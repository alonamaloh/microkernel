//! Unverified. The IOMMU (Arm's SMMUv3): the MMU through which devices access memory. It
//! uses page tables of the same format as the cores do, so a device can have an address
//! space like a program, and the verified kernel treats both in the same way.
//!
//! At boot, everything is blocked. Then we connect a device with an address space. When
//! that gets page tables, the kernel tells us, and only then can the device access what
//! is mapped there.
//!
//! What we write into its tables, and in which order, is verified: see streams.rs. Here are only the
//! registers, the memory, and the commands.
//!
//! After boot, all of this happens while we hold the kernel lock.

use crate::device_tree;
use crate::machine::{self, device_read, device_write};
use kernel::ipc::Lost;
use kernel::streams::{Hardware, Streams, Word, STREAMS};
use kernel::Ghost;
use core::arch::asm;
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

// Every device on PCI bus 0 has a number, its stream.
const COMMANDS: usize = 256;

/// What the IOMMU reads from memory.
#[repr(C, align(16384))]
pub struct Tables {
    /// What to do with each stream.
    streams: [[AtomicU64; 8]; STREAMS],
    /// For each stream that is not blocked: where its page tables are, and their format.
    contexts: [[AtomicU64; 8]; STREAMS],
    /// A ring of commands from us.
    commands: [[AtomicU64; 2]; COMMANDS],
}

impl Tables {
    pub fn empty() -> Tables {
        const ZERO: AtomicU64 = AtomicU64::new(0);
        Tables {
            streams: [const { [ZERO; 8] }; STREAMS],
            contexts: [const { [ZERO; 8] }; STREAMS],
            commands: [const { [ZERO; 2] }; COMMANDS],
        }
    }
}

/// Physical addresses, or 0 if there is no IOMMU.
static REGISTERS: AtomicU64 = AtomicU64::new(0);
static TABLES: AtomicU64 = AtomicU64::new(0);
/// How many commands we have given.
static GIVEN: AtomicU64 = AtomicU64::new(0);
/// Which device belongs to which address space. We only use this while we hold the kernel lock, or at boot.
struct State(UnsafeCell<Option<Streams>>);
unsafe impl Sync for State {}
static STATE: State = State(UnsafeCell::new(None));

fn streams() -> Option<&'static mut Streams> { unsafe { (*STATE.0.get()).as_mut() } }

// Its registers.
const CONTROL: u64 = 0x20;
const CONTROL_DONE: u64 = 0x24;
const MEMORY_TYPE: u64 = 0x28;
const STREAM_TABLE: u64 = 0x80;
const STREAM_TABLE_SIZE: u64 = 0x88;
const COMMAND_RING: u64 = 0x90;
const COMMANDS_GIVEN: u64 = 0x98;
const COMMANDS_DONE: u64 = 0x9c;

// Commands. The second word of the first one says that it is about everything.
const FORGET_CONFIGURATION: (u64, u64) = (0x04, 31);
const FORGET_TRANSLATIONS: (u64, u64) = (0x30, 0);
const FINISH: (u64, u64) = (0x46, 0);

fn tables() -> &'static Tables {
    unsafe { &*((machine::HIGH + TABLES.load(Relaxed)) as *const Tables) }
}

fn physical<T>(t: &T) -> u64 {
    t as *const T as u64 - machine::HIGH
}

pub fn registers() -> Option<(u64, u64)> {
    device_tree::iommu()
}

/// Give commands, and wait until the IOMMU has carried out all of them. In particular,
/// no device still uses what the IOMMU had to forget.
fn command(list: &[(u64, u64)]) {
    let base = REGISTERS.load(Relaxed);
    let mut given = GIVEN.load(Relaxed);
    for (a, b) in list.iter().chain([&FINISH]) {
        let place = &tables().commands[given as usize % COMMANDS];
        place[0].store(*a, Relaxed);
        place[1].store(*b, Relaxed);
        given += 1;
    }
    GIVEN.store(given, Relaxed);
    // The registers count up to twice the size of the ring.
    let count = (given % (2 * COMMANDS as u64)) as u32;
    unsafe { asm!("dsb ish") };
    device_write(base + COMMANDS_GIVEN, count);
    loop {
        let done = device_read(base + COMMANDS_DONE);
        assert!(done >> 24 & 0x7f == 0, "the IOMMU does not understand a command");
        if done == count {
            return;
        }
        core::hint::spin_loop();
    }
}

/// Switch the IOMMU on, with every device blocked.
pub fn start(memory: &'static Tables) {
    let Some((base, _)) = registers() else { return };
    let control = |value: u32| {
        device_write(base + CONTROL, value);
        while device_read(base + CONTROL_DONE) != value {}
    };
    REGISTERS.store(base, Relaxed);
    TABLES.store(physical(memory), Relaxed);
    let write = |register: u64, value: u64| {
        device_write(base + register, value as u32);
        device_write(base + register + 4, (value >> 32) as u32);
    };
    control(0);
    // It reads its tables through the shared caches.
    device_write(base + MEMORY_TYPE, 0xd75);
    write(STREAM_TABLE, physical(&memory.streams));
    device_write(base + STREAM_TABLE_SIZE, STREAMS.ilog2());
    write(COMMAND_RING, physical(&memory.commands) | COMMANDS.ilog2() as u64);
    device_write(base + COMMANDS_GIVEN, 0);
    device_write(base + COMMANDS_DONE, 0);
    control(1 << 3); // obey commands
    // Now it can forget what it may know from before. It blocks everything.
    unsafe { *STATE.0.get() = Some(Streams::start(&mut Iommu)) };
    control(1 << 3 | 1); // from now on, check all accesses
}

pub fn is_running() -> bool {
    REGISTERS.load(Relaxed) != 0
}

/// What the verified code needs from us.
struct Iommu;

impl Hardware for Iommu {
    fn context_address(&self, n: usize) -> u64 { physical(&tables().contexts[n]) }

    fn set(&mut self, n: usize, which: Word, word: u64, _: Ghost<Option<u64>>) {
        let (entry, context) = (&tables().streams[n], &tables().contexts[n]);
        let place = match which {
            Word::First => &entry[0],
            Word::Second => &entry[1],
            Word::Format => &context[0],
            Word::Root => &context[1],
            Word::Kinds => &context[3],
        };
        place.store(word, Relaxed);
        // The IOMMU sees this before whatever we write next.
        unsafe { asm!("dsb ish") };
    }

    fn forget_all(&mut self) { command(&[FORGET_CONFIGURATION, FORGET_TRANSLATIONS]); }

    fn forget_translations(&mut self) { command(&[FORGET_TRANSLATIONS]); }
}

/// From now on, this device uses this address space, which has no page tables yet.
pub fn connect(stream: u64, space: usize) {
    streams().unwrap().connect::<Iommu>(Ghost::assume_new_fallback(|| unreachable!()), stream as usize, space);
}

/// Make sure that no device uses an old translation of these address spaces any more.
pub fn forget_translations(lost: Lost) {
    if let Some(streams) = streams() { streams.forget(&mut Iommu, lost); }
}

/// This address space has its page tables here now, or none any more.
pub fn load_tables(space: usize, root: Option<u64>) {
    if let Some(streams) = streams() { streams.load(&mut Iommu, space, root); }
}
