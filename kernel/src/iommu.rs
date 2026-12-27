//! Unverified. The IOMMU (Arm's SMMUv3): the MMU through which devices access memory. It
//! uses page tables of the same format as the cores do, so a device can have an address
//! space like a program, and the verified kernel treats both in the same way.
//!
//! At boot, everything is blocked. Then we connect a device with an address space. When
//! that gets page tables, the kernel tells us, and only then can the device access what
//! is mapped there.
//!
//! After boot, all of this happens while we hold the kernel lock.

use crate::device_tree;
use crate::machine::{self, device_read, device_write};
use kernel::ipc::Lost;
use core::arch::asm;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};

/// Every device on PCI bus 0 has a number, its stream.
const STREAMS: usize = 256;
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
/// Which streams use which address space: 0 for none, or 1 + the number.
static SPACES: [AtomicUsize; STREAMS] = [const { AtomicUsize::new(0) }; STREAMS];
/// How many streams are not blocked.
static OPEN: AtomicUsize = AtomicUsize::new(0);

/// What the first word for a stream says if it can access nothing.
const BLOCKED: u64 = 1;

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
    for stream in &memory.streams {
        stream[0].store(BLOCKED, Relaxed);
    }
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
    command(&[FORGET_CONFIGURATION, FORGET_TRANSLATIONS]);
    control(1 << 3 | 1); // from now on, check all accesses
}

pub fn is_running() -> bool {
    REGISTERS.load(Relaxed) != 0
}

/// From now on, this device uses this address space, which has no page tables yet.
pub fn connect(stream: u64, space: usize) {
    SPACES[stream as usize].store(space + 1, Relaxed);
}

/// Make sure that no device uses an old translation of these address spaces any more.
pub fn forget_translations(lost: Lost) {
    // Usually no device uses any of them. Talking to the IOMMU is slow, so avoid it.
    let mut left = OPEN.load(Relaxed);
    for (stream, user) in SPACES.iter().enumerate() {
        if left == 0 {
            return;
        }
        if tables().streams[stream][0].load(Relaxed) != BLOCKED {
            left -= 1;
            let space = user.load(Relaxed) - 1;
            if (lost.from..lost.to).contains(&space) {
                return command(&[FORGET_TRANSLATIONS]);
            }
        }
    }
}

/// This address space has its page tables here now, or none any more.
pub fn load_tables(space: usize, root: Option<u64>) {
    if !is_running() {
        return;
    }
    for (stream, user) in SPACES.iter().enumerate() {
        if user.load(Relaxed) != space + 1 {
            continue;
        }
        // First block the device, so that it never sees a half of something.
        let entry = &tables().streams[stream];
        if entry[0].swap(BLOCKED, Relaxed) != BLOCKED {
            OPEN.fetch_sub(1, Relaxed);
        }
        command(&[FORGET_CONFIGURATION, FORGET_TRANSLATIONS]);
        let Some(root) = root else { continue };
        // Like TCR and MAIR in boot.s: 48-bit addresses, pages of 4 KB, tables read through
        // the shared caches, and the same two kinds of memory.
        let context = &tables().contexts[stream];
        let format = 16 | 1 << 8 | 1 << 10 | 3 << 12 // like TCR
            | 1 << 30          // there is no upper half
            | 1 << 31 | 5 << 32 | 1 << 41 // valid, 48-bit physical addresses, 64-bit format
            | 1 << 45 | 1 << 46 | 1 << 47 // refuse what is not allowed; not shared with cores
            | (stream as u64 + 1) << 48;
        context[1].store(root, Relaxed);
        context[3].store(0x04ff, Relaxed);
        context[0].store(format, Relaxed);
        // Read the context through the caches (1, 1, 3), and leave the kind of access as it is.
        entry[1].store(1 << 2 | 1 << 4 | 3 << 6 | 1 << 44, Relaxed);
        unsafe { asm!("dsb ish") };
        entry[0].store(physical(context) | 5 << 1 | 1, Relaxed); // translate
        OPEN.fetch_add(1, Relaxed);
        command(&[FORGET_CONFIGURATION, FORGET_TRANSLATIONS]);
    }
}
