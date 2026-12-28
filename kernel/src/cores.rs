//! Unverified. What belongs to one core: its stack, and some data that only this core
//! changes. All of it is allocated at boot, for as many cores as the machine has.

use crate::machine;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

const STACK_SIZE: u64 = 0x4_0000;
/// An unmapped page below the stack, so that overflowing it faults; the stack; and right
/// behind it, on a page of its own, `Core`. Thus one register is enough to find both.
const STRIDE: u64 = 4096 + STACK_SIZE + 4096;

/// boot.s knows where the first two fields are.
#[repr(C)]
pub struct Core {
    kernel_tables: AtomicU64,
    /// Our number for it, from 0. The kernel's state uses only this.
    pub index: usize,
    /// The number by which the hardware knows it.
    pub hardware_id: u64,
    /// Its part of the interrupt controller.
    pub interrupts: AtomicU64,
    /// How often it entered the kernel.
    pub entries: AtomicU64,
    /// The address space that it runs, or ran last.
    pub running: AtomicUsize,
    /// When the time slice of its thread ends, and when the clock server wants to hear from
    /// it: on the machine's clock, or `u64::MAX` for never.
    pub slice_end: AtomicU64,
    /// Whose slice this is.
    pub thread: AtomicUsize,
    pub alarm: AtomicU64,
    /// Can the program that it runs read the clock?
    pub shows_clock: AtomicBool,
    is_up: AtomicBool,
}
const _: () = assert!(core::mem::size_of::<Core>() <= 4096);

/// Physical address of the memory for all cores.
static START: AtomicU64 = AtomicU64::new(0);
static ALL_READY: AtomicBool = AtomicBool::new(false);

pub fn memory_for(cores: usize) -> u64 {
    cores as u64 * STRIDE
}

/// The part of the memory for core `i` that must be mapped.
pub fn mapped(i: usize) -> (u64, u64) {
    let start = START.load(Ordering::Relaxed) + i as u64 * STRIDE;
    (start + 4096, start + STRIDE)
}

fn address(i: usize) -> u64 {
    mapped(i).1 - 4096
}

/// Core number `i`, which must have been set up.
pub fn core(i: usize) -> &'static Core {
    unsafe { &*((machine::HIGH + address(i)) as *const Core) }
}

/// The core that runs this.
pub fn this_core() -> &'static Core {
    unsafe { &*machine::core_register() }
}

/// Call this first, with the address of enough memory.
pub fn set_memory(start: u64) {
    START.store(start, Ordering::Relaxed);
}

fn set_up(index: usize, hardware_id: u64, kernel_tables: u64) {
    let core = Core {
        kernel_tables: AtomicU64::new(kernel_tables),
        index,
        hardware_id,
        interrupts: AtomicU64::new(0),
        entries: AtomicU64::new(0),
        running: AtomicUsize::new(usize::MAX),
        slice_end: AtomicU64::new(u64::MAX),
        thread: AtomicUsize::new(usize::MAX),
        alarm: AtomicU64::new(u64::MAX),
        shows_clock: AtomicBool::new(false),
        is_up: AtomicBool::new(false),
    };
    unsafe { ((machine::HIGH + address(index)) as *mut Core).write(core) };
}

/// The core that runs this becomes core 0. It keeps the stack from boot for now.
pub fn set_up_first(kernel_tables: u64) {
    set_up(0, machine::hardware_id(), kernel_tables);
    machine::set_core_register(core(0));
}

/// Start another core, and give it the number `index`. It will wait for `let_all_go`.
/// Returns false if the machine cannot start it: then the number is still free.
pub fn start(index: usize, hardware_id: u64, kernel_tables: u64) -> bool {
    set_up(index, hardware_id, kernel_tables);
    if machine::start_core(hardware_id, address(index)) != 0 {
        return false;
    }
    while !core(index).is_up.load(Ordering::Acquire) {
        core::hint::spin_loop();
    }
    true
}

/// The other cores call this once they are running on the kernel's page tables.
pub fn wait_until_all_ready() {
    this_core().is_up.store(true, Ordering::Release);
    while !ALL_READY.load(Ordering::Acquire) {
        core::hint::spin_loop();
    }
}

pub fn let_all_go() {
    ALL_READY.store(true, Ordering::Release);
}
