//! Unverified glue: boot, start the user programs, and connect exceptions to
//! the verified kernel in the library.
#![no_std]
#![no_main]

mod machine;
mod mmu;

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use kernel::context::Context;
use kernel::ipc::{Cap, Caps, Event, Kernel, CORES};
use kernel::lock::Lock;

static CORE_1_IS_UP: AtomicBool = AtomicBool::new(false);

/// How often each core entered the kernel.
static ENTRIES: [AtomicU64; CORES] = [const { AtomicU64::new(0) }; CORES];

/// The kernel's state, behind its lock.
struct Global(UnsafeCell<MaybeUninit<Lock>>);
// Safe because `kmain` writes it once, before any core reads it.
unsafe impl Sync for Global {}
static KERNEL: Global = Global(UnsafeCell::new(MaybeUninit::uninit()));

const SENDER: usize = 0;
const CONSOLE: usize = 1;
const BUSY: usize = 2;

const SQUARE: usize = 3;

// Who may talk to whom. Endpoints:
const TO_CONSOLE: usize = 0;
const TO_SQUARE: usize = 1;
const REPLY_TO_SENDER: usize = 2;

const fn may_send(endpoint: usize, badge: u64) -> Option<Cap> {
    Some(Cap { endpoint, send: true, receive: false, badge })
}
const fn may_receive(endpoint: usize) -> Option<Cap> {
    Some(Cap { endpoint, send: false, receive: true, badge: 0 })
}

const CONSOLE_CAPS: Caps = [may_receive(TO_CONSOLE), None, None, None];
const SENDER_CAPS: Caps =
    [may_send(TO_CONSOLE, 1), may_send(TO_SQUARE, 1), may_receive(REPLY_TO_SENDER), None];
const BUSY_CAPS: Caps = [may_send(TO_CONSOLE, 2), None, None, None];
const SQUARE_CAPS: Caps = [may_receive(TO_SQUARE), may_send(REPLY_TO_SENDER, 0), None, None];

#[no_mangle]
extern "C" fn kmain() -> ! {
    // Which hostile program to run: attack.sh has QEMU put the number here.
    #[cfg(feature = "hostile")]
    let test = unsafe { ((machine::HIGH + 0x4900_0000) as *const u64).read_volatile() };
    let spaces = mmu::build();
    unsafe { machine::use_kernel_tables(mmu::root_address(spaces.kernel)) };
    println!("kernel: core 0 running at EL{}, on verified page tables", machine::exception_level());
    mmu::compare_with_hardware(&spaces);
    machine::set_up_shared_interrupts();

    let mut k = Kernel::new();
    // Servers run ahead of their clients, so that they answer at once. The busy
    // program gets whatever time is left, even though it starts first.
    let main = Context::starting_at(mmu::USER_CODE);
    let busy_caps = if cfg!(feature = "hostile") { [None; 4] } else { BUSY_CAPS };
    k.start(BUSY, main, spaces.busy, busy_caps, 0);
    #[cfg(not(feature = "hostile"))]
    k.start(SENDER, main, spaces.sender, SENDER_CAPS, 1);
    #[cfg(feature = "hostile")]
    {
        let mut ctx = main;
        ctx.x[20] = test;
        let [console, square, reply, _] = SENDER_CAPS;
        const NOBODY_LISTENS: usize = 3;
        let caps = [console, square, reply, may_send(NOBODY_LISTENS, 1)];
        k.start(SENDER, ctx, spaces.sender, caps, 1);
    }
    k.start(SQUARE, main, spaces.square, SQUARE_CAPS, 2);
    k.start(CONSOLE, main, spaces.console, CONSOLE_CAPS, 3);
    unsafe { (*KERNEL.0.get()).write(Lock::new(k)) };
    println!("kernel: starting user programs on {CORES} cores");
    start_core_1(&spaces);
    machine::set_up_interrupts();
    machine::run_threads()
}

fn start_core_1(spaces: &mmu::Spaces) {
    let r = machine::start_second_core(mmu::root_address(spaces.kernel));
    if r != 0 {
        panic!("could not start core 1 (error {r})");
    }
    while !CORE_1_IS_UP.load(Ordering::Acquire) {
        core::hint::spin_loop();
    }
}

#[no_mangle]
extern "C" fn secondary_main() -> ! {
    machine::set_up_interrupts();
    CORE_1_IS_UP.store(true, Ordering::Release);
    machine::run_threads()
}

/// Called by boot.s for each core's first thread. Fills in `ctx`.
#[no_mangle]
extern "C" fn first_thread(ctx: &mut MaybeUninit<Context>) {
    enter(ctx.write(Context::starting_at(0)), Event::Nothing);
}

/// Called by boot.s for a system call or a fault in user code, whose registers
/// are in `ctx`. On return, boot.s continues with whatever is in `ctx` then.
#[no_mangle]
extern "C" fn handle_trap(ctx: &mut Context, cause: u64, address: u64) {
    const SYSTEM_CALL: u64 = 0x15;
    if cause >> 26 == SYSTEM_CALL {
        enter(ctx, Event::SystemCall);
        return;
    }
    let core = machine::core_id();
    let pc = ctx.pc;
    if matches!(cause >> 26, 0x20 | 0x24) {
        println!("kernel: core {core} stops its thread for an illegal access to {address:#x} \
                  (at {pc:#x}, cause {cause:#x})");
    } else {
        println!("kernel: core {core} stops its thread for an illegal operation \
                  (at {pc:#x}, cause {cause:#x})");
    }
    enter(ctx, Event::Fault);
}

/// Called by boot.s for an interrupt in user code, in the same way.
#[no_mangle]
extern "C" fn handle_interrupt(ctx: &mut Context) {
    enter(ctx, which_event());
}

fn which_event() -> Event {
    match machine::acknowledge_interrupt() {
        machine::Interrupt::Timer => Event::TimeUp,
        machine::Interrupt::Reschedule | machine::Interrupt::None => Event::Nothing,
    }
}

/// Have the verified kernel handle an event, and do what it says. Returns when
/// this core has a thread to run, with its registers in `ctx`.
fn enter(ctx: &mut Context, mut event: Event) {
    let lock = unsafe { (*KERNEL.0.get()).assume_init_ref() };
    let core = machine::core_id() as usize;
    assert!(core < CORES);
    loop {
        ENTRIES[core].fetch_add(1, Ordering::Relaxed);
        let next = lock.enter(core, ctx, event).expect("event without a thread");
        if let Some(other) = next.interrupt {
            machine::interrupt_core(other);
        }
        if let Some(space) = next.space {
            machine::set_low_tables(Some(mmu::ttbr0(space)));
            if next.changed {
                machine::start_time_slice(); // whoever is next gets a full one
            }
            return;
        }
        machine::set_low_tables(None);
        machine::stop_timer();
        if next.finished {
            finish();
        }
        machine::wait_for_interrupt();
        event = which_event();
    }
}

/// No thread can run, on any core.
fn finish() -> ! {
    let [a, b] = [0, 1].map(|core: usize| ENTRIES[core].load(Ordering::Relaxed));
    println!("kernel: no thread can run; powering off (core 0 entered the kernel {a} times, \
              core 1 {b} times)");
    machine::power_off()
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("kernel: {info}");
    machine::power_off()
}
