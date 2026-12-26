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
use kernel::ipc::{Cap, Caps, Kernel};

static SECOND_CORE_IS_UP: AtomicBool = AtomicBool::new(false);
static TICKS: AtomicU64 = AtomicU64::new(0);

/// The kernel's state. Only core 0 runs threads for now, and it cannot be
/// interrupted inside the kernel, so nothing else can touch this. The kernel
/// lock belongs in `kernel_state` as soon as core 1 runs threads too.
struct Global(UnsafeCell<MaybeUninit<Kernel>>);
unsafe impl Sync for Global {}
static KERNEL: Global = Global(UnsafeCell::new(MaybeUninit::uninit()));

/// # Safety
/// Drop the previous reference first, and call it only after `kmain` has
/// stored a `Kernel`.
unsafe fn kernel_state() -> &'static mut Kernel {
    (*KERNEL.0.get()).assume_init_mut()
}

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
    start_core_1(&spaces);

    let mut k = Kernel::new();
    // Servers run ahead of their clients, so that they answer at once. The busy
    // program gets whatever time is left, even though it starts first.
    let main = Context::starting_at(mmu::USER_CODE);
    k.start(BUSY, main, spaces.busy, BUSY_CAPS, 0);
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
    unsafe { (*KERNEL.0.get()).write(k) };
    println!("kernel: starting user programs");
    machine::set_up_timer();
    run_next(0)
}

fn start_core_1(spaces: &mmu::Spaces) {
    let r = machine::start_second_core(mmu::root_address(spaces.kernel));
    if r != 0 {
        panic!("could not start core 1 (error {r})");
    }
    while !SECOND_CORE_IS_UP.load(Ordering::Acquire) {
        core::hint::spin_loop();
    }
}

#[no_mangle]
extern "C" fn secondary_main() -> ! {
    // Core 0 stays quiet until the flag is set, so the two never print at once.
    println!("kernel: core {} running too, idle for now", machine::core_id());
    SECOND_CORE_IS_UP.store(true, Ordering::Release);
    machine::sleep()
}

/// Called by boot.s with the current thread's registers already saved.
#[no_mangle]
extern "C" fn handle_trap(cause: u64, address: u64) -> ! {
    const SYSTEM_CALL: u64 = 0x15;
    let core = machine::core_id() as usize;
    let k = unsafe { kernel_state() };
    if cause >> 26 == SYSTEM_CALL {
        k.syscall(core);
    } else {
        let t = k.current[core].unwrap();
        let pc = k.threads[t].ctx.pc;
        print!("kernel: stopping thread {t} for an illegal operation at {pc:#x} (cause {cause:#x}");
        if matches!(cause >> 26, 0x20 | 0x24) {
            print!(", address {address:#x}"); // only memory faults have one
        }
        println!(")");
        k.fault(core);
    }
    run_next(core)
}

/// Called by boot.s when an interrupt stopped the current thread, whose
/// registers are already saved.
#[no_mangle]
extern "C" fn handle_interrupt() -> ! {
    let core = machine::core_id() as usize;
    if machine::acknowledge_interrupt() {
        TICKS.fetch_add(1, Ordering::Relaxed);
        unsafe { kernel_state() }.preempt(core);
    }
    run_next(core)
}

/// Let the most important thread that is ready continue.
fn run_next(core: usize) -> ! {
    let k = unsafe { kernel_state() };
    let before = k.current[core];
    k.schedule(core);
    if k.current[core] != before {
        machine::start_time_slice(); // whoever is next gets a full one
    }
    let Some(t) = k.current[core] else {
        println!("kernel: no thread can run after {} timer interrupts; powering off",
                 TICKS.load(Ordering::Relaxed));
        machine::power_off()
    };
    let thread = &mut k.threads[t];
    unsafe { machine::resume(&mut thread.ctx, mmu::ttbr0(thread.space)) }
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("kernel: {info}");
    machine::power_off()
}
