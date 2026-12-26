//! Unverified glue: boot, start the user programs, and connect exceptions to
//! the verified kernel in the library.
#![no_std]
#![no_main]

mod image;
mod machine;
mod mmu;

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use kernel::context::Context;
use kernel::ipc::{Cap, Caps, Event, Kernel, Object, CORES, ENDPOINTS, SLOTS};
use kernel::lock::Lock;

const _: &[u8] = include_bytes!("../kernel.ld"); // rebuild when it changes

static CORE_1_IS_UP: AtomicBool = AtomicBool::new(false);

/// How often each core entered the kernel.
static ENTRIES: [AtomicU64; CORES] = [const { AtomicU64::new(0) }; CORES];

/// The kernel's state, behind its lock.
struct Global(UnsafeCell<MaybeUninit<Lock>>);
// Safe because `kmain` writes it once, before any core reads it.
unsafe impl Sync for Global {}
static KERNEL: Global = Global(UnsafeCell::new(MaybeUninit::uninit()));

// ------------------------------------------------ Who may do what: the policy

// Endpoints:
const TO_CONSOLE: usize = 0;
const TO_SQUARE: usize = 1;
const REPLY_TO_SENDER: usize = 2;
const REPLY_TO_SHELL: usize = 3;
const KEYBOARD: usize = 4; // the serial port's interrupts arrive here
const INPUT: usize = 5; // what was typed
const NEVER: usize = 6; // nobody can send here: a place to wait forever
#[cfg(feature = "hostile")]
const NOBODY_LISTENS: usize = 7;

const DEVICES: [bool; ENDPOINTS] = {
    let mut devices = [false; ENDPOINTS];
    devices[KEYBOARD] = true;
    devices
};

const fn send(endpoint: usize, badge: u64) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, receive: false, grant: false, badge })
}
const fn receive(endpoint: usize) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: false, receive: true, grant: false, badge: 0 })
}
/// For a client to receive replies. It may pass on copies, so that servers can
/// send there.
const fn reply(endpoint: usize) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, receive: true, grant: true, badge: 0 })
}
/// A page of memory. With `grant`, its owner can share it.
const fn page(address: u64, write: bool, grant: bool) -> Option<Cap> {
    Some(Cap { object: Object::Memory(address), send: write, receive: true, grant, badge: 0 })
}
/// These capabilities in the first slots, and nothing in the others.
const fn slots<const N: usize>(list: [Option<Cap>; N]) -> Caps {
    let mut caps = [None; SLOTS];
    let mut i = 0;
    while i < N {
        caps[i] = list[i];
        i += 1;
    }
    caps
}

struct Program {
    image: image::Image,
    serial_port: bool,
    caps: Caps,
    priority: usize,
}

/// Every user program. Servers run ahead of their clients, so that they answer
/// at once. The busy program gets whatever time is left.
fn programs() -> [Program; 6] {
    let hostile = cfg!(feature = "hostile");
    let free_page = free_page!();
    [
        Program { // console server
            image: image!("console"),
            serial_port: true,
            // Slot 1 is for a page that a client wants to have printed.
            caps: slots([receive(TO_CONSOLE)]),
            priority: 3,
        },
        Program { // keyboard driver
            image: image!("keyboard"),
            serial_port: true,
            // During the hostile tests, the shell must not wake up and print.
            caps: slots([
                receive(KEYBOARD),
                if hostile { None } else { send(INPUT, 1) },
                receive(NEVER),
            ]),
            priority: 3,
        },
        Program { // square server
            image: image!("square"),
            serial_port: false,
            // Clients say where to send the reply. That goes into slot 1.
            caps: slots([receive(TO_SQUARE)]),
            priority: 2,
        },
        Program { // shell
            image: image!("shell"),
            serial_port: false,
            caps: slots([
                send(TO_CONSOLE, 3),
                receive(INPUT),
                send(TO_SQUARE, 2),
                reply(REPLY_TO_SHELL),
            ]),
            priority: 2,
        },
        Program { // sender, or a hostile program in its place
            #[cfg(not(feature = "hostile"))]
            image: image!("sender"),
            #[cfg(feature = "hostile")]
            image: image!("hostile"),
            serial_port: false,
            caps: slots([
                send(TO_CONSOLE, 1),
                send(TO_SQUARE, 1),
                reply(REPLY_TO_SENDER),
                #[cfg(not(feature = "hostile"))]
                page(free_page, true, true),
                #[cfg(feature = "hostile")]
                send(NOBODY_LISTENS, 1),
                #[cfg(feature = "hostile")]
                page(free_page, true, false),
                #[cfg(feature = "hostile")]
                page(free_page, false, false),
            ]),
            priority: 1,
        },
        Program { // busy
            image: image!("busy"),
            serial_port: false,
            // It must not print during the hostile tests.
            caps: if hostile { slots([]) } else {
                slots([send(TO_CONSOLE, 2), send(INPUT, 2), receive(NEVER)])
            },
            priority: 0,
        },
    ]
}

// ----------------------------------------------------------------------- Boot

#[no_mangle]
extern "C" fn kmain() -> ! {
    // Which hostile program to run: attack.sh has QEMU put the number here.
    #[cfg(feature = "hostile")]
    let test = unsafe { ((machine::HIGH + 0x4900_0000) as *const u64).read_volatile() };
    let programs = programs();
    let memory = |p: &Program| mmu::Memory { image: p.image, serial_port: p.serial_port };
    let spaces = mmu::build(programs.each_ref().map(memory));
    unsafe { machine::use_kernel_tables(mmu::root_address(spaces.kernel)) };
    println!("kernel: core 0 running at EL{}, on verified page tables", machine::exception_level());
    mmu::compare_with_hardware(&spaces);
    machine::set_up_shared_interrupts();

    let tables = unsafe { mmu::take_tables() };
    let mut k = Kernel::new(DEVICES, tables, spaces.nobody);
    for (t, p) in programs.into_iter().enumerate() {
        #[allow(unused_mut)]
        let mut ctx = Context::starting_at(p.image.entry());
        #[cfg(feature = "hostile")]
        {
            ctx.x[20] = test;
        }
        k.start(t, ctx, spaces.users[t], p.caps, p.priority);
    }
    unsafe { (*KERNEL.0.get()).write(Lock::new(k)) };
    println!("kernel: starting user programs on {CORES} cores");
    start_core_1(mmu::root_address(spaces.kernel));
    machine::set_up_interrupts();
    machine::run_threads()
}

fn start_core_1(tables: u64) {
    let r = machine::start_second_core(tables);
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

// ------------------------------------------------ Into and out of the kernel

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
        machine::Interrupt::SerialPort => Event::Interrupt { endpoint: KEYBOARD },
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
        if next.mapped {
            machine::publish_tables();
        }
        if next.rearm == Some(KEYBOARD) {
            machine::allow_serial_interrupt();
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

/// No thread can run, on any core, and no device can change that.
fn finish() -> ! {
    static FINISHING: AtomicBool = AtomicBool::new(false);
    if FINISHING.swap(true, Ordering::Relaxed) {
        machine::sleep(); // the other core is already doing this
    }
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
