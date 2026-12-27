//! Unverified glue: boot, start the user programs, and connect exceptions to
//! the verified kernel in the library.
#![no_std]
#![no_main]

mod cores;
mod device_tree;
mod image;
mod iommu;
mod log;
mod machine;
mod mmu;
mod pci;

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use cores::this_core;
use kernel::context::Context;
use kernel::ipc::{Cap, Caps, Endpoint, Event, Kernel, Kind, Object, Tables, Thread, BOOT_SLOTS};
use kernel::captable::Segment;
use kernel::lock::Lock;
use kernel::space::Space;

const _: &[u8] = include_bytes!("../kernel.ld"); // rebuild when it changes

/// How many cores take part.
static CORES: AtomicUsize = AtomicUsize::new(0);

const CONSOLE_SPACE: usize = 0; // it is the first program

fn is_running_console() -> bool {
    this_core().running.load(Ordering::Relaxed) == CONSOLE_SPACE
}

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
#[cfg(feature = "hostile")]
const TO_VICTIM: usize = 8;
#[cfg(not(feature = "hostile"))]
const TO_CONSUMER: usize = 9;
#[cfg(not(feature = "hostile"))]
const TO_PRODUCER: usize = 10;
#[cfg(not(feature = "hostile"))]
const TO_PARENT: usize = 11;

const DISK_INTERRUPT: usize = 12; // the disk has done something

#[cfg(not(feature = "hostile"))]
const TO_DISK: usize = 13;
#[cfg(not(feature = "hostile"))]
const REPLY_TO_FILES: usize = 14;
#[cfg(not(feature = "hostile"))]
const TO_FILES: usize = 15;
#[cfg(not(feature = "hostile"))]
const FILES_TO_SHELL: usize = 16;

/// The clock server hears from its clients here, and from the kernel's clock.
const TO_CLOCK: usize = 17;
#[cfg(not(feature = "hostile"))]
const FOR_PROGRAMS: usize = 18;

/// The others are spare.
const USED_ENDPOINTS: usize = 19;

const DEVICES: &[usize] = &[KEYBOARD, DISK_INTERRUPT];
/// Which interrupts these are, or 0 if there is no such device.
static INTERRUPTS: [AtomicU64; DEVICES.len()] = [const { AtomicU64::new(0) }; DEVICES.len()];

/// The rights that are left out below.
const NOTHING: Cap = Cap {
    object: Object::Endpoint(0),
    send: false,
    receive: false,
    grant: false,
    own: false,
    badge: 0,
    mapped: None,
};
const fn send(endpoint: usize, badge: u64) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, receive: false, badge, ..NOTHING })
}
const fn receive(endpoint: usize) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: false, receive: true, ..NOTHING })
}
/// For a client to receive replies. It may pass on copies, so that servers can
/// send there, and take them back.
const fn reply(endpoint: usize) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, receive: true, grant: true, own: true, ..NOTHING })
}
/// A page of memory. Its owner can lend it, take it back, or move it to somebody
/// else. If it is `live`, others can read it while one writes.
const fn page(address: u64, live: bool) -> Option<Cap> {
    memory(address, 1, live)
}
const fn memory(address: u64, pages: u64, live: bool) -> Option<Cap> {
    let object = Object::Memory { frame: address, pages, live };
    Some(Cap { object, send: true, receive: true, grant: true, own: true, ..NOTHING })
}
/// All the memory that nobody else uses. The last part is for others: see `PAGES`.
#[cfg(not(feature = "hostile"))]
fn free_memory(free: Free) -> Option<Cap> {
    memory(free.start, (free.end - free.start) / 4096 - PAGES.iter().sum::<u64>(), false)
}
/// Control over so many threads, which have no program at boot.
const fn spare_threads(first: usize, count: usize) -> Option<Cap> {
    let object = Object::Range { of: Kind::Threads, first, count };
    Some(Cap { object, grant: true, own: true, ..NOTHING })
}
/// So many endpoints that nobody uses yet.
const fn spare_endpoints(first: usize, count: usize) -> Option<Cap> {
    let object = Object::Range { of: Kind::Endpoints, first, count };
    Some(Cap { object, grant: true, own: true, ..NOTHING })
}
/// The kernel's messages, for the console server to print. The kernel writes
/// them, so nobody else may.
fn kernel_log() -> Option<Cap> {
    let object = Object::Memory { frame: log::physical_address(), pages: 1, live: true };
    Some(Cap { object, receive: true, ..NOTHING })
}
/// A page that nobody ever writes to.
#[cfg(feature = "hostile")]
const fn constant_page(address: u64) -> Option<Cap> {
    let object = Object::Memory { frame: address, pages: 1, live: false };
    Some(Cap { object, receive: true, ..NOTHING })
}
/// These capabilities in the first slots, and nothing in the others.
const fn slots<const N: usize>(list: [Option<Cap>; N]) -> Caps {
    let mut caps = [None; BOOT_SLOTS];
    let mut i = 0;
    while i < N {
        caps[i] = list[i];
        i += 1;
    }
    caps
}

/// So many slots that no thread has yet.
const fn spare_slots(first: usize, count: usize) -> Option<Cap> {
    let object = Object::Range { of: Kind::Slots, first, count };
    Some(Cap { object, grant: true, own: true, ..NOTHING })
}
/// The programs that are there at boot get the first slots. The one that can start very many
/// others gets many, and so does the clock server.
const fn used_slots(total_slots: usize) -> usize {
    if cfg!(feature = "hostile") {
        PROGRAMS * PROGRAM_SLOTS
    } else {
        (PROGRAMS - 2) * PROGRAM_SLOTS + total_slots / 4 + clock_slots(total_slots)
    }
}
/// The clock server needs one for everybody who sleeps.
const fn clock_slots(total_slots: usize) -> usize {
    total_slots / 32
}

struct Program {
    image: image::Image,
    serial_port: bool,
    /// Is it the disk driver? Then its arguments say where in the disk's registers what is.
    disk: bool,
    caps: Caps,
    /// How many slots for capabilities it has.
    slots: usize,
    priority: usize,
}

/// Every user program. Servers run ahead of their clients, so that they answer
/// at once. The busy program gets whatever time is left.
const PROGRAMS: usize = if cfg!(feature = "hostile") { 7 } else { 12 };
/// It is the last one.
const CLOCK_SPACE: usize = if cfg!(feature = "hostile") { usize::MAX } else { PROGRAMS - 1 };
/// The disk has an address space like a thread, but no program will ever run there. The
/// other threads come behind.
const DISK_SPACE: usize = PROGRAMS;
/// How many slots the programs have that are there at boot, except for two of them.
const PROGRAM_SLOTS: usize = if cfg!(feature = "hostile") { BOOT_SLOTS } else { 2 * BOOT_SLOTS };
/// How many pages some of them own, at the end of memory: the disk driver, its two buffers,
/// the file server, and the shell, which needs them for the programs that it starts.
#[cfg(not(feature = "hostile"))]
const PAGES: [u64; 5] = [64, 64, 64, 128, 0x2000];
/// Where these parts begin.
#[cfg(not(feature = "hostile"))]
fn part(free: Free, which: usize, live: bool) -> Option<Cap> {
    let behind: u64 = PAGES[which..].iter().sum();
    memory(free.end - behind * 4096, PAGES[which], live)
}
#[allow(unused_variables)]
fn programs(free: Free, threads: usize, total_slots: usize) -> [Program; PROGRAMS] {
    let hostile = cfg!(feature = "hostile");
    [
        Program { // console server
            image: image!("console"),
            serial_port: true,
            disk: false,
            // Slot 1 is for replying to a client. Then there is a page to lend
            // to each of the clients 1 to 5.
            caps: slots([
                receive(TO_CONSOLE),
                None,
                page(free_page!(), false),
                page(free_page!(), false),
                page(free_page!(), false),
                page(free_page!(), false),
                page(free_page!(), false),
                kernel_log(),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 3,
        },
        Program { // keyboard driver
            image: image!("keyboard"),
            serial_port: true,
            disk: false,
            // During the hostile tests, the shell must not wake up and print.
            caps: slots([
                receive(KEYBOARD),
                if hostile { None } else { send(INPUT, 1) },
                receive(NEVER),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 3,
        },
        Program { // square server
            #[cfg(not(feature = "hostile"))]
            image: image!("square"),
            #[cfg(feature = "hostile")]
            image: image!("square_both"),
            serial_port: false,
            disk: false,
            // Clients say where to send the reply. That goes into slot 1.
            caps: slots([receive(TO_SQUARE)]),
            slots: PROGRAM_SLOTS,
            priority: 2,
        },
        Program { // shell
            image: image!("shell"),
            serial_port: false,
            disk: false,
            caps: slots([
                // It passes this on to the programs that it starts.
                Some(Cap { grant: true, ..send(TO_CONSOLE, 3).unwrap() }),
                reply(INPUT),
                send(TO_SQUARE, 2),
                reply(REPLY_TO_SHELL),
                #[cfg(not(feature = "hostile"))]
                send(TO_FILES, 1),
                #[cfg(not(feature = "hostile"))]
                reply(FILES_TO_SHELL),
                #[cfg(not(feature = "hostile"))]
                spare_threads(DISK_SPACE + 1, 1),
                #[cfg(not(feature = "hostile"))]
                spare_slots(used_slots(total_slots) + BOOT_SLOTS, BOOT_SLOTS),
                #[cfg(not(feature = "hostile"))]
                part(free, 4, false),
                #[cfg(not(feature = "hostile"))]
                None,
                #[cfg(not(feature = "hostile"))]
                None,
                // These are for the programs that it starts too.
                #[cfg(not(feature = "hostile"))]
                Some(Cap { grant: true, ..send(TO_CLOCK, 1).unwrap() }),
                #[cfg(not(feature = "hostile"))]
                reply(FOR_PROGRAMS),
                #[cfg(not(feature = "hostile"))]
                Some(Cap { grant: true, ..send(TO_FILES, 2).unwrap() }),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 2,
        },
        Program { // sender, or a hostile program in its place
            #[cfg(not(feature = "hostile"))]
            image: image!("sender"),
            #[cfg(feature = "hostile")]
            image: image!("hostile"),
            serial_port: false,
            disk: false,
            caps: slots([
                send(TO_CONSOLE, 1),
                send(TO_SQUARE, 1),
                reply(REPLY_TO_SENDER),
                #[cfg(feature = "hostile")]
                send(NOBODY_LISTENS, 1),
                #[cfg(feature = "hostile")]
                page(free_page!(), false),
                #[cfg(feature = "hostile")]
                page(free_page!(), true),
                #[cfg(feature = "hostile")]
                constant_page(free_page!()),
                #[cfg(feature = "hostile")]
                send(TO_VICTIM, 1),
                #[cfg(feature = "hostile")]
                spare_threads(PROGRAMS, 2),
                #[cfg(feature = "hostile")]
                memory(free.start, 3, false),
                #[cfg(feature = "hostile")]
                memory(free.start + 3 * 4096, 4, false),
                #[cfg(feature = "hostile")]
                spare_endpoints(USED_ENDPOINTS, 2),
                #[cfg(feature = "hostile")]
                None,
                #[cfg(feature = "hostile")]
                None,
                #[cfg(feature = "hostile")]
                spare_slots(used_slots(total_slots), 20),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
        Program { // busy
            image: image!("busy"),
            serial_port: false,
            disk: false,
            // It must not print during the hostile tests.
            caps: if hostile { slots([]) } else {
                slots([send(TO_CONSOLE, 2), send(INPUT, 2), receive(NEVER)])
            },
            slots: PROGRAM_SLOTS,
            priority: 0,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // sends numbers to the next one, through shared memory
            image: image!("producer"),
            serial_port: false,
            disk: false,
            caps: slots([None, send(TO_CONSUMER, 1), reply(TO_PRODUCER)]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // consumer. It owns both pages of the queue
            image: image!("consumer"),
            serial_port: false,
            disk: false,
            caps: slots([
                send(TO_CONSOLE, 4),
                receive(TO_CONSUMER),
                None,
                page(free_page!(), true),
                page(free_page!(), true),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // creates and destroys other programs, with its own pages
            #[cfg(not(feature = "bench"))]
            image: image!("parent"),
            #[cfg(all(feature = "bench", not(feature = "scale")))]
            image: image!("bench"),
            #[cfg(feature = "scale")]
            image: image!("scale"),
            serial_port: false,
            disk: false,
            caps: slots([
                send(TO_CONSOLE, 4),
                reply(TO_PARENT),
                spare_threads(DISK_SPACE + 2, threads - DISK_SPACE - 2),
                free_memory(free),
                spare_endpoints(USED_ENDPOINTS, threads - USED_ENDPOINTS),
                spare_slots(used_slots(total_slots) + 2 * BOOT_SLOTS,
                    total_slots - used_slots(total_slots) - 2 * BOOT_SLOTS),
            ]),
            slots: total_slots / 4,
            priority: 1,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // disk driver
            image: image!("disk"),
            serial_port: false,
            disk: true,
            caps: slots([
                send(TO_CONSOLE, 5),
                spare_threads(DISK_SPACE, 1),
                spare_slots(used_slots(total_slots), BOOT_SLOTS),
                part(free, 0, false),
                page(free_page!(), true),
                page(free_page!(), true),
                // The registers of the disk.
                pci::disk_registers()
                    .and_then(|(start, end)| memory(start, (end - start) / 4096, true)),
                receive(DISK_INTERRUPT),
                receive(TO_DISK),
                part(free, 1, true),
                part(free, 2, true),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // file server
            image: image!("files"),
            serial_port: false,
            disk: false,
            caps: slots([
                send(TO_CONSOLE, 5),
                receive(TO_FILES),
                send(TO_DISK, 1),
                reply(REPLY_TO_FILES),
                part(free, 3, false),
            ]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
        #[cfg(not(feature = "hostile"))]
        Program { // clock server
            image: image!("clock"),
            serial_port: false,
            disk: false,
            caps: slots([receive(TO_CLOCK)]),
            slots: clock_slots(total_slots),
            priority: 3,
        },
        #[cfg(feature = "hostile")]
        Program { // borrows a page, and does not want to give it back
            image: image!("victim"),
            serial_port: false,
            disk: false,
            caps: slots([receive(TO_VICTIM)]),
            slots: PROGRAM_SLOTS,
            priority: 1,
        },
    ]
}

// ----------------------------------------------------------------------- Boot

/// Memory that nobody uses yet: physical addresses.
#[derive(Clone, Copy)]
struct Free {
    start: u64,
    end: u64,
}

impl Free {
    /// A table for as long as the machine runs.
    fn table<T>(&mut self, n: usize, element: impl Fn(usize) -> T) -> &'static mut [T] {
        self.start = self.start.next_multiple_of(core::mem::align_of::<T>() as u64);
        let first = (machine::HIGH + self.start) as *mut T;
        self.start += (n * core::mem::size_of::<T>()) as u64;
        assert!(self.start <= self.end, "not enough memory");
        for i in 0..n {
            unsafe { first.add(i).write(element(i)) };
        }
        unsafe { core::slice::from_raw_parts_mut(first, n) }
    }
}

/// This part of the memory is for the kernel's tables. It decides how many threads there
/// can be, and as many endpoints.
const FOR_TABLES: u64 = 64;

/// On average. How many a thread really has is up to whoever starts a program there.
const SLOTS_PER_THREAD: usize = 32;

fn number_of_threads(ram: u64) -> usize {
    use core::mem::size_of;
    let each = size_of::<Thread>() + size_of::<Endpoint>() + size_of::<Option<Space>>()
        + size_of::<Segment>()
        + SLOTS_PER_THREAD * (size_of::<Option<Cap>>() + 3 * size_of::<usize>());
    ((ram / FOR_TABLES) as usize / each).max(USED_ENDPOINTS + 2)
}

#[no_mangle]
extern "C" fn kmain() -> ! {
    // Which hostile program to run: attack.sh has QEMU put the number here.
    #[cfg(feature = "hostile")]
    let test = unsafe { ((machine::HIGH + 0x4900_0000) as *const u64).read_volatile() };
    let end_of_ram = device_tree::end_of_ram();
    let mut cores = 0;
    device_tree::for_each_core(|_| cores += 1);
    // The stacks and tables come right behind the kernel, and are protected like it.
    let start = machine::layout().kernel_end;
    cores::set_memory(start);
    let mut free = Free { start: start + cores::memory_for(cores), end: end_of_ram };
    let interrupts = || (0..).map_while(device_tree::interrupts_per_core);
    let kernel_space = mmu::kernel_space(
        free.table(mmu::tables_for_kernel(cores), |_| mmu::Table([0; 512])),
        cores, start + cores::memory_for(cores), end_of_ram, interrupts());
    cores::set_up_first(kernel_space.base);
    let threads = number_of_threads(end_of_ram - device_tree::RAM);
    let total_slots = threads * SLOTS_PER_THREAD;
    let mut tables = Tables {
        threads: free.table(threads, Kernel::unused),
        endpoints: free.table(threads, |_| Kernel::quiet()),
        cells: free.table(total_slots, |_| None),
        holders: free.table(total_slots, |_| 0),
        next: free.table(total_slots, |_| 0),
        prev: free.table(total_slots, |_| 0),
        segments: free.table(threads, |_| Segment { first: 0, count: 0 }),
        closing: free.table(threads + (end_of_ram / 4096) as usize, |_| false),
        current: free.table(cores, |_| None),
        guests: free.table(threads, |_| 0),
    };
    let list = free.table(threads, |_| None);
    let for_iommu = &free.table(1, |_| iommu::Tables::empty())[0];
    free.start = free.start.next_multiple_of(2 << 20); // so that large pages fit
    let programs = programs(free, threads, total_slots);
    let memory = |p: &Program| mmu::Memory { image: p.image, serial_port: p.serial_port };
    let spaces = mmu::user_spaces(&programs.each_ref().map(memory), list, free.start);
    unsafe { machine::use_kernel_tables(kernel_space.base) };
    println!("kernel: core 0 running at EL{}, on verified page tables, with {} MB of memory",
        machine::exception_level(), (end_of_ram - device_tree::RAM) >> 20);
    let cores = start_other_cores(kernel_space.base);
    CORES.store(cores, Ordering::Relaxed);
    tables.current = &mut core::mem::take(&mut tables.current)[..cores];
    println!("kernel: room for {threads} threads, as many endpoints, and {total_slots} capabilities");
    mmu::compare_with_hardware(&kernel_space, &spaces);

    // Without an IOMMU, a disk could overwrite everything, so then we do not offer it.
    iommu::start(for_iommu);
    let disk = if iommu::is_running() { pci::find_disk() } else { None };
    if let Some(d) = &disk {
        iommu::connect(d.stream, DISK_SPACE);
        println!("kernel: a disk, and an IOMMU that controls which memory it can access");
    }

    let mut k = Kernel::new(DEVICES, spaces, tables);
    let mut next_slot = 0;
    for (t, p) in programs.into_iter().enumerate() {
        #[allow(unused_mut)]
        let mut ctx = Context::starting_at(p.image.entry());
        #[cfg(feature = "hostile")]
        {
            ctx.x[20] = test;
        }
        // The first two arguments: how many pages of memory a program has in slot 3,
        // and which. It needs that only to see where large pages fit. The third: how
        // many threads it controls in slot 2. The fourth: how many endpoints it can make
        // from what is in slot 4.
        if let Some(Cap { object: Object::Memory { frame, pages, .. }, .. }) = p.caps[3] {
            ctx.x[0] = pages;
            ctx.x[1] = frame / 4096;
        }
        if let Some(Cap { object: Object::Range { count, .. }, .. }) = p.caps[2] {
            ctx.x[2] = count as u64;
        }
        if let Some(Cap { object: Object::Range { count, .. }, .. }) = p.caps[4] {
            ctx.x[3] = count as u64;
        }
        // How many slots it can give to others, from slot 5, and how many it has.
        if let Some(Cap { object: Object::Range { count, .. }, .. }) = p.caps[5] {
            ctx.x[4] = count as u64;
        }
        ctx.x[5] = p.slots as u64;
        ctx.x[6] = cores as u64;
        // The driver needs to know where in the disk's registers everything is. And where
        // its memory is, only to check that the disk cannot use that address.
        if p.disk {
            if let Some(d) = &disk {
                let first = ctx.x[1];
                ctx.x[..6].copy_from_slice(
                    &[1, d.common, d.notify, d.notify_step, d.device, first]);
                ctx.x[6] = d.interrupts;
            } else {
                ctx.x[0] = 0;
            }
        }
        let ok = k.give_slots(t, Segment { first: next_slot, count: p.slots });
        assert!(ok, "program {t} cannot have its slots");
        next_slot += p.slots;
        let ok = k.start(t, ctx, t, p.caps, p.priority);
        assert!(ok, "program {t} has a page that somebody else has too");
    }
    unsafe { (*KERNEL.0.get()).write(Lock::new(k)) };
    println!("kernel: starting user programs on {cores} core{}", if cores == 1 { "" } else { "s" });
    machine::find_interrupts(interrupts());
    machine::set_up_shared_interrupts();
    INTERRUPTS[0].store(machine::SERIAL_PORT, Ordering::Relaxed);
    if let Some(d) = &disk {
        INTERRUPTS[1].store(d.interrupt, Ordering::Relaxed);
    }
    for number in INTERRUPTS.iter().map(|n| n.load(Ordering::Relaxed)).filter(|n| *n != 0) {
        machine::set_up_interrupt(number);
    }
    machine::set_up_interrupts();
    cores::let_all_go();
    machine::run_threads()
}

/// Start every core but this one. They wait until the kernel is ready. Returns how many
/// there are now.
fn start_other_cores(kernel_tables: u64) -> usize {
    let mut cores = 1;
    device_tree::for_each_core(|id| {
        if id != machine::hardware_id() {
            if cores::start(cores, id, kernel_tables) {
                cores += 1;
            } else {
                println!("kernel: cannot start the core with number {id:#x}");
            }
        }
    });
    cores
}

#[no_mangle]
extern "C" fn secondary_main() -> ! {
    machine::find_interrupts((0..).map_while(device_tree::interrupts_per_core));
    machine::set_up_interrupts();
    cores::wait_until_all_ready();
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
    let core = this_core().index;
    let pc = ctx.pc;
    // If the console server is what failed, then it cannot print this.
    let print = if is_running_console() { machine::print_line } else { log::write_line };
    if matches!(cause >> 26, 0x20 | 0x24) {
        print(format_args!("kernel: core {core} stops its thread for an illegal access to \
                            {address:#x} (at {pc:#x}, cause {cause:#x})"));
    } else {
        print(format_args!("kernel: core {core} stops its thread for an illegal operation \
                            (at {pc:#x}, cause {cause:#x})"));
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
        machine::Interrupt::Alarm => Event::Interrupt { endpoint: TO_CLOCK },
        machine::Interrupt::Device(number) => {
            let which = INTERRUPTS.iter().position(|n| n.load(Ordering::Relaxed) == number);
            Event::Interrupt { endpoint: DEVICES[which.expect("unknown device")] }
        }
        machine::Interrupt::Reschedule | machine::Interrupt::None => Event::Nothing,
    }
}

/// Have the verified kernel handle an event, and do what it says. Returns when
/// this core has a thread to run, with its registers in `ctx`.
fn enter(ctx: &mut Context, mut event: Event) {
    let lock = unsafe { (*KERNEL.0.get()).assume_init_ref() };
    let this = this_core();
    let core = this.index;
    let mut changed = false;
    loop {
        this.entries.fetch_add(1, Ordering::Relaxed);
        // From here on, this core does not look at any program's page tables. So
        // they can be given back while it is still busy with something else.
        machine::set_low_tables(None);
        let argument = ctx.x[1];
        let next = lock
            .enter(&machine::Hardware, core, ctx, event)
            .expect("event without a thread");
        for other in [next.interrupt, next.halt].into_iter().flatten() {
            machine::interrupt_core(other);
        }
        if let Some(which) = DEVICES.iter().position(|e| next.rearm == Some(*e)) {
            let number = INTERRUPTS[which].load(Ordering::Relaxed);
            if number != 0 {
                machine::allow_interrupt(number);
            }
        }
        if next.rearm == Some(TO_CLOCK) {
            machine::set_alarm(argument); // when the clock server wants to hear from us
        }
        changed |= next.changed;
        if let Some(space) = next.space {
            this.running.store(space, Ordering::Relaxed);
        }
        if log::has_news() {
            // Tell the console server, as if a device had interrupted. If this
            // core has a thread now, its registers are already in `ctx`.
            event = Event::Interrupt { endpoint: TO_CONSOLE };
            continue;
        }
        if let Some(space) = next.space {
            machine::show_clock(space == CLOCK_SPACE);
            machine::set_low_tables(next.root.map(|root| mmu::ttbr0(space, root)));
            if changed {
                machine::start_time_slice(); // whoever is next gets a full one
            }
            return;
        }
        machine::stop_time_slice();
        // A thread can also wait for an alarm.
        if next.finished && !is_alarm_set() {
            finish();
        }
        machine::wait_for_interrupt();
        event = which_event();
    }
}

fn is_alarm_set() -> bool {
    (0..CORES.load(Ordering::Relaxed))
        .any(|i| cores::core(i).alarm.load(Ordering::Relaxed) != u64::MAX)
}

struct Entries;

impl core::fmt::Display for Entries {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        for i in 0..CORES.load(Ordering::Relaxed) {
            write!(f, " {}", cores::core(i).entries.load(Ordering::Relaxed))?;
        }
        Ok(())
    }
}

/// No thread can run, on any core, and no device can change that.
fn finish() -> ! {
    static FINISHING: AtomicBool = AtomicBool::new(false);
    if FINISHING.swap(true, Ordering::Relaxed) {
        machine::sleep(); // another core is already doing this
    }
    println!("kernel: no thread can run; powering off (each core entered the kernel so many \
              times:{})", Entries);
    machine::power_off()
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("kernel: {info}");
    machine::power_off()
}
