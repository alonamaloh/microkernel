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
mod programs;

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use cores::this_core;
use kernel::context::Context;
use kernel::captable::Segment;
use kernel::ipc::{Cap, Endpoint, Event, Kernel, Object, Tables, Thread};
use kernel::lock::Lock;
use kernel::space::Space;
use programs::{Role, Supplies, MOST_PROGRAMS, USED_ENDPOINTS};
use programs::{DISK_INTERRUPT, EXCHANGE_INTERRUPT, KEYBOARD, POWER, REPLY_TO_SHELL, TO_CLOCK, TO_CONSOLE, TO_FILES, TO_NETWORK};

const _: &[u8] = include_bytes!("../kernel.ld"); // rebuild when it changes

/// How many cores take part.
pub static CORES: AtomicUsize = AtomicUsize::new(0);

/// Which address spaces belong to the console server and to the clock server.
static CONSOLE_SPACE: AtomicUsize = AtomicUsize::new(usize::MAX);
static CLOCK_SPACE: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Devices have address spaces like threads, but no program will ever run there.
const DISK_SPACE: usize = MOST_PROGRAMS;
const NETWORK_SPACE: usize = MOST_PROGRAMS + 1;
const EXCHANGE_SPACE: usize = MOST_PROGRAMS + 2;

fn is_running_console() -> bool {
    this_core().running.load(Ordering::Relaxed) == CONSOLE_SPACE.load(Ordering::Relaxed)
}

/// The kernel's state, behind its lock.
struct Global(UnsafeCell<MaybeUninit<Lock>>);
// Safe because `kmain` writes it once, before any core reads it.
unsafe impl Sync for Global {}
static KERNEL: Global = Global(UnsafeCell::new(MaybeUninit::uninit()));

/// The endpoints where devices report.
const DEVICES: &[usize] = &[KEYBOARD, DISK_INTERRUPT, TO_NETWORK, EXCHANGE_INTERRUPT];
/// Which interrupts these are, or 0 if there is no such device.
static INTERRUPTS: [AtomicU64; DEVICES.len()] = [const { AtomicU64::new(0) }; DEVICES.len()];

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
const FOR_TABLES: u64 = 32;

/// On average. How many a thread really has is up to whoever starts a program there.
const SLOTS_PER_THREAD: usize = 32;

fn number_of_threads(ram: u64) -> usize {
    use core::mem::size_of;
    let each = size_of::<Thread>() + size_of::<Endpoint>() + size_of::<Option<Space>>()
        + size_of::<Segment>()
        + SLOTS_PER_THREAD * (size_of::<Option<Cap>>() + 3 * size_of::<usize>());
    ((ram / FOR_TABLES) as usize / each).max(USED_ENDPOINTS + 3 + MOST_PROGRAMS)
}

#[no_mangle]
extern "C" fn kmain() -> ! {
    // Which hostile program to run: attack.sh has QEMU put the number here.
    #[cfg(feature = "hostile")]
    let test = unsafe { ((machine::HIGH + 0x4900_0000) as *const u64).read_volatile() };
    let mut seed = device_tree::take_seed();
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
    let spaces = free.table(threads, |_| None);
    LEFT.store(free.table(threads, |_| AtomicU64::new(0)).as_mut_ptr(), Ordering::Relaxed);
    let for_iommu = &free.table(1, |_| iommu::Tables::empty())[0];
    free.start = free.start.next_multiple_of(2 << 20); // so that large pages fit
    let list = programs::all(Supplies {
        threads: EXCHANGE_SPACE + 1..threads, endpoints: USED_ENDPOINTS..threads, slots: 0..total_slots,
        memory: free.start..free.end,
    }, DISK_SPACE, NETWORK_SPACE, EXCHANGE_SPACE);
    let spaces = mmu::user_spaces(&list, spaces, free.start);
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
    let find = |kind| if iommu::is_running() { pci::find(kind) } else { None };
    let (disk, network, exchange) = (find(pci::Kind::Disk), find(pci::Kind::Network), find(pci::Kind::Exchange));
    if let Some(d) = &disk {
        iommu::connect(d.stream, DISK_SPACE);
        println!("kernel: a disk, and an IOMMU that controls which memory it can access");
    }
    if let Some(d) = &network {
        iommu::connect(d.stream, NETWORK_SPACE);
        println!("kernel: a network card, behind the IOMMU too");
    }

    if let Some(d) = &exchange {
        iommu::connect(d.stream, EXCHANGE_SPACE);
        println!("kernel: a second disk, to exchange files");
    }

    // The system ends when nothing can happen any more. But something can always come from the
    // network, so that does not count.
    let mut k = Kernel::new(&[KEYBOARD, DISK_INTERRUPT, EXCHANGE_INTERRUPT], spaces, tables);
    CONSOLE_SPACE.store(list.find(Role::Console).unwrap_or(usize::MAX), Ordering::Relaxed);
    CLOCK_SPACE.store(list.find(Role::Clock).unwrap_or(usize::MAX), Ordering::Relaxed);
    for (t, p) in list.iter() {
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
        ctx.x[5] = p.segment.count as u64;
        ctx.x[6] = cores as u64;
        ctx.x[7] = cfg!(feature = "demo") as u64;
        // Drivers need to know where in the device's registers everything is. And where
        // their memory is, only to check that the device cannot use that address.
        let device = match p.is {
            Role::DiskDriver => Some(&disk),
            Role::NetworkDriver => Some(&network),
            Role::ExchangeDriver => Some(&exchange),
            _ => None,
        };
        if let Some(device) = device {
            if let Some(d) = device {
                let first = ctx.x[1];
                ctx.x[..6].copy_from_slice(
                    &[1, d.common, d.notify, d.notify_step, d.device, first]);
                ctx.x[6] = d.interrupts;
            } else {
                ctx.x[0] = 0;
            }
        }
        if p.is == Role::Randomness {
            ctx.x[4] = seed.is_some() as u64;
            ctx.x[..4].copy_from_slice(&seed.unwrap_or([0; 4]));
            unsafe { (&raw mut seed).write_volatile(None) };
        }
        let ok = k.give_slots(t, p.segment);
        assert!(ok, "program {t} cannot have its slots");
        let ok = k.start(t, ctx, t, p.caps, p.priority);
        assert!(ok, "program {t} has a page that somebody else has too");
    }
    // The theorem about files begins here: see `serves` in promises.rs.
    if let Some(t) = list.find(Role::Files) {
        assert!(k.is_only_server(t, TO_FILES), "somebody has power over the file server, or could hear what is sent to it");
    }
    if let Some(t) = list.find(Role::NetworkDriver) {
        assert!(k.is_only_server(t, TO_NETWORK), "somebody has power over the gate, or could hear what is sent to it");
    }
    if let Some(t) = list.find(Role::Shell) {
        assert!(k.can_give_only(t, REPLY_TO_SHELL), "the shell could give rights to programs");
    }
    unsafe { (*KERNEL.0.get()).write(Lock::new(k)) };
    println!("kernel: starting user programs on {cores} core{}", if cores == 1 { "" } else { "s" });
    machine::find_interrupts(interrupts());
    machine::set_up_shared_interrupts();
    INTERRUPTS[0].store(machine::SERIAL_PORT, Ordering::Relaxed);
    for (i, device) in [&disk, &network, &exchange].into_iter().enumerate() {
        let number = device.as_ref().map_or(0, |d| d.interrupt);
        INTERRUPTS[1 + i].store(number, Ordering::Relaxed);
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
    // If the last turn is over, then a new one begins when we are done: we may have to wait for the lock, and
    // that must not take anything from it.
    let mut changed = matches!(event, Event::TimeUp);
    // What this thread has left of its slice. When it goes on at once after a message, it gets no more than that: only
    // in the queue one gets a new one. (`theorem_overtaking_costs` is about how often this can happen.)
    let (mut was, left) = (this.thread.load(Ordering::Relaxed), if changed { 0 } else { machine::time_left() });
    let mut news = None;
    loop {
        let told = log::lines_told();
        this.entries.fetch_add(1, Ordering::Relaxed);
        // From here on, this core does not look at any program's page tables. So
        // they can be given back while it is still busy with something else.
        machine::set_low_tables(None);
        let argument = ctx.x[1];
        // Whether an alarm can still come has to be asked before and after: before, for one that another core has just
        // got, and after, for one that the clock server has just set.
        let was_alarm_set = is_alarm_set();
        let is_alarm = matches!(event, Event::Interrupt { endpoint: TO_CLOCK });
        let next = lock
            .enter(&machine::Hardware, core, ctx, event)
            .expect("event without a thread");
        if is_alarm {
            machine::ALARMS_ON_THEIR_WAY.fetch_sub(1, Ordering::SeqCst);
        }
        if let Some(lines) = news.take() {
            log::told(lines);
        }
        for other in [next.interrupt, next.halt].into_iter().flatten() {
            machine::interrupt_core(other);
        }
        if let Some(which) = DEVICES.iter().position(|e| next.rearm == Some(*e)) {
            let number = INTERRUPTS[which].load(Ordering::Relaxed);
            if number != 0 {
                machine::allow_interrupt(number);
            }
        }
        if next.rearm == Some(POWER) {
            finish("goodbye"); // the shell wants that
        }
        if next.rearm == Some(TO_CLOCK) {
            // When the clock server wants to hear from us. The last time, it may have run on another core. Nobody
            // else does this at the same time: the clock server goes on here, and only then can it move.
            for i in (0..CORES.load(Ordering::Relaxed)).filter(|i| *i != core) {
                cores::core(i).alarm.store(u64::MAX, Ordering::SeqCst);
            }
            machine::set_alarm(argument);
        }
        changed |= next.changed;
        if let Some(space) = next.space {
            this.running.store(space, Ordering::Relaxed);
        }
        news = log::news();
        if news.is_some() {
            // Tell the console server, as if a device had interrupted. If this
            // core has a thread now, its registers are already in `ctx`.
            event = Event::Interrupt { endpoint: TO_CONSOLE };
            continue;
        }
        if let Some(space) = next.space {
            machine::show_clock(space == CLOCK_SPACE.load(Ordering::Relaxed));
            if let Some(root) = next.root {
                machine::use_space(core, space, root);
            }
            if changed {
                let table = LEFT.load(Ordering::Relaxed);
                // Safe because the table has a place for each thread, and stays for ever.
                let of = |t: usize| unsafe { &*table.add(t) };
                if was != usize::MAX {
                    of(was).store(left, Ordering::Relaxed);
                }
                if let Some(t) = next.thread {
                    this.thread.store(t, Ordering::Relaxed);
                    machine::start_time_slice(of(t).load(Ordering::Relaxed));
                }
            }
            return;
        }
        machine::stop_time_slice();
        if was != usize::MAX {
            unsafe { &*LEFT.load(Ordering::Relaxed).add(was) }.store(left, Ordering::Relaxed);
        }
        // From here on, it may run on another core.
        was = usize::MAX;
        this.thread.store(usize::MAX, Ordering::Relaxed);
        // A thread can also wait for an alarm. And the console server may have something to print that
        // another core is about to tell it.
        if next.finished && !was_alarm_set && !is_alarm_set() && log::lines() == told {
            finish("no thread can run; powering off");
        }
        machine::wait_for_interrupt();
        event = which_event();
        changed = true;
    }
}

/// For each thread: how much it had left of its time slice when it stopped running, or 0 if it gets a new one.
static LEFT: AtomicPtr<AtomicU64> = AtomicPtr::new(core::ptr::null_mut());

fn is_alarm_set() -> bool {
    (0..CORES.load(Ordering::Relaxed))
        .any(|i| cores::core(i).alarm.load(Ordering::SeqCst) != u64::MAX)
        || machine::ALARMS_ON_THEIR_WAY.load(Ordering::SeqCst) != 0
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

/// The end: no thread can run, on any core, and no device can change that.
fn finish(why: &str) -> ! {
    static FINISHING: AtomicBool = AtomicBool::new(false);
    if FINISHING.swap(true, Ordering::Relaxed) {
        machine::sleep(); // another core is already doing this
    }
    println!("kernel: {why} (each core entered the kernel so many \
              times:{})", Entries);
    machine::power_off()
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("kernel: {info}");
    machine::power_off()
}
