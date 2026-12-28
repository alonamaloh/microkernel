//! Unverified. Everything specific to Arm64 and QEMU's `virt` machine.
//! Portable code must not depend on anything but the functions here.

use crate::iommu;
use crate::cores::{self, this_core, Core};
use core::arch::{asm, global_asm};
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use kernel::ids;
use kernel::ipc::{Machine, MmuChange};

global_asm!(include_str!("boot.s"));

/// The kernel sees physical address `p` at `HIGH + p`.
pub const HIGH: u64 = 0xffff_0000_0000_0000;

/// `virt` has a PL011 serial port whose data register is at this physical
/// address.
pub const UART: u64 = 0x0900_0000;

pub struct Console;

impl fmt::Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() {
            // One plain store: the only kind a virtual device can decode.
            unsafe { asm!("str {b:w}, [{a}]", b = in(reg) b as u32, a = in(reg) HIGH + UART) };
        }
        Ok(())
    }
}

/// Print one line. Cores take turns, but do not wait forever: a core that
/// failed while printing must not silence the others.
pub fn print_line(line: fmt::Arguments) {
    use fmt::Write;
    static PRINTING: AtomicBool = AtomicBool::new(false);
    for _ in 0..10_000_000 {
        if !PRINTING.swap(true, Ordering::Acquire) {
            break;
        }
        core::hint::spin_loop();
    }
    let _ = writeln!(Console, "{line}");
    PRINTING.store(false, Ordering::Release);
}

#[macro_export]
macro_rules! println {
    ($($arg:tt)*) => { $crate::machine::print_line(format_args!($($arg)*)) };
}

/// Call the firmware (PSCI), which QEMU implements itself.
fn psci(function: u64, a: u64, b: u64, c: u64) -> i64 {
    let r: i64;
    unsafe {
        asm!("hvc #0", inout("x0") function => r, inout("x1") a => _,
             inout("x2") b => _, inout("x3") c => _,
             out("x4") _, out("x5") _, out("x6") _, out("x7") _, out("x8") _,
             out("x9") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _,
             out("x14") _, out("x15") _, out("x16") _, out("x17") _);
    }
    r
}

pub fn power_off() -> ! {
    psci(0x8400_0008, 0, 0, 0);
    sleep()
}

pub fn sleep() -> ! {
    loop {
        unsafe { asm!("wfe") };
    }
}

/// Start another core. `core` is the physical address of its `Core`. Zero means success.
pub fn start_core(hardware_id: u64, core: u64) -> i64 {
    extern "C" {
        fn _start_secondary();
    }
    psci(0xC400_0003, hardware_id, _start_secondary as *const () as u64 - HIGH, core)
}

/// Each core has a register that says where its `Core` is, and thus its stack.
pub fn set_core_register(core: &'static Core) {
    unsafe { asm!("msr tpidr_el1, {}", in(reg) core) };
}

pub fn core_register() -> *const Core {
    let core;
    unsafe { asm!("mrs {}, tpidr_el1", out(reg) core) };
    core
}

/// Physical addresses the linker script chose for each region.
pub struct Layout {
    pub kernel_start: u64,
    pub text_end: u64,
    pub rodata_end: u64,
    pub data_end: u64,
    pub stacks: [(u64, u64); 2],
    pub kernel_end: u64,
}

/// The physical address of a symbol from the assembly code or linker script.
#[macro_export]
macro_rules! symbol {
    ($name:ident) => {{
        extern "C" { static $name: u8; }
        &raw const $name as u64 - $crate::machine::HIGH
    }};
}

pub fn layout() -> Layout {
    Layout {
        kernel_start: symbol!(__kernel_start),
        text_end: symbol!(__text_end),
        rodata_end: symbol!(__rodata_end),
        data_end: symbol!(__data_end),
        stacks: [
            (symbol!(__boot_stack_bottom), symbol!(__boot_stack_top)),
            (symbol!(__fault_stack_bottom), symbol!(__fault_stack_top)),
        ],
        kernel_end: symbol!(__kernel_end),
    }
}

/// Replace this core's boot table with the real kernel tables.
///
/// # Safety
/// The tables at physical address `root` must map all the memory the kernel
/// is using, at `HIGH` plus its physical address.
pub unsafe fn use_kernel_tables(root: u64) {
    extern "C" {
        fn use_kernel_tables(root: u64);
    }
    use_kernel_tables(root);
}

/// Use other tables for low addresses. `None` means that no low address is
/// valid. The kernel itself never uses low addresses, so this cannot hurt it.
/// Cached translations can stay: they are marked with their address space.
pub fn set_low_tables(ttbr0: Option<u64>) {
    extern "C" {
        static empty_table: u8;
    }
    let ttbr0 = ttbr0.unwrap_or(&raw const empty_table as u64 - HIGH);
    unsafe { asm!("msr ttbr0_el1, {}", "isb", in(reg) ttbr0) };
}

/// The MMUs of all cores. Which IDs address spaces have, and when to forget what, is verified: see ids.rs.
struct Mmus;

impl ids::Hardware for Mmus {
    /// How many address spaces the MMU can tell apart. boot.s has enabled this.
    fn count_ids(&self) -> usize {
        let tcr: u64;
        unsafe { asm!("mrs {}, tcr_el1", out(reg) tcr) };
        if tcr >> 36 & 1 == 1 { 1 << 16 } else { 1 << 8 }
    }

    /// This is always for the core that we are on.
    fn forget_here(&mut self, _: usize, id: u64) {
        unsafe { asm!("dsb nshst", "tlbi aside1, {}", "dsb nsh", "isb", in(reg) id << 48) };
    }

    // "is" makes these reach all cores. We also wait for accesses that began with an old translation.
    fn forget_everywhere(&mut self, id: u64) {
        unsafe { asm!("dsb ishst", "tlbi aside1is, {}", "dsb ish", "isb", in(reg) id << 48) };
    }

    fn forget_all(&mut self) {
        unsafe { asm!("dsb ishst", "tlbi vmalle1is", "dsb ish", "isb") };
    }

    /// The top bits are the ID.
    fn load(&mut self, _: usize, id: u64, _: usize, root: u64) { set_low_tables(Some(root | id << 48)); }
}

/// This core goes on in this address space, whose page tables are there. No others may be in use here.
pub fn use_space(core: usize, space: usize, root: u64) { ids::use_space(&mut Mmus, core, space, root); }

/// What the verified kernel asks of us.
pub struct Hardware;

impl Machine for Hardware {
    fn table_memory(&self, frame: u64, pages: u64) -> &'static mut [[u64; 512]] {
        // mmu.rs has mapped all the memory that programs can own.
        unsafe { core::slice::from_raw_parts_mut((HIGH + frame) as *mut _, pages as usize) }
    }

    fn update_mmu(&self, change: MmuChange) {
        update_mmu(change);
        if let MmuChange::Removed(lost) = change {
            iommu::forget_translations(lost);
        }
    }

    fn load_tables(&self, space: usize, root: Option<u64>) {
        iommu::load_tables(space, root);
    }
}

/// Make sure that every core's MMU notices this change to the page tables.
/// Returns when they all have.
pub fn update_mmu(change: MmuChange) {
    match change {
        MmuChange::Nothing => {}
        // MMUs never remember that nothing was there, so no need to flush.
        MmuChange::Added { code: false } => unsafe { asm!("dsb ishst", "isb") },
        // The page may have held other instructions before.
        MmuChange::Added { code: true } => unsafe {
            asm!("dsb ishst", "ic ialluis", "dsb ish", "isb")
        },
        MmuChange::Removed(lost) => ids::forget_lost(&mut Mmus, lost),
    }
}

/// Forget all cached translations on this core.
pub fn flush_translations() {
    unsafe { asm!("dsb ish", "tlbi vmalle1", "dsb nsh", "isb") };
}

/// The part of the interrupt controller (a GICv3) that all cores share, as a range of
/// physical addresses. The device tree says where the parts for the single cores are.
pub const GIC_SHARED: (u64, u64) = (0x0800_0000, 0x0801_0000);

/// The interrupt number of each core's own ("virtual") timer.
const TIMER: u64 = 27;
/// The interrupt number of the serial port, for received characters.
pub const SERIAL_PORT: u64 = 33;
/// The interrupt one core sends another (numbers 0 to 15 are for this).
const RESCHEDULE: u64 = 0;
/// How many turns there are in a second, on all cores together. Each takes the kernel's lock, of which there is
/// only one, so with more cores each turn is longer. (On 4 cores: 2 ms.)
const TURNS_PER_SECOND: u64 = 2000;

pub fn device_write(physical: u64, value: u32) {
    unsafe { asm!("str {v:w}, [{a}]", v = in(reg) value, a = in(reg) HIGH + physical) };
}

pub fn device_read(physical: u64) -> u32 {
    let v: u32;
    unsafe { asm!("ldr {v:w}, [{a}]", v = out(reg) v, a = in(reg) HIGH + physical) };
    v
}

/// Look for this core's part of the interrupt controller. Each part says which core it
/// belongs to.
pub fn find_interrupts(ranges: impl Iterator<Item = (u64, u64)>) {
    let me = hardware_id();
    let me = (me >> 32 & 0xff) << 24 | me & 0xff_ffff;
    for (start, end) in ranges {
        let mut part = start;
        while part < end {
            let about: u64;
            unsafe { asm!("ldr {}, [{}]", out(reg) about, in(reg) HIGH + part + 8) };
            if about >> 32 == me {
                this_core().interrupts.store(part, Ordering::Relaxed);
                return;
            }
            if about & 1 << 4 != 0 {
                break; // the last one in this range
            }
            part += if about & 1 << 1 != 0 { 0x4_0000 } else { 0x2_0000 };
        }
    }
    panic!("the interrupt controller does not know core {me:#x}");
}

/// Set up the part of the interrupt controller that all cores share: route by
/// core (bit 4), and enable normal interrupts (bit 1).
pub fn set_up_shared_interrupts() {
    device_write(GIC_SHARED.0, 0x12);
}

/// Have a device's interrupt arrive at the core that runs this: a normal one, with middle
/// priority. The number comes from the device tree.
pub fn set_up_interrupt(number: u64) {
    let bit = 1 << (number % 32);
    device_write(GIC_SHARED.0 + 0x80 + 4 * (number / 32), device_read(GIC_SHARED.0 + 0x80 + 4 * (number / 32)) | bit);
    let priorities = GIC_SHARED.0 + 0x400 + (number & !3);
    let shift = 8 * (number & 3);
    device_write(priorities, device_read(priorities) & !(0xff << shift) | 0x80 << shift);
    let me = hardware_id();
    device_write(GIC_SHARED.0 + 0x6000 + 8 * number, me as u32 & 0xff_ffff);
    device_write(GIC_SHARED.0 + 0x6004 + 8 * number, (me >> 32) as u32 & 0xff);
    allow_interrupt(number);
}

/// Let this device interrupt again, now that its driver has served it.
pub fn allow_interrupt(number: u64) {
    device_write(GIC_SHARED.0 + 0x100 + 4 * (number / 32), 1 << (number % 32));
}

/// Ignore this device's interrupt, until its driver has served it.
fn block_interrupt(number: u64) {
    device_write(GIC_SHARED.0 + 0x180 + 4 * (number / 32), 1 << (number % 32));
    while device_read(GIC_SHARED.0) >> 31 != 0 {} // until that has taken effect
}

/// Let this core receive interrupts from its timer and from other cores. They
/// stay off inside the kernel, and arrive only while user code runs.
pub fn set_up_interrupts() {
    // Wake this core's part, then enable the two interrupts.
    let mine = this_core().interrupts.load(Ordering::Relaxed);
    device_write(mine + 0x14, device_read(mine + 0x14) & !2);
    while device_read(mine + 0x14) & 4 != 0 {}
    let private = mine + 0x1_0000;
    let both = 1 << TIMER | 1 << RESCHEDULE;
    device_write(private + 0x80, both); // normal interrupts
    device_write(private + 0x400 + (TIMER & !3), 0x8080_8080); // middle priority
    device_write(private + 0x400 + (RESCHEDULE & !3), 0x8080_8080);
    device_write(private + 0x100, both); // enable
    unsafe {
        asm!("msr icc_sre_el1, {on}", "isb", // use the registers below
             "msr icc_pmr_el1, {all}",       // accept every priority
             "msr icc_igrpen1_el1, {on}",
             "msr cntkctl_el1, xzr",         // user code may not touch the timer
             "isb", on = in(reg) 1u64, all = in(reg) 0xffu64);
    }
}

fn clock() -> u64 {
    let now: u64;
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) now) };
    now
}

/// This core has one timer, for two purposes: let it interrupt at the earlier time.
fn set_timer() {
    let core = this_core();
    let next = core.slice_end.load(Ordering::Relaxed).min(core.alarm.load(Ordering::Relaxed));
    unsafe {
        asm!("msr cntv_cval_el0, {t}", "msr cntv_ctl_el0, {on}", "isb",
             t = in(reg) next, on = in(reg) (next != u64::MAX) as u64);
    }
}

/// How long a whole slice is, in ticks of the clock.
fn time_slice() -> u64 {
    let per_second: u64;
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) per_second) };
    per_second * crate::CORES.load(Ordering::Relaxed) as u64 / TURNS_PER_SECOND
}

/// Interrupt this core when the slice is over of which so much is left, or 0 for a whole one.
pub fn start_time_slice(left: u64) {
    let whole = time_slice();
    // Very short ones would only cost time.
    let left = if left == 0 { whole } else { left.clamp(whole / 32, whole) };
    this_core().slice_end.store(clock() + left, Ordering::Relaxed);
    set_timer();
}

/// How much of the current slice is left: at least 1.
pub fn time_left() -> u64 { this_core().slice_end.load(Ordering::Relaxed).saturating_sub(clock()).max(1) }

/// This core has no thread to interrupt.
pub fn stop_time_slice() {
    this_core().slice_end.store(u64::MAX, Ordering::Relaxed);
    set_timer();
}

/// Alarms that have interrupted, but the kernel has not been told yet.
pub static ALARMS_ON_THEIR_WAY: AtomicU64 = AtomicU64::new(0);

/// Tell the clock server at this time, once. This is only about our own core. If another one has lost its alarm, then
/// its timer may still interrupt it once, which does no harm.
pub fn set_alarm(at: u64) {
    this_core().alarm.store(at, Ordering::SeqCst);
    set_timer();
}

/// Only the clock server may read the clock: with a clock, programs could find out much
/// about others. (The programs that measure things may too.)
pub fn show_clock(show: bool) {
    let show = show || cfg!(feature = "bench");
    if this_core().shows_clock.swap(show, Ordering::Relaxed) != show {
        unsafe { asm!("msr cntkctl_el1, {}", "isb", in(reg) if show { 3u64 } else { 0 }) };
    }
}

/// Make another core enter the kernel, to look at who should run.
pub fn interrupt_core(core: usize) {
    // The hardware's number has four parts of 8 bits. The lowest selects one of 16 bits,
    // and a group of 16.
    let id = cores::core(core).hardware_id;
    let part = |i: u64| id >> i & 0xff;
    let request = part(32) << 48 | (part(0) / 16) << 44 | part(16) << 32 | RESCHEDULE << 24
        | part(8) << 16 | 1 << (part(0) % 16);
    unsafe { asm!("dsb ish", "msr icc_sgi1r_el1, {}", "isb", in(reg) request) };
}

/// Sleep until there is an interrupt. It stays pending, because interrupts are
/// off inside the kernel: `acknowledge_interrupt` then says what it is.
pub fn wait_for_interrupt() {
    unsafe { asm!("dsb sy", "wfi") };
}

pub enum Interrupt {
    /// The time slice is over.
    Timer,
    /// It is the time that the clock server has chosen.
    Alarm,
    Reschedule,
    /// From the device with this number.
    Device(u64),
    None,
}

/// Which interrupt is this? The timer starts its next time slice. A device
/// stays quiet until `allow_interrupt`.
pub fn acknowledge_interrupt() -> Interrupt {
    let id: u64;
    unsafe { asm!("mrs {}, icc_iar1_el1", "dsb sy", out(reg) id) };
    let interrupt = match id {
        1020.. => return Interrupt::None, // it went away before we looked
        // Setting the timer again withdraws the current request.
        TIMER if this_core().alarm.load(Ordering::Relaxed) <= clock() => {
            // From here on, until the kernel knows, only this number says so: see `is_alarm_set` in main.rs.
            ALARMS_ON_THEIR_WAY.fetch_add(1, Ordering::SeqCst);
            set_alarm(u64::MAX);
            Interrupt::Alarm
        }
        TIMER => {
            start_time_slice(0);
            Interrupt::Timer
        }
        RESCHEDULE => Interrupt::Reschedule,
        32.. => {
            block_interrupt(id);
            Interrupt::Device(id)
        }
        _ => panic!("unexpected interrupt {id}"),
    };
    unsafe { asm!("msr icc_eoir1_el1, {}", "isb", in(reg) id) };
    interrupt
}

/// Let this core run user threads from now on.
pub fn run_threads() -> ! {
    extern "C" {
        fn run_threads() -> !;
    }
    unsafe { run_threads() }
}

#[derive(Clone, Copy)]
pub enum Access {
    KernelRead,
    KernelWrite,
    UserRead,
    UserWrite,
}

/// Ask the MMU itself to translate an address, without accessing it. Returns
/// the physical address and whether it is device memory, or `None` if that
/// access would fault.
pub fn ask_mmu(va: u64, access: Access) -> Option<(u64, bool)> {
    let par: u64;
    unsafe {
        match access {
            Access::KernelRead => asm!("at s1e1r, {}", in(reg) va),
            Access::KernelWrite => asm!("at s1e1w, {}", in(reg) va),
            Access::UserRead => asm!("at s1e0r, {}", in(reg) va),
            Access::UserWrite => asm!("at s1e0w, {}", in(reg) va),
        }
        asm!("isb", "mrs {}, par_el1", out(reg) par);
    }
    if par & 1 != 0 {
        return None;
    }
    let device = (par >> 56) & 0xf0 == 0;
    Some((par & 0x0000_ffff_ffff_f000 | va & 0xfff, device))
}

/// The number by which the hardware knows this core.
pub fn hardware_id() -> u64 {
    let id: u64;
    unsafe { asm!("mrs {}, mpidr_el1", out(reg) id) };
    id & 0xff_00ff_ffff
}

pub fn exception_level() -> u64 {
    let el: u64;
    unsafe { asm!("mrs {}, CurrentEL", out(reg) el) };
    (el >> 2) & 3
}

#[no_mangle]
extern "C" fn unexpected_exception(esr: u64, elr: u64, far: u64) -> ! {
    println!("unexpected exception: cause {esr:#x}, at {elr:#x}, address {far:#x}");
    power_off()
}
