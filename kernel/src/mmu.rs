//! Unverified glue between the verified page tables and the real MMU.

use crate::image::Image;
use crate::machine::{self, Access};
use kernel::paging::{MapError, Mapping, PageTables, Perms, TABLES};
use crate::println;
use core::cell::UnsafeCell;
use core::mem::MaybeUninit;

/// The page tables live in .bss, which boot.s has zeroed. All-zero bytes are
/// a valid `PageTables`, ready for `init`.
struct Shared(UnsafeCell<MaybeUninit<PageTables>>);
// Safe only because core 0 alone touches this, and only before core 1 starts.
unsafe impl Sync for Shared {}
static PAGE_TABLES: Shared = Shared(UnsafeCell::new(MaybeUninit::zeroed()));

/// Address spaces, by the number of their top table.
pub struct Spaces<const N: usize> {
    pub kernel: usize,
    test: usize,
    pub nobody: usize, // for threads that do not exist yet
    pub users: [usize; N],
}

/// The memory a user program gets: its image, and perhaps a device.
pub struct Memory {
    pub image: Image,
    pub serial_port: bool,
}

fn tables() -> *mut PageTables {
    PAGE_TABLES.0.get().cast()
}

/// The page tables, for the kernel to own from now on. Call once.
///
/// # Safety
/// `build` must have finished, and nothing else in this file but `ttbr0` and
/// `root_address` may be used afterwards.
pub unsafe fn take_tables() -> &'static mut PageTables {
    &mut *tables()
}

/// Physical address of an address space's top table.
pub fn root_address(space: usize) -> u64 {
    tables() as u64 - machine::HIGH + 4096 * space as u64
}

/// The TTBR0 value for a user address space. The top bits are its ID, which
/// marks its cached translations so that no other space can use them. Spaces
/// are never destroyed, so the table number is unique enough.
pub fn ttbr0(space: usize) -> u64 {
    root_address(space) | (space as u64) << 48
}

const CODE: Perms = Perms { user: false, write: false, exec: true, device: false };
const CONSTANTS: Perms = Perms { user: false, write: false, exec: false, device: false };
const DATA: Perms = Perms { user: false, write: true, exec: false, device: false };
const DEVICE: Perms = Perms { user: false, write: true, exec: false, device: true };

/// Each region gets only the permissions it needs. The tables for the high half
/// ignore the leading ones of an address, so "identity" here means HIGH + p.
fn map_kernel(t: &mut PageTables, root: usize) -> Result<(), MapError> {
    let l = machine::layout();
    t.map_identity(root, l.kernel_start, l.text_end, CODE)?;
    t.map_identity(root, l.text_end, l.rodata_end, CONSTANTS)?;
    t.map_identity(root, l.rodata_end, l.data_end, DATA)?;
    for (bottom, top) in l.stacks {
        t.map_identity(root, bottom, top, DATA)?;
    }
    let log = crate::log::physical_address();
    t.map_identity(root, log, log + 4096, DATA)?;
    let uart = (machine::UART, machine::UART + 4096);
    for (start, end) in [uart, machine::GIC_SHARED, machine::GIC_PER_CORE] {
        t.map_identity(root, start, end, DEVICE)?;
    }
    Ok(())
}

const fn user(write: bool, exec: bool) -> Perms {
    Perms { user: true, write, exec, device: false }
}

/// Where user programs have their image, and some of them the serial port. An
/// image that is large enough to reach the serial port fails to map. The window
/// for mapping pages at run time (see paging.rs) comes after both.
pub const USER_START: u64 = 0x1_0000;
const USER_UART: u64 = 0x1f_0000;

/// User pages at scattered addresses, only for `compare_with_hardware`.
fn map_test_pages(t: &mut PageTables, root: usize) -> Result<(), MapError> {
    for (va, frame, perms) in [
        (0x0000_1000, 0x4800_0000, user(true, false)),
        (0x0000_2000, 0x4800_1000, user(false, false)),
        (0x0000_3000, 0x4800_2000, user(false, true)),
        (0x7f_ffff_f000, 0x4800_3000, user(true, false)),
        (0x12_3456_7000, 0x4800_4000, CONSTANTS),
    ] {
        t.map(root, va, Mapping { frame, perms })?;
    }
    Ok(())
}

/// Build the tables. Call once, on core 0, before core 1 starts.
pub fn build<const N: usize>(programs: [Memory; N]) -> Spaces<N> {
    let t = unsafe { &mut *tables() };
    let l = machine::layout();
    let base = root_address(0);
    // What `init` requires; nobody has proved it of the linker script.
    assert!(base % 4096 == 0 && l.kernel_start <= base);
    assert!(base + 4096 * TABLES as u64 <= l.kernel_end && l.kernel_end <= 1 << 48);
    t.init(base, l.kernel_start, l.kernel_end);

    let mut space = || t.new_space().expect("no room for address spaces");
    let s = Spaces { kernel: space(), test: space(), nobody: space(), users: [(); N].map(|_| space()) };
    let mut built = map_kernel(t, s.kernel).and_then(|_| map_test_pages(t, s.test));
    for (space, memory) in s.users.into_iter().zip(programs) {
        built = built.and_then(|_| map_user(t, space, memory));
        built = built.and_then(|_| t.add_window(space));
    }
    built = built.and_then(|_| t.add_window(s.nobody));
    if built.is_err() {
        panic!("could not build the address spaces");
    }
    s
}

fn map_user(t: &mut PageTables, space: usize, memory: Memory) -> Result<(), MapError> {
    for part in memory.image.parts() {
        for va in (part.start..part.end).step_by(4096) {
            let frame = memory.image.physical(va);
            t.map(space, va, Mapping { frame, perms: user(part.write, part.exec) })?;
        }
    }
    if memory.serial_port {
        let perms = Perms { device: true, ..user(true, false) };
        t.map(space, USER_UART, Mapping { frame: machine::UART, perms })?;
    }
    Ok(())
}

/// Our proofs trust that `paging::walk` describes the real MMU. Test that:
/// `translate` is proved equal to `walk`, so compare it with the MMU's answers.
pub fn compare_with_hardware<const N: usize>(s: &Spaces<N>) {
    let mut asked = 0u64;
    let mut mapped = 0u64;
    let t = unsafe { &*tables() };
    let mut compare = |space: usize, offset: u64| {
        let ours = t.translate(space, offset);
        let va = if space == s.kernel { machine::HIGH | offset } else { offset };
        for access in
            [Access::KernelRead, Access::KernelWrite, Access::UserRead, Access::UserWrite]
        {
            let expected = ours.as_ref().and_then(|t| {
                let allowed = match access {
                    Access::KernelRead => true,
                    Access::KernelWrite => t.rights.writable,
                    Access::UserRead => t.rights.el0_access,
                    Access::UserWrite => t.rights.el0_access && t.rights.writable,
                };
                allowed.then_some((t.pa, t.rights.device))
            });
            let actual = machine::ask_mmu(va, access);
            if actual != expected {
                panic!("MMU disagrees at {va:#x}: expected {expected:x?}, got {actual:x?}");
            }
            asked += 1;
            mapped += expected.is_some() as u64;
        }
    };

    for space in [s.kernel, s.test].into_iter().chain(s.users) {
        if space != s.kernel {
            machine::set_low_tables(Some(ttbr0(space)));
            machine::flush_translations();
        }
        // Every page around the kernel, the serial port and the user pages...
        for start in [0u64, 0x0800_0000, 0x0900_0000 - 0x4000, 0x4010_0000, 0x12_3456_0000, 0x7f_fff0_0000] {
            for page in 0..512 {
                let offset = start + page * 4096 + page * 7 % 4096;
                // The kernel's half has no addresses beyond its 39 bits.
                if space != s.kernel || offset < 1 << 39 {
                    compare(space, offset);
                }
            }
        }
        // ...and addresses scattered over the whole range and a little beyond.
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..10_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            compare(space, x >> if space == s.kernel { 25 } else { 24 });
        }
    }
    machine::set_low_tables(None);
    machine::flush_translations();
    println!("kernel: MMU agrees with our specification on {asked} questions ({mapped} allowed)");
}
