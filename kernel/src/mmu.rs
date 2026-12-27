//! Unverified glue between the verified page tables and the real MMU.

use crate::image::{Image, Part};
use crate::machine::{self, Access};
use crate::println;
use core::cell::UnsafeCell;
use kernel::space::{Perms, Range, Space, ALL_PAGES};
use kernel::spaces::Spaces;

/// Memory for the page tables that are made at boot. Later, whoever creates a
/// program provides it.
#[repr(C, align(4096))]
struct Tables<const N: usize>(UnsafeCell<[[u64; 512]; N]>);
// Safe because each is used only once, by `new_space`.
unsafe impl<const N: usize> Sync for Tables<N> {}

/// How many tables a program that is there from the start can use. This limits
/// how much it can map at a time, unless large pages fit.
const FOR_PROGRAM: usize = 64;
static TEST: Tables<16> = Tables(UnsafeCell::new([[0; 512]; 16]));
static PROGRAMS: [Tables<FOR_PROGRAM>; crate::PROGRAMS] =
    [const { Tables(UnsafeCell::new([[0; 512]; FOR_PROGRAM])) }; crate::PROGRAMS];

#[derive(Clone, Copy)]
#[repr(C, align(4096))]
pub struct Table(pub [u64; 512]);

/// How many page tables the kernel needs for itself: the memory of the cores is mapped
/// page by page.
pub fn tables_for_kernel(cores: usize) -> usize {
    64 + cores / 4
}

/// Call this only once for each.
fn new_space<const N: usize>(tables: &'static Tables<N>) -> Space {
    new_space_in(unsafe { &mut *tables.0.get() })
}

fn new_space_in(pages: &'static mut [[u64; 512]]) -> Space {
    let base = pages.as_ptr() as u64 - machine::HIGH;
    assert!(base % 4096 == 0);
    Space::new(pages, base)
}

/// The memory a user program gets: its image, and perhaps a device.
pub struct Memory {
    pub image: Image,
    pub serial_port: bool,
    pub disk: bool,
}

/// The TTBR0 value for a user address space. The top bits are its ID, which marks its
/// cached translations so that no other space can use them. When it gets other page
/// tables, the kernel asks for a flush.
///
/// The MMU has only so many IDs. Address spaces with higher numbers share the last one,
/// so this core has to forget what it remembers of whoever used it before. That makes
/// switching to them slower, but not wrong. Call this right before using the value,
/// while no user tables are in use.
pub fn ttbr0(space: usize, root: u64) -> u64 {
    let id = space_id(space);
    if id as usize == machine::address_space_ids() - 1 {
        machine::forget_address_space(id);
    }
    root | id << 48
}

/// The ID of an address space. The highest one is for all that are left.
pub fn space_id(space: usize) -> u64 {
    (space + 1).min(machine::address_space_ids() - 1) as u64
}

const CODE: Perms = Perms { user: false, write: false, exec: true, device: false };
const CONSTANTS: Perms = Perms { user: false, write: false, exec: false, device: false };
const DATA: Perms = Perms { user: false, write: true, exec: false, device: false };
const DEVICE: Perms = Perms { user: false, write: true, exec: false, device: true };

fn map(s: &mut Space, start: u64, end: u64, frame: u64, perms: Perms) {
    assert!(start % 4096 == 0 && end % 4096 == 0 && frame % 4096 == 0 && start <= end);
    let range = Range { start: start / 4096, pages: (end - start) / 4096, frame, perms };
    assert!(s.map_range(range), "could not build the address spaces");
}

/// Each region gets only the permissions it needs. The tables for the high half
/// ignore the leading ones of an address, so this maps HIGH + p to p.
///
/// The cores have their memory right behind the kernel, up to `after_cores`. `interrupts` says where the interrupt controller has its parts for each core.
pub fn kernel_space(tables: &'static mut [Table], cores: usize, after_cores: u64,
    end_of_ram: u64, interrupts: impl Iterator<Item = (u64, u64)>) -> Space {
    let tables = unsafe { core::slice::from_raw_parts_mut(tables.as_mut_ptr().cast(), tables.len()) };
    let mut s = new_space_in(tables);
    let l = machine::layout();
    let uart = (machine::UART, machine::UART + 4096);
    let log = crate::log::physical_address();
    let regions = [
        (l.kernel_start, l.text_end, CODE),
        (l.text_end, l.rodata_end, CONSTANTS),
        (l.rodata_end, l.data_end, DATA),
        (uart.0, uart.1, DEVICE),
        (crate::device_tree::RAM, crate::device_tree::END, CONSTANTS),
        (machine::GIC_SHARED.0, machine::GIC_SHARED.1, DEVICE),
        // The kernel's messages, which the console server can read.
        (log, log + 4096, DATA),
        // The kernel's tables, and free memory: programs can provide it for page tables.
        (after_cores, end_of_ram, DATA),
    ];
    for (start, end, perms) in regions {
        map(&mut s, start, end, start, perms);
    }
    let others = [crate::iommu::registers(), crate::pci::configuration()];
    for (start, end) in interrupts.chain(others.into_iter().flatten()) {
        map(&mut s, start, end, start, DEVICE);
    }
    for (bottom, top) in l.stacks.into_iter().chain((0..cores).map(crate::cores::mapped)) {
        map(&mut s, bottom, top, bottom, DATA);
    }
    s
}

const fn user(write: bool, exec: bool) -> Perms {
    Perms { user: true, write, exec, device: false }
}

/// Where user programs have their image, and some of them the serial port. An
/// image that is large enough to reach the serial port fails to map. The window
/// for mapping memory at run time (see ipc.rs) comes after both.
pub const USER_START: u64 = 0x1_0000;
const USER_UART: u64 = 0x1f_0000;
const USER_DISK: u64 = 0x1e_0000;

/// The address spaces of the programs that are there from the start. The other
/// threads get theirs from whoever creates a program on them.
pub fn user_spaces(
    programs: &[Memory], list: &'static mut [Option<Space>], kernel_end: u64) -> Spaces {
    let l = machine::layout();
    let spaces = Spaces {
        list,
        kernel_lo: l.kernel_start,
        kernel_hi: kernel_end,
    };
    for (i, memory) in programs.iter().enumerate() {
        let mut s = new_space(&PROGRAMS[i]);
        for Part { start, end, write, exec } in memory.image.parts() {
            map(&mut s, start, end, memory.image.physical(start), user(write, exec));
        }
        if memory.serial_port {
            let perms = Perms { device: true, ..user(true, false) };
            map(&mut s, USER_UART, USER_UART + 4096, machine::UART, perms);
        }
        if let (true, Some((start, end))) = (memory.disk, crate::pci::disk_registers()) {
            let perms = Perms { device: true, ..user(true, false) };
            map(&mut s, USER_DISK, USER_DISK + (end - start), start, perms);
        }
        spaces.list[i] = Some(s);
    }
    spaces
}

/// Pages of all sizes at scattered addresses, only for `compare_with_hardware`.
fn test_space() -> Space {
    let mut s = new_space(&TEST);
    const GB: u64 = 1 << 30;
    for (start, size, frame, perms) in [
        (0x0000_1000, 4096, 0x4800_0000, user(true, false)),
        (0x0000_2000, 4096, 0x4800_1000, user(false, false)),
        (0x0000_3000, 4096, 0x4800_2000, user(false, true)),
        (0xffff_ffff_f000, 4096, 0x4800_3000, user(true, false)),
        (0x7f_ffff_f000, 2 * 4096, 0x4800_4000, user(true, false)),
        (0x12_3456_7000, 4096, 0x4800_6000, CONSTANTS),
        (0x12_4000_0000, 2 * GB, 4 * GB, user(false, true)),
        (0x1234_4020_0000, 0x60_0000, 0x4820_0000, user(true, false)),
    ] {
        map(&mut s, start, start + size, frame, perms);
    }
    s
}

/// Our proofs trust that `space::walk` describes the real MMU. Test that:
/// `lookup` is proved equal to `walk`, so compare it with the MMU's answers.
pub fn compare_with_hardware(kernel: &Space, users: &Spaces) {
    let test = test_space();
    let mut asked = 0u64;
    let mut mapped = 0u64;
    let mut compare = |space: &Space, high: bool, offset: u64| {
        let ours = if offset < ALL_PAGES * 4096 { space.lookup(offset / 4096) } else { None };
        let va = if high { machine::HIGH | offset } else { offset };
        for access in
            [Access::KernelRead, Access::KernelWrite, Access::UserRead, Access::UserWrite]
        {
            let expected = ours.and_then(|m| {
                let allowed = match access {
                    Access::KernelRead => true,
                    Access::KernelWrite => m.perms.write,
                    Access::UserRead => m.perms.user,
                    Access::UserWrite => m.perms.user && m.perms.write,
                };
                allowed.then_some((m.frame + offset % 4096, m.perms.device))
            });
            let actual = machine::ask_mmu(va, access);
            if actual != expected {
                panic!("MMU disagrees at {va:#x}: expected {expected:x?}, got {actual:x?}");
            }
            asked += 1;
            mapped += expected.is_some() as u64;
        }
    };

    let low = users.list.iter().flatten().chain([&test]);
    for (i, space) in [kernel].into_iter().chain(low).enumerate() {
        let high = i == 0;
        if !high {
            machine::set_low_tables(Some(ttbr0(0, space.base)));
            machine::flush_translations();
        }
        // Every page around the kernel, the serial port and the user pages...
        for start in [
            0u64, 0x0800_0000, 0x0900_0000 - 0x4000, 0x4070_0000, 0x12_3456_0000, 0x12_3ff0_0000,
            0x7f_fff0_0000, 0x1234_4010_0000, 0x1234_4070_0000, 0xffff_fff0_0000,
        ] {
            for page in 0..512 {
                let offset = start + page * 4096 + page * 7 % 4096;
                // The kernel's half has no addresses beyond its 48 bits.
                if !high || offset < 1 << 48 {
                    compare(space, high, offset);
                }
            }
        }
        // ...and addresses scattered over the whole range and a little beyond.
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for n in 0..10_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            // Often in the part of the test space with the largest pages.
            let offset = if n % 4 == 0 { 0x12_0000_0000 + (x >> 31) } else { x >> 16 };
            compare(space, high, if high { offset } else { offset + (n % 2 << 47) });
        }
    }
    machine::set_low_tables(None);
    machine::flush_translations();
    println!("kernel: MMU agrees with our specification on {asked} questions ({mapped} allowed)");
}
