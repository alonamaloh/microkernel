//! Trial: does the IOMMU stop a disk?
use crate::{machine::HIGH, println};
use core::arch::asm;
use core::cell::UnsafeCell;
const SMMU: u64 = 0x0905_0000;
const ECAM: u64 = 0x3f00_0000;
const BAR: u64 = 0x1100_0000;
fn r32(a: u64) -> u32 { let v: u32; unsafe { asm!("ldr {:w}, [{}]", out(reg) v, in(reg) HIGH + a) }; v }
fn w32(a: u64, v: u32) { unsafe { asm!("dsb sy", "str {:w}, [{}]", in(reg) v, in(reg) HIGH + a) } }
fn w16(a: u64, v: u16) { unsafe { asm!("dsb sy", "strh {:w}, [{}]", in(reg) v as u32, in(reg) HIGH + a) } }
fn r8(a: u64) -> u8 { let v: u32; unsafe { asm!("ldrb {:w}, [{}]", out(reg) v, in(reg) HIGH + a) }; v as u8 }
fn w8(a: u64, v: u8) { unsafe { asm!("dsb sy", "strb {:w}, [{}]", in(reg) v as u32, in(reg) HIGH + a) } }
fn w64(a: u64, v: u64) { w32(a, v as u32); w32(a + 4, (v >> 32) as u32) }

#[repr(C, align(65536))]
struct Mem(UnsafeCell<[u64; 32 * 512]>); // 32 pages
unsafe impl Sync for Mem {}
static MEM: Mem = Mem(UnsafeCell::new([0; 32 * 512]));
// pages: 0-3 stream table, 4 context, 5 commands, 6 events, 7-10 tables, 16 queue, 17 buffer, 18 forbidden
fn page(i: u64) -> u64 { MEM.0.get() as u64 - HIGH + i * 4096 }
fn put(a: u64, v: u64) { unsafe { ((HIGH + a) as *mut u64).write_volatile(v) } }
fn get(a: u64) -> u64 { unsafe { ((HIGH + a) as *const u64).read_volatile() } }
fn wait(mut f: impl FnMut() -> bool) -> bool { for _ in 0..3_000_000 { if f() { return true } core::hint::spin_loop(); } false }

static mut PROD: u32 = 0;
fn command(a: u64, b: u64) {
    let p = unsafe { PROD };
    let at = page(5) + (p & 31) as u64 * 16;
    put(at, a); put(at + 8, b);
    unsafe { PROD = (p + 1) & 63 };
    w32(SMMU + 0x98, (p + 1) & 63);
    assert!(wait(|| r32(SMMU + 0x9c) & 63 == (p + 1) & 63), "command stuck");
}
fn new_config() { command(4, 31); command(0x30, 0); command(0x46, 0); }

/// Read one sector. `queue` and `buffer` are the addresses that the disk uses.
fn read(name: &str, common: u64, notify: u64, queue: u64, buffer: u64) {
    let (q, b, forbidden) = (page(16), page(17), page(18));
    for i in 0..512 { put(q + i * 8, 0); put(b + i * 8, 0x5555); put(forbidden + i * 8, 0x5555); }
    w8(common + 20, 0); wait(|| r8(common + 20) == 0);
    w8(common + 20, 1); w8(common + 20, 3);
    w32(common + 8, 0); w32(common + 12, 0);
    w32(common + 8, 1); w32(common + 12, 3); // VERSION_1, ACCESS_PLATFORM
    w8(common + 20, 11); assert!(r8(common + 20) & 8 != 0, "features");
    w16(common + 22, 0); w16(common + 24, 4);
    w64(common + 32, queue); w64(common + 40, queue + 0x100); w64(common + 48, queue + 0x200);
    w16(common + 28, 1); w8(common + 20, 15);
    // descriptors: header, data, status
    let d = |i: u64, a: u64, len: u64, flags: u64, next: u64| { put(q + 16 * i, a); put(q + 16 * i + 8, len | flags << 32 | next << 48); };
    d(0, queue + 0x300, 16, 1, 1); d(1, buffer, 512, 3, 2); d(2, queue + 0x320, 1, 2, 0);
    put(q + 0x320, 0xff);
    put(q + 0x100, 1 << 16); // available: index 1, first entry 0
    w16(notify, 0);
    let done = wait(|| get(q + 0x200) >> 16 & 0xffff == 1);
    let text = get(b);
    let events = r32(SMMU + 0x1_00a8);
    println!("{name}: finished={done} status={:#x} buffer={text:#x} forbidden page={:#x} events={events} last={:#x}",
        get(q + 0x320) & 0xff, get(forbidden), get(page(6)) & 0xff);
}

pub fn run() {
    println!("IDR0 {:#x} IDR1 {:#x} IDR5 {:#x} GBPA {:#x}", r32(SMMU), r32(SMMU + 4), r32(SMMU + 0x14), r32(SMMU + 0x44));
    let Some(dev) = (0..32u64).find(|d| r32(ECAM + (d << 15)) == 0x1042_1af4) else { println!("no disk"); return };
    let cfg = ECAM + (dev << 15);
    w32(cfg + 0x20, BAR as u32 | 0xc); w32(cfg + 0x24, 0);
    w16(cfg + 4, 6);
    let (mut common, mut notify) = (0, 0);
    let mut c = r8(cfg + 0x34) as u64;
    while c != 0 {
        if r8(cfg + c) == 9 && r8(cfg + c + 4) == 4 {
            let at = BAR + r32(cfg + c + 8) as u64;
            match r8(cfg + c + 3) { 1 => common = at, 2 => notify = at, _ => {} }
        }
        c = r8(cfg + c + 1) as u64;
    }
    println!("disk is device {dev}, common {common:#x} notify {notify:#x}");
    let (q, b, forbidden) = (page(16), page(17), page(18));
    read("IOMMU off        ", common, notify, q, b);

    // Queues, and a table in which every device is blocked.
    w64(SMMU + 0x80, page(0)); w32(SMMU + 0x88, 8);
    w64(SMMU + 0x90, page(5) | 5); w32(SMMU + 0x98, 0); w32(SMMU + 0x9c, 0);
    w64(SMMU + 0xa0, page(6) | 5); w32(SMMU + 0x1_00a8, 0); w32(SMMU + 0x1_00ac, 0);
    w32(SMMU + 0x28, 0xd75);
    w32(SMMU + 0x20, 8); assert!(wait(|| r32(SMMU + 0x24) == 8));
    for i in 0..256 { put(page(0) + i * 64, 1); } // valid, abort
    new_config();
    w32(SMMU + 0x20, 13); assert!(wait(|| r32(SMMU + 0x24) == 13), "not enabled");
    read("everything blocked", common, notify, q, b);

    // Now two pages, at other addresses, in tables with the format of the processor.
    let ste = page(0) + (dev << 3) * 64;
    put(page(7), page(8) | 3); put(page(8), page(9) | 3); put(page(9), page(10) | 3);
    let entry = |pa: u64| pa | 3 | 1 << 6 | 3 << 8 | 1 << 10 | 1 << 11 | 3 << 53;
    put(page(10) + 8 * 0x40, entry(q)); put(page(10) + 8 * 0x41, entry(b));
    put(page(4), 16 | 1 << 8 | 1 << 10 | 3 << 12 | 1 << 30 | 1 << 31 | 5 << 32 | 1 << 41 | 1 << 45 | 1 << 46 | 1 << 47 | 1 << 48);
    put(page(4) + 8, page(7)); put(page(4) + 24, 0x04ff);
    put(ste + 8, 1 << 2 | 1 << 4 | 3 << 6 | 1 << 44);
    put(ste, 1 | 5 << 1 | page(4));
    new_config();
    read("two pages mapped ", common, notify, 0x4_0000, 0x4_1000);
    read("to a third page  ", common, notify, 0x4_0000, forbidden);
    // Take the buffer back.
    put(page(10) + 8 * 0x41, 0); new_config();
    read("buffer taken back", common, notify, 0x4_0000, 0x4_1000);
}
