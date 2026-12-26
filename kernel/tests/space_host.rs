//! Runs the four-level page tables on the Mac, against a walker written
//! separately from the specification. Unverified, on purpose: it guards against
//! mistakes in the specification itself. Run it with ./check.sh.

#[path = "../src/space.rs"]
mod space;
use space::*;
use std::collections::BTreeMap;

const BASE: u64 = 0x4100_0000;
const RW: Perms = Perms { user: true, write: true, exec: false, device: false };
const CODE: Perms = Perms { user: true, write: false, exec: true, device: false };

fn new_space(tables: usize) -> Space {
    // Garbage, as in memory that somebody else has used.
    Space::new(vec![[0xdead_beef_dead_beefu64; 512]; tables].leak(), BASE)
}

/// An independent walker, using shifts and masks as hardware manuals do. Returns
/// the physical address, the attributes and the size of the page.
fn hardware(s: &Space, va: u64) -> Option<(u64, u64, u32)> {
    if va >> 48 != 0 { return None; }
    let mut table = BASE;
    for shift in [39, 30, 21, 12] {
        let e = s.pages[((table - BASE) >> 12) as usize][(va >> shift & 0x1ff) as usize];
        if e & 1 == 0 { return None; }
        let is_table = e & 2 != 0 && shift != 12;
        if is_table {
            table = e & 0x0000_ffff_ffff_f000;
            continue;
        }
        assert!(shift != 39 && (e & 2 != 0) == (shift == 12));
        let offset = va & ((1 << shift) - 1);
        let address = e & 0x0000_ffff_ffff_f000;
        assert_eq!(address & ((1 << shift) - 1), 0, "a large page must be aligned");
        return Some((address | offset, e & !0x0000_ffff_ffff_f000, shift));
    }
    unreachable!()
}

fn main() {
    // 1 TB, well aligned: a thousand entries.
    let mut s = new_space(8);
    let tb = Range { start: 1 << 28, pages: 1 << 28, frame: 1 << 40, perms: RW };
    assert!(s.map_range(tb));
    assert_eq!(s.used, 3);
    for va in [1 << 40, (1 << 40) + 0x1234_5678_9abc / 32, (1 << 41) - 1] {
        assert_eq!(hardware(&s, va), Some((va, 0x0060_0000_0000_0f41, 30)));
    }
    assert_eq!(hardware(&s, (1 << 40) - 1), None);
    assert_eq!(hardware(&s, 1 << 41), None);
    s.unmap_range(tb);
    assert_eq!(hardware(&s, 1 << 40), None);

    // An entry worked out by hand, for a page of code.
    assert!(s.map_range(Range { start: 5, pages: 1, frame: 0x5000_1000, perms: CODE }));
    assert_eq!(hardware(&s, 0x5abc), Some((0x5000_1abc, 0x0020_0000_0000_0fc3, 12)));

    // No room for the tables: nothing may change.
    let mut s = new_space(2);
    assert!(!s.map_range(Range { start: 0, pages: 1, frame: 0x5000_0000, perms: RW }));
    assert_eq!(hardware(&s, 0), None);

    // Many random ranges, compared page by page with a simple model.
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
    let (mut mapped, mut refused, mut large) = (0, 0, 0);
    for _ in 0..40 {
        let mut s = new_space(40);
        let mut model: BTreeMap<u64, u64> = BTreeMap::new();
        let mut ranges: Vec<Range> = Vec::new();
        for _ in 0..60 {
            if random(3) == 0 && !ranges.is_empty() {
                let r = ranges.swap_remove(random(ranges.len() as u64) as usize);
                s.unmap_range(r);
                for i in 0..r.pages { model.remove(&(r.start + i)); }
            } else {
                // Around a 1 GB boundary, often aligned so that large pages fit.
                let start = 0x4_0000 - 0x1000 + random(0x2000);
                let start = if random(2) == 0 { start & !511 } else { start };
                let shift = if random(2) == 0 { 0 } else { random(600) };
                let r = Range {
                    start, pages: 1 + random(1500), frame: (0x10_0000 + start + shift) << 12,
                    perms: RW,
                };
                let free = (0..r.pages).all(|i| !model.contains_key(&(r.start + i)));
                let ok = s.map_range(r);
                assert!(free || !ok);
                if ok {
                    for i in 0..r.pages { model.insert(r.start + i, r.frame + (i << 12)); }
                    ranges.push(r);
                    mapped += 1;
                } else { refused += 1; }
            }
            for page in (0x3_e000..0x4_3000).step_by(7) {
                let found = hardware(&s, page << 12 | 0x123);
                assert_eq!(found.map(|f| f.0), model.get(&page).map(|p| p | 0x123));
                large += found.is_some_and(|f| f.2 == 21) as u32;
                assert_eq!(s.lookup(page).map(|m| m.frame), model.get(&page).copied());
            }
        }
    }
    assert!(mapped > 500 && refused > 100 && large > 1000);
    println!("four-level page table test: passed ({mapped} ranges mapped, {refused} refused)");
}
