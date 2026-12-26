//! Runs the page-table builder on the Mac, against a walker written
//! separately from the specification. Unverified, on purpose: it guards
//! against mistakes in the specification itself. Run it with ./check.sh.

#[path = "../src/paging.rs"]
mod paging;
use paging::*;

const BASE: u64 = 0x4100_0000;

/// An independent walker, using shifts and masks as hardware manuals do.
fn hardware(t: &PageTables, root: usize, va: u64) -> Option<(u64, u64)> {
    if va >> 39 != 0 { return None; }
    let mut table = BASE + 4096 * root as u64;
    for shift in [30, 21, 12] {
        let e = t.pages[((table - BASE) >> 12) as usize][(va >> shift & 0x1ff) as usize];
        if e & 1 == 0 { return None; }
        assert_eq!(e & 3, 3);
        table = e & 0x0000_ffff_ffff_f000;
        if shift == 12 { return Some((table | va & 0xfff, e)); }
    }
    unreachable!()
}

fn main() {
    let p = |user, write, exec, device| Perms { user, write, exec, device };
    // All-zero bytes are a valid value of this type, as in the kernel's .bss.
    let mut t: Box<PageTables> = unsafe { Box::new_zeroed().assume_init() };
    t.init(BASE, 0x4020_0000, 0x4400_0000);
    let a = t.new_space().unwrap();
    let b = t.new_space().unwrap();

    // Expected entries worked out by hand from Arm's descriptor format.
    let good = [
        (a, 0x4020_3000, 0x5000_0000, p(true, true, false, false), 0x0060_0000_5000_0f43),
        (a, 0x4020_4000, 0x5000_1000, p(true, false, true, false), 0x0020_0000_5000_1fc3),
        (a, 0x7f_ffff_f000, 0x5000_2000, p(true, false, false, false), 0x0060_0000_5000_2fc3),
        (a, 0x0900_0000, 0x0900_0000, p(false, true, false, true), 0x0060_0000_0900_0707),
        (a, 0x4020_0000, 0x4020_0000, p(false, false, true, false), 0x0040_0000_4020_0783),
        (b, 0x4020_3000, 0x5000_3000, p(true, true, false, false), 0x0060_0000_5000_3f43),
    ];
    for (root, va, frame, perms, _) in good {
        assert!(t.map(root, va, Mapping { frame, perms }).is_ok());
    }
    for (root, va, frame, _, entry) in good {
        assert_eq!(hardware(&t, root, va + 0xabc), Some((frame + 0xabc, entry)));
    }
    // Neighbouring pages, and the other space, are untouched.
    for (root, va) in [(a, 0x4020_2abc), (a, 0x4020_5abc), (b, 0x4020_4abc), (b, 0), (a, 1 << 39)] {
        assert_eq!(hardware(&t, root, va), None);
    }

    let rw = p(true, true, false, false);
    let mut try_map = |va, frame, perms| t.map(a, va, Mapping { frame, perms });
    use MapError::*;
    assert!(matches!(try_map(0x4020_3000, 0x5000_9000, rw), Err(AlreadyMapped)));
    assert!(matches!(try_map(0x4020_3008, 0x5000_9000, rw), Err(BadAddress)));
    assert!(matches!(try_map(1 << 39, 0x5000_9000, rw), Err(BadAddress)));
    assert!(matches!(try_map(0x1000, 0x5000_9000, p(true, true, true, false)), Err(Forbidden)));
    assert!(matches!(try_map(0x1000, BASE, rw), Err(Forbidden)));
    // Distant pages each need new tables, so the pool runs out eventually.
    let mut i = 1 << 10;
    while try_map(i << 21, 0x5000_9000, rw).is_ok() { i += 1; }
    assert!(matches!(try_map(i << 21, 0x5000_9000, rw), Err(OutOfTables)));
    println!("paging host test: passed");
}
