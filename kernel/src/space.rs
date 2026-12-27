//! Arm64 page tables for one address space: 48-bit addresses, four levels, and
//! pages of 4 KB, 2 MB or 1 GB.
//!
//! The tables live in a piece of memory that somebody else provides, and are made
//! only when they are needed. The size of that piece is the only limit.
//!
//! Read it in this order:
//!   1. Interface  what the rest of the kernel asks for
//!   2. Hardware   how the MMU reads the tables (TRUSTED to match Arm's manual)
//!   3. Tables     data, what is mapped, and the invariant
//!   4. Theorems   what the hardware will do with our tables
//!   5. Code
//!   6. Proofs

use vstd::prelude::*;

verus! {

// ----------------------------------------------------------- 1. Interface

#[derive(Clone, Copy)]
pub struct Perms {
    pub user: bool,    // for user programs (EL0), or for the kernel (EL1)?
    pub write: bool,
    pub exec: bool,
    pub device: bool,  // device registers rather than ordinary memory
}

/// What one 4 KB page of an address space refers to.
#[derive(Clone, Copy)]
pub struct Mapping {
    pub frame: u64,    // physical address of the page
    pub perms: Perms,
    pub level: u64,    // 3 if it has an entry of its own, or else it shares one
}

/// Page numbers go up to here: 2^48 bytes in all.
pub const ALL_PAGES: u64 = 0x10_0000_0000;

/// How many pages an entry at this level covers: 512 GB, 1 GB, 2 MB or 4 KB.
pub open spec fn span(level: int) -> int {
    if level <= 0 { 0x800_0000 } else if level == 1 { 0x4_0000 }
    else if level == 2 { 512 } else { 1 }
}

/// Some pages in a row, and the physically contiguous memory they refer to.
#[derive(Clone, Copy)]
pub struct Range {
    pub start: u64,  // page number
    pub pages: u64,
    pub frame: u64,  // physical address of the first
    pub perms: Perms,
}

pub open spec fn range_ok(r: Range) -> bool {
    &&& r.start + r.pages <= ALL_PAGES
    &&& r.frame % 4096 == 0 && r.frame + r.pages * 4096 <= 0x1_0000_0000_0000
    &&& !(r.perms.write && r.perms.exec)
}

/// Can page `n` of this range have an entry at this level? The whole block then
/// has to be in the range, and the memory has to be aligned in the same way.
pub open spec fn block_fits(r: Range, level: int, n: int) -> bool {
    let b = n - n % span(level);
    r.start <= b && b + span(level) <= r.start + r.pages
        && (r.frame + (b - r.start) * 4096) % (span(level) * 4096) == 0
}

/// We always use the largest pages that fit. So 1 TB needs only 1024 entries, if
/// it is aligned well.
pub open spec fn best_level(r: Range, n: int) -> int {
    if block_fits(r, 1, n) { 1 } else if block_fits(r, 2, n) { 2 } else { 3 }
}

/// What page `n` should refer to when the range is mapped.
pub open spec fn mapping_in(r: Range, n: int) -> Mapping {
    Mapping {
        frame: (r.frame + (n - r.start) * 4096) as u64, perms: r.perms,
        level: best_level(r, n) as u64,
    }
}

pub open spec fn in_range(r: Range, n: int) -> bool { r.start <= n < r.start + r.pages }

// ------------------------------------------------------------ 2. Hardware

/// What the MMU lets each privilege level do with a page.
pub struct Rights {
    pub el0_access: bool,
    pub writable: bool,
    pub el0_exec: bool,
    pub el1_exec: bool,
    pub device: bool,
    pub global: bool,  // is the cached translation shared by all address spaces?
}

pub enum Walk {
    Fault,
    Page { pa: int, rights: Rights },
    /// Something legal that this model does not describe. Never assume
    /// anything about it: prove it cannot occur.
    Unmodelled,
}

/// Bits 12 to 47 of an entry: a physical page address.
pub spec const ADDR: u64 = 0x0000_ffff_ffff_f000;

/// An entry above the last level can be a plain pointer to a table.
pub open spec fn plain_table(e: u64) -> bool {
    e & !ADDR == 3
}

/// The entry for page `n` in a table of this level.
pub open spec fn index(level: int, n: int) -> int { (n / span(level)) % 512 }

/// The MMU's walk. `mem` is physical memory, read 8 bytes at a time.
pub open spec fn walk(mem: spec_fn(int) -> u64, root: int, va: int) -> Walk {
    if 0 <= va < 0x1_0000_0000_0000 { walk_from(mem, root, 0, va) } else { Walk::Fault }
}

pub open spec fn walk_from(mem: spec_fn(int) -> u64, table: int, level: int, va: int) -> Walk
    decreases 3 - level,
{
    let e = mem(table + 8 * index(level, va / 4096));
    if e & 1 == 0 { Walk::Fault }
    else if 0 <= level < 3 && plain_table(e) { walk_from(mem, (e & ADDR) as int, level + 1, va) }
    else { decode(e, level, va % (span(level) * 4096)) }
}

/// An entry that says where memory is, rather than where to look next. The two
/// low bits are 3 at the last level, and 1 for large pages. Bits we vary:
///   2 memory type, 6 EL0 access, 7 read-only, 11 not global,
///   53 no EL1 execute, 54 no EL0 execute.
/// All others are fixed: shareable between cores (8, 9), accessed (10).
pub open spec fn decode(e: u64, level: int, offset: int) -> Walk {
    let low = if level == 3 { 0x703u64 } else { 0x701 };
    if !(1 <= level <= 3) || e & !(ADDR | 0x0060_0000_0000_08c4) != low
        || (e & ADDR) as int % (span(level) * 4096) != 0 { Walk::Unmodelled }
    else {
        Walk::Page {
            pa: (e & ADDR) + offset,
            rights: Rights {
                el0_access: e & 0x40 != 0,
                writable: e & 0x80 == 0,
                el0_exec: e & 0x0040_0000_0000_0000 == 0,
                el1_exec: e & 0x0020_0000_0000_0000 == 0,
                device: e & 0x4 != 0,
                global: e & 0x800 == 0,
            },
        }
    }
}

/// The rights we mean by each set of permissions.
pub open spec fn rights_of(p: Perms) -> Rights {
    Rights {
        el0_access: p.user,
        writable: p.write,
        el0_exec: p.user && p.exec,
        el1_exec: !p.user && p.exec,
        device: p.device,
        global: !p.user,
    }
}

// -------------------------------------------------------------- 3. Tables

/// Proof-only: which part of the address space a table is for. It covers the
/// pages from `prefix * 512 * span(level)`. Level -1 means that it is free.
pub ghost struct Place {
    pub level: int,
    pub prefix: int,
}

pub struct Space {
    pub pages: &'static mut [[u64; 512]],
    pub base: u64,    // physical address of `pages`. The first table is the root
    pub used: usize,  // tables in use so far. The others contain garbage
    pub free: usize,  // the first of those that are free again, or 0
    pub places: Ghost<Seq<Place>>,
    pub parents: Ghost<Seq<(int, int)>>,  // the table and entry pointing here
    pub frees: Ghost<Seq<int>>,  // the free tables. Each says which is next
}

pub open spec fn free_place(t: int) -> Place { Place { level: -1, prefix: t } }

pub open spec fn child_place(p: Place, j: int) -> Place {
    Place { level: p.level + 1, prefix: p.prefix * 512 + j }
}

pub open spec fn table_entry(pa: u64) -> u64 { pa | 3 }

pub open spec fn leaf_entry(frame: u64, p: Perms, level: int) -> u64 {
    frame | (if level == 3 { 0x703u64 } else { 0x701 })
        | (if p.device { 0x4u64 } else { 0 })
        | (if p.user { 0x840u64 } else { 0 })
        | (if p.write { 0u64 } else { 0x80 })
        | (if p.user && p.exec { 0u64 } else { 0x0040_0000_0000_0000 })
        | (if !p.user && p.exec { 0u64 } else { 0x0020_0000_0000_0000 })
}

/// What such an entry says. It inverts `leaf_entry`.
pub open spec fn perms_of(e: u64) -> Perms {
    let user = e & 0x40 != 0;
    Perms {
        user,
        write: e & 0x80 == 0,
        exec: if user { e & 0x0040_0000_0000_0000 == 0 } else { e & 0x0020_0000_0000_0000 == 0 },
        device: e & 0x4 != 0,
    }
}

/// Is this an entry that we could have made at this level?
pub open spec fn is_leaf(e: u64, level: int) -> bool {
    &&& 1 <= level <= 3
    &&& e == leaf_entry(e & ADDR, perms_of(e), level)
    &&& (e & ADDR) as int % (span(level) * 4096) == 0
    &&& !(perms_of(e).write && perms_of(e).exec)
}

/// What it means for page `n`.
pub open spec fn leaf_mapping(e: u64, level: int, n: int) -> Mapping {
    Mapping {
        frame: ((e & ADDR) + n % span(level) * 4096) as u64, perms: perms_of(e),
        level: level as u64,
    }
}

impl Space {
    pub open spec fn entry(self, t: int, j: int) -> u64 { self.pages@[t]@[j] }

    /// The physical address of table `t`.
    pub open spec fn pa(self, t: int) -> int { self.base + t * 4096 }

    /// Does physical memory `mem` contain these tables, where they belong?
    pub open spec fn in_memory(self, mem: spec_fn(int) -> u64) -> bool {
        forall|t: int, j: int| 0 <= t < self.used && 0 <= j < 512 ==>
            mem(self.pa(t) + 8 * j) == #[trigger] self.entry(t, j)
    }

    /// The simplest such memory.
    pub open spec fn mem(self) -> spec_fn(int) -> u64 {
        |pa: int| self.entry((pa - self.base) / 4096, ((pa - self.base) % 4096) / 8)
    }

    pub proof fn lemma_mem_contains_tables(self)
        ensures self.in_memory(self.mem()),
    {
        assert forall|t: int, j: int| 0 <= t < self.used && 0 <= j < 512 implies
            (self.mem())(self.pa(t) + 8 * j) == #[trigger] self.entry(t, j) by {
            let d = t * 4096 + 8 * j;
            assert(d / 4096 == t && (d % 4096) / 8 == j) by (nonlinear_arith)
                requires d == t * 4096 + 8 * j, 0 <= t, 0 <= j < 512;
            assert(self.pa(t) + 8 * j - self.base == d);
        }
    }

    /// The table an entry points to.
    pub open spec fn kid(self, t: int, j: int) -> int {
        ((self.entry(t, j) & ADDR) - self.base) / 4096
    }

    /// What table `t`, of this level, says about page `n`.
    pub open spec fn look(self, t: int, level: int, n: int) -> Option<Mapping>
        decreases 3 - level,
    {
        let j = index(level, n);
        let e = self.entry(t, j);
        if e == 0 { None }
        else if 0 <= level < 3 && plain_table(e) { self.look(self.kid(t, j), level + 1, n) }
        else { Some(leaf_mapping(e, level, n)) }
    }

    /// What page `n` of this address space refers to.
    pub open spec fn at(self, n: int) -> Option<Mapping> {
        if 0 <= n < ALL_PAGES { self.look(0, 0, n) } else { None }
    }

    /// All of it, as a map.
    pub open spec fn map(self) -> IMap<int, Mapping> {
        IMap::new(|n: int| self.at(n) is Some, |n: int| self.at(n).unwrap())
    }

    pub open spec fn wf_basic(self) -> bool {
        &&& 1 <= self.used <= self.pages@.len()
        &&& self.base % 4096 == 0
        &&& self.base + self.pages@.len() * 4096 <= 0x1_0000_0000_0000
        &&& self.places@.len() == self.used
        &&& self.parents@.len() == self.used
        &&& self.places@[0] == (Place { level: 0, prefix: 0 })
    }

    /// Each table knows its place, and no two share one.
    #[verifier::opaque]
    pub open spec fn wf_places(self) -> bool {
        &&& forall|t: int| 0 <= t < self.used ==> {
                let p = #[trigger] self.places@[t];
                0 <= p.level <= 3 && 0 <= p.prefix || p == free_place(t)
            }
        &&& forall|a: int, b: int| 0 <= a < self.used && 0 <= b < self.used
                && #[trigger] self.places@[a] == #[trigger] self.places@[b] ==> a == b
    }

    /// Entries are empty, or describe memory, or point down to the right table.
    #[verifier::opaque]
    pub open spec fn wf_entries(self) -> bool {
        forall|t: int, j: int| 0 <= t < self.used && 0 <= j < 512 ==>
            self.entry_ok(t, j, #[trigger] self.entry(t, j))
    }

    pub open spec fn entry_ok(self, t: int, j: int, e: u64) -> bool {
        let level = self.places@[t].level;
        ||| e == 0
        ||| level == -1
        ||| is_leaf(e, level)
        ||| level < 3 && self.points_to(t, j, e, ((e & ADDR) - self.base) / 4096)
    }

    pub open spec fn points_to(self, t: int, j: int, e: u64, k: int) -> bool {
        &&& 0 < k < self.used
        &&& e == table_entry(self.pa(k) as u64)
        &&& self.places@[k] == child_place(self.places@[t], j)
    }

    /// Parents point back up.
    #[verifier::opaque]
    pub open spec fn wf_parents(self) -> bool {
        forall|k: int| 0 < k < self.used && self.places@[k].level != -1 ==>
            self.is_kid(#[trigger] self.parents@[k], k)
    }

    pub open spec fn is_kid(self, parent: (int, int), k: int) -> bool {
        let (t, j) = parent;
        &&& 0 <= t < self.used && 0 <= j < 512 && 0 <= self.places@[t].level < 3
        &&& self.points_to(t, j, self.entry(t, j), k)
    }

    /// The free tables form a chain, through their first entries.
    #[verifier::opaque]
    pub open spec fn wf_free(self) -> bool {
        let f = self.frees@;
        &&& self.free == (if f.len() > 0 { f[0] } else { 0 })
        &&& forall|i: int| 0 <= i < f.len() ==> {
                &&& 0 < #[trigger] f[i] < self.used && self.places@[f[i]] == free_place(f[i])
                &&& self.entry(f[i], 0) == (if i + 1 < f.len() { f[i + 1] } else { 0 })
            }
        &&& forall|i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i] != #[trigger] f[j]
    }

    pub open spec fn inv(self) -> bool {
        &&& self.wf_basic() && self.wf_places() && self.wf_entries() && self.wf_parents()
        &&& self.wf_free()
    }
}

// ------------------------------------------------------------ 4. Theorems

impl Space {
    /// For EVERY address, the hardware does exactly what `at` says, as long as
    /// the tables are in memory.
    pub proof fn theorem_walk(self, mem: spec_fn(int) -> u64, va: int)
        requires self.inv(), self.in_memory(mem),
        ensures
            walk(mem, self.pa(0), va) == match self.at(va / 4096) {
                None => Walk::Fault,
                Some(m) => if 0 <= va {
                    Walk::Page { pa: m.frame + va % 4096, rights: rights_of(m.perms) }
                } else { Walk::Fault },
            },
    {
        if 0 <= va < 0x1_0000_0000_0000 {
            let n = va / 4096;
            assert(0 <= n < ALL_PAGES);
            assert(place_of(0, n) == (Place { level: 0, prefix: 0 })) by {
                assert(n / 0x800_0000 < 512);
            }
            self.lemma_walk_from(mem, 0, 0, va);
        }
    }

    /// Nothing is both writable and executable, and all of it is where physical
    /// memory can be.
    pub proof fn theorem_mapping(self, n: int)
        requires self.inv(), self.at(n) is Some,
        ensures ({
            let m = self.at(n).unwrap();
            &&& !(m.perms.write && m.perms.exec)
            &&& m.frame % 4096 == 0 && m.frame < 0x1_0000_0000_0000
            &&& 1 <= m.level <= 3
        }),
    {
        self.lemma_look(0, 0, n);
    }
}

// ---------------------------------------------------------------- 5. Code

pub fn span_of(level: u64) -> (s: u64)
    requires level <= 3,
    ensures s == span(level as int),
{
    if level == 0 { 0x800_0000 } else if level == 1 { 0x4_0000 }
    else if level == 2 { 512 } else { 1 }
}

fn make_leaf(frame: u64, p: Perms, level: u64) -> (e: u64)
    ensures e == leaf_entry(frame, p, level as int),
{
    frame | (if level == 3 { 0x703u64 } else { 0x701 })
        | (if p.device { 0x4u64 } else { 0 })
        | (if p.user { 0x840u64 } else { 0 })
        | (if p.write { 0u64 } else { 0x80 })
        | (if p.user && p.exec { 0u64 } else { 0x0040_0000_0000_0000 })
        | (if !p.user && p.exec { 0u64 } else { 0x0020_0000_0000_0000 })
}

fn is_table(e: u64) -> (b: bool)
    ensures b == plain_table(e),
{
    e & !0x0000_ffff_ffff_f000u64 == 3
}

impl Space {
    /// An empty address space. Its tables go into `pages`, whose physical address
    /// must really be `base`. Nobody else may use that memory.
    pub fn new(pages: &'static mut [[u64; 512]], base: u64) -> (s: Space)
        requires
            0 < old(pages)@.len(), base % 4096 == 0,
            base + old(pages)@.len() * 4096 <= 0x1_0000_0000_0000,
        ensures
            s.inv(), s.base == base, s.pages@.len() == old(pages)@.len(),
            forall|n: int| (#[trigger] s.at(n)) is None,
    {
        pages[0] = [0; 512];
        let s = Space {
            pages, base, used: 1, free: 0, frees: Ghost(Seq::empty()),
            places: Ghost(Seq::empty().push(Place { level: 0, prefix: 0 })),
            parents: Ghost(Seq::empty().push((0, 0))),
        };
        proof {
            assert forall|j: int| 0 <= j < 512 implies #[trigger] s.entry(0, j) == 0 by {}
            reveal(Space::wf_places);
            reveal(Space::wf_entries);
            reveal(Space::wf_parents);
            reveal(Space::wf_free);
            assert forall|n: int| (#[trigger] s.at(n)) is None by {
                assert(s.entry(0, index(0, n)) == 0);
            }
        }
        s
    }

    /// The entry for page `n` in table `t`, and what follows from its place.
    fn find(&self, t: usize, level: u64, n: u64) -> (r: (usize, u64))
        requires
            self.inv(), t < self.used, n < ALL_PAGES, level <= 3,
            self.places@[t as int] == place_of(level as int, n as int),
        ensures
            r.0 == index(level as int, n as int), r.0 < 512,
            r.1 == self.entry(t as int, r.0 as int),
            self.entry_ok(t as int, r.0 as int, r.1),
    {
        let j = ((n / span_of(level)) % 512) as usize;
        proof {
            reveal(Space::wf_entries);
            assert(self.entry_ok(t as int, j as int, self.entry(t as int, j as int)));
        }
        (j, self.pages[t][j])
    }

    /// The table that such an entry points to.
    fn follow(&self, Ghost(t): Ghost<int>, Ghost(level): Ghost<int>, Ghost(n): Ghost<int>, e: u64) -> (k: usize)
        requires
            self.inv(), 0 <= t < self.used, 0 <= n < ALL_PAGES, 0 <= level < 3,
            self.places@[t] == place_of(level, n), plain_table(e),
            e == self.entry(t, index(level, n)),
        ensures
            0 < k < self.used, k == self.kid(t, index(level, n)),
            self.places@[k as int] == place_of(level + 1, n),
    {
        proof {
            self.lemma_link(t, index(level, n));
            lemma_place_of(level, n);
        }
        (((e & 0x0000_ffff_ffff_f000) - self.base) / 4096) as usize
    }

    /// What page `n` refers to, computed in software. Comparing it with the real
    /// MMU tests the specification.
    pub fn lookup(&self, n: u64) -> (r: Option<Mapping>)
        requires self.inv(), n < ALL_PAGES,
        ensures r == self.at(n as int),
    {
        let mut t: usize = 0;
        let mut level: u64 = 0;
        proof { assert(place_of(0, n as int) == (Place { level: 0, prefix: 0 })); }
        loop
            invariant
                self.inv(), n < ALL_PAGES, level <= 3, t < self.used,
                self.places@[t as int] == place_of(level as int, n as int),
                self.look(t as int, level as int, n as int) == self.at(n as int),
            decreases 3 - level,
        {
            let (_, e) = self.find(t, level, n);
            if e == 0 { return None; }
            if level < 3 && is_table(e) {
                t = self.follow(Ghost(t as int), Ghost(level as int), Ghost(n as int), e);
                level += 1;
            } else {
                proof { self.lemma_not_table(t as int, index(level as int, n as int)); }
                assert(e & 0x0000_ffff_ffff_f000 <= 0x0000_ffff_ffff_f000) by (bit_vector);
                let user = e & 0x40 != 0;
                return Some(Mapping {
                    frame: (e & 0x0000_ffff_ffff_f000) + n % span_of(level) * 4096,
                    perms: Perms {
                        user,
                        write: e & 0x80 == 0,
                        exec: if user { e & 0x0040_0000_0000_0000 == 0 }
                            else { e & 0x0020_0000_0000_0000 == 0 },
                        device: e & 0x4 != 0,
                    },
                    level,
                });
            }
        }
    }

    /// Point the entry of this level for page `n` at memory. That fails if there
    /// is something already, or no room for another table.
    pub fn fill(&mut self, n: u64, level: u64, frame: u64, perms: Perms) -> (ok: bool)
        requires
            old(self).inv(), n < ALL_PAGES, 1 <= level <= 3,
            n as int % span(level as int) == 0,
            frame as int % (span(level as int) * 4096) == 0, frame < 0x1_0000_0000_0000,
            !(perms.write && perms.exec),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            !ok ==> forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            ok ==> forall|m: int| #[trigger] final(self).at(m) == (
                if n <= m < n + span(level as int) {
                    Some(Mapping {
                        frame: (frame + (m - n) * 4096) as u64, perms, level,
                    })
                } else { old(self).at(m) }),
            ok ==> forall|m: int| n <= m < n + span(level as int) ==>
                (#[trigger] old(self).at(m)) is None,
    {
        let mut t: usize = 0;
        let mut l: u64 = 0;
        proof { assert(place_of(0, n as int) == (Place { level: 0, prefix: 0 })); }
        while l < level
            invariant
                self.inv(), n < ALL_PAGES, l <= level, 1 <= level <= 3, t < self.used,
                self.same_memory(*old(self)),
                self.places@[t as int] == place_of(l as int, n as int),
                forall|m: int| #[trigger] self.at(m) == old(self).at(m),
            decreases level - l,
        {
            let (j, e) = self.find(t, l, n);
            if e == 0 {
                t = self.add_table(t, j, Ghost(l as int), Ghost(n as int));
                if t == 0 { return false; }
            } else if is_table(e) {
                t = self.follow(Ghost(t as int), Ghost(l as int), Ghost(n as int), e);
            } else {
                return false;  // a larger page is in the way
            }
            l += 1;
        }
        // There may be tables below that are empty by now. They are in the way.
        if level < 3 { self.prune(t, level, n); }
        let (j, e) = self.find(t, level, n);
        if e != 0 { return false; }
        let e = make_leaf(frame, perms, level);
        proof {
            lemma_aligned(frame, level as int);
            lemma_leaf_entry(frame, perms, level as int);
            assert forall|m: int| n <= m < n + span(level as int) implies
                (#[trigger] old(self).at(m)) is None by {
                lemma_block_fits(level as int, n as int);
                lemma_same_place(level as int, n as int, m);
                self.lemma_reach(t as int, m);
                assert(self.at(m) == old(self).at(m));
            }
        }
        proof {
            assert(is_leaf(e, level as int));
            assert(!plain_table(0)) by {
                assert(0u64 & !0x0000_ffff_ffff_f000u64 != 3) by (bit_vector);
            }
        }
        let ghost before = *self;
        self.pages[t][j] = e;
        proof {
            self.lemma_leaf_changed(before, t as int, level as int, n as int, e);
            assert forall|m: int| n <= m < n + span(level as int) implies
                #[trigger] leaf_mapping(e, level as int, m) == (Mapping {
                    frame: (frame + (m - n) * 4096) as u64, perms, level,
                }) by { lemma_in_block(level as int, n as int, m); }
        }
        true
    }

    /// Empty the entry that page `n` has, which is at this level.
    pub fn clear(&mut self, n: u64, level: u64)
        requires
            old(self).inv(), n < ALL_PAGES, 1 <= level <= 3,
            n as int % span(level as int) == 0,
            old(self).at(n as int) matches Some(m) && m.level == level,
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            forall|m: int| #[trigger] final(self).at(m) == (
                if n <= m < n + span(level as int) { None } else { old(self).at(m) }),
    {
        let mut t: usize = 0;
        let mut l: u64 = 0;
        proof { assert(place_of(0, n as int) == (Place { level: 0, prefix: 0 })); }
        while l < level
            invariant
                *self == *old(self), self.inv(), n < ALL_PAGES, l <= level, 1 <= level <= 3,
                t < self.used, self.places@[t as int] == place_of(l as int, n as int),
                self.look(t as int, l as int, n as int) == self.at(n as int),
                self.at(n as int) matches Some(m) && m.level == level,
            decreases level - l,
        {
            let (_, e) = self.find(t, l, n);
            proof {
                // Otherwise its level would be `l`.
                assert(plain_table(e));
            }
            t = self.follow(Ghost(t as int), Ghost(l as int), Ghost(n as int), e);
            l += 1;
        }
        let (j, _) = self.find(t, level, n);
        proof {
            self.lemma_no_deeper(t as int, level as int, n as int);
        }
        let ghost before = *self;
        self.pages[t][j] = 0;
        proof {
            self.lemma_leaf_changed(before, t as int, level as int, n as int, 0);
        }
    }

    /// Map a whole range. If some of it is in use already, or there is no room for
    /// all the tables, then nothing changes.
    pub fn map_range(&mut self, r: Range) -> (ok: bool)
        requires old(self).inv(), range_ok(r),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            !ok ==> forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            ok ==> forall|m: int| #[trigger] final(self).at(m) == (
                if in_range(r, m) { Some(mapping_in(r, m)) } else { old(self).at(m) }),
            ok ==> forall|m: int| in_range(r, m) ==> (#[trigger] old(self).at(m)) is None,
    {
        let end = r.start + r.pages;
        let mut n = r.start;
        while n < end
            invariant
                self.inv(), self.same_memory(*old(self)), range_ok(r), end == r.start + r.pages,
                r.start <= n <= end, is_boundary(r, n as int),
                forall|m: int| #[trigger] self.at(m) == (
                    if r.start <= m < n { Some(mapping_in(r, m)) } else { old(self).at(m) }),
                forall|m: int| r.start <= m < n ==> (#[trigger] old(self).at(m)) is None,
            decreases end - n,
        {
            let level = self.level_for(&r, n);
            let ghost before = *self;
            proof { lemma_next_block(r, n as int); }
            if !self.fill(n, level, r.frame + (n - r.start) * 4096, r.perms) {
                assert forall|m: int| r.start <= m < n implies
                    self.at(m) == Some(mapping_in(r, m)) by { assert(before.at(m) is Some); }
                self.unmap_until(&r, n);
                self.tidy_up(&r, n);
                assert forall|m: int| #[trigger] self.at(m) == old(self).at(m) by {
                    if r.start <= m < n { assert(old(self).at(m) is None); }
                }
                return false;
            }
            proof {
                assert forall|m: int| r.start <= m < n + span(level as int) implies
                    (#[trigger] old(self).at(m)) is None by { assert(before.at(m) == before.at(m)); }
                assert forall|m: int| n <= m < n + span(level as int) implies
                    self.at(m) == Some(mapping_in(r, m)) by {
                    lemma_same_level(r, n as int, m);
                }
            }
            n = n + span_of(level);
        }
        true
    }

    /// Undo that.
    pub fn unmap_range(&mut self, r: Range)
        requires
            old(self).inv(), range_ok(r),
            forall|m: int| in_range(r, m) ==>
                #[trigger] old(self).at(m) == Some(mapping_in(r, m)),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            forall|m: int| #[trigger] final(self).at(m) == (
                if in_range(r, m) { None } else { old(self).at(m) }),
    {
        proof { lemma_end_is_boundary(r); }
        self.unmap_until(&r, r.start + r.pages);
        self.tidy_up(&r, r.start + r.pages);
    }

    fn unmap_until(&mut self, r: &Range, end: u64)
        requires
            old(self).inv(), range_ok(*r), r.start <= end <= r.start + r.pages,
            is_boundary(*r, end as int),
            forall|m: int| r.start <= m < end ==>
                #[trigger] old(self).at(m) == Some(mapping_in(*r, m)),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            forall|m: int| #[trigger] final(self).at(m) == (
                if r.start <= m < end { None } else { old(self).at(m) }),
    {
        let mut n = r.start;
        while n < end
            invariant
                self.inv(), self.same_memory(*old(self)), range_ok(*r),
                r.start <= n <= end <= r.start + r.pages,
                is_boundary(*r, n as int), is_boundary(*r, end as int),
                forall|m: int| r.start <= m < end ==>
                    #[trigger] old(self).at(m) == Some(mapping_in(*r, m)),
                forall|m: int| #[trigger] self.at(m) == (
                    if r.start <= m < n { None } else { old(self).at(m) }),
            decreases end - n,
        {
            let level = self.level_for(r, n);
            proof {
                lemma_next_block(*r, n as int);
                assert(self.at(n as int) == old(self).at(n as int));
                // The block ends before `end`, which is not inside any block.
                if n + span(level as int) > end { lemma_same_level(*r, n as int, end as int); }
            }
            self.clear(n, level);
            n = n + span_of(level);
        }
    }

    /// The best level for page `n` of a range.
    fn level_for(&self, r: &Range, n: u64) -> (level: u64)
        requires range_ok(*r), in_range(*r, n as int),
        ensures level == best_level(*r, n as int), 1 <= level <= 3,
    {
        if does_block_fit(r, 1, n) { 1 } else if does_block_fit(r, 2, n) { 2 } else { 3 }
    }

    /// Make a new table for the empty entry `j` of table `t`. Returns its number,
    /// or 0 if there is no room.
    fn add_table(&mut self, t: usize, j: usize, Ghost(level): Ghost<int>, Ghost(n): Ghost<int>)
        -> (k: usize)
        requires
            old(self).inv(), t < old(self).used, 0 <= level < 3, 0 <= n < ALL_PAGES,
            old(self).places@[t as int] == place_of(level, n), j == index(level, n),
            old(self).entry(t as int, j as int) == 0,
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            k == 0 ==> *final(self) == *old(self),
            k != 0 ==> k < final(self).used
                && final(self).places@[k as int] == place_of(level + 1, n),
    {
        let k = if self.free != 0 {
            let k = self.free;
            proof { self.lemma_first_free(); }
            self.free = self.pages[k][0] as usize;
            k
        } else if self.used == self.pages.len() {
            return 0;
        } else {
            self.used = self.used + 1;
            self.used - 1
        };
        let pa = self.base + (k as u64) * 4096;
        self.pages[k] = [0; 512];
        self.pages[t][j] = pa | 3;
        proof {
            let place = child_place(self.places@[t as int], j as int);
            if old(self).free != 0 {
                self.places@ = self.places@.update(k as int, place);
                self.parents@ = self.parents@.update(k as int, (t as int, j as int));
                self.frees@ = self.frees@.drop_first();
            } else {
                self.places@ = self.places@.push(place);
                self.parents@ = self.parents@.push((t as int, j as int));
            }
            lemma_table_entry(pa);
            lemma_place_of(level, n);
            self.lemma_new_table(*old(self), t as int, j as int, k as int);
        }
        k
    }

    proof fn lemma_first_free(self)
        requires self.inv(), self.free != 0,
        ensures
            0 < self.free < self.used, self.places@[self.free as int] == free_place(self.free as int),
            0 <= self.entry(self.free as int, 0) < self.used,
            self.frees@.len() > 0,
    {
        reveal(Space::wf_free);
        let f = self.frees@;
        assert(f[0] == self.free);
        if f.len() > 1 { assert(f[1] < self.used); }
    }

    /// After this range was unmapped up to `end`, free the tables that are empty now. (It
    /// does not matter if some stay: `fill` finds them when they are in the way. But that
    /// takes longer.)
    fn tidy_up(&mut self, r: &Range, end: u64)
        requires old(self).inv(), range_ok(*r), r.start <= end <= r.start + r.pages,
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
    {
        if end == r.start { return; }
        self.tidy(0, 0, end - 1);
        if r.start / 512 == (end - 1) / 512 { return; }  // they were the same tables
        // One table for every GB. If there are many, then large pages fill whole GBs, and
        // need no tables there.
        let step = if end - r.start < 0x10_0000 { 0x4_0000 } else { end - r.start };
        let mut n = r.start;
        while n < end
            invariant
                self.inv(), self.same_memory(*old(self)), range_ok(*r),
                r.start <= n, end <= r.start + r.pages, 0 < step <= ALL_PAGES, n <= 2 * ALL_PAGES,
                forall|m: int| #[trigger] self.at(m) == old(self).at(m),
            decreases end + step - n,
        {
            self.tidy(0, 0, n);
            n += step;
        }
    }

    /// Free the tables on the way to page `n` that are empty, below table `t`.
    fn tidy(&mut self, t: usize, level: u64, n: u64)
        requires
            old(self).inv(), t < old(self).used, level < 3, n < ALL_PAGES,
            old(self).places@[t as int] == place_of(level as int, n as int),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            final(self).used == old(self).used,
            forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            forall|a: int| 0 <= a < old(self).used && old(self).places@[a].level <= level ==>
                #[trigger] final(self).places@[a] == old(self).places@[a],
        decreases 3 - level,
    {
        let (_, e) = self.find(t, level, n);
        if e == 0 || !is_table(e) { return; }
        let k = self.follow(Ghost(t as int), Ghost(level as int), Ghost(n as int), e);
        if level < 2 { self.tidy(k, level + 1, n); }
        let (j, e) = self.find(t, level, n);
        if e == 0 || !is_table(e) { return; }
        let k = self.follow(Ghost(t as int), Ghost(level as int), Ghost(n as int), e);
        proof { self.lemma_link(t as int, j as int); }
        if self.is_empty(k) { self.remove_table(t, j, k); }
    }

    /// Remove empty tables below the entry of this level for page `n`, in table `t`.
    fn prune(&mut self, t: usize, level: u64, n: u64)
        requires
            old(self).inv(), t < old(self).used, 1 <= level < 3, n < ALL_PAGES,
            old(self).places@[t as int] == place_of(level as int, n as int),
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            final(self).used == old(self).used,
            forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            // Only tables further down can go away.
            forall|a: int| 0 <= a < old(self).used && old(self).places@[a].level <= level ==>
                #[trigger] final(self).places@[a] == old(self).places@[a],
        decreases 3 - level,
    {
        let (_, e) = self.find(t, level, n);
        if e == 0 || !is_table(e) { return; }
        let k = self.follow(Ghost(t as int), Ghost(level as int), Ghost(n as int), e);
        if level == 1 {
            let first = n - n % 0x4_0000;
            proof { lemma_block_fits(1, first as int); }
            let mut i: u64 = 0;
            while i < 512
                invariant
                    self.inv(), self.same_memory(*old(self)), self.used == old(self).used,
                    i <= 512, k < self.used, first < ALL_PAGES, first + 0x4_0000 <= ALL_PAGES,
                    first as int % 0x4_0000 == 0, first == n - n % 0x4_0000,
                    self.places@[k as int] == place_of(2, n as int),
                    forall|a: int| 0 <= a < old(self).used && old(self).places@[a].level <= 2 ==>
                        #[trigger] self.places@[a] == old(self).places@[a],
                    t < self.used, old(self).places@[t as int] == place_of(1, n as int),
                    old(self).places@[k as int].level == 2, level == 1,
                    forall|m: int| #[trigger] self.at(m) == old(self).at(m),
                decreases 512 - i,
            {
                proof { lemma_in_large_block(n as int, first as int, i as int); }
                self.prune(k, 2, first + i * 512);
                i += 1;
            }
        }
        // It may be gone, or be something else, only if we removed it ourselves.
        let (j, e) = self.find(t, level, n);
        if e == 0 || !is_table(e) { return; }
        let k = self.follow(Ghost(t as int), Ghost(level as int), Ghost(n as int), e);
        proof { self.lemma_link(t as int, j as int); }
        if self.is_empty(k) { self.remove_table(t, j, k); }
    }

    fn is_empty(&self, k: usize) -> (b: bool)
        requires self.inv(), k < self.used,
        ensures b ==> forall|i: int| 0 <= i < 512 ==> #[trigger] self.entry(k as int, i) == 0,
    {
        let mut i: usize = 0;
        while i < 512
            invariant
                self.inv(), k < self.used, i <= 512,
                forall|l: int| 0 <= l < i ==> #[trigger] self.entry(k as int, l) == 0,
            decreases 512 - i,
        {
            if self.pages[k][i] != 0 { return false; }
            i += 1;
        }
        true
    }

    /// Table `k` is empty, and entry `j` of table `t` points to it. Free it.
    fn remove_table(&mut self, t: usize, j: usize, k: usize)
        requires
            old(self).inv(), t < old(self).used, j < 512, k < old(self).used,
            0 <= old(self).places@[t as int].level < 3,
            old(self).points_to(t as int, j as int, old(self).entry(t as int, j as int), k as int),
            forall|i: int| 0 <= i < 512 ==> #[trigger] old(self).entry(k as int, i) == 0,
        ensures
            final(self).inv(), final(self).same_memory(*old(self)),
            final(self).used == old(self).used,
            forall|m: int| #[trigger] final(self).at(m) == old(self).at(m),
            forall|a: int| 0 <= a < old(self).used && a != k ==>
                #[trigger] final(self).places@[a] == old(self).places@[a],
    {
        proof { reveal(Space::wf_places); }
        self.pages[t][j] = 0;
        self.pages[k][0] = self.free as u64;
        self.free = k;
        proof {
            self.places@ = self.places@.update(k as int, free_place(k as int));
            self.frees@ = seq![k as int].add(self.frees@);
            self.lemma_table_removed(*old(self), t as int, j as int, k as int);
        }
    }
}

// -------------------------------------------------------------- 6. Proofs

/// The place of the table of this level on the way to page `n`.
pub open spec fn place_of(level: int, n: int) -> Place {
    Place { level, prefix: n / span(level) / 512 }
}

proof fn lemma_place_of(level: int, n: int)
    requires 0 <= level < 3, 0 <= n < ALL_PAGES,
    ensures
        0 <= index(level, n) < 512,
        child_place(place_of(level, n), index(level, n)) == place_of(level + 1, n),
{
    let q = n / span(level);
    assert(q / 512 * 512 + q % 512 == q);
}

fn does_block_fit(r: &Range, level: u64, n: u64) -> (b: bool)
    requires range_ok(*r), in_range(*r, n as int), 1 <= level <= 3,
    ensures b == block_fits(*r, level as int, n as int),
{
    let s = span_of(level);
    let first = n - n % s;
    r.start <= first && s <= r.start + r.pages - first
        && (r.frame + (first - r.start) * 4096) % (s * 4096) == 0
}

/// Does no block of this range contain page `n`, except as its first?
pub open spec fn is_boundary(r: Range, n: int) -> bool {
    n < r.start + r.pages ==> n % span(best_level(r, n)) == 0
}

proof fn lemma_end_is_boundary(r: Range)
    ensures is_boundary(r, r.start + r.pages),
{
}

/// All pages of a block have the same level.
proof fn lemma_same_level(r: Range, n: int, m: int)
    requires
        range_ok(r), in_range(r, n), is_boundary(r, n),
        n <= m < n + span(best_level(r, n)),
    ensures best_level(r, m) == best_level(r, n), in_range(r, m), n == m || !is_boundary(r, m),
{
    let level = best_level(r, n);
    lemma_in_block(level, n, m);
    if level == 2 {
        // A block of 1 GB that contains one of them contains the other.
        lemma_same_large_block(1, 2, n, m);
    }
}

/// Large blocks consist of smaller ones.
proof fn lemma_same_large_block(large: int, small: int, n: int, m: int)
    requires
        1 <= large <= small <= 3, 0 <= n, n % span(small) == 0, n <= m < n + span(small),
    ensures m - m % span(large) == n - n % span(large),
{
    if large == 1 && small == 2 {
        let q = n / 512;
        assert(n == q * 512);
        assert(m / 512 == q);
        assert(n / 0x4_0000 == q / 512 && m / 0x4_0000 == q / 512);
    }
}

/// Where a block ends, blocks of the same size and smaller ones can begin.
proof fn lemma_smaller_boundary(large: int, small: int, n: int)
    requires 1 <= large <= small <= 3, 0 <= n, n % span(large) == 0,
    ensures (n + span(large)) % span(small) == 0,
{
    // In each case, the sum is a multiple of the smaller size.
    if large == 1 {
        let q = n / 0x4_0000 + 1;
        assert(n + 0x4_0000 == q * 0x4_0000);
        if small == 1 {
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q, 0x4_0000);
        } else if small == 2 {
            assert(q * 0x4_0000 == (q * 512) * 512);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q * 512, 512);
        }
    } else if large == 2 && small == 2 {
        let q = n / 512 + 1;
        assert(n + 512 == q * 512);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q, 512);
    }
}

/// The next block starts at a boundary, and what `fill` requires holds.
proof fn lemma_next_block(r: Range, n: int)
    requires range_ok(r), in_range(r, n), is_boundary(r, n),
    ensures ({
        let level = best_level(r, n);
        &&& n % span(level) == 0
        &&& n + span(level) <= r.start + r.pages
        &&& (r.frame + (n - r.start) * 4096) % (span(level) * 4096) == 0
        &&& is_boundary(r, n + span(level))
    }),
{
    let level = best_level(r, n);
    assert(n % span(level) == 0);
    if level == 3 {
        assert((r.frame + (n - r.start) * 4096) % 4096 == 0);
        assert(span(level) * 4096 == 4096);
    } else {
        assert(block_fits(r, level, n));
        assert(n - n % span(level) == n);
    }
    let next = n + span(level);
    if next < r.start + r.pages {
        let l = best_level(r, next);
        if next % span(l) != 0 {
            // Then that block began earlier, and contains `n` too: contradiction.
            let b = next - next % span(l);
            if l >= level {
                lemma_smaller_boundary(level, l, n);
                assert(false);
            }
            // The last page of our block is in the same block as `next - 1`.
            lemma_before(l, next);
            lemma_same_large_block(l, level, n, next - 1);
            assert(n - n % span(l) == b);
            assert(block_fits(r, l, n));
            assert(false);
        }
    }
}

/// If a block does not begin at `next`, then it contains the page before.
proof fn lemma_before(level: int, next: int)
    requires 1 <= level <= 3, 0 < next, next % span(level) != 0,
    ensures (next - 1) - (next - 1) % span(level) == next - next % span(level),
{
}

impl Space {
    pub open spec fn same_memory(self, o: Space) -> bool {
        self.base == o.base && self.pages@.len() == o.pages@.len()
    }

    /// Following a pointer.
    proof fn lemma_link(self, t: int, j: int)
        requires
            self.inv(), 0 <= t < self.used, 0 <= j < 512, 0 <= self.places@[t].level < 3,
            plain_table(self.entry(t, j)),
        ensures
            self.points_to(t, j, self.entry(t, j), self.kid(t, j)),
            self.entry(t, j) & ADDR == self.pa(self.kid(t, j)),
            self.entry(t, j) & 1 != 0, self.entry(t, j) != 0,
    {
        reveal(Space::wf_entries);
        let e = self.entry(t, j);
        assert(self.entry_ok(t, j, e));
        assert(0u64 & !0x0000_ffff_ffff_f000u64 != 3) by (bit_vector);
        lemma_addr(e);
        if is_leaf(e, self.places@[t].level) {
            lemma_leaf_entry(e & ADDR, perms_of(e), self.places@[t].level);
        }
        lemma_table_entry(self.pa(self.kid(t, j)) as u64);
    }

    /// What is neither empty nor a pointer describes memory.
    proof fn lemma_not_table(self, t: int, j: int)
        requires
            self.inv(), 0 <= t < self.used, 0 <= j < 512, self.entry(t, j) != 0,
            0 <= self.places@[t].level, self.places@[t].level < 3 ==> !plain_table(self.entry(t, j)),
        ensures is_leaf(self.entry(t, j), self.places@[t].level),
    {
        reveal(Space::wf_entries);
        let e = self.entry(t, j);
        assert(self.entry_ok(t, j, e));
        if !is_leaf(e, self.places@[t].level) {
            lemma_table_entry(self.pa(((e & ADDR) - self.base) / 4096) as u64);
        }
    }

    /// The hardware's walk and our `look` agree, from any table on the way.
    proof fn lemma_walk_from(self, mem: spec_fn(int) -> u64, t: int, level: int, va: int)
        requires
            self.inv(), self.in_memory(mem), 0 <= va < 0x1_0000_0000_0000,
            0 <= t < self.used, 0 <= level <= 3,
            self.places@[t] == place_of(level, va / 4096),
        ensures
            walk_from(mem, self.pa(t), level, va) == match self.look(t, level, va / 4096) {
                None => Walk::Fault,
                Some(m) => Walk::Page { pa: m.frame + va % 4096, rights: rights_of(m.perms) },
            },
        decreases 3 - level,
    {
        let n = va / 4096;
        let j = index(level, n);
        let e = self.entry(t, j);
        assert(0 <= j < 512);
        assert(mem(self.pa(t) + 8 * j) == e);
        assert(0u64 & 1 == 0) by (bit_vector);
        if e != 0 {
            if level < 3 && plain_table(e) {
                self.lemma_link(t, j);
                lemma_place_of(level, n);
                self.lemma_walk_from(mem, self.kid(t, j), level + 1, va);
            } else {
                self.lemma_not_table(t, j);
                lemma_addr(e);
                lemma_leaf_entry(e & ADDR, perms_of(e), level);
                lemma_offset(level, va);
                lemma_frame_fits(e & ADDR, level, n);
            }
        }
    }

    /// What a mapping that `look` finds is like.
    proof fn lemma_look(self, t: int, level: int, n: int)
        requires
            self.inv(), 0 <= n < ALL_PAGES, 0 <= t < self.used, 0 <= level <= 3,
            self.places@[t] == place_of(level, n), self.look(t, level, n) is Some,
        ensures ({
            let m = self.look(t, level, n).unwrap();
            &&& !(m.perms.write && m.perms.exec)
            &&& m.frame % 4096 == 0 && m.frame < 0x1_0000_0000_0000
            &&& 1 <= m.level <= 3 && level <= m.level
        }),
        decreases 3 - level,
    {
        let j = index(level, n);
        let e = self.entry(t, j);
        if level < 3 && plain_table(e) {
            self.lemma_link(t, j);
            lemma_place_of(level, n);
            self.lemma_look(self.kid(t, j), level + 1, n);
        } else {
            self.lemma_not_table(t, j);
            lemma_addr(e);
            lemma_leaf_entry(e & ADDR, perms_of(e), level);
            lemma_frame_fits(e & ADDR, level, n);
        }
    }

    /// If the mapping has this level, then the entry is not a pointer.
    proof fn lemma_no_deeper(self, t: int, level: int, n: int)
        requires
            self.inv(), 0 <= n < ALL_PAGES, 0 <= t < self.used, 1 <= level <= 3,
            self.places@[t] == place_of(level, n),
            self.look(t, level, n) matches Some(m) && m.level == level,
        ensures
            self.entry(t, index(level, n)) != 0,
            level < 3 ==> !plain_table(self.entry(t, index(level, n))),
    {
        let j = index(level, n);
        if level < 3 && plain_table(self.entry(t, j)) {
            self.lemma_link(t, j);
            lemma_place_of(level, n);
            self.lemma_look(self.kid(t, j), level + 1, n);
        }
    }

    /// Every table is really on the way to the pages in its place.
    proof fn lemma_reach(self, t: int, n: int)
        requires
            self.inv(), 0 <= t < self.used, 0 <= n < ALL_PAGES,
            0 <= self.places@[t].level, self.places@[t] == place_of(self.places@[t].level, n),
        ensures self.at(n) == self.look(t, self.places@[t].level, n),
        decreases self.places@[t].level,
    {
        reveal(Space::wf_places);
        if t > 0 {
            reveal(Space::wf_parents);
            let (p, j) = self.parents@[t];
            assert(self.is_kid(self.parents@[t], t));
            let (level, up) = (self.places@[t].level, self.places@[p]);
            assert(level == up.level + 1);
            lemma_place_of(up.level, n);
            // place(t).prefix == up.prefix * 512 + j, so both are the ones for `n`.
            lemma_digits(up.prefix, j, n / span(up.level) / 512, index(up.level, n));
            assert(up == place_of(up.level, n) && j == index(up.level, n));
            self.lemma_reach(p, n);
            lemma_table_entry(self.pa(t) as u64);
            assert(self.kid(p, j) == t);
        } else {
            assert(self.places@[0].level == 0);
        }
    }

    /// `self` is `o` after entry `index(level, n)` of table `t` changed to `e`,
    /// which is empty or describes memory. It did not point to a table before.
    proof fn lemma_leaf_changed(self, o: Space, t: int, level: int, n: int, e: u64)
        requires self.one_changed(o, t, level, n, e),
        ensures
            self.inv(),
            forall|m: int| #[trigger] self.at(m) == (
                if n <= m < n + span(level) {
                    if e == 0 { None } else { Some(leaf_mapping(e, level, m)) }
                } else { o.at(m) }),
    {
        if e != 0 { lemma_is_leaf(e, level); }
        self.lemma_one_changed_inv(o, t, level, n, e);
        assert forall|m: int| #[trigger] self.at(m) == (
            if n <= m < n + span(level) {
                if e == 0 { None } else { Some(leaf_mapping(e, level, m)) }
            } else { o.at(m) }) by {
            if 0 <= m < ALL_PAGES {
                lemma_same_place(level, n, m);
                if n <= m < n + span(level) {
                    self.lemma_reach(t, m);
                } else {
                    self.lemma_elsewhere(o, t, level, n, e, 0, 0, m);
                }
            } else {
                lemma_block_fits(level, n);
            }
        }
    }

    pub open spec fn one_changed(self, o: Space, t: int, level: int, n: int, e: u64) -> bool {
        let j = index(level, n);
        &&& o.inv() && self.same_memory(o) && self.used == o.used
        &&& self.places@ == o.places@ && self.parents@ == o.parents@
        &&& self.free == o.free && self.frees@ == o.frees@
        &&& 0 <= t < o.used && 1 <= level <= 3 && 0 <= n < ALL_PAGES && n % span(level) == 0
        &&& o.places@[t] == place_of(level, n)
        &&& level < 3 ==> !plain_table(o.entry(t, j))
        &&& e == 0 || is_leaf(e, level)
        &&& self.entry(t, j) == e
        &&& forall|a: int, b: int| 0 <= a < o.used && 0 <= b < 512 && !(a == t && b == j) ==>
                #[trigger] self.entry(a, b) == o.entry(a, b)
    }

    proof fn lemma_one_changed_inv(self, o: Space, t: int, level: int, n: int, e: u64)
        requires self.one_changed(o, t, level, n, e),
        ensures self.inv(),
    {
        let j = index(level, n);
        assert(self.wf_places()) by { reveal(Space::wf_places); }
        assert(self.wf_entries()) by {
            reveal(Space::wf_entries);
            assert forall|a: int, b: int| 0 <= a < self.used && 0 <= b < 512 implies
                self.entry_ok(a, b, #[trigger] self.entry(a, b)) by {
                if !(a == t && b == j) { assert(o.entry_ok(a, b, o.entry(a, b))); }
            }
        }
        assert(self.wf_parents()) by {
            reveal(Space::wf_parents);
            assert forall|k: int| 0 < k < self.used && self.places@[k].level != -1 implies
                self.is_kid(#[trigger] self.parents@[k], k) by {
                assert(o.is_kid(o.parents@[k], k));
                let (a, b) = o.parents@[k];
                lemma_table_entry(o.pa(k) as u64);
                if a == t && b == j { reveal(Space::wf_places); }
            }
        }
        assert(self.wf_free()) by { reveal(Space::wf_free); }
    }

    /// Other pages are not affected.
    proof fn lemma_elsewhere(
        self, o: Space, t: int, level: int, n: int, e: u64, a: int, l: int, m: int)
        requires
            self.one_changed(o, t, level, n, e), self.inv(), 0 <= m < ALL_PAGES,
            !(n <= m < n + span(level)), 0 <= a < o.used, 0 <= l <= 3,
            o.places@[a] == place_of(l, m),
        ensures self.look(a, l, m) == o.look(a, l, m),
        decreases 3 - l,
    {
        let j = index(l, m);
        lemma_same_place(level, n, m);
        if a == t {
            assert(l == level);
            assert(j != index(level, n));
        }
        assert(self.entry(a, j) == o.entry(a, j));
        if l < 3 && plain_table(o.entry(a, j)) {
            o.lemma_link(a, j);
            lemma_place_of(l, m);
            self.lemma_elsewhere(o, t, level, n, e, o.kid(a, j), l + 1, m);
        }
    }

    /// `self` is `o` after an empty entry was pointed at table `k`, which was not
    /// in use before, and is empty.
    pub open spec fn table_added(self, o: Space, t: int, j: int, k: int) -> bool {
        &&& o.inv() && self.same_memory(o) && self.wf_basic()
        &&& 0 < k < self.used && (k == o.used || o.places@[k] == free_place(k))
        &&& self.used == (if k == o.used { o.used + 1 } else { o.used as int })
        &&& 0 <= t < o.used && 0 <= j < 512 && t != k
        &&& 0 <= o.places@[t].level < 3 && o.entry(t, j) == 0
        &&& self.entry(t, j) == table_entry(self.pa(k) as u64)
        &&& self.places@[k] == child_place(o.places@[t], j)
        &&& self.parents@[k] == (t, j)
        &&& forall|a: int| 0 <= a < o.used && a != k ==>
                #[trigger] self.places@[a] == o.places@[a] && self.parents@[a] == o.parents@[a]
        &&& forall|a: int, b: int| 0 <= a < o.used && a != k && 0 <= b < 512
                && !(a == t && b == j) ==> #[trigger] self.entry(a, b) == o.entry(a, b)
        &&& forall|b: int| 0 <= b < 512 ==> #[trigger] self.entry(k, b) == 0
    }

    proof fn lemma_new_table(self, o: Space, t: int, j: int, k: int)
        requires
            self.table_added(o, t, j, k),
            if o.free != 0 {
                k == o.free && self.free == o.entry(k, 0) as usize
                    && self.frees@ == o.frees@.drop_first()
            } else { k == o.used && self.free == o.free && self.frees@ == o.frees@ },
        ensures
            self.inv(),
            forall|m: int| #[trigger] self.at(m) == o.at(m),
    {
        lemma_table_entry(self.pa(k) as u64);
        self.lemma_table_added_places(o, t, j, k);
        assert(self.wf_free()) by {
            reveal(Space::wf_free);
            let (f, g) = (o.frees@, self.frees@);
            if o.free != 0 {
                assert forall|i: int| 0 <= i < g.len() implies #[trigger] g[i] == f[i + 1] by {}
                assert forall|i: int| 0 <= i < g.len() implies {
                    &&& 0 < #[trigger] g[i] < self.used && self.places@[g[i]] == free_place(g[i])
                    &&& self.entry(g[i], 0) == (if i + 1 < g.len() { g[i + 1] } else { 0 })
                } by {
                    assert(f[0] != f[i + 1]);
                    if i + 1 < g.len() { assert(g[i + 1] == f[i + 2]); }
                }
                assert(f[0] == k);
                if g.len() > 0 { assert(g[0] == f[1]); }
            }
        }
        assert(self.wf_entries()) by {
            reveal(Space::wf_entries);
            assert forall|a: int, b: int| 0 <= a < self.used && 0 <= b < 512 implies
                self.entry_ok(a, b, #[trigger] self.entry(a, b)) by {
                if a != k && !(a == t && b == j) {
                    assert(o.entry_ok(a, b, o.entry(a, b)));
                    let l = ((o.entry(a, b) & ADDR) - o.base) / 4096;
                    assert(o.places@[a].level >= -1) by { reveal(Space::wf_places); }
                    if o.places@[a].level >= 0 && o.points_to(a, b, o.entry(a, b), l) {
                        assert(l != k);
                        assert(self.places@[l] == o.places@[l]);
                        assert(self.points_to(a, b, self.entry(a, b), l));
                    }
                } else if a != k {
                    assert(self.points_to(t, j, self.entry(t, j), k));
                    assert(((self.entry(t, j) & ADDR) - self.base) / 4096 == k);
                }
            }
        }
        assert(self.wf_parents()) by {
            reveal(Space::wf_parents);
            assert forall|c: int| 0 < c < self.used && self.places@[c].level != -1 implies
                self.is_kid(#[trigger] self.parents@[c], c) by {
                if c != k {
                    assert(o.is_kid(o.parents@[c], c));
                    assert(o.parents@[c].0 != k);
                    lemma_table_entry(o.pa(c) as u64);
                }
            }
        }
        assert forall|m: int| #[trigger] self.at(m) == o.at(m) by {
            if 0 <= m < ALL_PAGES { self.lemma_table_added_look(o, t, j, k, 0, 0, m); }
        }
    }

    /// The new table's place was free, or the entry would not have been empty.
    proof fn lemma_table_added_places(self, o: Space, t: int, j: int, k: int)
        requires self.table_added(o, t, j, k),
        ensures self.wf_places(),
    {
        reveal(Space::wf_places);
        let new = child_place(o.places@[t], j);
        assert forall|a: int| 0 <= a < o.used && a != k implies #[trigger] o.places@[a] != new by {
            if o.places@[a] == new {
                reveal(Space::wf_parents);
                assert(a > 0);
                assert(o.is_kid(o.parents@[a], a));
                let (p, i) = o.parents@[a];
                lemma_digits(o.places@[p].prefix, i, o.places@[t].prefix, j);
                assert(o.places@[p] == o.places@[t]);
                lemma_table_entry(o.pa(a) as u64);
            }
        }
    }

    /// An empty table says the same as a missing one.
    proof fn lemma_table_added_look(self, o: Space, t: int, j: int, k: int, a: int, l: int, m: int)
        requires
            self.table_added(o, t, j, k), 0 <= m < ALL_PAGES,
            0 <= a < o.used, a != k, 0 <= l <= 3, o.places@[a] == place_of(l, m),
        ensures self.look(a, l, m) == o.look(a, l, m),
        decreases 3 - l,
    {
        let i = index(l, m);
        lemma_table_entry(self.pa(k) as u64);
        if a == t && i == j {
            assert(self.kid(t, j) == k);
            assert(self.entry(k, index(l + 1, m)) == 0);
            assert(self.look(k, l + 1, m) is None);
        } else {
            assert(self.entry(a, i) == o.entry(a, i));
            if l < 3 && plain_table(o.entry(a, i)) {
                o.lemma_link(a, i);
                lemma_place_of(l, m);
                // The new table was free, so nothing in `o` leads there.
                let next = o.kid(a, i);
                assert(o.places@[next] == place_of(l + 1, m) && 0 < next < o.used);
                assert(next != k);
                assert(self.kid(a, i) == next);
                self.lemma_table_added_look(o, t, j, k, next, l + 1, m);
            }
        }
    }

    /// `self` is `o` after the empty table `k` was freed.
    proof fn lemma_table_removed(self, o: Space, t: int, j: int, k: int)
        requires
            o.inv(), self.same_memory(o), self.used == o.used,
            0 <= t < o.used, 0 <= j < 512, 0 < k < o.used, 0 <= o.places@[t].level < 3,
            o.points_to(t, j, o.entry(t, j), k),
            forall|i: int| 0 <= i < 512 ==> #[trigger] o.entry(k, i) == 0,
            t != k, self.entry(t, j) == 0, self.entry(k, 0) == o.free,
            forall|a: int, b: int| 0 <= a < o.used && 0 <= b < 512 && a != k
                && !(a == t && b == j) ==> #[trigger] self.entry(a, b) == o.entry(a, b),
            self.places@ == o.places@.update(k, free_place(k)), self.parents@ == o.parents@,
            self.free == k, self.frees@ == seq![k].add(o.frees@),
        ensures
            self.inv(),
            forall|m: int| #[trigger] self.at(m) == o.at(m),
    {
        lemma_table_entry(o.pa(k) as u64);
        assert(self.wf_places()) by { reveal(Space::wf_places); }
        assert(o.places@[k].level != -1);
        assert(self.wf_free()) by {
            reveal(Space::wf_free);
            let (f, g) = (o.frees@, self.frees@);
            assert(g[0] == k);
            assert forall|i: int| 1 <= i < g.len() implies #[trigger] g[i] == f[i - 1] by {}
            assert forall|i: int| 0 <= i < g.len() implies {
                &&& 0 < #[trigger] g[i] < self.used && self.places@[g[i]] == free_place(g[i])
                &&& self.entry(g[i], 0) == (if i + 1 < g.len() { g[i + 1] } else { 0 })
            } by {
                if i > 0 {
                    assert(f[i - 1] != k && f[i - 1] != t);
                    if i + 1 < g.len() { assert(g[i + 1] == f[i]); }
                } else if g.len() > 1 { assert(g[1] == f[0]); }
            }
        }
        assert(self.wf_entries()) by {
            reveal(Space::wf_entries);
            assert forall|a: int, b: int| 0 <= a < self.used && 0 <= b < 512 implies
                self.entry_ok(a, b, #[trigger] self.entry(a, b)) by {
                if a != k && !(a == t && b == j) {
                    assert(o.entry_ok(a, b, o.entry(a, b)));
                    let l = ((o.entry(a, b) & ADDR) - o.base) / 4096;
                    if 0 <= o.places@[a].level < 3 && o.points_to(a, b, o.entry(a, b), l) && l == k {
                        // Then both would be for the same place.
                        lemma_digits(o.places@[a].prefix, b, o.places@[t].prefix, j);
                        assert(o.places@[a] == o.places@[t]);
                        reveal(Space::wf_places);
                    }
                }
            }
        }
        assert(self.wf_parents()) by {
            reveal(Space::wf_parents);
            assert forall|c: int| 0 < c < self.used && self.places@[c].level != -1 implies
                self.is_kid(#[trigger] self.parents@[c], c) by {
                assert(c != k);
                assert(o.is_kid(o.parents@[c], c));
                let (a, b) = o.parents@[c];
                lemma_table_entry(o.pa(c) as u64);
                if a == t && b == j { reveal(Space::wf_places); }
                if a == k { assert(o.entry(k, b) == 0); }
            }
        }
        assert forall|m: int| #[trigger] self.at(m) == o.at(m) by {
            if 0 <= m < ALL_PAGES { self.lemma_table_removed_look(o, t, j, k, 0, 0, m); }
        }
    }

    proof fn lemma_table_removed_look(
        self, o: Space, t: int, j: int, k: int, a: int, l: int, m: int)
        requires
            o.inv(), 0 <= t < o.used, 0 <= j < 512, 0 < k < o.used, 0 <= o.places@[t].level < 3,
            self.base == o.base, o.points_to(t, j, o.entry(t, j), k), self.entry(t, j) == 0,
            forall|i: int| 0 <= i < 512 ==> #[trigger] o.entry(k, i) == 0,
            forall|b: int, c: int| 0 <= b < o.used && 0 <= c < 512 && b != k
                && !(b == t && c == j) ==> #[trigger] self.entry(b, c) == o.entry(b, c),
            0 <= m < ALL_PAGES, 0 <= a < o.used, a != k, 0 <= l <= 3,
            o.places@[a] == place_of(l, m),
        ensures self.look(a, l, m) == o.look(a, l, m),
        decreases 3 - l,
    {
        let i = index(l, m);
        lemma_table_entry(o.pa(k) as u64);
        if a == t && i == j {
            assert(o.kid(t, j) == k);
            assert(o.entry(k, index(l + 1, m)) == 0);
            assert(o.look(k, l + 1, m) is None);
        } else {
            assert(self.entry(a, i) == o.entry(a, i));
            if l < 3 && plain_table(o.entry(a, i)) {
                o.lemma_link(a, i);
                lemma_place_of(l, m);
                if o.kid(a, i) == k {
                    lemma_digits(o.places@[a].prefix, i, o.places@[t].prefix, j);
                    reveal(Space::wf_places);
                }
                self.lemma_table_removed_look(o, t, j, k, o.kid(a, i), l + 1, m);
            }
        }
    }
}

/// Block `i` of 2 MB in the block of 1 GB that contains `n`.
proof fn lemma_in_large_block(n: int, first: int, i: int)
    requires 0 <= n < ALL_PAGES, first == n - n % 0x4_0000, 0 <= i < 512,
    ensures
        0 <= first + i * 512 < ALL_PAGES,
        place_of(2, first + i * 512) == place_of(2, n),
{
    let q = n / 0x4_0000;
    assert(first == q * 0x4_0000);
    assert((first + i * 512) / 512 == q * 512 + i);
    assert((q * 512 + i) / 512 == q);
    assert(n / 512 / 512 == q);
}

/// `p * 512 + i` determines `p` and `i`.
proof fn lemma_digits(p: int, i: int, q: int, j: int)
    requires 0 <= i < 512, 0 <= j < 512, p * 512 + i == q * 512 + j,
    ensures p == q, i == j,
{
}

/// Pages with the same entry at this level are the ones in the same block.
proof fn lemma_same_place(level: int, n: int, m: int)
    requires 1 <= level <= 3, 0 <= n < ALL_PAGES, 0 <= m < ALL_PAGES, n % span(level) == 0,
    ensures
        n <= m < n + span(level) <==>
            place_of(level, n) == place_of(level, m) && index(level, n) == index(level, m),
{
    let (a, b) = (n / span(level), m / span(level));
    // One case for each size: dividing by a plain number is easy for the solver.
    assert(n <= m < n + span(level) <==> a == b) by {
        if level == 1 {
            assert(n % 0x4_0000 == 0);
            assert(n <= m < n + 0x4_0000 <==> n / 0x4_0000 == m / 0x4_0000);
        } else if level == 2 {
            assert(n % 512 == 0);
            assert(n <= m < n + 512 <==> n / 512 == m / 512);
        } else {
            assert(a == n && b == m);
        }
    }
    assert(a / 512 * 512 + a % 512 == a && b / 512 * 512 + b % 512 == b);
}

proof fn lemma_in_block(level: int, n: int, m: int)
    requires 1 <= level <= 3, 0 <= n, n % span(level) == 0, n <= m < n + span(level),
    ensures m % span(level) == m - n,
{
}

proof fn lemma_block_fits(level: int, n: int)
    requires 1 <= level <= 3, 0 <= n < ALL_PAGES, n % span(level) == 0,
    ensures n + span(level) <= ALL_PAGES,
{
}

/// The offset in a large page, split into pages and bytes.
proof fn lemma_offset(level: int, va: int)
    requires 1 <= level <= 3, 0 <= va,
    ensures va % (span(level) * 4096) == (va / 4096) % span(level) * 4096 + va % 4096,
{
    let (n, r) = (va / 4096, va % 4096);
    let s = span(level);
    let (a, b) = (n / s, n % s);
    assert(va == n * 4096 + r);
    assert(n == a * s + b);
    assert(va == a * (s * 4096) + (b * 4096 + r)) by (nonlinear_arith)
        requires va == n * 4096 + r, n == a * s + b;
    assert(0 <= b * 4096 + r < s * 4096);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        va, s * 4096, a, b * 4096 + r);
}

proof fn lemma_frame_fits(frame: u64, level: int, n: int)
    requires
        1 <= level <= 3, 0 <= n, frame as int % (span(level) * 4096) == 0,
        frame < 0x1_0000_0000_0000,
    ensures
        frame + n % span(level) * 4096 < 0x1_0000_0000_0000,
        (frame + n % span(level) * 4096) % 4096 == 0,
{
    let s = span(level);
    assert(0 <= n % s < s);
    if level == 1 {
        let q = frame as int / 0x4000_0000;
        assert(frame == q * 0x4000_0000 && q < 0x4_0000);
        assert(frame + n % s * 4096 == (q * 0x4_0000 + n % s) * 4096);
    } else if level == 2 {
        let q = frame as int / 0x20_0000;
        assert(frame == q * 0x20_0000 && q < 0x800_0000);
        assert(frame + n % s * 4096 == (q * 512 + n % s) * 4096);
    } else {
        assert(frame as int % 4096 == 0);
    }
}

/// The address in an entry.
proof fn lemma_addr(e: u64)
    ensures (e & ADDR) & ADDR == e & ADDR, e & ADDR < 0x1_0000_0000_0000, (e & ADDR) % 4096 == 0,
{
    assert((e & 0x0000_ffff_ffff_f000) & 0x0000_ffff_ffff_f000 == e & 0x0000_ffff_ffff_f000
        && e & 0x0000_ffff_ffff_f000 < 0x1_0000_0000_0000
        && (e & 0x0000_ffff_ffff_f000) % 4096 == 0) by (bit_vector);
}

proof fn lemma_aligned(frame: u64, level: int)
    requires
        1 <= level <= 3, frame as int % (span(level) * 4096) == 0, frame < 0x1_0000_0000_0000,
    ensures frame & ADDR == frame,
{
    lemma_frame_fits(frame, level, 0);
    assert(frame & 0x0000_ffff_ffff_f000 == frame) by (bit_vector)
        requires frame % 4096 == 0, frame < 0x1_0000_0000_0000;
}

/// An entry that describes memory is not empty, and not a pointer.
proof fn lemma_is_leaf(e: u64, level: int)
    requires is_leaf(e, level),
    ensures e != 0, !plain_table(e),
{
    lemma_addr(e);
    lemma_leaf_entry(e & ADDR, perms_of(e), level);
}

/// A pointer to a table reads back as we wrote it.
proof fn lemma_table_entry(pa: u64)
    requires pa % 4096 == 0, pa < 0x1_0000_0000_0000,
    ensures
        table_entry(pa) != 0,
        table_entry(pa) & 1 != 0,
        table_entry(pa) & ADDR == pa,
        plain_table(table_entry(pa)),
{
    assert(pa | 3 != 0 && (pa | 3) & 1 != 0
        && (pa | 3) & 0x0000_ffff_ffff_f000 == pa
        && (pa | 3) & !0x0000_ffff_ffff_f000u64 == 3) by (bit_vector)
        requires pa % 4096 == 0, pa < 0x1_0000_0000_0000;
}

/// The hardware decodes our entries to what we meant, and so do we.
proof fn lemma_leaf_entry(frame: u64, p: Perms, level: int)
    requires frame & ADDR == frame,
    ensures ({
        let e = leaf_entry(frame, p, level);
        &&& e != 0 && e & 1 != 0 && !plain_table(e)
        &&& e & ADDR == frame && perms_of(e) == p
        &&& forall|offset: int| 1 <= level <= 3 && frame as int % (span(level) * 4096) == 0 ==>
                #[trigger] decode(e, level, offset)
                    == (Walk::Page { pa: frame + offset, rights: rights_of(p) })
    }),
{
    let (f, d, u, w, x, last) = (frame, p.device, p.user, p.write, p.exec, level == 3);
    let e = leaf_entry(frame, p, level);
    assert(e & 1 != 0 && e != 0 && e & !0x0000_ffff_ffff_f000u64 != 3
        && e & !(0x0000_ffff_ffff_f000 | 0x0060_0000_0000_08c4u64)
            == (if last { 0x703u64 } else { 0x701 })
        && e & 0x0000_ffff_ffff_f000 == f
        && (e & 0x40 != 0) == u
        && (e & 0x80 == 0) == w
        && (e & 0x0040_0000_0000_0000 == 0) == (u && x)
        && (e & 0x0020_0000_0000_0000 == 0) == (!u && x)
        && (e & 0x4 != 0) == d
        && (e & 0x800 == 0) == !u) by (bit_vector)
        requires
            f & 0x0000_ffff_ffff_f000 == f,
            e == f | (if last { 0x703u64 } else { 0x701 })
                | (if d { 0x4u64 } else { 0 })
                | (if u { 0x840u64 } else { 0 })
                | (if w { 0u64 } else { 0x80 })
                | (if u && x { 0u64 } else { 0x0040_0000_0000_0000 })
                | (if !u && x { 0u64 } else { 0x0020_0000_0000_0000 });
}

} // verus!
