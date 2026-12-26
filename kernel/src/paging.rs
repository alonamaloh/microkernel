//! Arm64 page tables: 4 KB pages, 39-bit addresses, three levels.
//!
//! Read it in this order:
//!   1. Interface  what the rest of the kernel asks for
//!   2. Hardware   how the MMU reads the tables (TRUSTED to match Arm's manual)
//!   3. Builder    data, and the invariant tying the tables to a simple map
//!   4. Theorems   what the hardware will do with our tables
//!   5. Code       building the tables
//!   6. Proofs     supporting lemmas

use vstd::prelude::*;
#[allow(unused_imports)] // only proofs use it
use vstd::set_lib::*;

verus! {

// ----------------------------------------------------------- 1. Interface

#[derive(Clone, Copy)]
pub struct Perms {
    pub user: bool,    // for user programs (EL0), or for the kernel (EL1)?
    pub write: bool,
    pub exec: bool,
    pub device: bool,  // device registers rather than ordinary memory
}

#[derive(Clone, Copy)]
pub struct Mapping {
    pub frame: u64,    // physical address of the page
    pub perms: Perms,
}

#[derive(Clone, Copy)]
pub enum MapError {
    BadAddress,        // misaligned or out of range
    Forbidden,         // unsafe permissions, or kernel memory offered to a user
    AlreadyMapped,
    OutOfTables,
}

/// Mappings we are willing to install. `lo..hi` is the kernel's own memory.
pub open spec fn allowed(m: Mapping, lo: int, hi: int) -> bool {
    &&& m.frame % 4096 == 0
    &&& m.frame < 0x1_0000_0000_0000
    &&& !(m.perms.write && m.perms.exec)
    &&& !(m.perms.device && m.perms.exec)
    &&& m.perms.user ==> m.frame + 4096 <= lo || hi <= m.frame
}

/// The part of each address space where its programs can map memory at run time,
/// as page numbers: the second gigabyte. All its tables exist from the start, so
/// mapping never needs memory for new ones. (They take 2 MB for each space.)
pub const WINDOW: u64 = 0x4_0000;
pub const WINDOW_PAGES: u64 = 0x4_0000;

/// A page of ordinary memory, for user programs.
pub open spec fn user_page(frame: u64, write: bool, exec: bool) -> Mapping {
    Mapping { frame, perms: Perms { user: true, write, exec, device: false } }
}

/// An address space after `count` pages were mapped from page number `n`, to
/// memory that starts at `frame`.
pub open spec fn with_pages(space: Map<int, Mapping>, n: int, count: int, frame: u64,
    write: bool, exec: bool) -> Map<int, Mapping> {
    Map::new(
        space.dom().union(set_int_range(n, n + count)),
        |p: int| if n <= p < n + count {
            user_page((frame + (p - n) * 4096) as u64, write, exec)
        } else { space[p] },
    )
}

/// An address space without `count` pages from page number `n`.
pub open spec fn without_pages(space: Map<int, Mapping>, n: int, count: int)
    -> Map<int, Mapping> {
    Map::new(space.dom().difference(set_int_range(n, n + count)), |p: int| space[p])
}

/// What these two mean.
pub proof fn lemma_with_pages(space: Map<int, Mapping>, n: int, count: int, frame: u64,
    write: bool, exec: bool)
    requires count >= 0,
    ensures ({
        let after = with_pages(space, n, count, frame, write, exec);
        &&& forall|p: int| #[trigger] after.contains_key(p)
                <==> space.contains_key(p) || n <= p < n + count
        &&& forall|p: int| n <= p < n + count ==> #[trigger] after[p]
                == user_page((frame + (p - n) * 4096) as u64, write, exec)
        &&& forall|p: int| space.contains_key(p) && !(n <= p < n + count) ==>
                #[trigger] after[p] == space[p]
    }),
{
    lemma_int_range(n, n + count);
}

pub proof fn lemma_without_pages(space: Map<int, Mapping>, n: int, count: int)
    requires count >= 0,
    ensures ({
        let after = without_pages(space, n, count);
        &&& forall|p: int| #[trigger] after.contains_key(p)
                <==> space.contains_key(p) && !(n <= p < n + count)
        &&& forall|p: int| after.contains_key(p) ==> #[trigger] after[p] == space[p]
    }),
{
    lemma_int_range(n, n + count);
}

/// Is none of these pages in use?
pub open spec fn is_free(space: Map<int, Mapping>, n: int, count: int) -> bool {
    forall|p: int| n <= p < n + count ==> !#[trigger] space.contains_key(p)
}

/// Everything that was mapped still is, in the same way.
pub open spec fn grew(a: Map<int, Map<int, Mapping>>, b: Map<int, Map<int, Mapping>>) -> bool {
    forall|r: int, n: int| a.contains_key(r) && #[trigger] a[r].contains_key(n) ==>
        b.contains_key(r) && b[r].contains_key(n) && b[r][n] == a[r][n]
}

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

pub struct Translation {
    pub pa: u64,
    pub rights: Rights,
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

/// The entry at levels 1 and 2 must be a plain pointer to a table.
pub open spec fn plain_table(e: u64) -> bool {
    e & !ADDR == 3
}

/// The MMU's walk. `mem` is physical memory, read 8 bytes at a time.
pub open spec fn walk(mem: spec_fn(int) -> u64, root: int, va: int) -> Walk {
    if !(0 <= va < 0x80_0000_0000) {
        Walk::Fault
    } else {
        let e1 = mem(root + 8 * (va / 0x4000_0000));
        if e1 & 1 == 0 { Walk::Fault }
        else if !plain_table(e1) { Walk::Unmodelled }
        else {
            let e2 = mem((e1 & ADDR) + 8 * ((va / 0x20_0000) % 512));
            if e2 & 1 == 0 { Walk::Fault }
            else if !plain_table(e2) { Walk::Unmodelled }
            else {
                let e3 = mem((e2 & ADDR) + 8 * ((va / 4096) % 512));
                decode_page(e3, va % 4096)
            }
        }
    }
}

/// The final entry. Bits we vary:
///   2 memory type, 6 EL0 access, 7 read-only, 11 not global,
///   53 no EL1 execute, 54 no EL0 execute.
/// All others are fixed: valid page (0, 1), shareable between cores (8, 9),
/// accessed (10).
pub open spec fn decode_page(e: u64, offset: int) -> Walk {
    if e & 1 == 0 { Walk::Fault }
    else if e & !(ADDR | 0x0060_0000_0000_08c4) != 0x703 { Walk::Unmodelled }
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

// ------------------------------------------------------------- 3. Builder

/// Enough for 16 address spaces with a full window, and for the kernel's own.
pub const TABLES: usize = 8448;

/// Proof-only: which part of which address space a table describes.
pub ghost struct Place {
    pub root: int,
    pub level: int,
    pub prefix: int,  // the page number's leading digits, in base 512
}

#[repr(C, align(4096))]
pub struct PageTables {
    pub pages: [[u64; 512]; TABLES],
    pub base: u64,       // physical address of `pages`
    pub used: usize,     // tables handed out so far
    pub kernel_lo: u64,  // the kernel's own memory, which users never see
    pub kernel_hi: u64,
    pub places: Ghost<Seq<Place>>,
    pub parents: Ghost<Seq<(int, int)>>,  // the table and entry pointing here
    pub maps: Ghost<Map<int, Map<int, Mapping>>>,  // root -> page number -> mapping
}

pub open spec fn child_place(p: Place, j: int) -> Place {
    Place { root: p.root, level: p.level + 1, prefix: p.prefix * 512 + j }
}

pub open spec fn table_entry(pa: u64) -> u64 { pa | 3 }

pub open spec fn page_entry(m: Mapping) -> u64 {
    m.frame | 0x703
        | (if m.perms.device { 0x4u64 } else { 0 })
        | (if m.perms.user { 0x840u64 } else { 0 })
        | (if m.perms.write { 0u64 } else { 0x80 })
        | (if m.perms.user && m.perms.exec { 0u64 } else { 0x0040_0000_0000_0000 })
        | (if !m.perms.user && m.perms.exec { 0u64 } else { 0x0020_0000_0000_0000 })
}

pub open spec fn leaf_entry(m: Option<Mapping>) -> u64 {
    match m { Some(m) => page_entry(m), None => 0 }
}

impl PageTables {
    pub open spec fn entry(self, t: int, j: int) -> u64 { self.pages@[t]@[j] }

    /// The physical address of table `t`.
    pub open spec fn pa(self, t: int) -> int { self.base + t * 4096 }

    /// Does physical memory `mem` contain these tables, where they belong?
    pub open spec fn in_memory(self, mem: spec_fn(int) -> u64) -> bool {
        forall|t: int, j: int| 0 <= t < TABLES && 0 <= j < 512 ==>
            mem(self.pa(t) + 8 * j) == #[trigger] self.entry(t, j)
    }

    /// The simplest such memory.
    pub open spec fn mem(self) -> spec_fn(int) -> u64 {
        |pa: int| self.entry((pa - self.base) / 4096, ((pa - self.base) % 4096) / 8)
    }

    /// The table an entry points to.
    pub open spec fn kid(self, t: int, j: int) -> int {
        ((self.entry(t, j) & ADDR) - self.base) / 4096
    }

    pub open spec fn is_root(self, r: int) -> bool {
        0 <= r < self.used && self.places@[r].level == 1
    }

    /// The last-level entry for page number `n`, or 0 if the path stops early.
    pub open spec fn leaf(self, r: int, n: int) -> u64 {
        if self.entry(r, n / 0x4_0000) == 0 { 0 } else {
            let t2 = self.kid(r, n / 0x4_0000);
            if self.entry(t2, (n / 512) % 512) == 0 { 0 } else {
                self.entry(self.kid(t2, (n / 512) % 512), n % 512)
            }
        }
    }

    /// Do the first `n` last-level tables for the window exist?
    pub open spec fn window_until(self, r: int, n: int) -> bool {
        forall|j: int| 0 <= j < n ==> #[trigger] self.entry(self.kid(r, 1), j) != 0
    }

    /// Do the tables for the window exist?
    pub open spec fn has_window(self, r: int) -> bool {
        self.is_root(r) && self.entry(r, 1) != 0 && self.window_until(r, 512)
    }

    pub open spec fn wf_basic(self) -> bool {
        &&& self.used <= TABLES
        &&& self.base % 4096 == 0
        &&& self.kernel_lo <= self.base
        &&& self.base + TABLES * 4096 <= self.kernel_hi <= 0x1_0000_0000_0000
        &&& self.places@.len() == self.used
        &&& self.parents@.len() == self.used
        &&& forall|t: int, j: int| self.used <= t < TABLES && 0 <= j < 512 ==>
            #[trigger] self.entry(t, j) == 0
    }

    /// Each table knows its place, and no two share one.
    #[verifier::opaque]
    pub open spec fn wf_places(self) -> bool {
        &&& forall|t: int| 0 <= t < self.used ==> {
            let p = #[trigger] self.places@[t];
            1 <= p.level <= 3 && 0 <= p.root < self.used && 0 <= p.prefix
            && (p.level == 1 ==> p.root == t && p.prefix == 0)
        }
        &&& forall|a: int, b: int| 0 <= a < self.used && 0 <= b < self.used
            && #[trigger] self.places@[a] == #[trigger] self.places@[b] ==> a == b
    }

    /// Entries point down to the right table, and parents point back up.
    #[verifier::opaque]
    pub open spec fn wf_links(self) -> bool {
        &&& forall|t: int, j: int| 0 <= t < self.used && 0 <= j < 512
            && self.places@[t].level < 3 && #[trigger] self.entry(t, j) != 0 ==> {
                let k = self.kid(t, j);
                0 <= k < self.used
                && self.entry(t, j) == table_entry(self.pa(k) as u64)
                && self.places@[k] == child_place(self.places@[t], j)
            }
        &&& forall|k: int| 0 <= k < self.used && (#[trigger] self.places@[k]).level > 1 ==> {
                let (t, j) = self.parents@[k];
                0 <= t < self.used && 0 <= j < 512 && self.places@[t].level < 3
                && self.entry(t, j) != 0 && self.kid(t, j) == k
            }
    }

    /// The tables say exactly what `maps` says.
    #[verifier::opaque]
    pub open spec fn wf_maps(self) -> bool {
        &&& forall|r: int| #[trigger] self.maps@.contains_key(r) <==> self.is_root(r)
        &&& forall|r: int, n: int| self.is_root(r) && 0 <= n < 0x800_0000 ==>
            #[trigger] self.leaf(r, n) == (
                if self.maps@[r].contains_key(n) { page_entry(self.maps@[r][n]) } else { 0 })
        &&& forall|r: int, n: int| self.is_root(r) && #[trigger] self.maps@[r].contains_key(n) ==>
            0 <= n < 0x800_0000
            && allowed(self.maps@[r][n], self.kernel_lo as int, self.kernel_hi as int)
    }

    pub open spec fn inv(self) -> bool {
        self.wf_basic() && self.wf_places() && self.wf_links() && self.wf_maps()
    }
}

// ------------------------------------------------------------ 4. Theorems

impl PageTables {
    /// For EVERY address, the hardware does exactly what `maps` says, as long
    /// as the tables are in memory.
    pub proof fn theorem_walk(self, mem: spec_fn(int) -> u64, r: int, va: int)
        requires self.inv(), self.is_root(r), self.in_memory(mem),
        ensures
            walk(mem, self.pa(r), va) == (
                if 0 <= va && self.maps@[r].contains_key(va / 4096) {
                    let m = self.maps@[r][va / 4096];
                    Walk::Page { pa: m.frame + va % 4096, rights: rights_of(m.perms) }
                } else {
                    Walk::Fault
                }),
    {
        let n = va / 4096;
        self.lemma_leaf(r, n);
        if self.maps@[r].contains_key(n) {
            lemma_page_entry(self.maps@[r][n], va % 4096);
        }
        if 0 <= va < 0x80_0000_0000 {
            let (i1, i2, i3) = (n / 0x4_0000, (n / 512) % 512, n % 512);
            assert(va / 0x4000_0000 == i1 && va / 0x20_0000 == n / 512);
            assert(0u64 & 1 == 0) by (bit_vector);
            assert(mem(self.pa(r) + 8 * i1) == self.entry(r, i1));
            if self.entry(r, i1) != 0 {
                let t2 = self.kid(r, i1);
                self.lemma_link(r, i1);
                assert(mem(self.pa(t2) + 8 * i2) == self.entry(t2, i2));
                if self.entry(t2, i2) != 0 {
                    let t3 = self.kid(t2, i2);
                    self.lemma_link(t2, i2);
                    assert(mem(self.pa(t3) + 8 * i3) == self.entry(t3, i3));
                }
            }
        }
    }

    /// A user program can never reach the kernel's memory, which includes
    /// these tables, and nothing is both writable and executable.
    pub proof fn theorem_protection(self, mem: spec_fn(int) -> u64, r: int, va: int)
        requires self.inv(), self.is_root(r), self.in_memory(mem),
        ensures
            match walk(mem, self.pa(r), va) {
                Walk::Fault => true,
                Walk::Unmodelled => false,
                Walk::Page { pa, rights } => {
                    &&& (rights.el0_access || rights.el0_exec) ==>
                        !(self.kernel_lo <= pa < self.kernel_hi)
                    &&& !(rights.writable && (rights.el0_exec || rights.el1_exec))
                },
            },
    {
        self.theorem_walk(mem, r, va);
        self.lemma_leaf(r, va / 4096);
    }
}

// ---------------------------------------------------------------- 5. Code

fn make_page_entry(m: Mapping) -> (e: u64)
    ensures e == page_entry(m),
{
    m.frame | 0x703
        | (if m.perms.device { 0x4u64 } else { 0 })
        | (if m.perms.user { 0x840u64 } else { 0 })
        | (if m.perms.write { 0u64 } else { 0x80 })
        | (if m.perms.user && m.perms.exec { 0u64 } else { 0x0040_0000_0000_0000 })
        | (if !m.perms.user && m.perms.exec { 0u64 } else { 0x0020_0000_0000_0000 })
}

/// Decode a last-level entry, just as the hardware does.
fn read_page_entry(e: u64, offset: u64) -> (t: Translation)
    requires decode_page(e, offset as int) is Page, offset < 4096,
    ensures decode_page(e, offset as int) == (Walk::Page { pa: t.pa as int, rights: t.rights }),
{
    assert(e & 0x0000_ffff_ffff_f000 <= 0x0000_ffff_ffff_f000) by (bit_vector);
    Translation {
        pa: (e & 0x0000_ffff_ffff_f000) + offset,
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

impl PageTables {
    /// Start with no address spaces. `base` must really be the physical address
    /// of this structure.
    pub fn init(&mut self, base: u64, kernel_lo: u64, kernel_hi: u64)
        requires
            base % 4096 == 0,
            kernel_lo <= base,
            base + TABLES * 4096 <= kernel_hi <= 0x1_0000_0000_0000,
        ensures
            final(self).inv(), final(self).used == 0, final(self).base == base,
            final(self).kernel_lo == kernel_lo, final(self).kernel_hi == kernel_hi,
    {
        self.base = base;
        self.used = 0;
        self.kernel_lo = kernel_lo;
        self.kernel_hi = kernel_hi;
        self.places = Ghost(Seq::empty());
        self.parents = Ghost(Seq::empty());
        self.maps = Ghost(Map::empty());
        let mut t = 0;
        while t < TABLES
            invariant
                t <= TABLES,
                self.base == base, self.used == 0,
                self.kernel_lo == kernel_lo, self.kernel_hi == kernel_hi,
                self.places@.len() == 0, self.parents@.len() == 0,
                self.maps@ == Map::<int, Map<int, Mapping>>::empty(),
                forall|a: int, j: int| 0 <= a < t && 0 <= j < 512 ==>
                    #[trigger] self.entry(a, j) == 0,
            decreases TABLES - t,
        {
            let ghost before = *self;
            self.pages[t] = [0; 512];
            proof {
                assert forall|a: int, j: int| 0 <= a < t + 1 && 0 <= j < 512 implies
                    #[trigger] self.entry(a, j) == 0 by {
                    if a < t { assert(before.entry(a, j) == 0); }
                }
            }
            t += 1;
        }
        proof {
            reveal(PageTables::wf_places);
            reveal(PageTables::wf_links);
            reveal(PageTables::wf_maps);
        }
    }

    /// Create an empty address space. Returns its top table's number.
    pub fn new_space(&mut self) -> (r: Option<usize>)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            match r {
                None => final(self).maps@ == old(self).maps@,
                Some(r) => final(self).is_root(r as int)
                    && (forall|s: int| old(self).has_window(s) ==>
                        #[trigger] final(self).has_window(s))
                    && !old(self).maps@.contains_key(r as int)
                    && final(self).maps@ == old(self).maps@.insert(r as int, Map::empty()),
            },
    {
        if self.used == TABLES { return None; }
        let r = self.used;
        proof { reveal(PageTables::wf_maps); }  // `r` is not yet a space
        self.used = r + 1;
        proof {
            let place = Place { root: r as int, level: 1, prefix: 0 };
            self.places@ = self.places@.push(place);
            self.parents@ = self.parents@.push((0, 0));
            self.maps@ = self.maps@.insert(r as int, Map::empty());
            self.lemma_after_new_space(*old(self));
            assert forall|s: int| old(self).has_window(s) implies
                #[trigger] self.has_window(s) by {
                assert(self.places@[s] == old(self).places@[s]);
                assert forall|j: int| 0 <= j < 512 implies
                    #[trigger] self.entry(self.kid(s, 1), j) != 0 by {
                    assert(old(self).entry(old(self).kid(s, 1), j) != 0);
                }
            }
        }
        Some(r)
    }

    /// Make the page at `va` in address space `root` refer to `m`.
    pub fn map(&mut self, root: usize, va: u64, m: Mapping) -> (r: Result<(), MapError>)
        requires old(self).inv(), old(self).is_root(root as int),
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            final(self).is_root(root as int),
            match r {
                Err(_) => final(self).maps@ == old(self).maps@,
                Ok(_) => {
                    let space = old(self).maps@[root as int];
                    &&& va % 4096 == 0
                    &&& !space.contains_key(va as int / 4096)
                    &&& final(self).maps@ == old(self).maps@.insert(
                            root as int, space.insert(va as int / 4096, m))
                },
            },
    {
        if va % 4096 != 0 || va >= 0x80_0000_0000
            || m.frame % 4096 != 0 || m.frame >= 0x1_0000_0000_0000 {
            return Err(MapError::BadAddress);
        }
        if m.perms.exec && (m.perms.write || m.perms.device) {
            return Err(MapError::Forbidden);
        }
        if m.perms.user && m.frame + 4096 > self.kernel_lo && m.frame < self.kernel_hi {
            return Err(MapError::Forbidden);
        }
        let n = va / 4096;
        let i1 = (n / 0x4_0000) as usize;
        let i2 = ((n / 512) % 512) as usize;
        let i3 = (n % 512) as usize;
        proof { self.lemma_root_place(root as int); }
        let t2 = match self.child(root, i1) {
            Some(t) => t,
            None => return Err(MapError::OutOfTables),
        };
        let t3 = match self.child(t2, i2) {
            Some(t) => t,
            None => return Err(MapError::OutOfTables),
        };
        let ghost before = *self;
        proof {
            assert(self.leaf(root as int, n as int) == self.entry(t3 as int, i3 as int));
            self.lemma_leaf(root as int, n as int);
        }
        if self.pages[t3][i3] != 0 {
            return Err(MapError::AlreadyMapped);
        }
        proof {
            lemma_page_entry(m, 0);
            if before.maps@[root as int].contains_key(n as int) {
                lemma_page_entry(before.maps@[root as int][n as int], 0);
            }
        }
        self.pages[t3][i3] = make_page_entry(m);
        proof {
            let space = self.maps@[root as int].insert(n as int, m);
            self.maps@ = self.maps@.insert(root as int, space);
            self.lemma_after_map(before, root as int, n as int, t3 as int, Some(m));
        }
        Ok(())
    }

    /// Create the tables for the window of address space `root`.
    pub fn add_window(&mut self, root: usize) -> (r: Result<(), MapError>)
        requires old(self).inv(), old(self).is_root(root as int),
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            final(self).maps@ == old(self).maps@,
            r is Ok ==> final(self).has_window(root as int),
            forall|s: int| old(self).has_window(s) ==> #[trigger] final(self).has_window(s),
            forall|s: int| old(self).is_root(s) ==> #[trigger] final(self).is_root(s),
    {
        proof { self.lemma_root_place(root as int); }
        let t2 = self.child(root, 1);
        proof { self.lemma_extends_windows(*old(self)); }
        let Some(t2) = t2 else { return Err(MapError::OutOfTables); };
        let mut j: usize = 0;
        while j < 512
            invariant
                j <= 512, self.inv(), self.same_config(*old(self)),
                self.maps@ == old(self).maps@, self.is_root(root as int),
                t2 < self.used, self.places@[t2 as int].level == 2,
                self.entry(root as int, 1) != 0, self.kid(root as int, 1) == t2,
                self.window_until(root as int, j as int),
                forall|s: int| old(self).has_window(s) ==> #[trigger] self.has_window(s),
                forall|s: int| old(self).is_root(s) ==> #[trigger] self.is_root(s),
            decreases 512 - j,
        {
            let ghost before = *self;
            let t3 = self.child(t2, j);
            proof {
                self.lemma_extends_windows(before);
                assert(before.entry(root as int, 1) == self.entry(root as int, 1));
                assert forall|l: int| 0 <= l < j implies
                    #[trigger] self.entry(self.kid(root as int, 1), l) != 0 by {
                    assert(before.entry(before.kid(root as int, 1), l) != 0);
                    assert(self.entry(t2 as int, l) == before.entry(t2 as int, l));
                }
            }
            if t3.is_none() { return Err(MapError::OutOfTables); }
            j += 1;
        }
        Ok(())
    }

    /// Map page `i` of the window. Fails only if that is already in use.
    pub fn map_in_window(&mut self, root: usize, i: usize, m: Mapping) -> (ok: bool)
        requires
            old(self).inv(), old(self).has_window(root as int), i < WINDOW_PAGES,
            allowed(m, old(self).kernel_lo as int, old(self).kernel_hi as int),
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            forall|s: int| old(self).has_window(s) ==> #[trigger] final(self).has_window(s),
            ({
                let space = old(self).maps@[root as int];
                let n = WINDOW + i;
                &&& ok == !space.contains_key(n)
                &&& final(self).maps@ == (if ok {
                        old(self).maps@.insert(root as int, space.insert(n, m))
                    } else {
                        old(self).maps@
                    })
            }),
    {
        let ghost n = WINDOW + i;
        let t3 = self.find_in_window(root, i);
        let j = i % 512;
        proof {
            self.lemma_leaf(root as int, n);
            lemma_page_entry(m, 0);
            if self.maps@[root as int].contains_key(n) {
                lemma_page_entry(self.maps@[root as int][n], 0);
            }
        }
        if self.pages[t3][j] != 0 { return false; }
        self.pages[t3][j] = make_page_entry(m);
        proof {
            let space = self.maps@[root as int].insert(n, m);
            self.maps@ = self.maps@.insert(root as int, space);
            self.lemma_after_map(*old(self), root as int, n, t3 as int, Some(m));
            self.lemma_after_map_windows(*old(self), root as int, n, t3 as int, Some(m));
        }
        true
    }

    /// Find the entry for page `i` of the window. Returns its table.
    #[allow(unused_variables)]
    fn find_in_window(&self, root: usize, i: usize) -> (t3: usize)
        requires self.inv(), self.has_window(root as int), i < WINDOW_PAGES,
        ensures ({
            let n = WINDOW + i;
            &&& t3 < self.used && n % 512 == i % 512
            &&& self.leaf(root as int, n) == self.entry(t3 as int, i as int % 512)
            &&& self.places@[t3 as int] == (Place { root: root as int, level: 3, prefix: n / 512 })
            &&& self.entry(root as int, n / 0x4_0000) != 0
            &&& self.entry(self.kid(root as int, n / 0x4_0000), (n / 512) % 512) != 0
            &&& self.kid(self.kid(root as int, n / 0x4_0000), (n / 512) % 512) == t3
        }),
    {
        let ghost n = WINDOW + i;
        proof {
            self.lemma_root_place(root as int);
            assert(n / 0x4_0000 == 1 && (n / 512) % 512 == i / 512 && n % 512 == i % 512);
            self.lemma_path(root as int, n);
            assert(self.entry(self.kid(root as int, 1), i as int / 512) != 0);
        }
        let t2 = self.follow(root, 1).unwrap();
        self.follow(t2, i / 512).unwrap()
    }

    /// Empty page `i` of the window.
    pub fn unmap_in_window(&mut self, root: usize, i: usize)
        requires old(self).inv(), old(self).has_window(root as int), i < WINDOW_PAGES,
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            forall|s: int| old(self).has_window(s) ==> #[trigger] final(self).has_window(s),
            final(self).maps@ == old(self).maps@.insert(
                root as int, old(self).maps@[root as int].remove(WINDOW + i)),
    {
        let ghost n = WINDOW + i;
        let t3 = self.find_in_window(root, i);
        self.pages[t3][i % 512] = 0;
        proof {
            let space = self.maps@[root as int].remove(n);
            self.maps@ = self.maps@.insert(root as int, space);
            self.lemma_after_map(*old(self), root as int, n, t3 as int, None);
            self.lemma_after_map_windows(*old(self), root as int, n, t3 as int, None);
        }
    }

    /// Is something mapped at page `i` of the window?
    fn is_mapped(&self, root: usize, i: usize) -> (b: bool)
        requires self.inv(), self.has_window(root as int), i < WINDOW_PAGES,
        ensures b == self.maps@[root as int].contains_key(WINDOW + i),
    {
        let t3 = self.find_in_window(root, i);
        proof {
            let n = WINDOW + i;
            self.lemma_leaf(root as int, n);
            if self.maps@[root as int].contains_key(n) {
                lemma_page_entry(self.maps@[root as int][n], 0);
            }
        }
        self.pages[t3][i % 512] != 0
    }

    /// Map `count` pages of memory from `frame`, at page `i` of the window. Does
    /// nothing unless they are all free.
    pub fn map_range(&mut self, root: usize, i: usize, count: usize, frame: u64, write: bool,
        exec: bool) -> (ok: bool)
        requires
            old(self).inv(), old(self).has_window(root as int), i + count <= WINDOW_PAGES,
            frame % 4096 == 0, frame + count * 4096 <= 0x1_0000_0000_0000, !(write && exec),
            frame + count * 4096 <= old(self).kernel_lo || old(self).kernel_hi <= frame,
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            forall|s: int| old(self).has_window(s) ==> #[trigger] final(self).has_window(s),
            ({
                let space = old(self).maps@[root as int];
                &&& ok == is_free(space, WINDOW + i, count as int)
                &&& final(self).maps@ == (if ok {
                        old(self).maps@.insert(root as int, with_pages(
                            space, WINDOW + i, count as int, frame, write, exec))
                    } else {
                        old(self).maps@
                    })
            }),
    {
        let mut l: usize = 0;
        while l < count
            invariant
                l <= count, i + count <= WINDOW_PAGES, *self == *old(self),
                self.inv(), self.has_window(root as int),
                is_free(self.maps@[root as int], WINDOW + i, l as int),
            decreases count - l,
        {
            if self.is_mapped(root, i + l) {
                assert(self.maps@[root as int].contains_key(WINDOW + i + l));
                return false;
            }
            l += 1;
        }
        let ghost space = self.maps@[root as int];
        proof {
            self.lemma_roots(root as int);
            lemma_with_pages(space, WINDOW + i, 0, frame, write, exec);
            assert(with_pages(space, WINDOW + i, 0, frame, write, exec) =~= space);
            assert(self.maps@ =~= self.maps@.insert(root as int, space));
        }
        let mut l: usize = 0;
        while l < count
            invariant
                l <= count, i + count <= WINDOW_PAGES, self.inv(), self.same_config(*old(self)),
                self.has_window(root as int),
                forall|s: int| old(self).has_window(s) ==> #[trigger] self.has_window(s),
                frame % 4096 == 0, frame + count * 4096 <= 0x1_0000_0000_0000,
                !(write && exec),
                frame + count * 4096 <= self.kernel_lo || self.kernel_hi <= frame,
                space == old(self).maps@[root as int],
                is_free(space, WINDOW + i, count as int),
                self.maps@ == old(self).maps@.insert(root as int, with_pages(
                    space, WINDOW + i, l as int, frame, write, exec)),
            decreases count - l,
        {
            let ghost before = with_pages(space, WINDOW + i, l as int, frame, write, exec);
            let ghost after = with_pages(space, WINDOW + i, l + 1, frame, write, exec);
            let page = Mapping {
                frame: frame + l as u64 * 4096,
                perms: Perms { user: true, write, exec, device: false },
            };
            proof {
                lemma_with_pages(space, WINDOW + i, l as int, frame, write, exec);
                lemma_with_pages(space, WINDOW + i, l + 1, frame, write, exec);
                assert(!space.contains_key(WINDOW + i + l));
            }
            let _ = self.map_in_window(root, i + l, page);
            assert(after =~= before.insert(WINDOW + i + l, page));
            assert(self.maps@ =~= old(self).maps@.insert(root as int, after));
            l += 1;
        }
        true
    }

    /// Empty `count` pages of the window, from page `i`.
    pub fn unmap_range(&mut self, root: usize, i: usize, count: usize)
        requires
            old(self).inv(), old(self).has_window(root as int), i + count <= WINDOW_PAGES,
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            forall|s: int| old(self).has_window(s) ==> #[trigger] final(self).has_window(s),
            final(self).maps@ == old(self).maps@.insert(root as int, without_pages(
                old(self).maps@[root as int], WINDOW + i, count as int)),
    {
        let ghost space = self.maps@[root as int];
        proof {
            self.lemma_roots(root as int);
            lemma_without_pages(space, WINDOW + i, 0);
            assert(without_pages(space, WINDOW + i, 0) =~= space);
            assert(self.maps@ =~= self.maps@.insert(root as int, space));
        }
        let mut l: usize = 0;
        while l < count
            invariant
                l <= count, i + count <= WINDOW_PAGES, self.inv(), self.same_config(*old(self)),
                self.has_window(root as int),
                forall|s: int| old(self).has_window(s) ==> #[trigger] self.has_window(s),
                space == old(self).maps@[root as int],
                self.maps@ == old(self).maps@.insert(root as int,
                    without_pages(space, WINDOW + i, l as int)),
            decreases count - l,
        {
            let ghost before = without_pages(space, WINDOW + i, l as int);
            let ghost after = without_pages(space, WINDOW + i, l + 1);
            proof {
                lemma_without_pages(space, WINDOW + i, l as int);
                lemma_without_pages(space, WINDOW + i, l + 1);
            }
            self.unmap_in_window(root, i + l);
            assert(after =~= before.remove(WINDOW + i + l));
            assert(self.maps@ =~= old(self).maps@.insert(root as int, after));
            l += 1;
        }
    }

    /// Map each page from `start` up to `end` to the physical page with the
    /// same address.
    pub fn map_identity(&mut self, root: usize, start: u64, end: u64, perms: Perms)
        -> (r: Result<(), MapError>)
        requires
            old(self).inv(), old(self).is_root(root as int),
            start % 4096 == 0, end % 4096 == 0, start <= end <= 0x80_0000_0000,
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            final(self).is_root(root as int),
            r is Ok ==> final(self).identity_added(*old(self), root as int,
                start as int / 4096, end as int / 4096, perms),
    {
        let mut va = start;
        while va < end
            invariant
                self.inv(), self.is_root(root as int), self.same_config(*old(self)),
                start <= va <= end <= 0x80_0000_0000,
                start % 4096 == 0, end % 4096 == 0, va % 4096 == 0,
                self.identity_added(*old(self), root as int,
                    start as int / 4096, va as int / 4096, perms),
            decreases end - va,
        {
            match self.map(root, va, Mapping { frame: va, perms }) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            va += 4096;
        }
        Ok(())
    }

    /// What the hardware will do at `va`, computed in software. Proved equal
    /// to `walk`, so comparing it with the real MMU tests the specification.
    pub fn translate(&self, root: usize, va: u64) -> (r: Option<Translation>)
        requires self.inv(), self.is_root(root as int),
        ensures
            walk(self.mem(), self.pa(root as int), va as int) == (match r {
                None => Walk::Fault,
                Some(t) => Walk::Page { pa: t.pa as int, rights: t.rights },
            }),
    {
        if va >= 0x80_0000_0000 { return None; }
        let n = va / 4096;
        let i1 = (n / 0x4_0000) as usize;
        let i2 = ((n / 512) % 512) as usize;
        let i3 = (n % 512) as usize;
        proof { self.lemma_walk_is_leaf(root as int, va as int); }
        let Some(t2) = self.follow(root, i1) else { return None; };
        let Some(t3) = self.follow(t2, i2) else { return None; };
        let e = self.pages[t3][i3];
        assert(self.leaf(root as int, n as int) == e);
        if e == 0 { return None; }
        Some(read_page_entry(e, va % 4096))
    }

    /// The table that entry `j` of table `t` points to, if any.
    fn follow(&self, t: usize, j: usize) -> (r: Option<usize>)
        requires
            self.inv(), t < self.used, j < 512, self.places@[t as int].level < 3,
        ensures
            match r {
                None => self.entry(t as int, j as int) == 0,
                Some(k) => self.entry(t as int, j as int) != 0 && k < self.used
                    && k == self.kid(t as int, j as int)
                    && self.places@[k as int] == child_place(self.places@[t as int], j as int),
            },
    {
        let e = self.pages[t][j];
        if e == 0 { return None; }
        proof { self.lemma_link(t as int, j as int); }
        Some((((e & 0x0000_ffff_ffff_f000) - self.base) / 4096) as usize)
    }

    /// The table that entry `j` of table `t` points to, created if missing.
    fn child(&mut self, t: usize, j: usize) -> (r: Option<usize>)
        requires
            old(self).inv(), t < old(self).used, j < 512,
            old(self).places@[t as int].level < 3,
        ensures
            final(self).inv(),
            final(self).same_config(*old(self)),
            final(self).maps@ == old(self).maps@,
            final(self).extends(*old(self)),
            r is Some ==> {
                let k = r.unwrap() as int;
                &&& k < final(self).used
                &&& final(self).entry(t as int, j as int) != 0
                &&& final(self).kid(t as int, j as int) == k
                &&& final(self).places@[k] == child_place(old(self).places@[t as int], j as int)
            },
    {
        let e = self.pages[t][j];
        if e != 0 {
            proof {
                self.lemma_link(t as int, j as int);
            }
            return Some((((e & 0x0000_ffff_ffff_f000) - self.base) / 4096) as usize);
        }
        if self.used == TABLES { return None; }
        let k = self.used;
        let pa = self.base + (k as u64) * 4096;
        self.pages[t][j] = pa | 3;
        self.used = k + 1;
        proof {
            let place = child_place(self.places@[t as int], j as int);
            self.places@ = self.places@.push(place);
            self.parents@ = self.parents@.push((t as int, j as int));
            lemma_table_entry(pa);
            self.lemma_after_child(*old(self), t as int, j as int);
        }
        Some(k)
    }
}

// -------------------------------------------------------------- 6. Proofs

impl PageTables {
    pub open spec fn same_config(self, o: PageTables) -> bool {
        self.base == o.base && self.kernel_lo == o.kernel_lo && self.kernel_hi == o.kernel_hi
    }

    /// Space `r` gained identity mappings for pages `lo..hi`, and nothing else
    /// changed.
    pub open spec fn identity_added(
        self, o: PageTables, r: int, lo: int, hi: int, perms: Perms) -> bool {
        &&& forall|n: int| #[trigger] self.maps@[r].contains_key(n)
                <==> o.maps@[r].contains_key(n) || lo <= n < hi
        &&& forall|n: int| #[trigger] self.maps@[r].contains_key(n) ==>
                self.maps@[r][n] == (if lo <= n < hi {
                    Mapping { frame: (n * 4096) as u64, perms }
                } else {
                    o.maps@[r][n]
                })
        &&& forall|r2: int| r2 != r ==>
                (#[trigger] self.maps@.contains_key(r2) <==> o.maps@.contains_key(r2))
                && self.maps@[r2] == o.maps@[r2]
    }

    /// Tables were only added; everything already in use still stands.
    pub open spec fn extends(self, o: PageTables) -> bool {
        &&& o.used <= self.used
        &&& forall|t: int| 0 <= t < o.used ==> #[trigger] self.places@[t] == o.places@[t]
        &&& forall|t: int, j: int| 0 <= t < TABLES && 0 <= j < 512 && o.entry(t, j) != 0 ==>
            #[trigger] self.entry(t, j) == o.entry(t, j)
    }

    /// New tables do not disturb the windows that exist.
    proof fn lemma_extends_windows(self, o: PageTables)
        requires self.inv(), o.inv(), self.extends(o), self.same_config(o),
        ensures
            forall|r: int| o.has_window(r) ==> #[trigger] self.has_window(r),
            forall|r: int| o.is_root(r) ==> #[trigger] self.is_root(r),
    {
        assert forall|r: int| o.is_root(r) implies #[trigger] self.is_root(r) by {
            assert(self.places@[r] == o.places@[r]);
        }
        assert forall|r: int| o.has_window(r) implies #[trigger] self.has_window(r) by {
            o.lemma_root_place(r);
            o.lemma_link(r, 1);
            assert(self.entry(r, 1) == o.entry(r, 1));
            let t2 = o.kid(r, 1);
            assert forall|j: int| 0 <= j < 512 implies
                #[trigger] self.entry(self.kid(r, 1), j) != 0 by {
                assert(o.entry(o.kid(r, 1), j) != 0);
                assert(self.entry(t2, j) == o.entry(t2, j));
            }
        }
    }

    /// Nor does filling in a last-level table.
    proof fn lemma_after_map_windows(
        self, o: PageTables, r: int, n: int, t3: int, m: Option<Mapping>)
        requires self.one_page_changed(o, r, n, t3, m),
        ensures forall|s: int| o.has_window(s) ==> #[trigger] self.has_window(s),
    {
        assert forall|s: int| o.has_window(s) implies #[trigger] self.has_window(s) by {
            o.lemma_root_place(s);
            o.lemma_link(s, 1);
            assert(self.entry(s, 1) == o.entry(s, 1));
            let t2 = o.kid(s, 1);
            assert forall|j: int| 0 <= j < 512 implies
                #[trigger] self.entry(self.kid(s, 1), j) != 0 by {
                assert(o.entry(o.kid(s, 1), j) != 0);
                assert(self.entry(t2, j) == o.entry(t2, j));
            }
        }
    }

    /// `maps` lists exactly the address spaces.
    pub proof fn lemma_roots(self, r: int)
        requires self.inv(),
        ensures self.maps@.contains_key(r) <==> self.is_root(r),
    {
        reveal(PageTables::wf_maps);
    }

    pub proof fn lemma_mem_contains_tables(self)
        ensures self.in_memory(self.mem()),
    {
        assert forall|t: int, j: int| 0 <= t < TABLES && 0 <= j < 512 implies
            (self.mem())(self.pa(t) + 8 * j) == #[trigger] self.entry(t, j) by {
            self.lemma_read(t, j);
        }
    }

    /// Reading physical memory at a table's address finds that table.
    proof fn lemma_read(self, t: int, j: int)
        requires 0 <= t, 0 <= j < 512,
        ensures (self.mem())(self.pa(t) + 8 * j) == self.entry(t, j),
    {
        let d = t * 4096 + 8 * j;
        assert(d / 4096 == t && (d % 4096) / 8 == j) by (nonlinear_arith)
            requires d == t * 4096 + 8 * j, 0 <= t, 0 <= j < 512;
        assert(self.pa(t) + 8 * j - self.base == d);
    }

    /// The walk's answer depends only on the last-level entry.
    proof fn lemma_walk_is_leaf(self, r: int, va: int)
        requires self.inv(), self.is_root(r), 0 <= va < 0x80_0000_0000,
        ensures ({
            let e = self.leaf(r, va / 4096);
            let w = walk(self.mem(), self.pa(r), va);
            &&& self.places@[r].level == 1
            &&& e == 0 ==> w is Fault
            &&& e != 0 ==> w is Page && w == decode_page(e, va % 4096)
        }),
    {
        self.lemma_root_place(r);
        self.lemma_mem_contains_tables();
        self.theorem_walk(self.mem(), r, va);
        self.lemma_leaf(r, va / 4096);
        if self.maps@[r].contains_key(va / 4096) {
            lemma_page_entry(self.maps@[r][va / 4096], va % 4096);
        }
    }

    proof fn lemma_root_place(self, r: int)
        requires self.inv(), self.is_root(r),
        ensures self.places@[r] == (Place { root: r, level: 1, prefix: 0 }),
    {
        reveal(PageTables::wf_places);
    }

    /// Following a non-empty entry above the last level.
    proof fn lemma_link(self, t: int, j: int)
        requires
            self.inv(), 0 <= t < self.used, 0 <= j < 512,
            self.places@[t].level < 3, self.entry(t, j) != 0,
        ensures
            0 <= self.kid(t, j) < self.used,
            self.places@[self.kid(t, j)] == child_place(self.places@[t], j),
            self.entry(t, j) & 1 != 0,
            plain_table(self.entry(t, j)),
            self.entry(t, j) & ADDR == self.pa(self.kid(t, j)),
    {
        reveal(PageTables::wf_links);
        lemma_table_entry(self.pa(self.kid(t, j)) as u64);
    }

    /// The map and the last-level entry agree about page `n`.
    pub proof fn lemma_leaf(self, r: int, n: int)
        requires self.inv(), self.is_root(r),
        ensures
            self.maps@.contains_key(r),
            0 <= n < 0x800_0000 ==> self.leaf(r, n) == (
                if self.maps@[r].contains_key(n) { page_entry(self.maps@[r][n]) } else { 0 }),
            self.maps@[r].contains_key(n) ==> 0 <= n < 0x800_0000
                && allowed(self.maps@[r][n], self.kernel_lo as int, self.kernel_hi as int),
    {
        reveal(PageTables::wf_maps);
    }

    /// Where the path for page `n` leads.
    proof fn lemma_path(self, r: int, n: int)
        requires self.inv(), self.is_root(r), 0 <= n < 0x800_0000,
        ensures
            0 <= n / 0x4_0000 < 512,
            self.entry(r, n / 0x4_0000) != 0 ==> {
                let t2 = self.kid(r, n / 0x4_0000);
                &&& 0 <= t2 < self.used
                &&& self.places@[t2] == (Place { root: r, level: 2, prefix: n / 0x4_0000 })
                &&& self.entry(t2, (n / 512) % 512) != 0 ==> {
                    let t3 = self.kid(t2, (n / 512) % 512);
                    &&& 0 <= t3 < self.used
                    &&& self.places@[t3] == (Place { root: r, level: 3, prefix: n / 512 })
                }
            },
    {
        reveal(PageTables::wf_places); reveal(PageTables::wf_links); reveal(PageTables::wf_maps);
        assert(self.places@[r].root == r);
        assert((n / 0x4_0000) * 512 + (n / 512) % 512 == n / 512);
    }

    proof fn lemma_after_new_space(self, o: PageTables)
        requires
            o.inv(), o.used < TABLES, self.same_config(o), self.pages == o.pages,
            self.used == o.used + 1,
            self.places@ == o.places@.push(Place { root: o.used as int, level: 1, prefix: 0 }),
            self.parents@ == o.parents@.push((0, 0)),
            self.maps@ == o.maps@.insert(o.used as int, Map::empty()),
        ensures self.inv(),
    {
        reveal(PageTables::wf_places); reveal(PageTables::wf_links); reveal(PageTables::wf_maps);
        assert forall|t: int, j: int| #[trigger] self.entry(t, j) == o.entry(t, j)
            && self.kid(t, j) == o.kid(t, j) by {}
        assert forall|r: int, n: int| self.is_root(r) && 0 <= n < 0x800_0000 implies
            #[trigger] self.leaf(r, n) == (
                if self.maps@[r].contains_key(n) { page_entry(self.maps@[r][n]) } else { 0 }) by {
            if r < o.used {
                assert(o.is_root(r));
                assert(self.leaf(r, n) == o.leaf(r, n));
            } else {
                assert(o.entry(r, n / 0x4_0000) == 0);
            }
        }
    }

    /// `self` is `o` after entry `j` of table `t`, empty before, was pointed at
    /// a newly allocated table.
    pub open spec fn one_table_added(self, o: PageTables, t: int, j: int) -> bool {
        &&& o.inv() && o.used < TABLES && self.same_config(o)
        &&& 0 <= t < o.used && 0 <= j < 512 && o.places@[t].level < 3 && o.entry(t, j) == 0
        &&& self.used == o.used + 1
        &&& self.entry(t, j) == table_entry(self.pa(o.used as int) as u64)
        &&& forall|a: int, b: int| 0 <= a < TABLES && 0 <= b < 512 && !(a == t && b == j) ==>
                #[trigger] self.entry(a, b) == o.entry(a, b)
        &&& self.places@ == o.places@.push(child_place(o.places@[t], j))
        &&& self.parents@ == o.parents@.push((t, j))
        &&& self.maps@ == o.maps@
    }

    proof fn lemma_after_child(self, o: PageTables, t: int, j: int)
        requires self.one_table_added(o, t, j),
        ensures self.inv(), self.extends(o), self.kid(t, j) == o.used,
    {
        lemma_table_entry(self.pa(o.used as int) as u64);
        self.lemma_after_child_places(o, t, j);
        self.lemma_after_child_links(o, t, j);
        assert forall|r: int| #[trigger] self.is_root(r) == o.is_root(r) by {
            reveal(PageTables::wf_places);
        }
        assert forall|r: int, n: int| self.is_root(r) && 0 <= n < 0x800_0000 implies
            #[trigger] self.leaf(r, n) == (
                if self.maps@[r].contains_key(n) { page_entry(self.maps@[r][n]) } else { 0 }) by {
            self.lemma_after_child_leaf(o, t, j, r, n);
            o.lemma_leaf(r, n);
        }
        assert(self.wf_maps()) by {
            reveal(PageTables::wf_maps);
            assert forall|r: int| #[trigger] self.maps@.contains_key(r) <==> self.is_root(r) by {
                assert(o.maps@.contains_key(r) <==> o.is_root(r));
            }
        }
    }

    /// The new table's place was free, or the entry would not have been empty.
    proof fn lemma_after_child_places(self, o: PageTables, t: int, j: int)
        requires self.one_table_added(o, t, j),
        ensures self.wf_places(),
    {
        reveal(PageTables::wf_places);
        let new = child_place(o.places@[t], j);
        assert forall|a: int| 0 <= a < o.used implies #[trigger] o.places@[a] != new by {
            if o.places@[a] == new {
                let (pt, pj) = o.parents@[a];
                assert(o.entry(pt, pj) != 0 && o.kid(pt, pj) == a && 0 <= pt < o.used
                    && 0 <= pj < 512 && o.places@[pt].level < 3) by {
                    reveal(PageTables::wf_links);
                }
                o.lemma_link(pt, pj);
                assert(o.places@[pt].prefix == o.places@[t].prefix && pj == j);
                assert(o.places@[pt] == o.places@[t]);
            }
        }
        assert forall|a: int| 0 <= a < o.used implies
            #[trigger] self.places@[a] == o.places@[a] by {}
        assert(self.places@[o.used as int] == new);
    }

    proof fn lemma_after_child_links(self, o: PageTables, t: int, j: int)
        requires self.one_table_added(o, t, j),
        ensures self.wf_links(), self.kid(t, j) == o.used,
    {
        lemma_table_entry(self.pa(o.used as int) as u64);
        reveal(PageTables::wf_links);
        assert forall|a: int, b: int| 0 <= a < TABLES && 0 <= b < 512 && !(a == t && b == j)
            implies #[trigger] self.entry(a, b) == o.entry(a, b)
                && self.kid(a, b) == o.kid(a, b) by {}
        assert forall|a: int| 0 <= a < o.used implies
            #[trigger] self.places@[a] == o.places@[a] && self.parents@[a] == o.parents@[a] by {}
    }

    /// An empty table reads the same as a missing one.
    proof fn lemma_after_child_leaf(self, o: PageTables, t: int, j: int, r: int, n: int)
        requires self.one_table_added(o, t, j), o.is_root(r), 0 <= n < 0x800_0000,
        ensures self.leaf(r, n) == o.leaf(r, n),
    {
        lemma_table_entry(self.pa(o.used as int) as u64);
        assert(self.kid(t, j) == o.used);
        o.lemma_path(r, n);
        let (i1, i2, i3) = (n / 0x4_0000, (n / 512) % 512, n % 512);
        assert(o.entry(o.used as int, i2) == 0 && o.entry(o.used as int, i3) == 0);
        if r == t && i1 == j {
            assert(self.entry(o.used as int, i2) == 0);
        } else {
            assert(self.entry(r, i1) == o.entry(r, i1));
            if o.entry(r, i1) != 0 {
                let t2 = o.kid(r, i1);
                assert(self.kid(r, i1) == t2);
                if t2 == t && i2 == j {
                    assert(self.entry(o.used as int, i3) == 0);
                } else {
                    assert(self.entry(t2, i2) == o.entry(t2, i2));
                    if o.entry(t2, i2) != 0 {
                        let t3 = o.kid(t2, i2);
                        assert(self.kid(t2, i2) == t3);
                        assert(self.entry(t3, i3) == o.entry(t3, i3));
                    }
                }
            }
        }
    }

    /// `self` is `o` after page `n` of space `r`, held in table `t3`, became `m`,
    /// or empty.
    pub open spec fn one_page_changed(
        self, o: PageTables, r: int, n: int, t3: int, m: Option<Mapping>) -> bool {
        &&& o.inv() && o.is_root(r) && 0 <= n < 0x800_0000 && 0 <= t3 < o.used
        &&& m is Some ==> allowed(m.unwrap(), o.kernel_lo as int, o.kernel_hi as int)
        &&& o.places@[t3] == (Place { root: r, level: 3, prefix: n / 512 })
        &&& o.entry(r, n / 0x4_0000) != 0
        &&& o.entry(o.kid(r, n / 0x4_0000), (n / 512) % 512) != 0
        &&& o.kid(o.kid(r, n / 0x4_0000), (n / 512) % 512) == t3
        &&& self.same_config(o) && self.used == o.used
        &&& self.places@ == o.places@ && self.parents@ == o.parents@
        &&& self.entry(t3, n % 512) == leaf_entry(m)
        &&& forall|a: int, b: int| 0 <= a < TABLES && 0 <= b < 512
            && !(a == t3 && b == n % 512) ==> #[trigger] self.entry(a, b) == o.entry(a, b)
        &&& self.maps@ == o.maps@.insert(r, match m {
                Some(m) => o.maps@[r].insert(n, m),
                None => o.maps@[r].remove(n),
            })
    }

    proof fn lemma_after_map(self, o: PageTables, r: int, n: int, t3: int, m: Option<Mapping>)
        requires self.one_page_changed(o, r, n, t3, m),
        ensures self.inv(),
    {
        self.lemma_after_map_links(o, r, n, t3, m);
        assert(self.wf_places()) by { reveal(PageTables::wf_places); }
        assert forall|r2: int, n2: int| self.is_root(r2) && 0 <= n2 < 0x800_0000 implies
            #[trigger] self.leaf(r2, n2) == (
                if self.maps@[r2].contains_key(n2) { page_entry(self.maps@[r2][n2]) } else { 0 })
        by {
            self.lemma_after_map_leaf(o, r, n, t3, m, r2, n2);
            o.lemma_leaf(r2, n2);
        }
        assert forall|r2: int| #[trigger] self.maps@.contains_key(r2) <==> self.is_root(r2) by {
            reveal(PageTables::wf_maps);
            assert(o.maps@.contains_key(r2) <==> o.is_root(r2));
        }
        assert forall|r2: int, n2: int| self.is_root(r2)
            && #[trigger] self.maps@[r2].contains_key(n2) implies
            0 <= n2 < 0x800_0000
            && allowed(self.maps@[r2][n2], self.kernel_lo as int, self.kernel_hi as int) by {
            assert(o.is_root(r2));
            o.lemma_leaf(r2, n2);
        }
        reveal(PageTables::wf_maps);
    }

    /// Changing a last-level table leaves the links alone.
    proof fn lemma_after_map_links(
        self, o: PageTables, r: int, n: int, t3: int, m: Option<Mapping>)
        requires self.one_page_changed(o, r, n, t3, m),
        ensures self.wf_links(),
    {
        reveal(PageTables::wf_links);
        assert forall|a: int, b: int| 0 <= a < TABLES && 0 <= b < 512 && a != t3
            implies #[trigger] self.entry(a, b) == o.entry(a, b)
                && self.kid(a, b) == o.kid(a, b) by {}
    }

    /// Only page `n` of space `r` is affected.
    proof fn lemma_after_map_leaf(
        self, o: PageTables, r: int, n: int, t3: int, m: Option<Mapping>, r2: int, n2: int)
        requires self.one_page_changed(o, r, n, t3, m), o.is_root(r2), 0 <= n2 < 0x800_0000,
        ensures
            self.leaf(r2, n2) == (if r2 == r && n2 == n { leaf_entry(m) } else { o.leaf(r2, n2) }),
    {
        o.lemma_path(r2, n2);
        let (i1, i2, i3) = (n2 / 0x4_0000, (n2 / 512) % 512, n2 % 512);
        assert(self.entry(r2, i1) == o.entry(r2, i1));
        if o.entry(r2, i1) != 0 {
            let t2 = o.kid(r2, i1);
            assert(self.kid(r2, i1) == t2);
            assert(self.entry(t2, i2) == o.entry(t2, i2));
            if o.entry(t2, i2) != 0 {
                let t = o.kid(t2, i2);
                assert(self.kid(t2, i2) == t);
                if t == t3 && i3 == n % 512 { assert(n2 == n); }
            }
        }
    }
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

/// The hardware decodes our page entries to the rights we meant.
proof fn lemma_page_entry(m: Mapping, offset: int)
    requires m.frame % 4096 == 0, m.frame < 0x1_0000_0000_0000,
    ensures
        page_entry(m) != 0,
        decode_page(page_entry(m), offset)
            == (Walk::Page { pa: m.frame + offset, rights: rights_of(m.perms) }),
{
    let (f, d, u, w, x) =
        (m.frame, m.perms.device, m.perms.user, m.perms.write, m.perms.exec);
    let e = page_entry(m);
    assert(e & 1 != 0 && e != 0
        && e & !(0x0000_ffff_ffff_f000 | 0x0060_0000_0000_08c4u64) == 0x703
        && e & 0x0000_ffff_ffff_f000 == f
        && (e & 0x40 != 0) == u
        && (e & 0x80 == 0) == w
        && (e & 0x0040_0000_0000_0000 == 0) == (u && x)
        && (e & 0x0020_0000_0000_0000 == 0) == (!u && x)
        && (e & 0x4 != 0) == d
        && (e & 0x800 == 0) == !u) by (bit_vector)
        requires
            f % 4096 == 0, f < 0x1_0000_0000_0000,
            e == f | 0x703
                | (if d { 0x4u64 } else { 0 })
                | (if u { 0x840u64 } else { 0 })
                | (if w { 0u64 } else { 0x80 })
                | (if u && x { 0u64 } else { 0x0040_0000_0000_0000 })
                | (if !u && x { 0u64 } else { 0x0020_0000_0000_0000 });
}

} // verus!
