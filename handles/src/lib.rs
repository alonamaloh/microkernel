//! Folders as capabilities. Each handle stands for a folder with everything in it, or for a
//! single file, and says whether its holder may change something there. From a handle, one
//! can derive narrower ones for others, and withdraw them again.
//!
//! What is proved: whatever somebody asks for by a handle lies within what every handle
//! above it stands for, and allows changes only if all of those do. When a handle is
//! withdrawn, everything derived from it is gone too, and no number is ever used again.
//!
//! This knows nothing about disks. It only computes with paths. That the file system finds
//! `a/b` inside of `a` is for others to show. (There are never any `..` in our paths.)
//!
//! Read it in this order:
//!   1. Paths     what it means that one is within another
//!   2. Handles   the table, and what is always true of it
//!   3. Code
//!   4. Proofs
#![no_std]

use vstd::prelude::*;

verus! {

// --------------------------------------------------------------- 1. Paths

/// How long the path of a handle, or a complete path, can be.
pub const LONGEST: usize = 1024;

pub const SLASH: u8 = 0x2f;
pub const DOT: u8 = 0x2e;

/// Is `q` the same as `p`, or somewhere below it? The empty path is the top.
pub open spec fn within(p: Seq<u8>, q: Seq<u8>) -> bool {
    p.len() == 0 || q == p
        || q.len() > p.len() && q.subrange(0, p.len() as int) == p && q[p.len() as int] == SLASH
}

/// Does a name end right before this place?
pub open spec fn ends_at(s: Seq<u8>, i: int) -> bool { i == s.len() || i < s.len() && s[i] == SLASH }

/// Is there a `.` or a `..` as a whole name at this place?
pub open spec fn dots_at(s: Seq<u8>, i: int) -> bool {
    (i == 0 || s[i - 1] == SLASH) && s[i] == DOT
        && (ends_at(s, i + 1) || i + 1 < s.len() && s[i + 1] == DOT && ends_at(s, i + 2))
}

/// No path with these names can lead upwards.
pub open spec fn is_plain(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !#[trigger] dots_at(s, i)
}

/// `b`, seen from `a`.
pub open spec fn join(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    if a.len() == 0 { b } else if b.len() == 0 { a } else { a.push(SLASH) + b }
}

#[derive(Clone, Copy)]
pub struct Path {
    bytes: [u8; LONGEST],
    length: usize,
}

impl Path {
    pub closed spec fn ok(self) -> bool { self.length <= LONGEST }

    pub closed spec fn view(self) -> Seq<u8> { self.bytes@.subrange(0, self.length as int) }
}

// ------------------------------------------------------------- 2. Handles

/// How many handles there can be at a time.
pub const SIZE: usize = 2048;
/// The first handle: everything.
pub const ROOT: usize = 1;

#[derive(Clone, Copy)]
pub struct Handle {
    is_live: bool,
    /// Its holder is known by this number. It is `serial * SIZE + ` the place in the table.
    badge: u64,
    /// The one that it was derived from.
    parent: usize,
    path: Path,
    may_change: bool,
    /// Can others be made from it? If not, then it is *final*.
    may_share: bool,
}

/// `next` is the serial number for the next handle.
pub struct Table {
    handles: &'static mut [Handle],
    next: u64,
}

pub ghost struct State {
    pub handles: Seq<Handle>,
    pub next: int,
}

impl Handle {
    pub closed spec fn live(self) -> bool { self.is_live }
    pub closed spec fn number(self) -> u64 { self.badge }
    pub closed spec fn above(self) -> int { self.parent as int }
    pub closed spec fn place(self) -> Seq<u8> { self.path@ }
    pub closed spec fn changes(self) -> bool { self.may_change }
    pub closed spec fn shares(self) -> bool { self.may_share }
    pub closed spec fn has_good_path(self) -> bool { self.path.ok() }
    pub closed spec fn serial(self) -> int { self.badge as int / SIZE as int }
}

/// What a handle has to do with the one it was derived from: it was there before, and allows
/// at least as much.
pub open spec fn is_narrower(h: Handle, above: Handle) -> bool {
    &&& above.live() && above.serial() < h.serial()
    &&& within(above.place(), h.place())
    &&& h.changes() ==> above.changes()
    // Nothing comes from a final handle.
    &&& above.shares()
}

/// What is always true.
pub open spec fn inv(v: State) -> bool {
    &&& v.handles.len() == SIZE
    &&& v.handles[ROOT as int].live() && v.handles[ROOT as int].serial() == 0
    &&& 1 <= v.next
    &&& forall|i: int| 0 <= i < SIZE && (#[trigger] v.handles[i]).live() ==> {
            let h = v.handles[i];
            &&& h.number() == h.serial() * SIZE + i && 0 <= h.serial() < v.next
            &&& is_plain(h.place()) && h.has_good_path()
            &&& i != ROOT ==> 0 <= h.above() < SIZE && is_narrower(h, v.handles[h.above()])
        }
}

/// Was `i` derived from `a`, directly or in several steps? Also true if they are the same.
pub open spec fn is_from(v: State, i: int, a: int) -> bool
    decreases v.handles[i].serial(),
    when inv(v) && 0 <= i < SIZE && v.handles[i].live()
{
    i == a || i != ROOT && is_from(v, v.handles[i].above(), a)
}

impl Table {
    pub closed spec fn view(&self) -> State { State { handles: self.handles@, next: self.next as int } }

    /// Does this number belong to the handle at place `i`?
    pub open spec fn is_at(&self, badge: u64, i: int) -> bool {
        0 <= i < SIZE && self@.handles[i].live() && self@.handles[i].number() == badge
    }
}

/// THE RULE. Whatever one finds by a handle, all handles above that one allow too.
pub proof fn theorem_never_wider(v: State, i: int, a: int, path: Seq<u8>)
    requires
        inv(v), 0 <= i < SIZE, v.handles[i].live(), is_from(v, i, a),
        within(v.handles[i].place(), path),
    ensures
        v.handles[a].live(), within(v.handles[a].place(), path),
        v.handles[i].changes() ==> v.handles[a].changes(),
    decreases v.handles[i].serial(),
{
    if i != a {
        let p = v.handles[i].above();
        lemma_within(v.handles[p].place(), v.handles[i].place(), path);
        theorem_never_wider(v, p, a, path);
    }
}

/// NOTHING COMES FROM A FINAL HANDLE. Whoever has one cannot get others from it, for anybody.
pub proof fn theorem_final(v: State, i: int, a: int)
    requires inv(v), 0 <= i < SIZE, v.handles[i].live(), is_from(v, i, a), 0 <= a < SIZE, !v.handles[a].shares(),
    ensures i == a,
    decreases v.handles[i].serial(),
{
    if i != a {
        let p = v.handles[i].above();
        assert(is_narrower(v.handles[i], v.handles[p]));
        theorem_final(v, p, a);
    }
}

// ---------------------------------------------------------------- 3. Code

impl Path {
    pub fn empty() -> (p: Path)
        ensures p.ok(), p@ == Seq::<u8>::empty(),
    {
        let p = Path { bytes: [0; LONGEST], length: 0 };
        assert(p@ =~= Seq::<u8>::empty());
        p
    }

    pub fn len(&self) -> (n: usize)
        requires self.ok(),
        ensures n == self@.len(),
    {
        self.length
    }

    pub fn get(&self, i: usize) -> (b: u8)
        requires self.ok(), i < self@.len(),
        ensures b == self@[i as int],
    {
        self.bytes[i]
    }

    pub fn as_slice(&self) -> (r: &[u8])
        requires self.ok(),
        ensures r@ == self@,
    {
        vstd::slice::slice_subrange(self.bytes.as_slice(), 0, self.length)
    }

    fn push(&mut self, b: u8)
        requires old(self).ok(), old(self)@.len() < LONGEST,
        ensures final(self).ok(), final(self)@ == old(self)@.push(b),
    {
        self.bytes[self.length] = b;
        self.length += 1;
        assert(self@ =~= old(self)@.push(b));
    }
}

fn is_end(s: &[u8], i: usize) -> (b: bool)
    requires i <= s@.len(),
    ensures b == ends_at(s@, i as int),
{
    i == s.len() || s[i] == SLASH
}

/// Has this path neither `.` nor `..` in it?
pub fn check_plain(s: &[u8]) -> (b: bool)
    ensures b == is_plain(s@),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(), forall|j: int| 0 <= j < i ==> !#[trigger] dots_at(s@, j),
        decreases s.len() - i,
    {
        let starts = i == 0 || s[i - 1] == SLASH;
        if starts && s[i] == DOT
            && (is_end(s, i + 1) || i + 1 < s.len() && s[i + 1] == DOT && is_end(s, i + 2)) {
            assert(dots_at(s@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

impl Handle {
    pub fn nothing() -> (h: Handle)
        ensures !h.live(),
    {
        Handle { is_live: false, badge: 0, parent: 0, path: Path::empty(), may_change: false, may_share: false }
    }
}

impl Table {
    /// A table with one handle, for everything. Its number is `ROOT`. All others will have a `serial` of at least
    /// `first`. So if there was a table before, and nobody has got such a number from that, then none is ever used twice.
    pub fn new(handles: &'static mut [Handle], first: u64) -> (t: Table)
        requires old(handles)@.len() == SIZE,
        ensures
            inv(t@), t@.next >= first, t@.next >= 1, t.is_at(ROOT as u64, ROOT as int),
            t@.handles[ROOT as int].place() == Seq::<u8>::empty(),
            t@.handles[ROOT as int].changes(), t@.handles[ROOT as int].shares(),
            forall|i: int| 0 <= i < SIZE && i != ROOT ==> !(#[trigger] t@.handles[i]).live(),
    {
        let mut i: usize = 0;
        while i < SIZE
            invariant
                i <= SIZE, handles@.len() == SIZE,
                forall|j: int| 0 <= j < i ==> !(#[trigger] handles@[j]).live(),
            decreases SIZE - i,
        {
            handles[i] = Handle::nothing();
            i += 1;
        }
        handles[ROOT] = Handle {
            is_live: true, badge: ROOT as u64, parent: ROOT, path: Path::empty(), may_change: true, may_share: true,
        };
        Table { handles, next: if first > 1 { first } else { 1 } }
    }

    /// The `serial` of whatever comes after this number, for `new`.
    pub fn after(badge: u64) -> (n: u64)
        ensures n == badge as int / SIZE as int + 1,
    {
        badge / SIZE as u64 + 1
    }

    /// The place of the handle with this number, if it has not been withdrawn.
    pub fn find(&self, badge: u64) -> (r: Option<usize>)
        requires inv(self@),
        ensures match r {
            Some(i) => self.is_at(badge, i as int),
            None => forall|i: int| !#[trigger] self.is_at(badge, i),
        },
    {
        let i = (badge % SIZE as u64) as usize;
        if self.handles[i].is_live && self.handles[i].badge == badge { return Some(i); }
        assert forall|j: int| !#[trigger] self.is_at(badge, j) by {
            if self.is_at(badge, j) {
                let h = self@.handles[j];
                assert(h.number() == h.serial() * SIZE + j);
                assert(badge as int % SIZE as int == j) by (nonlinear_arith)
                    requires badge as int == h.serial() * SIZE + j, 0 <= j < SIZE;
            }
        }
        None
    }

    pub fn may_change(&self, i: usize) -> (b: bool)
        requires inv(self@), i < SIZE,
        ensures b == self@.handles[i as int].changes(),
    {
        self.handles[i].may_change
    }

    /// Is this for everything, and not only for some folder or file?
    pub fn is_for_all(&self, i: usize) -> (b: bool)
        requires inv(self@), i < SIZE,
    {
        self.handles[i].path.length == 0
    }

    pub fn may_share(&self, i: usize) -> (b: bool)
        requires inv(self@), i < SIZE,
        ensures b == self@.handles[i as int].shares(),
    {
        self.handles[i].may_share
    }

    /// Does the handle at place `i` stand for this complete path, or for something above it?
    pub fn allows(&self, i: usize, path: &[u8]) -> (b: bool)
        requires inv(self@), i < SIZE, self@.handles[i as int].live(),
        ensures b == within(self@.handles[i as int].place(), path@),
    {
        let place = self.handles[i].path;
        assert(place.ok()) by { assert(self@.handles[i as int].has_good_path()); }
        let n = place.len();
        if n == 0 { return true; }
        if path.len() < n { return false; }
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n, n == place@.len(), n <= path@.len(), place.ok(),
                place@ == self@.handles[i as int].place(),
                forall|j: int| 0 <= j < k ==> place@[j] == path@[j],
            decreases n - k,
        {
            if place.get(k) != path[k] {
                assert(path@.subrange(0, n as int)[k as int] == path@[k as int]);
                assert(path@[k as int] != place@[k as int]);
                return false;
            }
            k += 1;
        }
        assert(path@.subrange(0, n as int) =~= place@);
        if path.len() == n {
            assert(path@ =~= place@);
            return true;
        }
        path[n] == SLASH
    }

    /// The complete path for what somebody calls `path`, who has the handle at place `i`. By
    /// `theorem_never_wider`, every handle above that one allows it.
    pub fn resolve(&self, i: usize, path: &[u8]) -> (r: Option<Path>)
        requires inv(self@), i < SIZE, self@.handles[i as int].live(),
        ensures
            r matches Some(p) ==> p.ok() && p@.len() <= LONGEST && p@ == join(self@.handles[i as int].place(), path@)
                && within(self@.handles[i as int].place(), p@) && is_plain(p@),
            r is None ==> !is_plain(path@) || join(self@.handles[i as int].place(), path@).len() > LONGEST,
    {
        let start = self.handles[i].path;
        proof {
            assert(self@.handles[i as int].live());
            lemma_join(start@, path@);
        }
        assert(start.ok()) by { assert(self@.handles[i as int].has_good_path()); }
        assert(join(start@, path@).len() == if start@.len() == 0 { path@.len() } else if path@.len() == 0 { start@.len() }
            else { start@.len() + 1 + path@.len() });
        if !check_plain(path) || path.len() > LONGEST { return None; }
        let mut p = start;
        if path.len() == 0 { return Some(p); }
        if p.len() > 0 {
            if LONGEST - p.len() < 1 + path.len() { return None; }
            p.push(SLASH);
        }
        let ghost before = p@;
        let mut k: usize = 0;
        while k < path.len()
            invariant
                p.ok(), k <= path@.len(), before.len() + path@.len() <= LONGEST,
                p@ == before + path@.subrange(0, k as int),
            decreases path.len() - k,
        {
            p.push(path[k]);
            assert(path@.subrange(0, k + 1) =~= path@.subrange(0, k as int).push(path@[k as int]));
            assert(p@ =~= before + path@.subrange(0, k + 1));
            k += 1;
        }
        assert(path@.subrange(0, k as int) =~= path@);
        assert(p@ =~= join(start@, path@));
        Some(p)
    }

    /// Make a narrower handle from the one at place `i`: for this path, seen from there.
    /// Returns its number, or `None` if there are too many, or the path makes no sense, or it
    /// would allow changes when the one above does not.
    pub fn derive(&mut self, i: usize, path: &[u8], may_change: bool, may_share: bool) -> (r: Option<u64>)
        requires inv(old(self)@), i < SIZE, old(self)@.handles[i as int].live(),
        ensures
            inv(final(self)@),
            match r {
                None => final(self)@ == old(self)@,
                Some(badge) => {
                    let j = badge as int % SIZE as int;
                    let new = final(self)@.handles[j];
                    &&& !old(self)@.handles[j].live()
                    &&& final(self)@.handles == old(self)@.handles.update(j, new)
                    &&& final(self).is_at(badge, j) && new.above() == i && badge < 0x8000_0000_0000_0000
                    &&& new.changes() ==> old(self)@.handles[i as int].changes()
                    &&& new.place() == join(old(self)@.handles[i as int].place(), path@)
                    &&& new.changes() == may_change && new.shares() == may_share
                    &&& old(self)@.handles[i as int].shares()
                    // Nobody has ever had this number.
                    &&& new.serial() == old(self)@.next && final(self)@.next == old(self)@.next + 1
                },
            },
    {
        if may_change && !self.handles[i].may_change || !self.handles[i].may_share { return None; }
        if self.next >= 0x1_0000_0000_0000 { return None; }
        let Some(p) = self.resolve(i, path) else { return None; };
        let mut j: usize = 0;
        while j < SIZE && self.handles[j].is_live
            invariant
                inv(self@), self@ == old(self)@, j <= SIZE,
            decreases SIZE - j,
        {
            j += 1;
        }
        if j == SIZE { return None; }
        let badge = self.next * SIZE as u64 + j as u64;
        assert(badge as int / SIZE as int == self.next && badge as int % SIZE as int == j)
            by (nonlinear_arith)
            requires badge as int == self.next * SIZE + j, 0 <= j < SIZE;
        let new = Handle { is_live: true, badge, parent: i, path: p, may_change, may_share };
        self.handles[j] = new;
        self.next = self.next + 1;
        assert(self@.handles =~= old(self)@.handles.update(j as int, new));
        proof {
            assert forall|k: int| 0 <= k < SIZE && (#[trigger] self@.handles[k]).live() implies {
                let h = self@.handles[k];
                &&& h.number() == h.serial() * SIZE + k && 0 <= h.serial() < self@.next
                &&& is_plain(h.place()) && h.has_good_path()
                &&& k != ROOT ==> 0 <= h.above() < SIZE
                        && is_narrower(h, self@.handles[h.above()])
            } by {
                if k != j { assert(self@.handles[k] == old(self)@.handles[k]); }
            }
        }
        Some(badge)
    }

    /// Is the handle at place `i` derived from the one at `a`, or the same?
    fn check_from(&self, i: usize, a: usize) -> (b: bool)
        requires inv(self@), i < SIZE, self@.handles[i as int].live(),
        ensures b == is_from(self@, i as int, a as int),
    {
        let mut k = i;
        while k != a && k != ROOT
            invariant
                inv(self@), k < SIZE, self@.handles[k as int].live(),
                is_from(self@, i as int, a as int) == is_from(self@, k as int, a as int),
            decreases self@.handles[k as int].serial(),
        {
            assert(is_narrower(self@.handles[k as int], self@.handles[self@.handles[k as int].above()]));
            k = self.handles[k].parent;
        }
        k == a
    }

    /// Mark all that were derived from the one at place `a`, and that one too.
    fn mark(&self, a: usize, gone: &mut [bool; SIZE])
        requires inv(self@), a < SIZE, self@.handles.len() == SIZE,
        ensures forall|m: int| 0 <= m < SIZE ==> #[trigger] final(gone)@[m]
            == (self@.handles[m].live() && is_from(self@, m, a as int)),
    {
        // Otherwise, the solver goes from each handle to the one above, and so on.
        hide(inv);
        hide(is_from);
        let mut k: usize = 0;
        while k < SIZE
            invariant
                k <= SIZE, a < SIZE, inv(self@), self@.handles.len() == SIZE,
                forall|m: int| 0 <= m < k ==> #[trigger] gone@[m]
                    == (self@.handles[m].live() && is_from(self@, m, a as int)),
            decreases SIZE - k,
        {
            gone[k] = self.handles[k].is_live && self.check_from(k, a);
            k += 1;
        }
    }

    /// Whoever has the handle at place `by` ends the one at place `a`, and all that were
    /// derived from that. Only those above can do this. Sets `gone` for all that have ended.
    pub fn withdraw(&mut self, by: usize, a: usize, gone: &mut [bool; SIZE]) -> (ok: bool)
        requires
            inv(old(self)@), by < SIZE, a < SIZE, old(self)@.handles[by as int].live(),
            old(self)@.handles[a as int].live(),
        ensures
            inv(final(self)@), final(self)@.next == old(self)@.next,
            ok == (a != by && is_from(old(self)@, a as int, by as int)),
            !ok ==> final(self)@ == old(self)@,
            ok ==> forall|k: int| 0 <= k < SIZE ==> {
                let ends = old(self)@.handles[k].live() && is_from(old(self)@, k, a as int);
                &&& #[trigger] final(gone)@[k] == ends
                &&& final(self)@.handles[k].live() == (old(self)@.handles[k].live() && !ends)
                &&& !ends ==> final(self)@.handles[k] == old(self)@.handles[k]
            },
    {
        if a == by || !self.check_from(a, by) { return false; }
        // First find them all, as long as everything is there.
        self.mark(a, gone);
        let ghost before = self@;
        let mut k: usize = 0;
        while k < SIZE
            invariant
                k <= SIZE, before == old(self)@, self@.next == before.next,
                self@.handles.len() == SIZE, before.handles.len() == SIZE,
                forall|m: int| 0 <= m < SIZE ==> #[trigger] gone@[m]
                    == (before.handles[m].live() && is_from(before, m, a as int)),
                forall|m: int| 0 <= m < SIZE ==>
                    (#[trigger] self@.handles[m]) == before.handles[m]
                        || m < k && gone@[m] && !self@.handles[m].live(),
                forall|m: int| 0 <= m < k && gone@[m] ==> !(#[trigger] self@.handles[m]).live(),
            decreases SIZE - k,
        {
            if gone[k] { self.handles[k] = Handle::nothing(); }
            k += 1;
        }
        proof { lemma_withdrawn(before, self@, by as int, a as int, gone@); }
        true
    }
}

// -------------------------------------------------------------- 4. Proofs

proof fn lemma_within(p: Seq<u8>, q: Seq<u8>, r: Seq<u8>)
    requires within(p, q), within(q, r),
    ensures within(p, r),
{
    if p.len() > 0 && q != p && r != q {
        assert(r.subrange(0, p.len() as int) =~= q.subrange(0, p.len() as int)) by {
            assert forall|i: int| 0 <= i < p.len() implies r[i] == q[i] by {
                assert(r.subrange(0, q.len() as int)[i] == r[i]);
            }
        }
        assert(r.subrange(0, q.len() as int)[p.len() as int] == r[p.len() as int]);
    }
}

proof fn lemma_join(a: Seq<u8>, b: Seq<u8>)
    ensures
        within(a, join(a, b)), is_plain(a) && is_plain(b) ==> is_plain(join(a, b)),
{
    let j = join(a, b);
    if a.len() > 0 && b.len() > 0 {
        assert(j.subrange(0, a.len() as int) =~= a);
        let n = a.len() as int + 1;
        if is_plain(a) && is_plain(b) {
            assert forall|i: int| 0 <= i < j.len() implies !#[trigger] dots_at(j, i) by {
                if i < a.len() {
                    assert(!dots_at(a, i));
                    assert forall|k: int| 0 <= k <= a.len() implies ends_at(j, k) == ends_at(a, k) by {}
                } else if i >= n {
                    assert(!dots_at(b, i - n));
                    assert forall|k: int| 0 <= k <= b.len() implies ends_at(j, n + k) == ends_at(b, k) by {}
                }
            }
        }
    }
}

/// Without these, everything still fits together: the one above each is still there.
proof fn lemma_withdrawn(before: State, after: State, by: int, a: int, gone: Seq<bool>)
    requires
        inv(before), 0 <= a < SIZE, 0 <= by < SIZE, a != by, before.handles[a].live(),
        is_from(before, a, by), after.next == before.next, after.handles.len() == SIZE,
        before.handles[by].live(),
        forall|m: int| 0 <= m < SIZE ==> #[trigger] gone[m]
            == (before.handles[m].live() && is_from(before, m, a)),
        forall|m: int| 0 <= m < SIZE ==> (#[trigger] after.handles[m]) == before.handles[m]
            || gone[m] && !after.handles[m].live(),
        forall|m: int| 0 <= m < SIZE && gone[m] ==> !(#[trigger] after.handles[m]).live(),
    ensures inv(after),
{
    // The root stays, as only those above can withdraw something, and nobody is above it.
    assert(a != ROOT);
    assert(!gone[ROOT as int]);
    assert forall|i: int| 0 <= i < SIZE && (#[trigger] after.handles[i]).live() implies {
        let h = after.handles[i];
        &&& h.number() == h.serial() * SIZE + i && 0 <= h.serial() < after.next
        &&& is_plain(h.place()) && h.has_good_path()
        &&& i != ROOT ==> 0 <= h.above() < SIZE && is_narrower(h, after.handles[h.above()])
    } by {
        assert(!gone[i] && before.handles[i].live());
        if i != ROOT {
            let p = before.handles[i].above();
            assert(is_narrower(before.handles[i], before.handles[p]));
            assert(!gone[p]);
            assert(after.handles[p] == before.handles[p]);
        }
    }
}

} // verus!
