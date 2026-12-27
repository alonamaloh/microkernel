//! The slots for capabilities, of all threads. They are in one large table. Every thread
//! has a segment of it, which can be large or small, or empty.

use crate::ipc::{Cap, Object};
use crate::rings::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

/// Marks slots that no thread has.
pub const NOBODY: usize = usize::MAX;

/// These slots in the table are the ones of some thread: its slot 0 is number `first`.
#[derive(Clone, Copy)]
#[verifier::ext_equal]
pub struct Segment {
    pub first: usize,
    pub count: usize,
}

pub struct CapTable {
    pub cells: &'static mut [Option<Cap>],
    pub holders: &'static mut [usize],  // whose slot this is
    pub segments: &'static mut [Segment],  // one for each thread
    /// The slots with capabilities for the same object form a ring.
    pub rings: Rings<Object>,
}

pub open spec fn key_of(c: Option<Cap>) -> Option<Object> {
    match c { Some(c) => Some(c.object), None => None }
}

pub open spec fn with_cap(caps: Seq<Seq<Option<Cap>>>, t: int, i: int, new: Option<Cap>)
    -> Seq<Seq<Option<Cap>>> { caps.update(t, caps[t].update(i, new)) }

pub open spec fn within(s: Segment, x: int) -> bool { s.first <= x < s.first + s.count }

impl CapTable {
    /// What slot `i` of thread `t` contains. Slots that do not exist are empty.
    pub open spec fn cell(self, t: int, i: int) -> Option<Cap> {
        if i < self.segments@[t].count { self.cells@[self.segments@[t].first + i] } else { None }
    }

    pub open spec fn caps(self) -> Seq<Seq<Option<Cap>>> {
        Seq::new(threads() as nat, |t: int| Seq::new(slots() as nat, |i: int| self.cell(t, i)))
    }

    pub open spec fn number(self, t: int, i: int) -> int { self.segments@[t].first + i }

    pub open spec fn segs(self) -> Seq<Segment> { self.segments@ }

    pub open spec fn ring_len(self, o: Object) -> nat { self.rings.ring(o).len() }

    #[verifier::opaque]
    pub open spec fn inv(self) -> bool {
        &&& self.cells@.len() == slots() && self.holders@.len() == slots()
        &&& self.segments@.len() == threads()
        &&& self.rings.wf() && self.rings.size() == slots() && self.rings.keys@.len() == slots()
        &&& forall|x: int| 0 <= x < slots() ==>
                #[trigger] self.rings.keys@[x] == key_of(self.cells@[x])
        // Segments and holders say the same. So no two threads share a slot.
        &&& forall|t: int| 0 <= t < threads() ==>
                (#[trigger] self.segments@[t]).first + self.segments@[t].count <= slots()
        &&& forall|x: int, t: int| 0 <= x < slots() && 0 <= t < threads()
                && within(#[trigger] self.segments@[t], x) ==> #[trigger] self.holders@[x] == t
        &&& forall|x: int| 0 <= x < slots() && (#[trigger] self.holders@[x]) != NOBODY ==>
                self.holders@[x] < threads() && within(self.segments@[self.holders@[x] as int], x)
        &&& forall|x: int| 0 <= x < slots() && #[trigger] self.holders@[x] == NOBODY ==>
                self.cells@[x] is None
    }

    /// The tables may contain anything: this clears them. Nobody has any slots yet.
    pub fn new(cells: &'static mut [Option<Cap>], holders: &'static mut [usize],
        segments: &'static mut [Segment], next: &'static mut [usize], prev: &'static mut [usize])
        -> (r: CapTable)
        requires
            old(cells)@.len() == slots(), old(holders)@.len() == slots(),
            old(segments)@.len() == threads(),
            old(next)@.len() == slots(), old(prev)@.len() == slots(),
        ensures
            r.inv(), r.segs().len() == threads(),
            forall|t: int| 0 <= t < threads() ==>
                #[trigger] r.segments@[t] == (Segment { first: 0, count: 0 }),
    {
        let n = cells.len();
        let mut x: usize = 0;
        while x < n
            invariant
                x <= n, n == slots(), cells@.len() == n, holders@.len() == n,
                forall|y: int| 0 <= y < x ==>
                    (#[trigger] cells@[y]) is None && holders@[y] == NOBODY,
            decreases n - x,
        {
            cells[x] = None;
            holders[x] = NOBODY;
            x += 1;
        }
        let m = segments.len();
        let mut t: usize = 0;
        while t < m
            invariant
                t <= m, m == threads(), segments@.len() == m,
                forall|u: int| 0 <= u < t ==>
                    #[trigger] segments@[u] == (Segment { first: 0, count: 0 }),
            decreases m - t,
        {
            segments[t] = Segment { first: 0, count: 0 };
            t += 1;
        }
        let r = CapTable { cells, holders, segments, rings: Rings::empty(next, prev) };
        proof {
            assert forall|x: int| 0 <= x < slots() implies
                #[trigger] r.rings.keys@[x] == key_of(r.cells@[x]) by {
                assert(r.cells@[x] is None);
            }
            assert(r.cells@.len() == slots() && r.holders@.len() == slots());
            assert(r.segments@.len() == threads());
            assert(r.rings.wf() && r.rings.size() == slots() && r.rings.keys@.len() == slots());
            assert forall|x: int| 0 <= x < slots() implies #[trigger] r.holders@[x] == NOBODY
                && r.cells@[x] is None by { assert(r.cells@[x] is None); }
            assert forall|t: int, x: int| 0 <= t < threads() implies
                !#[trigger] within(r.segments@[t], x) by {}
            reveal(CapTable::inv);
        }
        r
    }

    pub fn count(&self, t: usize) -> (n: usize)
        requires self.inv(), t < threads(),
        ensures n == self.segs()[t as int].count, n <= slots(),
    {
        proof { reveal(CapTable::inv); }
        self.segments[t].count
    }

    pub fn segment(&self, t: usize) -> (s: Segment)
        requires self.inv(), t < threads(),
        ensures s == self.segs()[t as int], s.first + s.count <= slots(),
    {
        proof { reveal(CapTable::inv); }
        self.segments[t]
    }

    pub fn get(&self, t: usize, i: usize) -> (c: Option<Cap>)
        requires self.inv(), t < threads(),
        ensures
            i < slots() ==> c == self.caps()[t as int][i as int],
            c is Some ==> i < slots() && i < self.segs()[t as int].count,
    {
        proof { reveal(CapTable::inv); }
        let s = self.segments[t];
        if i < s.count { self.cells[s.first + i] } else { None }
    }

    /// Where a slot that exists is in the table, and that it is in no other segment.
    spec fn is_at(self, t: int, i: int) -> bool {
        let x = self.segments@[t].first + i;
        &&& 0 <= x < slots() && i < slots() && self.cells@.len() == slots()
        &&& self.caps()[t][i] == self.cells@[x]
        &&& self.rings.keys@[x] == key_of(self.cells@[x])
        &&& self.holders@[x] == t && self.rings.wf() && self.rings.size() == slots()
        &&& forall|u: int, j: int| 0 <= u < threads() && 0 <= j < self.segments@[u].count
                && !(u == t && i == j) ==> #[trigger] self.number(u, j) != x
    }

    proof fn lemma_place(self, t: int, i: int)
        requires self.inv(), 0 <= t < threads(), 0 <= i < self.segments@[t].count,
        ensures self.is_at(t, i),
    {
        reveal(CapTable::inv);
        let x = self.segments@[t].first + i;
        assert(within(self.segments@[t], x) && self.holders@[x] == t);
        assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < self.segments@[u].count
            && !(u == t && i == j) implies #[trigger] self.number(u, j) != x by {
            if self.number(u, j) == x {
                assert(within(self.segments@[u], x));
                assert(self.holders@[x] == u);
            }
        }
    }

    /// One slot has changed, and its ring with it.
    proof fn lemma_changed(self, o: Self, t: int, i: int, new: Option<Cap>)
        requires
            o.inv(), 0 <= t < threads(), 0 <= i < o.segments@[t].count,
            self.segments@ == o.segments@, self.holders@ == o.holders@,
            self.cells@ == o.cells@.update(o.segments@[t].first + i, new),
            self.rings.wf(), self.rings.size() == o.rings.size(),
            self.rings.keys@ == o.rings.keys@.update(o.segments@[t].first + i, key_of(new)),
        ensures self.inv(), self.caps() == with_cap(o.caps(), t, i, new),
    {
        o.lemma_place(t, i);
        assert(self.inv()) by { reveal(CapTable::inv); }
        let (a, b) = (self.caps(), with_cap(o.caps(), t, i, new));
        assert forall|u: int| 0 <= u < threads() implies #[trigger] a[u] == b[u] by {
            assert forall|j: int| 0 <= j < slots() implies #[trigger] a[u][j] == b[u][j] by {
                assert(a[u][j] == self.cell(u, j) && o.caps()[u][j] == o.cell(u, j));
                if u == t && j == i {
                    assert(self.cells@[o.number(t, i)] == new);
                } else if j < o.segments@[u].count {
                    o.lemma_place(u, j);
                    assert(o.number(u, j) != o.number(t, i));
                }
            }
            assert(a[u] =~= b[u]);
        }
        assert(a =~= b);
    }

    /// Change what may be done with an object, but not the object.
    pub fn set(&mut self, t: usize, i: usize, new: Option<Cap>)
        requires
            old(self).inv(), t < threads(), i < slots(),
            old(self).caps()[t as int][i as int] is Some,
            key_of(new) == key_of(old(self).caps()[t as int][i as int]),
        ensures
            final(self).inv(), final(self).segments@ == old(self).segments@,
            final(self).caps() == with_cap(old(self).caps(), t as int, i as int, new),
            forall|o: Object| #[trigger] final(self).ring_len(o) == old(self).ring_len(o),
    {
        proof {
            self.lemma_place(t as int, i as int);
            reveal(CapTable::inv);
        }
        let x = self.segments[t].first + i;
        self.cells[x] = new;
        proof {
            assert(self.rings.keys@ =~= old(self).rings.keys@.update(x as int, key_of(new)));
            self.lemma_changed(*old(self), t as int, i as int, new);
        }
    }

    /// Empty a slot.
    pub fn take(&mut self, t: usize, i: usize)
        requires
            old(self).inv(), t < threads(), i < slots(),
            old(self).caps()[t as int][i as int] is Some,
        ensures
            final(self).inv(), final(self).segments@ == old(self).segments@,
            final(self).caps() == with_cap(old(self).caps(), t as int, i as int, None),
            ({
                let o = old(self).caps()[t as int][i as int].unwrap().object;
                final(self).ring_len(o) + 1 == old(self).ring_len(o)
            }),
    {
        proof {
            self.lemma_place(t as int, i as int);
            reveal(CapTable::inv);
        }
        let x = self.segments[t].first + i;
        self.rings.remove(x, Ghost(self.cells@[x as int].unwrap().object));
        self.cells[x] = None;
        proof { self.lemma_changed(*old(self), t as int, i as int, None); }
    }

    /// Fill an empty slot with a capability for something that no other slot has.
    pub fn put_first(&mut self, t: usize, i: usize, c: Cap)
        requires
            old(self).inv(), t < threads(), i < old(self).segments@[t as int].count,
            old(self).caps()[t as int][i as int] is None,
            forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
                key_of(#[trigger] old(self).caps()[u][j]) != Some(c.object),
        ensures
            final(self).inv(), final(self).segments@ == old(self).segments@,
            final(self).caps() == with_cap(old(self).caps(), t as int, i as int, Some(c)),
    {
        proof {
            self.lemma_place(t as int, i as int);
            reveal(CapTable::inv);
            assert forall|y: int| 0 <= y < slots() implies
                #[trigger] self.rings.keys@[y] != Some(c.object) by {
                if self.cells@[y] is Some {
                    let u = self.holders@[y] as int;
                    assert(within(self.segments@[u], y));
                    let j = y - self.segments@[u].first;
                    assert(self.caps()[u][j] == self.cells@[y]);
                }
            }
        }
        let x = self.segments[t].first + i;
        self.rings.add_alone(x, Ghost(c.object));
        self.cells[x] = Some(c);
        proof { self.lemma_changed(*old(self), t as int, i as int, Some(c)); }
    }

    /// Fill an empty slot with a capability for the same object as slot `j` of thread `u`.
    pub fn put_beside(&mut self, t: usize, i: usize, u: usize, j: usize, c: Cap)
        requires
            old(self).inv(), t < threads(), i < old(self).segments@[t as int].count,
            old(self).caps()[t as int][i as int] is None, u < threads(), j < slots(),
            key_of(old(self).caps()[u as int][j as int]) == Some(c.object),
        ensures
            final(self).inv(), final(self).segments@ == old(self).segments@,
            final(self).caps() == with_cap(old(self).caps(), t as int, i as int, Some(c)),
    {
        proof {
            self.lemma_place(t as int, i as int);
            self.lemma_place(u as int, j as int);
            reveal(CapTable::inv);
        }
        let (x, y) = (self.segments[t].first + i, self.segments[u].first + j);
        self.rings.add_after(x, y, Ghost(c.object));
        self.cells[x] = Some(c);
        proof { self.lemma_changed(*old(self), t as int, i as int, Some(c)); }
    }

    /// The next slot with a capability for the same object. If that is this slot itself,
    /// then there is no other.
    pub fn next(&self, t: usize, i: usize) -> (r: (usize, usize))
        requires
            self.inv(), t < threads(), i < slots(), self.caps()[t as int][i as int] is Some,
        ensures ({
            let o = key_of(self.caps()[t as int][i as int]);
            &&& r.0 < threads() && r.1 < slots()
            &&& key_of(self.caps()[r.0 as int][r.1 as int]) == o
            &&& r == (t, i) ==> forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots()
                    && key_of(#[trigger] self.caps()[u][j]) == o ==> u == t && j == i
        }),
    {
        proof {
            self.lemma_place(t as int, i as int);
            reveal(CapTable::inv);
        }
        let ghost o = self.caps()[t as int][i as int].unwrap().object;
        let x = self.segments[t].first + i;
        proof { self.rings.lemma_members(o); }
        let ghost q = self.rings.ring(o);
        let ghost k = q.index_of(x);
        assert(0 <= k < q.len() && q[k] == x);
        let y = self.rings.next(x, Ghost(o), Ghost(k));
        assert(self.cells@[y as int] is Some);
        let u = self.holders[y];
        assert(within(self.segments@[u as int], y as int));
        let j = y - self.segments[u].first;
        assert(self.caps()[u as int][j as int] == self.cells@[y as int]);
        proof {
            if (u, j) == (t, i) {
                assert(x == y);
                assert(q.len() == 1) by { assert(q[after(k, q.len() as int)] == q[k]); }
                assert forall|v: int, l: int| 0 <= v < threads() && 0 <= l < slots()
                    && key_of(#[trigger] self.caps()[v][l]) == Some(o) implies v == t && l == i by {
                    self.lemma_place(v, l);
                    let z = self.segments@[v].first + l;
                    assert(q.contains(z as usize));
                }
            }
        }
        (u, j)
    }

    /// Any slot with a capability for this object. This looks at the whole table.
    pub fn find(&self, o: Object) -> (r: Option<(usize, usize)>)
        requires self.inv(),
        ensures match r {
            Some((u, j)) => u < threads() && j < slots()
                && key_of(self.caps()[u as int][j as int]) == Some(o),
            None => forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
                key_of(#[trigger] self.caps()[u][j]) != Some(o),
        },
    {
        proof { reveal(CapTable::inv); }
        let mut x: usize = 0;
        while x < self.cells.len()
            invariant
                self.inv(), x <= slots(), self.cells@.len() == slots(),
                self.holders@.len() == slots(), self.segments@.len() == threads(),
                forall|y: int| 0 <= y < x ==> key_of(#[trigger] self.cells@[y]) != Some(o),
            decreases slots() - x,
        {
            if let Some(c) = self.cells[x] {
                if crate::ipc::is_equal_object(c.object, o) {
                    proof { reveal(CapTable::inv); }
                    let u = self.holders[x];
                    assert(within(self.segments@[u as int], x as int));
                    let j = x - self.segments[u].first;
                    assert(self.caps()[u as int][j as int] == self.cells@[x as int]);
                    return Some((u, j));
                }
            }
            x += 1;
        }
        proof {
            assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() implies
                key_of(#[trigger] self.caps()[u][j]) != Some(o) by {
                if j < self.segments@[u].count { self.lemma_place(u, j); }
            }
        }
        None
    }

    /// Does no thread have any of these slots?
    pub open spec fn is_free(segments: Seq<Segment>, s: Segment) -> bool {
        forall|u: int, x: int| 0 <= u < threads() && within(s, x) ==>
            !#[trigger] within(segments[u], x)
    }

    /// Give thread `t` the `n` slots that come after the ones it has. If it has none, it
    /// gets the ones from `first`. This fails if some belong to somebody.
    pub fn grow(&mut self, t: usize, first: usize, n: usize) -> (ok: bool)
        requires
            old(self).inv(), t < threads(),
            old(self).segments@[t as int].count == 0 || old(self).segments@[t as int].first == first,
            first + old(self).segments@[t as int].count + n <= slots(),
        ensures
            final(self).inv(), final(self).caps() == old(self).caps(),
            ({
                let have = old(self).segments@[t as int].count;
                let more = Segment { first: (first + have) as usize, count: n };
                &&& ok == Self::is_free(old(self).segments@, more)
                &&& final(self).segments@ == (if ok {
                        old(self).segments@.update(
                            t as int, Segment { first, count: (have + n) as usize })
                    } else { old(self).segments@ })
            }),
    {
        proof { reveal(CapTable::inv); }
        let have = self.segments[t].count;
        let s = Segment { first: first + have, count: n };
        let ghost more = Segment { first: (first + have) as usize, count: n };
        let mut x = s.first;
        while x < s.first + s.count
            invariant
                self.inv(), s.first <= x <= s.first + s.count <= slots(),
                self.holders@.len() == slots(), *self == *old(self), more == s,
                more == (Segment {
                    first: (first + old(self).segments@[t as int].count) as usize, count: n,
                }),
                forall|y: int| s.first <= y < x ==> #[trigger] self.holders@[y] == NOBODY,
            decreases s.first + s.count - x,
        {
            if self.holders[x] != NOBODY {
                proof {
                    reveal(CapTable::inv);
                    assert(within(s, x as int)
                        && within(self.segments@[self.holders@[x as int] as int], x as int));
                    let u = self.holders@[x as int] as int;
                    assert(0 <= u < threads());
                    assert(more.first == s.first && more.count == s.count);
                    assert(within(more, x as int) && within(self.segments@[u], x as int));
                    assert(!Self::is_free(self.segments@, more));
                    assert(self.segments@ == old(self).segments@);
                }
                return false;
            }
            x += 1;
        }
        proof {
            reveal(CapTable::inv);
            assert forall|u: int, x: int| 0 <= u < threads() && within(s, x) implies
                !#[trigger] within(self.segments@[u], x) by {
                assert(self.holders@[x] == NOBODY);
            }
        }
        let mut x = s.first;
        while x < s.first + s.count
            invariant
                s.first <= x <= s.first + s.count <= slots(), self.holders@.len() == slots(),
                self.segments == old(self).segments, self.cells == old(self).cells,
                self.rings == old(self).rings,
                forall|y: int| 0 <= y < slots() ==> #[trigger] self.holders@[y] == (
                    if s.first <= y < x { t } else { old(self).holders@[y] }),
            decreases s.first + s.count - x,
        {
            self.holders[x] = t;
            x += 1;
        }
        let new = Segment { first, count: have + n };
        self.segments[t] = new;
        proof { self.lemma_resized(*old(self), t as int, new); }
        true
    }

    /// Are the last `n` slots of this thread empty?
    pub fn are_last_empty(&self, t: usize, n: usize) -> (b: bool)
        requires self.inv(), t < threads(), n <= self.segs()[t as int].count,
        ensures
            b == forall|i: int| self.segs()[t as int].count - n <= i < slots() ==>
                (#[trigger] self.caps()[t as int][i]) is None,
    {
        let count = self.count(t);
        let mut i = count - n;
        while i < count
            invariant
                self.inv(), t < threads(), n <= count, count - n <= i <= count,
                count == self.segs()[t as int].count, count <= slots(),
                forall|j: int| count - n <= j < i ==> (#[trigger] self.caps()[t as int][j]) is None,
            decreases count - i,
        {
            if self.get(t, i).is_some() {
                assert(self.caps()[t as int][i as int] is Some);
                return false;
            }
            i += 1;
        }
        true
    }

    /// Take away the last `n` slots of a thread. They have to be empty.
    pub fn shrink(&mut self, t: usize, n: usize)
        requires
            old(self).inv(), t < threads(), n <= old(self).segments@[t as int].count,
            forall|i: int| old(self).segments@[t as int].count - n <= i < slots() ==>
                (#[trigger] old(self).caps()[t as int][i]) is None,
        ensures
            final(self).inv(), final(self).caps() == old(self).caps(),
            final(self).segments@ == old(self).segments@.update(t as int, Segment {
                count: (old(self).segments@[t as int].count - n) as usize,
                ..old(self).segments@[t as int]
            }),
    {
        proof { reveal(CapTable::inv); }
        let s = self.segments[t];
        let start = s.first + (s.count - n);
        let mut x = start;
        while x < s.first + s.count
            invariant
                start <= x <= s.first + s.count <= slots(), self.holders@.len() == slots(),
                self.segments == old(self).segments, self.cells == old(self).cells,
                self.rings == old(self).rings,
                forall|y: int| 0 <= y < slots() ==> #[trigger] self.holders@[y] == (
                    if start <= y < x { NOBODY } else { old(self).holders@[y] }),
            decreases s.first + s.count - x,
        {
            self.holders[x] = NOBODY;
            x += 1;
        }
        let new = Segment { first: s.first, count: s.count - n };
        self.segments[t] = new;
        proof {
            assert forall|x: int| within(s, x) && !within(new, x) implies
                (#[trigger] self.cells@[x]) is None by {
                assert(old(self).caps()[t as int][x - s.first] == old(self).cells@[x]);
            }
            self.lemma_resized(*old(self), t as int, new);
        }
    }

    /// Thread `t` has more slots now, or fewer. The ones that it got or lost are empty.
    proof fn lemma_resized(self, o: Self, t: int, s: Segment)
        requires
            o.inv(), 0 <= t < threads(), s.first + s.count <= slots(),
            s.first == o.segments@[t].first || o.segments@[t].count == 0,
            self.cells@ == o.cells@, self.rings == o.rings,
            self.segments@ == o.segments@.update(t, s), self.holders@.len() == slots(),
            forall|x: int| 0 <= x < slots() ==> #[trigger] self.holders@[x] == (
                if within(s, x) { t as usize }
                else if within(o.segments@[t], x) { NOBODY } else { o.holders@[x] }),
            forall|x: int| within(s, x) && !within(o.segments@[t], x) ==>
                #[trigger] o.holders@[x] == NOBODY,
            forall|x: int| within(o.segments@[t], x) && !within(s, x) ==>
                (#[trigger] o.cells@[x]) is None,
        ensures self.inv(), self.caps() == o.caps(),
    {
        reveal(CapTable::inv);
        let b = o.segments@[t];
        assert forall|x: int, u: int| 0 <= x < slots() && 0 <= u < threads()
            && within(#[trigger] self.segments@[u], x) implies #[trigger] self.holders@[x] == u by {
            if u != t { assert(o.holders@[x] == u); }
        }
        assert forall|u: int| 0 <= u < threads() implies
            #[trigger] self.caps()[u] == o.caps()[u] by {
            assert forall|i: int| 0 <= i < slots() implies
                #[trigger] self.caps()[u][i] == o.caps()[u][i] by {
                if u == t {
                    if b.count <= i < s.count { assert(o.holders@[s.first + i] == NOBODY); }
                    if s.count <= i < b.count { assert(o.cells@[b.first + i] is None); }
                }
            }
            assert(self.caps()[u] =~= o.caps()[u]);
        }
        assert(self.caps() =~= o.caps());
    }
}

} // verus!
