//! Keeps blocks of a disk in memory. Reading them again is fast then, and writing can wait: when
//! `flush` comes, blocks that are next to each other go to the disk together.
//!
//! For everything above, this is a disk like any other. What is proved: every state that the real
//! disk goes through is *covered* by one that this disk has gone through, at the same time or just
//! before: a power failure cannot leave anything there that could not have been left here. So all
//! that `volume` says about power failures is true for the real disk: see `theorem_real_disk`.

use alloc::vec::Vec;
use crate::disk::*;
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::volume::is_safe_for;
use crate::Tree as Files;
use vstd::prelude::*;

verus! {

/// A place for one block. Block `b` can only be at place `b % N`.
pub struct Slot {
    pub block: u64,
    pub is_full: bool,
    /// Does the disk not have this yet?
    pub is_new: bool,
    pub data: [u8; BLOCK],
}

pub struct Cached<D: Runs> {
    pub inner: D,
    pub slots: Vec<Slot>,
    pub size: u64,
    /// The history that everybody above sees.
    pub seen: Ghost<Seq<Disk>>,
    /// The state of the real disk where we began, and for each one since then, the number of a
    /// state in `seen` that covers it.
    pub base: Ghost<int>,
    pub cover: Ghost<Seq<int>>,
}

/// Whatever can be left of `below`, can be left of `d` too.
pub open spec fn covers(d: Disk, below: Disk) -> bool {
    d.now.len() == below.now.len() && d.maybe.len() == d.now.len() && below.maybe.len() == d.now.len()
        && forall|b: int, c: Block| 0 <= b < d.now.len() && #[trigger] below.maybe[b].contains(c) ==> d.maybe[b].contains(c)
}

/// Which slot is for block `b`?
pub open spec fn place(b: int, n: nat) -> int { b % n as int }

/// The most blocks that we write with one request.
const LONGEST_RUN: usize = 64;

impl<D: Runs> Cached<D> {
    pub open spec fn real(self) -> Disk { self.inner.history().last() }

    pub open spec fn slot(self, b: int) -> Slot { self.slots@[place(b, self.slots@.len())] }

    pub open spec fn holds(self, b: int) -> bool { self.slot(b).is_full && self.slot(b).block == b }

    /// What block `b` has.
    pub open spec fn has(self, b: int) -> Block { if self.holds(b) { self.slot(b).data@ } else { self.real().now[b] } }

    pub open spec fn cover_ok(self) -> bool {
        let (h, c, base) = (self.inner.history(), self.cover@, self.base@);
        &&& 0 <= base && base + c.len() == h.len()
        &&& forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < self.seen@.len() && covers(self.seen@[c[i]], h[base + i])
        &&& forall|i: int, j: int| 0 <= i <= j < c.len() ==> #[trigger] c[i] <= #[trigger] c[j]
    }

    pub open spec fn slot_ok(self, i: int) -> bool {
        let s = self.slots@[i];
        s.is_full ==> s.block < self.size && place(s.block as int, self.slots@.len()) == i
            && (!s.is_new ==> s.data@ == self.real().now[s.block as int])
    }

    pub open spec fn inv(self) -> bool {
        let d = self.seen@.last();
        &&& self.inner.ok() && self.inner.history().len() > 0 && self.real().ok() && self.seen@.len() > 0 && d.ok()
        &&& self.size == d.now.len() && covers(d, self.real()) && self.slots@.len() > 0
        &&& forall|i: int| 0 <= i < self.slots@.len() ==> #[trigger] self.slot_ok(i)
        &&& forall|b: int| 0 <= b < self.size ==> #[trigger] d.now[b] == self.has(b) && d.maybe[b].contains(d.now[b])
        &&& self.cover_ok()
    }

    pub fn new(disk: D, slots: usize) -> (r: Option<Cached<D>>)
        requires disk.ok(), slots > 0,
        ensures r matches Some(c) ==> c.ok() && c.history() == seq![disk.history().last().flush()],
    {
        let mut inner = disk;
        proof { inner.is_ok(); }
        if !inner.flush() { return None; }
        proof { inner.is_ok(); }
        let size = inner.size();
        let mut all: Vec<Slot> = Vec::with_capacity(slots);
        while all.len() < slots
            invariant forall|i: int| 0 <= i < all@.len() ==> !(#[trigger] all@[i]).is_full, all@.len() <= slots,
            decreases slots - all@.len(),
        {
            all.push(Slot { block: 0, is_full: false, is_new: false, data: [0; BLOCK] });
        }
        let ghost d = inner.history().last();
        let ghost (seen, cover, base) = (seq![d], seq![0int], inner.history().len() - 1);
        let c = Cached { inner, slots: all, size, seen: Ghost(seen), cover: Ghost(cover), base: Ghost(base) };
        proof {
            assert forall|b: int| 0 <= b < size implies #[trigger] d.now[b] == c.has(b) && d.maybe[b].contains(d.now[b]) by {
                lemma_place(b, c.slots@.len());
            }
        }
        Some(c)
    }

    /// Write what is in slot `i` to the disk.
    fn write_out(&mut self, i: usize) -> (done: bool)
        requires old(self).inv(), i < old(self).slots@.len(), old(self).slots@[i as int].is_full, old(self).slots@[i as int].is_new,
        ensures
            final(self).inv(), final(self).seen == old(self).seen, final(self).slots@.len() == old(self).slots@.len(),
            final(self).size == old(self).size, done ==> !final(self).slots@[i as int].is_new,
            final(self).slots@[i as int].block == old(self).slots@[i as int].block,
    {
        let ghost (s0, d) = (*self, self.seen@.last());
        let b = self.slots[i].block;
        proof { self.inner.is_ok(); assert(self.slot_ok(i as int)); }
        let done = self.inner.write(b, &self.slots[i].data);
        self.cover = Ghost(self.cover@.push(self.seen@.len() - 1));
        proof {
            self.inner.is_ok();
            assert(d.now[b as int] == s0.has(b as int));
            assert forall|x: int, c: Block| 0 <= x < d.now.len() && #[trigger] self.real().maybe[x].contains(c) implies d.maybe[x].contains(c) by {
                if x != b || c != d.now[x] { assert(s0.real().maybe[x].contains(c)); }
            }
            lemma_cover_grows(*self, s0);
            assert forall|j: int| 0 <= j < self.slots@.len() implies #[trigger] self.slot_ok(j) by {
                assert(s0.slot_ok(j));
            }
            assert forall|x: int| 0 <= x < self.size implies #[trigger] d.now[x] == self.has(x) && d.maybe[x].contains(d.now[x]) by {
                assert(d.now[x] == s0.has(x));
            }
        }
        if done {
            let ghost s1 = *self;
            self.slots[i].is_new = false;
            proof { lemma_marked(*self, s1, i as int); }
        }
        done
    }

    /// Write all that the disk does not have yet.
    fn write_all_out(&mut self) -> (done: bool)
        requires old(self).inv(),
        ensures
            final(self).inv(), final(self).seen == old(self).seen, final(self).slots@.len() == old(self).slots@.len(),
            final(self).size == old(self).size,
            done ==> forall|i: int| 0 <= i < final(self).slots@.len() ==> !(#[trigger] final(self).slots@[i]).is_full || !final(self).slots@[i].is_new,
    {
        let mut at: usize = 0;
        let count = self.slots.len();
        while at < count
            invariant
                count == self.slots@.len(), self.inv(), self.seen == old(self).seen, self.slots@.len() == old(self).slots@.len(), self.size == old(self).size,
                at <= self.slots@.len(),
                forall|i: int| 0 <= i < at ==> !(#[trigger] self.slots@[i]).is_full || !self.slots@[i].is_new,
            decreases self.slots@.len() - at,
        {
            if !self.slots[at].is_full || !self.slots[at].is_new {
                at += 1;
                continue;
            }
            let (b, mut data, mut n) = (self.slots[at].block, Vec::<u8>::new(), 0usize);
            assert(self.slot_ok(at as int));
            // As many as are next to each other.
            while n < count - at && n < LONGEST_RUN && self.slots[at + n].is_full && self.slots[at + n].is_new
                && self.slots[at + n].block >= b && self.slots[at + n].block - b == n as u64
                invariant
                    count == self.slots@.len(), at < count,
                    self.inv(), at + n <= self.slots@.len(), n <= LONGEST_RUN, data@.len() == BLOCK * n, b < self.size,
                    at < self.slots@.len(), n == 0 ==> self.slots@[at as int].is_full && self.slots@[at as int].is_new && self.slots@[at as int].block == b,
                    forall|j: int| 0 <= j < n ==> is_in_run(self.slots@, at as int, b, data@, j),
                    n > 0 ==> b + n <= self.size,
                decreases LONGEST_RUN - n,
            {
                let ghost before = data@;
                push_block(&mut data, &self.slots[at + n].data);
                proof {
                    assert(self.slot_ok(at + n));
                    assert forall|j: int| 0 <= j < n + 1 implies is_in_run(self.slots@, at as int, b, data@, j) by {
                        if j < n {
                            assert(is_in_run(self.slots@, at as int, b, before, j));
                            assert(block_in(data@, j) =~= block_in(before, j));
                        } else {
                            assert(block_in(data@, j) =~= self.slots@[at + j].data@);
                        }
                    }
                }
                n += 1;
            }
            if n == 0 { return false; }
            let ghost s0 = *self;
            proof { self.inner.is_ok(); assert(data@.len() / BLOCK as nat == n); assert(data@.len() % BLOCK as nat == 0); }
            let done = self.inner.write_run(b, &data);
            self.cover = Ghost(self.cover@.push(self.seen@.len() - 1));
            proof {
                self.inner.is_ok();
                lemma_run_written(*self, s0, at as int, b, data@, n as int, done);
            }
            if !done { return false; }
            let mut j: usize = 0;
            while j < n
                invariant
                    count == self.slots@.len(),
                    self.inv(), self.seen == s0.seen, self.slots@.len() == s0.slots@.len(), self.size == s0.size, at + n <= self.slots@.len(),
                    s0.seen == old(self).seen, s0.slots@.len() == old(self).slots@.len(), s0.size == old(self).size,
                    j <= n, b + n <= self.size,
                    forall|k: int| 0 <= k < n ==> (#[trigger] self.slots@[at + k]).is_full && self.slots@[at + k].block == b + k
                        && self.slots@[at + k].data@ == self.real().now[b + k],
                    forall|i: int| 0 <= i < at + j ==> !(#[trigger] self.slots@[i]).is_full || !self.slots@[i].is_new,
                decreases n - j,
            {
                let ghost s1 = *self;
                assert(self.slots@[at + j].is_full);
                self.slots[at + j].is_new = false;
                proof {
                    lemma_marked(*self, s1, at + j);
                    assert forall|k: int| 0 <= k < n implies (#[trigger] self.slots@[at + k]).is_full && self.slots@[at + k].block == b + k
                        && self.slots@[at + k].data@ == self.real().now[b + k] by { assert(s1.slots@[at + k].is_full); }
                }
                j += 1;
            }
            at += n;
        }
        true
    }
}

/// Is block `j` of a run, which begins with slot `at`, in the right place?
pub open spec fn is_in_run(slots: Seq<Slot>, at: int, b: u64, data: Seq<u8>, j: int) -> bool {
    let s = slots[at + j];
    s.is_full && s.is_new && s.block == b + j && block_in(data, j) == s.data@
}

fn push_block(v: &mut Vec<u8>, c: &[u8; BLOCK])
    ensures final(v)@ == old(v)@ + c@,
{
    let mut i: usize = 0;
    while i < BLOCK
        invariant i <= BLOCK, v@ == old(v)@ + c@.take(i as int),
        decreases BLOCK - i,
    {
        v.push(c[i]);
        i += 1;
        assert(v@ =~= old(v)@ + c@.take(i as int));
    }
    assert(c@.take(i as int) =~= c@);
}

proof fn lemma_place(b: int, n: nat)
    requires 0 <= b, n > 0,
    ensures 0 <= place(b, n) < n,
{
    vstd::arithmetic::div_mod::lemma_mod_bound(b, n as int);
}

/// One more state of the real disk, covered by the latest that everybody sees.
proof fn lemma_cover_grows<D: Runs>(new: Cached<D>, old: Cached<D>)
    requires
        old.cover_ok(), old.seen@.len() > 0, new.seen == old.seen, new.base == old.base, new.cover@ == old.cover@.push(old.seen@.len() - 1),
        new.inner.history().len() == old.inner.history().len() + 1, new.inner.history().drop_last() == old.inner.history(),
        covers(new.seen@.last(), new.real()),
    ensures new.cover_ok(),
{
    let (h, c, base) = (new.inner.history(), new.cover@, new.base@);
    assert forall|i: int| 0 <= i < c.len() implies 0 <= #[trigger] c[i] < new.seen@.len() && covers(new.seen@[c[i]], h[base + i]) by {
        if i < old.cover@.len() {
            assert(c[i] == old.cover@[i]);
            assert(h[base + i] == h.drop_last()[base + i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i <= j < c.len() implies #[trigger] c[i] <= #[trigger] c[j] by {
        if i < old.cover@.len() { assert(c[i] == old.cover@[i]); }
        if j < old.cover@.len() { assert(c[j] == old.cover@[j]); }
    }
}

/// The disk has what is in this slot now.
proof fn lemma_marked<D: Runs>(new: Cached<D>, old: Cached<D>, i: int)
    requires
        old.inv(), 0 <= i < old.slots@.len(), new.inner == old.inner, new.seen == old.seen, new.cover == old.cover, new.base == old.base,
        new.size == old.size, new.slots@ == old.slots@.update(i, Slot { is_new: false, ..old.slots@[i] }),
        old.slots@[i].is_full, old.slots@[i].data@ == old.real().now[old.slots@[i].block as int],
    ensures new.inv(),
{
    assert(old.slot_ok(i));
    assert forall|j: int| 0 <= j < new.slots@.len() implies #[trigger] new.slot_ok(j) by { assert(old.slot_ok(j)); }
    let d = new.seen@.last();
    assert forall|b: int| 0 <= b < new.size implies #[trigger] d.now[b] == new.has(b) && d.maybe[b].contains(d.now[b]) by {
        lemma_place(b, new.slots@.len());
        assert(d.now[b] == old.has(b));
    }
}

/// After writing a run, everybody still sees the same.
proof fn lemma_run_written<D: Runs>(new: Cached<D>, old: Cached<D>, at: int, b: u64, data: Seq<u8>, n: int, done: bool)
    requires
        old.inv(), 0 < n, 0 <= at, at + n <= old.slots@.len(), b + n <= old.size, data.len() == BLOCK * n,
        forall|j: int| 0 <= j < n ==> is_in_run(old.slots@, at, b, data, j),
        new.slots == old.slots, new.seen == old.seen, new.base == old.base, new.size == old.size,
        new.cover@ == old.cover@.push(old.seen@.len() - 1), new.inner.ok(), new.real().ok(),
        new.inner.history().len() == old.inner.history().len() + 1, new.inner.history().drop_last() == old.inner.history(),
        ({
            let written = old.real().write_run(b as int, data);
            &&& new.real().maybe == written.maybe && new.real().now.len() == old.real().now.len()
            &&& done ==> new.real() == written
            &&& forall|i: int| 0 <= i < new.real().now.len() && !(b <= i < b + n) ==> #[trigger] new.real().now[i] == old.real().now[i]
        }),
    ensures
        new.inv(),
        done ==> forall|k: int| 0 <= k < n ==> (#[trigger] new.slots@[at + k]).is_full && new.slots@[at + k].block == b + k
            && new.slots@[at + k].data@ == new.real().now[b + k],
{
    let d = new.seen@.last();
    assert(data.len() / BLOCK as nat == n);
    // The blocks of the run are all in the cache, and new there.
    assert forall|x: int| b <= x < b + n implies old.holds(x) && old.slot(x).is_new && block_in(data, x - b) == old.slot(x).data@
        && #[trigger] d.now[x] == block_in(data, x - b)
    by {
        assert(is_in_run(old.slots@, at, b, data, x - b));
        assert(old.slot_ok(at + (x - b)));
        assert(d.now[x] == old.has(x));
    }
    assert(covers(d, new.real())) by {
        assert forall|x: int, c: Block| 0 <= x < d.now.len() && #[trigger] new.real().maybe[x].contains(c) implies d.maybe[x].contains(c) by {
            if b <= x < b + n {
                assert(d.maybe[x].contains(d.now[x]));
                if c != block_in(data, x - b) { assert(old.real().maybe[x].contains(c)); }
            } else {
                assert(old.real().maybe[x].contains(c));
            }
        }
    }
    lemma_cover_grows(new, old);
    assert forall|i: int| 0 <= i < new.slots@.len() implies #[trigger] new.slot_ok(i) by {
        assert(old.slot_ok(i));
        let s = new.slots@[i];
        if s.is_full && !s.is_new && b <= s.block < b + n {
            let x = s.block as int;
            assert(d.now[x] == d.now[x]);
            assert(old.slot(x).is_new);
        }
    }
    assert forall|x: int| 0 <= x < new.size implies #[trigger] d.now[x] == new.has(x) && d.maybe[x].contains(d.now[x]) by {
        assert(d.now[x] == old.has(x));
    }
    if done {
        assert forall|k: int| 0 <= k < n implies (#[trigger] new.slots@[at + k]).is_full && new.slots@[at + k].block == b + k
            && new.slots@[at + k].data@ == new.real().now[b + k] by
        { assert(is_in_run(old.slots@, at, b, data, k)); }
    }
}

impl<D: Runs> Device for Cached<D> {
    open spec fn history(&self) -> Seq<Disk> { self.seen@ }

    open spec fn ok(&self) -> bool { self.inv() }

    proof fn is_ok(&self) {}

    fn size(&self) -> (n: u64) { self.size }

    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> (done: bool) {
        proof { lemma_place(b as int, self.slots@.len()); }
        let count = self.slots.len();
        let i = (b % count as u64) as usize;
        let ghost d = self.seen@.last();
        assert(d.now[b as int] == self.has(b as int));
        if self.slots[i].is_full && self.slots[i].block == b {
            *to = self.slots[i].data;
            return true;
        }
        if self.slots[i].is_full && self.slots[i].is_new && !self.write_out(i) { return false; }
        proof { self.inner.is_ok(); assert(d.now[b as int] == self.has(b as int)); }
        let ghost s2 = *self;
        let done = self.inner.read(b, to);
        proof { lemma_same_inner(*self, s2); }
        if !done { return false; }
        let ghost s1 = *self;
        self.slots[i] = Slot { block: b, is_full: true, is_new: false, data: *to };
        proof {
            assert(self.slots@[i as int].data@ =~= to@);
            lemma_replaced(*self, s1, i as int, b);
        }
        true
    }

    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> (done: bool) {
        proof { lemma_place(b as int, self.slots@.len()); }
        let count = self.slots.len();
        let i = (b % count as u64) as usize;
        let ghost (d, s0) = (self.seen@.last(), *self);
        let done = !self.slots[i].is_full || !self.slots[i].is_new || self.slots[i].block == b || self.write_out(i);
        let ghost s1 = *self;
        if !done {
            self.seen = Ghost(self.seen@.push(Disk { now: d.now, maybe: d.write(b as int, data@).maybe }));
            proof {
                lemma_seen_grows(*self, s1);
                assert(self.seen@.drop_last() =~= s0.seen@);
                assert forall|x: int| 0 <= x < self.size implies #[trigger] self.seen@.last().now[x] == self.has(x)
                    && self.seen@.last().maybe[x].contains(self.seen@.last().now[x]) by { assert(d.now[x] == s1.has(x)); }
                assert forall|j: int| 0 <= j < self.slots@.len() implies #[trigger] self.slot_ok(j) by { assert(s1.slot_ok(j)); }
            }
            return false;
        }
        self.slots[i] = Slot { block: b, is_full: true, is_new: true, data: *data };
        self.seen = Ghost(self.seen@.push(d.write(b as int, data@)));
        proof {
            assert(self.slots@[i as int].data@ =~= data@);
            lemma_seen_grows(*self, s1);
            assert(self.seen@.drop_last() =~= s0.seen@);
            assert forall|j: int| 0 <= j < self.slots@.len() implies #[trigger] self.slot_ok(j) by { assert(s1.slot_ok(j)); }
            assert forall|x: int| 0 <= x < self.size implies #[trigger] self.seen@.last().now[x] == self.has(x)
                && self.seen@.last().maybe[x].contains(self.seen@.last().now[x]) by
            {
                lemma_place(x, self.slots@.len());
                assert(d.now[x] == s1.has(x));
                assert(s1.slot_ok(i as int));
            }
        }
        true
    }

    fn flush(&mut self) -> (done: bool) {
        if !self.write_all_out() { return false; }
        let ghost (s1, d) = (*self, self.seen@.last());
        proof { self.inner.is_ok(); }
        let done = self.inner.flush();
        if !done {
            proof { lemma_same_inner(*self, s1); }
            return false;
        }
        assert(self.inner.history().drop_last() =~= s1.inner.history());
        self.seen = Ghost(self.seen@.push(d.flush()));
        self.cover = Ghost(self.cover@.push(self.seen@.len() - 1));
        proof {
            self.inner.is_ok();
            let new = d.flush();
            // Everything is on the disk now.
            assert forall|x: int| 0 <= x < self.size implies #[trigger] new.now[x] == self.real().now[x] && new.now[x] == self.has(x) by {
                lemma_place(x, self.slots@.len());
                assert(d.now[x] == s1.has(x));
                assert(s1.slot_ok(place(x, self.slots@.len())));
            }
            assert(covers(new, self.real())) by {
                assert forall|b: int, c: Block| 0 <= b < new.now.len() && #[trigger] self.real().maybe[b].contains(c) implies new.maybe[b].contains(c) by {
                    assert(new.now[b] == self.real().now[b]);
                }
            }
            assert forall|j: int| 0 <= j < self.slots@.len() implies #[trigger] self.slot_ok(j) by { assert(s1.slot_ok(j)); }
            let middle = Cached { seen: self.seen, ..s1 };
            lemma_seen_grows(middle, s1);
            lemma_cover_grows(*self, middle);
        }
        true
    }
}

/// Nothing has happened to the real disk.
proof fn lemma_same_inner<D: Runs>(new: Cached<D>, old: Cached<D>)
    requires
        old.inv(), new.inner.ok(), new.inner.history() == old.inner.history(), new.slots == old.slots, new.seen == old.seen,
        new.cover == old.cover, new.base == old.base, new.size == old.size,
    ensures new.inv(),
{
    assert forall|j: int| 0 <= j < new.slots@.len() implies #[trigger] new.slot_ok(j) by { assert(old.slot_ok(j)); }
    let d = new.seen@.last();
    assert forall|x: int| 0 <= x < new.size implies #[trigger] d.now[x] == new.has(x) && d.maybe[x].contains(d.now[x]) by {
        assert(d.now[x] == old.has(x));
    }
}

proof fn lemma_seen_grows<D: Runs>(new: Cached<D>, old: Cached<D>)
    requires
        old.cover_ok(), new.inner == old.inner, new.cover == old.cover, new.base == old.base,
        new.seen@.len() == old.seen@.len() + 1, new.seen@.drop_last() =~= old.seen@,
    ensures new.cover_ok(),
{
    assert forall|i: int| 0 <= i < new.cover@.len() implies
        0 <= #[trigger] new.cover@[i] < new.seen@.len() && covers(new.seen@[new.cover@[i]], new.inner.history()[new.base@ + i])
    by { assert(new.seen@.drop_last()[old.cover@[i]] == new.seen@[old.cover@[i]]); }
}

/// Another block comes into slot `i`, just as it is on the disk.
proof fn lemma_replaced<D: Runs>(new: Cached<D>, old: Cached<D>, i: int, b: u64)
    requires
        old.inv(), b < old.size, i == place(b as int, old.slots@.len()), 0 <= i < old.slots@.len(),
        !old.slots@[i].is_full || !old.slots@[i].is_new, !old.holds(b as int),
        new.inner == old.inner, new.seen == old.seen, new.cover == old.cover, new.base == old.base, new.size == old.size,
        new.slots@ == old.slots@.update(i, new.slots@[i]), new.slots@[i].is_full, !new.slots@[i].is_new, new.slots@[i].block == b,
        new.slots@[i].data@ == old.real().now[b as int],
    ensures new.inv(),
{
    let d = new.seen@.last();
    assert forall|j: int| 0 <= j < new.slots@.len() implies #[trigger] new.slot_ok(j) by { assert(old.slot_ok(j)); }
    assert forall|x: int| 0 <= x < new.size implies #[trigger] d.now[x] == new.has(x) && d.maybe[x].contains(d.now[x]) by {
        lemma_place(x, new.slots@.len());
        assert(d.now[x] == old.has(x));
        assert(old.slot_ok(i));
    }
}

/// FOR THE REAL DISK. Take any state that it has gone through since we began. There is one that
/// everybody above has seen, at the same time or just before. If that was safe, then so is this.
pub proof fn theorem_real_disk<D: Runs>(c: Cached<D>, i: int, one: Files, other: Files)
    requires c.inv(), c.base@ <= i < c.inner.history().len(), is_safe_for(c.history()[c.cover@[i - c.base@]], one, other),
    ensures is_safe_for(c.inner.history()[i], one, other), 0 <= c.cover@[i - c.base@] < c.history().len(),
{
    let j = c.cover@[i - c.base@];
    assert(covers(c.seen@[j], c.inner.history()[c.base@ + (i - c.base@)]));
    lemma_covered_is_safe(c.seen@[j], c.inner.history()[i], one, other);
}

proof fn lemma_mix_of_more(c: Block, a: Set<Block>, b: Set<Block>)
    requires is_mix(c, a), forall|o: Block| #[trigger] a.contains(o) ==> b.contains(o),
    ensures is_mix(c, b),
{
    assert forall|i: int| 0 <= i < 8 implies #[trigger] is_from(sector(c, i), i, b) by {
        assert(is_from(sector(c, i), i, a));
        let o = choose|o: Block| #[trigger] a.contains(o) && sector(c, i) == sector(o, i);
        assert(b.contains(o));
    }
}

proof fn lemma_covered_is_safe(d: Disk, below: Disk, one: Files, other: Files)
    requires covers(d, below), is_safe_for(d, one, other),
    ensures is_safe_for(below, one, other),
{
    assert forall|after: Seq<Block>| #[trigger] can_remain(below, after) implies
        crate::volume::has_files(after, one) || crate::volume::has_files(after, other)
    by {
        assert forall|b: int| 0 <= b < after.len() implies is_mix(#[trigger] after[b], d.maybe[b]) by {
            lemma_mix_of_more(after[b], below.maybe[b], d.maybe[b]);
        }
        assert(can_remain(d, after));
    }
}

/// And right now: what everybody sees as safe, is on the real disk.
pub proof fn theorem_real_now<D: Runs>(c: Cached<D>, one: Files, other: Files)
    requires c.inv(), is_safe_for(c.history().last(), one, other),
    ensures is_safe_for(c.inner.history().last(), one, other),
{
    lemma_covered_is_safe(c.history().last(), c.real(), one, other);
}

} // verus!
