//! Rings: which slots hold capabilities for the same object?
//!
//! Every slot in the kernel has a number. The slots with the same object (or in
//! general, the same `key`) form a ring: each one points to the next and to the
//! previous one. So whoever has one can visit all of them, and only them. Adding
//! or removing one takes the same time for a ring of any size.

use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(K)]
pub struct Rings<K> {
    pub next: &'static mut [usize],
    pub prev: &'static mut [usize],
    /// Proof-only: the key of each slot that is in a ring.
    pub keys: Ghost<Seq<Option<K>>>,
    /// Proof-only: the members of each ring in order, from an arbitrary one.
    pub rings: Ghost<spec_fn(K) -> Seq<usize>>,
}

/// The place after `k` in a ring with `len` members.
pub open spec fn after(k: int, len: int) -> int { if k + 1 < len { k + 1 } else { 0 } }

impl<K> Rings<K> {
    /// How many slots there are.
    pub open spec fn size(self) -> int { self.next@.len() as int }

    pub open spec fn ring(self, key: K) -> Seq<usize> { (self.rings@)(key) }

    /// The links between member `k` and the next one are right.
    pub open spec fn member_ok(self, key: K, k: int) -> bool {
        let q = self.ring(key);
        let l = after(k, q.len() as int);
        &&& q[k] < self.size() && self.keys@[q[k] as int] == Some(key)
        &&& self.next@[q[k] as int] == q[l] && self.prev@[q[l] as int] == q[k]
    }

    pub open spec fn ring_ok(self, key: K) -> bool {
        &&& self.ring(key).no_duplicates()
        &&& forall|k: int| 0 <= k < self.ring(key).len() ==> #[trigger] self.member_ok(key, k)
    }

    #[verifier::opaque]
    pub open spec fn wf(self) -> bool {
        &&& self.keys@.len() == self.size() && self.prev@.len() == self.size()
        &&& self.size() <= usize::MAX
        &&& forall|key: K| #[trigger] self.ring_ok(key)
        &&& forall|x: int| 0 <= x < self.size() && (#[trigger] self.keys@[x]) is Some ==>
                self.ring(self.keys@[x].unwrap()).contains(x as usize)
    }

    /// It does not matter what these tables contain now.
    pub fn empty(next: &'static mut [usize], prev: &'static mut [usize]) -> (r: Self)
        requires old(next)@.len() == old(prev)@.len(),
        ensures
            r.wf(), r.size() == old(next)@.len(),
            r.keys@ == Seq::new(r.size() as nat, |x: int| None::<K>),
    {
        let _ = next.len();
        let r = Rings {
            next, prev,
            keys: Ghost(Seq::new(old(next)@.len(), |x: int| None::<K>)),
            rings: Ghost(|key: K| Seq::<usize>::empty()),
        };
        proof { reveal(Rings::wf); }
        r
    }

    /// The members of a ring are the slots with that key.
    pub proof fn lemma_members(self, key: K)
        requires self.wf(),
        ensures
            self.keys@.len() == self.size() && old(self.prev)@.len() == self.size(),
            self.size() <= usize::MAX,
            self.ring(key).no_duplicates(),
            forall|k: int| 0 <= k < self.ring(key).len() ==>
                (#[trigger] self.ring(key)[k]) < self.size()
                && self.keys@[self.ring(key)[k] as int] == Some(key),
            forall|x: int| 0 <= x < self.size() && #[trigger] self.keys@[x] == Some(key) ==>
                self.ring(key).contains(x as usize),
    {
        reveal(Rings::wf);
        assert(self.ring_ok(key));
        assert forall|k: int| 0 <= k < self.ring(key).len() implies
            (#[trigger] self.ring(key)[k]) < self.size()
            && self.keys@[self.ring(key)[k] as int] == Some(key) by {
            assert(self.member_ok(key, k));
        }
    }

    /// Whoever comes after member number `k`.
    pub fn next(&self, x: usize, Ghost(key): Ghost<K>, Ghost(k): Ghost<int>) -> (y: usize)
        requires self.wf(), 0 <= k < self.ring(key).len(), self.ring(key)[k] == x,
        ensures y == self.ring(key)[after(k, self.ring(key).len() as int)], y < self.size(),
    {
        proof {
            self.lemma_members(key);
            assert(self.member_ok(key, k)) by { reveal(Rings::wf); assert(self.ring_ok(key)); }
        }
        self.next[x]
    }

    /// Start a ring, for a key that no other slot has.
    pub fn add_alone(&mut self, x: usize, Ghost(key): Ghost<K>)
        requires
            old(self).wf(), x < old(self).size(), old(self).keys@[x as int] is None,
            forall|y: int| 0 <= y < old(self).size() ==> #[trigger] old(self).keys@[y] != Some(key),
        ensures
            final(self).size() == old(self).size(),
            final(self).wf(),
            final(self).keys@ == old(self).keys@.update(x as int, Some(key)),
    {
        proof { self.lemma_members(key); }
        self.next[x] = x;
        self.prev[x] = x;
        proof {
            old(self).lemma_members(key);
            let old_rings = self.rings@;
            assert(old_rings(key).len() == 0) by {
                if old_rings(key).len() > 0 {
                    let y = old(self).ring(key)[0];
                    assert(old(self).keys@[y as int] == Some(key));
                }
            }
            self.keys@ = self.keys@.update(x as int, Some(key));
            self.rings@ = |k: K| if k == key { seq![x] } else { old_rings(k) };
            self.lemma_rest_kept(*old(self), key, x, x, x);
            assert(self.ring(key)[0] == x);
            assert(self.member_ok(key, 0));
            assert(self.ring_ok(key));
            self.lemma_wf(*old(self), key, x);
        }
    }

    /// Add slot `x` to the ring of slot `y`.
    pub fn add_after(&mut self, x: usize, y: usize, Ghost(key): Ghost<K>)
        requires
            old(self).wf(), x < old(self).size(), y < old(self).size(), old(self).keys@[x as int] is None,
            old(self).keys@[y as int] == Some(key),
        ensures
            final(self).size() == old(self).size(),
            final(self).wf(),
            final(self).keys@ == old(self).keys@.update(x as int, Some(key)),
    {
        let ghost q = self.ring(key);
        let ghost k = q.index_of(y);
        proof {
            self.lemma_members(key);
            assert(q[k] == y && 0 <= k < q.len());
            self.lemma_links(key, k);
        }
        let z = self.next[y];
        self.next[y] = x;
        self.next[x] = z;
        self.prev[x] = y;
        self.prev[z] = x;
        proof {
            let old_rings = self.rings@;
            self.keys@ = self.keys@.update(x as int, Some(key));
            self.rings@ = |p: K| if p == key { q.insert(k + 1, x) } else { old_rings(p) };
            self.lemma_rest_kept(*old(self), key, x, y, z);
            self.lemma_inserted(*old(self), key, k, x);
            self.lemma_wf(*old(self), key, x);
        }
    }

    /// Take slot `x` out of its ring.
    pub fn remove(&mut self, x: usize, Ghost(key): Ghost<K>)
        requires old(self).wf(), x < old(self).size(), old(self).keys@[x as int] == Some(key),
        ensures
            final(self).size() == old(self).size(),
            final(self).wf(),
            final(self).keys@ == old(self).keys@.update(x as int, None),
            final(self).ring(key).len() + 1 == old(self).ring(key).len(),
    {
        let ghost q = self.ring(key);
        let ghost k = q.index_of(x);
        proof {
            self.lemma_members(key);
            assert(q[k] == x && 0 <= k < q.len());
            self.lemma_links(key, k);
        }
        let (y, z) = (self.prev[x], self.next[x]);
        self.next[y] = z;
        self.prev[z] = y;
        proof {
            let old_rings = self.rings@;
            self.keys@ = self.keys@.update(x as int, None);
            self.rings@ = |p: K| if p == key { q.remove(k) } else { old_rings(p) };
            self.lemma_rest_kept(*old(self), key, x, y, z);
            self.lemma_taken_out(*old(self), key, k);
            self.lemma_wf(*old(self), key, x);
        }
    }

    /// The neighbours of member `k`.
    proof fn lemma_links(self, key: K, k: int)
        requires self.wf(), 0 <= k < self.ring(key).len(),
        ensures ({
            let q = self.ring(key);
            let (n, x) = (q.len() as int, q[k] as int);
            let before = if k > 0 { k - 1 } else { n - 1 };
            &&& old(self.next)@[x] == q[after(k, n)] && q[after(k, n)] < self.size()
            &&& old(self.prev)@[x] == q[before] && q[before] < self.size()
        }),
    {
        self.lemma_members(key);
        let q = self.ring(key);
        let before = if k > 0 { k - 1 } else { q.len() - 1 };
        assert(after(before, q.len() as int) == k);
        assert(self.member_ok(key, before) && self.member_ok(key, k)) by {
            reveal(Rings::wf);
            assert(self.ring_ok(key));
        }
    }

    /// Changing links in one ring does not affect the others.
    proof fn lemma_rest_kept(self, o: Self, key: K, x: usize, y: usize, z: usize)
        requires
            self.next@.len() == o.next@.len(), self.prev@.len() == o.prev@.len(),
            o.wf(), x < o.size(), y < o.size(), z < o.size(),
            o.keys@[x as int] is None || o.keys@[x as int] == Some(key),
            y != x ==> o.keys@[y as int] == Some(key), z != x ==> o.keys@[z as int] == Some(key),
            forall|p: K| p != key ==> #[trigger] self.ring(p) == o.ring(p),
            forall|i: int| 0 <= i < self.size() && i != x ==> #[trigger] self.keys@[i] == o.keys@[i],
            forall|i: int| 0 <= i < self.size() && i != x && i != y ==>
                #[trigger] self.next@[i] == o.next@[i],
            forall|i: int| 0 <= i < self.size() && i != x && i != z ==>
                #[trigger] self.prev@[i] == o.prev@[i],
        ensures forall|p: K| p != key ==> #[trigger] self.ring_ok(p),
    {
        reveal(Rings::wf);
        assert forall|p: K| p != key implies #[trigger] self.ring_ok(p) by {
            assert(o.ring_ok(p));
            let q = o.ring(p);
            assert(self.ring(p) == q);
            assert forall|k: int| 0 <= k < q.len() implies #[trigger] self.member_ok(p, k) by {
                assert(o.member_ok(p, k) && o.member_ok(p, after(k, q.len() as int)));
            }
        }
    }

    proof fn lemma_wf(self, o: Self, key: K, x: usize)
        requires
            self.next@.len() == o.next@.len(), self.prev@.len() == o.prev@.len(),
            o.wf(), x < self.size(), self.keys@.len() == self.size(),
            forall|p: K| #[trigger] self.ring_ok(p),
            forall|p: K| p != key ==> #[trigger] self.ring(p) == o.ring(p),
            forall|i: int| 0 <= i < self.size() && i != x ==> #[trigger] self.keys@[i] == o.keys@[i],
            self.keys@[x as int] matches Some(p) ==> p == key && self.ring(key).contains(x),
            forall|y: usize| y != x && o.ring(key).contains(y) ==>
                #[trigger] self.ring(key).contains(y),
        ensures self.wf(),
    {
        reveal(Rings::wf);
    }

    /// `self` is `o` after `x` was put behind member `k`.
    pub open spec fn inserted(self, o: Self, key: K, k: int, x: usize) -> bool {
        let q = o.ring(key);
        let (y, z) = (q[k] as int, q[after(k, q.len() as int)] as int);
        &&& o.wf() && 0 <= k < q.len() && x < o.size() && o.keys@[x as int] is None
        &&& self.ring(key) == q.insert(k + 1, x)
        &&& self.keys@ == o.keys@.update(x as int, Some(key))
        &&& self.next@ == o.next@.update(y, x).update(x as int, z as usize)
        &&& self.prev@ == o.prev@.update(x as int, y as usize).update(z, x)
    }

    proof fn lemma_inserted(self, o: Self, key: K, k: int, x: usize)
        requires self.inserted(o, key, k, x),
        ensures
            self.ring_ok(key), self.ring(key).contains(x),
            forall|y: usize| y != x && o.ring(key).contains(y) ==>
                #[trigger] self.ring(key).contains(y),
    {
        let (q, r) = (o.ring(key), self.ring(key));
        o.lemma_members(key);
        assert(r[k + 1] == x);
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies r[i] != r[j] by {
            let (a, b) = (if i <= k { i } else { i - 1 }, if j <= k { j } else { j - 1 });
            if i != k + 1 { assert(r[i] == q[a]); }
            if j != k + 1 { assert(r[j] == q[b]); }
        }
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] self.member_ok(key, j) by {
            self.lemma_inserted_member(o, key, k, x, j);
        }
        assert forall|y: usize| y != x && q.contains(y) implies #[trigger] r.contains(y) by {
            let j = q.index_of(y);
            assert(r[if j <= k { j } else { j + 1 }] == y);
        }
    }

    proof fn lemma_inserted_member(self, o: Self, key: K, k: int, x: usize, j: int)
        requires self.inserted(o, key, k, x), 0 <= j < self.ring(key).len(),
        ensures self.member_ok(key, j),
    {
        o.lemma_members(key);
        let (q, r) = (o.ring(key), self.ring(key));
        let n = q.len() as int;
        let l = after(j, n + 1);
        // Where these two were in the old ring.
        let (a, b) = (if j <= k { j } else { j - 1 }, if l <= k { l } else { l - 1 });
        if j != k + 1 { assert(r[j] == q[a] && q[a] != x); } else { assert(r[j] == x); }
        if l != k + 1 { assert(r[l] == q[b] && q[b] != x); } else { assert(r[l] == x); }
        if j != k && j != k + 1 {
            assert(after(a, n) == b && a != k);
            assert(o.member_ok(key, a)) by { reveal(Rings::wf); assert(o.ring_ok(key)); }
            assert(q[a] != q[k]);
            let z = after(k, n);
            assert(b != z);
            assert(q[b] != q[z]);
        } else if j == k + 1 {
            assert(b == after(k, n));
        }
    }

    /// `self` is `o` after member `k` was taken out.
    pub open spec fn taken_out(self, o: Self, key: K, k: int) -> bool {
        let q = o.ring(key);
        let (y, z) = (q[if k > 0 { k - 1 } else { q.len() - 1 }], q[after(k, q.len() as int)]);
        &&& o.wf() && 0 <= k < q.len()
        &&& self.ring(key) == q.remove(k)
        &&& self.keys@ == o.keys@.update(q[k] as int, None)
        &&& self.next@ == o.next@.update(y as int, z)
        &&& self.prev@ == o.prev@.update(z as int, y)
    }

    proof fn lemma_taken_out(self, o: Self, key: K, k: int)
        requires self.taken_out(o, key, k),
        ensures
            self.ring_ok(key),
            forall|y: usize| y != o.ring(key)[k] && o.ring(key).contains(y) ==>
                #[trigger] self.ring(key).contains(y),
    {
        let (q, r) = (o.ring(key), self.ring(key));
        o.lemma_members(key);
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies r[i] != r[j] by {
            assert(r[i] == q[if i < k { i } else { i + 1 }]);
            assert(r[j] == q[if j < k { j } else { j + 1 }]);
        }
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] self.member_ok(key, j) by {
            self.lemma_taken_out_member(o, key, k, j);
        }
        assert forall|y: usize| y != q[k] && q.contains(y) implies #[trigger] r.contains(y) by {
            let j = q.index_of(y);
            assert(r[if j < k { j } else { j - 1 }] == y);
        }
    }

    proof fn lemma_taken_out_member(self, o: Self, key: K, k: int, j: int)
        requires self.taken_out(o, key, k), 0 <= j < self.ring(key).len(),
        ensures self.member_ok(key, j),
    {
        o.lemma_members(key);
        let (q, r) = (o.ring(key), self.ring(key));
        let n = q.len() as int;
        let l = after(j, n - 1);
        // Where these two were in the old ring.
        let (a, b) = (if j < k { j } else { j + 1 }, if l < k { l } else { l + 1 });
        assert(r[j] == q[a] && r[l] == q[b]);
        assert(q[a] != q[k] && q[b] != q[k]);
        let (y, z) = (if k > 0 { k - 1 } else { n - 1 }, after(k, n));
        if a == y {
            assert(b == z);  // only `k` was between them
        } else {
            assert(after(a, n) == b && b != z);
            assert(o.member_ok(key, a)) by { reveal(Rings::wf); assert(o.ring_ok(key)); }
            assert(q[a] != q[y] && q[b] != q[z]);
        }
    }
}

} // verus!
