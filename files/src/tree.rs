//! A sorted table on a disk, of any size: a B-tree. It finds, changes or removes an entry in a
//! few steps. A change never overwrites anything: it writes new blocks for the entry and for all
//! that leads there, and releases the old ones. See `store` for how that becomes valid.
//!
//! What is proved: after any changes, the table has exactly what was put there; it uses exactly
//! the blocks that it should, so that none is lost or used twice; and if the disk is full in the
//! middle of a change, then nothing has happened.
//!
//! Read it in this order:
//!   1. Trees     as mathematical objects: what is in them, and which ones are in order
//!   2. Blocks    what it means that a tree is on the disk
//!   3. Lemmas
//!   4. Code

use alloc::vec::Vec;
use crate::disk::*;
use crate::node::*;
use crate::store::*;
use vstd::prelude::*;

verus! {

// --------------------------------------------------------------- 1. Trees

/// At the bottom, the entries are those of the table. Above that, the value of each entry is the
/// number of a block, where the tree continues with all keys from this one to the next. (What the
/// first key says there does not matter.) All ways to the bottom have the same length `h`.
pub ghost struct Tree {
    pub block: int,
    /// The checksum of this block.
    pub sum: u64,
    pub entries: Seq<Pair>,
    pub kids: Seq<Tree>,
}

/// From `lo` on, and before `hi`, if there is one.
pub open spec fn inside(k: Key, lo: Key, hi: Option<Key>) -> bool {
    !less(k, lo) && (hi matches Some(h) ==> less(k, h))
}

pub open spec fn low(e: Seq<Pair>, i: int, lo: Key) -> Key { if i == 0 { lo } else { e[i].0 } }

pub open spec fn high(e: Seq<Pair>, i: int, hi: Option<Key>) -> Option<Key> {
    if i + 1 < e.len() { Some(e[i + 1].0) } else { hi }
}

/// From entry `from` on, the keys are sorted, and inside.
pub open spec fn ordered(e: Seq<Pair>, from: int, lo: Key, hi: Option<Key>) -> bool {
    &&& forall|i: int, j: int| from <= i < j < e.len() ==> less((#[trigger] e[i]).0, (#[trigger] e[j]).0)
    &&& forall|i: int| from <= i < e.len() ==> inside((#[trigger] e[i]).0, lo, hi) && (from > 0 ==> less(lo, e[i].0))
}

/// Does this value say where this tree begins?
pub open spec fn points_to(v: Value, t: Tree) -> bool { v.len() == 16 && word(v, 0) == t.block && word(v, 8) == t.sum }

pub open spec fn begins_at(t: Tree, p: Ptr) -> bool { t.block == p.block && t.sum == p.sum }

/// Do these entries lead to these trees?
pub open spec fn leads_to(e: Seq<Pair>, kids: Seq<Tree>) -> bool {
    kids.len() == e.len() && forall|i: int| 0 <= i < e.len() ==> #[trigger] points_to(e[i].1, kids[i])
}

/// Is everything where it belongs? This leaves out whether it fits into a block.
pub open spec fn in_order(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>) -> bool
    decreases h, 0nat,
{
    if h == 0 { ordered(e, 0, lo, hi) && kids.len() == 0 } else {
        &&& ordered(e, 1, lo, hi) && e.len() > 0 && leads_to(e, kids)
        &&& forall|i: int| 0 <= i < kids.len() ==>
                shape(#[trigger] kids[i], (h - 1) as nat, low(e, i, lo), high(e, i, hi))
    }
}

pub open spec fn shape(t: Tree, h: nat, lo: Key, hi: Option<Key>) -> bool
    decreases h, 1nat,
{
    fits(t.entries) && in_order(t.entries, t.kids, h, lo, hi)
}

/// Where to go on with this key, among the first `n` entries.
pub open spec fn route(e: Seq<Pair>, k: Key, n: nat) -> int
    decreases n,
{
    if n <= 1 { 0 } else if !less(k, e[n - 1].0) { n - 1 } else { route(e, k, (n - 1) as nat) }
}

/// What the table has for this key.
pub open spec fn look(e: Seq<Pair>, kids: Seq<Tree>, h: nat, k: Key) -> Option<Value>
    decreases h,
{
    if h == 0 {
        if exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == k {
            Some(e[choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == k].1)
        } else { None }
    } else {
        let t = kids[route(e, k, e.len())];
        look(t.entries, t.kids, (h - 1) as nat, k)
    }
}

pub open spec fn find(t: Tree, h: nat, k: Key) -> Option<Value> { look(t.entries, t.kids, h, k) }

// -------------------------------------------------------------- 2. Blocks

/// Is this block a part of the tree?
pub open spec fn has_block(t: Tree, h: nat, x: int) -> bool
    decreases h,
{
    x == t.block || h > 0 && exists|i: int| 0 <= i < t.kids.len() && has_block(#[trigger] t.kids[i], (h - 1) as nat, x)
}

pub open spec fn any_has(ts: Seq<Tree>, h: nat, x: int) -> bool {
    exists|i: int| 0 <= i < ts.len() && has_block(#[trigger] ts[i], h, x)
}

/// Are these trees on the disk, without a block in common?
pub open spec fn all_on(m: Map<int, Block>, ts: Seq<Tree>, h: nat) -> bool
    decreases h, 1nat,
{
    &&& forall|i: int| 0 <= i < ts.len() ==> is_on(m, #[trigger] ts[i], h)
    &&& forall|i: int, j: int, x: int| 0 <= i < j < ts.len() ==>
            !(#[trigger] has_block(ts[i], h, x) && #[trigger] has_block(ts[j], h, x))
}

pub open spec fn is_on(m: Map<int, Block>, t: Tree, h: nat) -> bool
    decreases h, 0nat,
{
    &&& m.contains_key(t.block) && parse(m[t.block]) == Some(t.entries) && sum_of(m[t.block]) == t.sum
    &&& h > 0 ==> all_on(m, t.kids, (h - 1) as nat) && !any_has(t.kids, (h - 1) as nat, t.block)
}

// -------------------------------------------------------------- 3. Lemmas

proof fn lemma_on_has(m: Map<int, Block>, t: Tree, h: nat, x: int)
    requires is_on(m, t, h), has_block(t, h, x),
    ensures m.contains_key(x),
    decreases h,
{
    if x != t.block {
        let i = choose|i: int| 0 <= i < t.kids.len() && has_block(#[trigger] t.kids[i], (h - 1) as nat, x);
        lemma_on_has(m, t.kids[i], (h - 1) as nat, x);
    }
}

proof fn lemma_has_block(t: Tree, h: nat)
    requires h > 0,
    ensures forall|x: int| #[trigger] has_block(t, h, x) <==> x == t.block || any_has(t.kids, (h - 1) as nat, x),
{
    assert forall|x: int| #[trigger] has_block(t, h, x) <==> x == t.block || any_has(t.kids, (h - 1) as nat, x) by {}
}

/// A tree only depends on its own blocks.
proof fn lemma_on_stays(m: Map<int, Block>, n: Map<int, Block>, t: Tree, h: nat)
    requires
        is_on(m, t, h),
        forall|x: int| #[trigger] has_block(t, h, x) ==> n.contains_key(x) && n[x] == m[x],
    ensures is_on(n, t, h),
    decreases h,
{
    assert(has_block(t, h, t.block));
    if h > 0 {
        assert forall|i: int| 0 <= i < t.kids.len() implies is_on(n, #[trigger] t.kids[i], (h - 1) as nat) by {
            assert forall|x: int| #[trigger] has_block(t.kids[i], (h - 1) as nat, x) implies
                n.contains_key(x) && n[x] == m[x]
            by { assert(has_block(t, h, x)); }
            lemma_on_stays(m, n, t.kids[i], (h - 1) as nat);
        }
    }
}

proof fn lemma_all_stay(m: Map<int, Block>, n: Map<int, Block>, ts: Seq<Tree>, h: nat)
    requires
        all_on(m, ts, h),
        forall|x: int| #[trigger] any_has(ts, h, x) ==> n.contains_key(x) && n[x] == m[x],
    ensures all_on(n, ts, h),
{
    assert forall|i: int| 0 <= i < ts.len() implies is_on(n, #[trigger] ts[i], h) by {
        assert forall|x: int| #[trigger] has_block(ts[i], h, x) implies n.contains_key(x) && n[x] == m[x] by {
            assert(any_has(ts, h, x));
        }
        lemma_on_stays(m, n, ts[i], h);
    }
}

pub proof fn lemma_route(e: Seq<Pair>, k: Key, n: nat)
    requires 1 <= n <= e.len(),
    ensures ({
        let r = route(e, k, n);
        &&& 0 <= r < n && (r > 0 ==> !less(k, e[r].0))
        &&& forall|j: int| r < j < n ==> less(k, (#[trigger] e[j]).0)
    }),
    decreases n,
{
    if n > 1 { lemma_route(e, k, (n - 1) as nat); }
}

/// There is only one right way.
proof fn lemma_route_is(e: Seq<Pair>, k: Key, i: int, lo: Key, hi: Option<Key>)
    requires
        ordered(e, 1, lo, hi), 0 <= i < e.len(), i > 0 ==> !less(k, e[i].0),
        i + 1 < e.len() ==> less(k, e[i + 1].0),
    ensures route(e, k, e.len()) == i,
{
    lemma_route(e, k, e.len());
    let r = route(e, k, e.len());
    if r > i {
        // k < e[i + 1] <= e[r] <= k
        if r > i + 1 { lemma_less(k, e[i + 1].0, e[r].0); }
    }
}

/// `a <= b < c` and so on.
proof fn lemma_less_or_same(a: Key, b: Key, c: Key)
    ensures
        !less(b, a) && less(b, c) ==> less(a, c),
        less(a, b) && !less(c, b) ==> less(a, c),
        !less(b, a) && !less(c, b) ==> !less(c, a),
{
    lemma_one_is_less(a, b);
    lemma_one_is_less(b, c);
    if less(a, b) && less(b, c) { lemma_less(a, b, c); }
    if !less(b, a) && !less(c, b) && less(c, a) {
        if less(a, b) { lemma_less(c, a, b); }
    }
}

proof fn lemma_kid_bounds(e: Seq<Pair>, i: int, lo: Key, hi: Option<Key>, k: Key)
    requires ordered(e, 1, lo, hi), 0 <= i < e.len(), inside(k, low(e, i, lo), high(e, i, hi)),
    ensures inside(k, lo, hi), route(e, k, e.len()) == i,
{
    if i > 0 { lemma_less_or_same(lo, e[i].0, k); lemma_one_is_less(lo, e[i].0); lemma_not_less_twice(lo, e[i].0); }
    if i + 1 < e.len() {
        if let Some(h) = hi { lemma_less(k, e[i + 1].0, h); }
    }
    lemma_route_is(e, k, i, lo, hi);
}

pub proof fn lemma_not_less_twice(a: Key, b: Key)
    ensures !(less(a, b) && less(b, a)),
{
    if less(a, b) && less(b, a) { lemma_less(a, b, a); lemma_not_less_itself(a); }
}

/// The part of the tree where this key belongs has room for it.
proof fn lemma_route_bounds(e: Seq<Pair>, k: Key, lo: Key, hi: Option<Key>)
    requires ordered(e, 1, lo, hi), e.len() > 0, inside(k, lo, hi),
    ensures ({ let i = route(e, k, e.len()); 0 <= i < e.len() && inside(k, low(e, i, lo), high(e, i, hi)) }),
{
    lemma_route(e, k, e.len());
}

/// A tree has nothing outside of its bounds.
pub proof fn lemma_found_inside(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, k: Key)
    requires in_order(e, kids, h, lo, hi), look(e, kids, h, k) is Some,
    ensures inside(k, lo, hi),
    decreases h,
{
    if h > 0 {
        lemma_route(e, k, e.len());
        let i = route(e, k, e.len());
        let t = kids[i];
        assert(shape(t, (h - 1) as nat, low(e, i, lo), high(e, i, hi)));
        lemma_found_inside(t.entries, t.kids, (h - 1) as nat, low(e, i, lo), high(e, i, hi), k);
        lemma_kid_bounds(e, i, lo, hi, k);
    }
}

proof fn lemma_look_at(e: Seq<Pair>, kids: Seq<Tree>, lo: Key, hi: Option<Key>, i: int)
    requires ordered(e, 0, lo, hi), 0 <= i < e.len(),
    ensures look(e, kids, 0, e[i].0) == Some(e[i].1),
{
    let k = e[i].0;
    let j = choose|j: int| 0 <= j < e.len() && (#[trigger] e[j]).0 == k;
    assert(0 <= j < e.len() && e[j].0 == k);
    lemma_not_less_itself(k);
    if i < j { assert(less(e[i].0, e[j].0)); }
    if j < i { assert(less(e[j].0, e[i].0)); }
}

/// If less is to the left of a tree, it can begin earlier.
proof fn lemma_begin_earlier(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, earlier: Key)
    requires in_order(e, kids, h, lo, hi), less(earlier, lo),
    ensures in_order(e, kids, h, earlier, hi),
    decreases h,
{
    assert forall|i: int| (if h == 0 { 0 } else { 1int }) <= i < e.len() implies
        inside((#[trigger] e[i]).0, earlier, hi) && less(earlier, e[i].0)
    by {
        lemma_less_or_same(earlier, lo, e[i].0);
        lemma_not_less_twice(earlier, e[i].0);
    }
    if h > 0 {
        let t = kids[0];
        assert(shape(t, (h - 1) as nat, lo, high(e, 0, hi)));
        lemma_begin_earlier(t.entries, t.kids, (h - 1) as nat, lo, high(e, 0, hi), earlier);
        assert forall|i: int| 0 <= i < kids.len() implies
            shape(#[trigger] kids[i], (h - 1) as nat, low(e, i, earlier), high(e, i, hi))
        by { assert(shape(kids[i], (h - 1) as nat, low(e, i, lo), high(e, i, hi))); }
    }
}

// ------------------------------------------- Cutting a node into two

/// Which keys are in the two halves.
proof fn lemma_cut_keys(e: Seq<Pair>, from: int, lo: Key, hi: Option<Key>, m: int)
    requires ordered(e, from, lo, hi), from == 0 || from == 1, 0 < m < e.len(),
    ensures
        less(lo, e[m].0), inside(e[m].0, lo, hi),
        ordered(e.take(m), from, lo, Some(e[m].0)), ordered(e.skip(m), from, e[m].0, hi),
{
    let k = e[m].0;
    let (a, b) = (e.take(m), e.skip(m));
    if from == 0 { lemma_less_or_same(lo, e[0].0, k); assert(less(e[0].0, k)); }
    assert forall|i: int| from <= i < a.len() implies
        inside((#[trigger] a[i]).0, lo, Some(k)) && (from > 0 ==> less(lo, a[i].0))
    by { assert(a[i] == e[i] && less(e[i].0, e[m].0)); }
    assert forall|i: int| from <= i < b.len() implies
        inside((#[trigger] b[i]).0, k, hi) && (from > 0 ==> less(k, b[i].0))
    by {
        assert(b[i] == e[m + i]);
        if i > 0 { lemma_not_less_twice(e[m].0, e[m + i].0); } else { lemma_not_less_itself(k); }
    }
    assert forall|i: int, j: int| from <= i < j < a.len() implies less((#[trigger] a[i]).0, (#[trigger] a[j]).0) by {
        assert(a[i] == e[i] && a[j] == e[j]);
    }
    assert forall|i: int, j: int| from <= i < j < b.len() implies less((#[trigger] b[i]).0, (#[trigger] b[j]).0) by {
        assert(b[i] == e[m + i] && b[j] == e[m + j]);
    }
}

proof fn lemma_cut_leaf(e: Seq<Pair>, kids: Seq<Tree>, lo: Key, hi: Option<Key>, m: int, x: Key)
    requires ordered(e, 0, lo, hi), 0 < m < e.len(),
    ensures look(e, kids, 0, x) ==
        if less(x, e[m].0) { look(e.take(m), kids, 0, x) } else { look(e.skip(m), kids, 0, x) },
{
    let k = e[m].0;
    let (a, b) = (e.take(m), e.skip(m));
    lemma_cut_keys(e, 0, lo, hi, m);
    if exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == x {
        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == x;
        lemma_look_at(e, kids, lo, hi, i);
        if i < m {
            assert(a[i] == e[i]);
            lemma_look_at(a, kids, lo, Some(k), i);
            assert(less(e[i].0, e[m].0));
        } else {
            assert(b[i - m] == e[i]);
            lemma_look_at(b, kids, k, hi, i - m);
            if i > m { assert(less(e[m].0, e[i].0)); lemma_not_less_twice(k, x); } else { lemma_not_less_itself(k); }
        }
    } else {
        assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]).0 != x by { assert(a[i] == e[i]); }
        assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).0 != x by { assert(b[i] == e[m + i]); }
    }
}

proof fn lemma_cut_leads(e: Seq<Pair>, kids: Seq<Tree>, m: int)
    requires leads_to(e, kids), 0 < m < e.len(),
    ensures leads_to(e.take(m), kids.take(m)), leads_to(e.skip(m), kids.skip(m)),
{
    assert forall|i: int| 0 <= i < e.skip(m).len() implies #[trigger] points_to(e.skip(m)[i].1, kids.skip(m)[i]) by {
        assert(points_to(e[m + i].1, kids[m + i]));
    }
    assert forall|i: int| 0 <= i < e.take(m).len() implies #[trigger] points_to(e.take(m)[i].1, kids.take(m)[i]) by {
        assert(points_to(e[i].1, kids[i]));
    }
}

proof fn lemma_cut_kids(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, m: int)
    requires in_order(e, kids, h, lo, hi), h > 0, 0 < m < e.len(),
    ensures in_order(e.take(m), kids.take(m), h, lo, Some(e[m].0)), in_order(e.skip(m), kids.skip(m), h, e[m].0, hi),
{
    let (a, b, left, right, k) = (e.take(m), e.skip(m), kids.take(m), kids.skip(m), e[m].0);
    lemma_cut_keys(e, 1, lo, hi, m);
    assert forall|i: int| 0 <= i < left.len() implies
        shape(#[trigger] left[i], (h - 1) as nat, low(a, i, lo), high(a, i, Some(k)))
    by { assert(shape(kids[i], (h - 1) as nat, low(e, i, lo), high(e, i, hi))); }
    assert forall|i: int| 0 <= i < right.len() implies
        shape(#[trigger] right[i], (h - 1) as nat, low(b, i, k), high(b, i, hi))
    by { assert(shape(kids[m + i], (h - 1) as nat, low(e, m + i, lo), high(e, m + i, hi))); }
    lemma_cut_leads(e, kids, m);
}

proof fn lemma_cut_look(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, m: int, x: Key)
    requires ordered(e, 1, lo, hi), kids.len() == e.len(), h > 0, 0 < m < e.len(),
    ensures look(e, kids, h, x) ==
        if less(x, e[m].0) { look(e.take(m), kids.take(m), h, x) } else { look(e.skip(m), kids.skip(m), h, x) },
{
    let (a, b, k) = (e.take(m), e.skip(m), e[m].0);
    lemma_cut_keys(e, 1, lo, hi, m);
    lemma_route(e, x, e.len());
    let r = route(e, x, e.len());
    if less(x, k) {
        if r > m { assert(less(e[m].0, e[r].0)); lemma_less(x, k, e[r].0); }
        assert(r < m);
        lemma_route_is(a, x, r, lo, Some(k));
        assert(kids.take(m)[r] == kids[r]);
    } else {
        assert(r >= m);
        lemma_route_is(b, x, r - m, k, hi);
        assert(kids.skip(m)[r - m] == kids[r]);
    }
}

// ------------------------------------------------- Changes at the bottom

/// Everything before entry `p` has smaller keys, and nothing after it does.
pub open spec fn is_place(e: Seq<Pair>, k: Key, p: int) -> bool {
    &&& 0 <= p <= e.len()
    &&& forall|i: int| 0 <= i < p ==> less((#[trigger] e[i]).0, k)
    &&& forall|i: int| p <= i < e.len() ==> !less((#[trigger] e[i]).0, k)
}

pub open spec fn is_there(e: Seq<Pair>, k: Key, p: int) -> bool { p < e.len() && e[p].0 == k }

/// The entries after a change.
pub open spec fn leaf_after(e: Seq<Pair>, k: Key, p: int, value: Option<Value>) -> Seq<Pair> {
    match value {
        Some(v) => if is_there(e, k, p) { e.update(p, (k, v)) } else { e.insert(p, (k, v)) },
        None => if is_there(e, k, p) { e.remove(p) } else { e },
    }
}

proof fn lemma_leaf_order(e: Seq<Pair>, lo: Key, hi: Option<Key>, k: Key, p: int, value: Option<Value>)
    requires ordered(e, 0, lo, hi), is_place(e, k, p), inside(k, lo, hi),
    ensures ordered(leaf_after(e, k, p, value), 0, lo, hi),
{
    let n = leaf_after(e, k, p, value);
    let old = |i: int| if value is Some && !is_there(e, k, p) { if i < p { i } else { i - 1 } }
        else if value is None && is_there(e, k, p) { if i < p { i } else { i + 1 } } else { i };
    let is_new = |i: int| value is Some && i == p;
    assert forall|i: int| 0 <= i < n.len() implies
        if is_new(i) { (#[trigger] n[i]).0 == k } else { 0 <= old(i) < e.len() && n[i] == e[old(i)] } by {}
    assert forall|i: int| 0 <= i < n.len() implies inside((#[trigger] n[i]).0, lo, hi) by {
        if !is_new(i) { assert(inside(e[old(i)].0, lo, hi)); }
    }
    assert forall|i: int, j: int| 0 <= i < j < n.len() implies less((#[trigger] n[i]).0, (#[trigger] n[j]).0) by {
        if is_new(i) {
            let q = old(j);
            assert(!less(e[q].0, k));
            lemma_one_is_less(e[q].0, k);
            if e[q].0 == k {
                // Then it is the entry that has been replaced, or one after that.
                if q > p { assert(less(e[p].0, e[q].0)); }
            }
        } else if is_new(j) {
            assert(less(e[old(i)].0, k));
        } else {
            assert(less(e[old(i)].0, e[old(j)].0));
        }
    }
}

/// Nothing with this key: then there is nothing to find.
proof fn lemma_look_nothing(e: Seq<Pair>, kids: Seq<Tree>, x: Key)
    requires forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).0 != x,
    ensures look(e, kids, 0, x) is None,
{
}

proof fn lemma_removed(e: Seq<Pair>, kids: Seq<Tree>, lo: Key, hi: Option<Key>, k: Key, p: int)
    requires ordered(e, 0, lo, hi), is_place(e, k, p),
    ensures look(leaf_after(e, k, p, None), kids, 0, k) is None,
{
    let n = leaf_after(e, k, p, None);
    lemma_not_less_itself(k);
    assert forall|i: int| 0 <= i < n.len() implies (#[trigger] n[i]).0 != k by {
        if i < p { assert(n[i] == e[i]); }
        else if is_there(e, k, p) { assert(n[i] == e[i + 1]); assert(less(e[p].0, e[i + 1].0)); }
        else { assert(n[i] == e[i]); if i > p { assert(less(e[p].0, e[i].0)); assert(!less(e[p].0, k)); } }
    }
    lemma_look_nothing(n, kids, k);
}

/// Where another entry is afterwards.
proof fn lemma_others_stay(e: Seq<Pair>, k: Key, p: int, value: Option<Value>, i: int) -> (j: int)
    requires is_place(e, k, p), 0 <= i < e.len(), e[i].0 != k,
    ensures 0 <= j < leaf_after(e, k, p, value).len(), leaf_after(e, k, p, value)[j] == e[i],
{
    if value is Some && !is_there(e, k, p) && i >= p { i + 1 }
    else if value is None && is_there(e, k, p) && i > p { i - 1 } else { i }
}

/// And where it was before.
proof fn lemma_others_were(e: Seq<Pair>, k: Key, p: int, value: Option<Value>, i: int) -> (j: int)
    requires is_place(e, k, p), 0 <= i < leaf_after(e, k, p, value).len(), leaf_after(e, k, p, value)[i].0 != k,
    ensures 0 <= j < e.len(), leaf_after(e, k, p, value)[i] == e[j],
{
    if value is Some && !is_there(e, k, p) && i > p { i - 1 }
    else if value is None && is_there(e, k, p) && i >= p { i + 1 } else { i }
}

proof fn lemma_leaf_look(e: Seq<Pair>, kids: Seq<Tree>, lo: Key, hi: Option<Key>, k: Key, p: int, value: Option<Value>, x: Key)
    requires ordered(e, 0, lo, hi), is_place(e, k, p), inside(k, lo, hi),
    ensures look(leaf_after(e, k, p, value), kids, 0, x) == if x == k { value } else { look(e, kids, 0, x) },
{
    hide(leaf_after);
    hide(is_place);
    let n = leaf_after(e, k, p, value);
    lemma_leaf_order(e, lo, hi, k, p, value);
    if x == k {
        if value is Some {
            assert(0 <= p < n.len() && n[p] == (k, value->0)) by { reveal(leaf_after); reveal(is_place); }
            lemma_look_at(n, kids, lo, hi, p);
        } else {
            lemma_removed(e, kids, lo, hi, k, p);
        }
    } else if exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == x {
        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == x;
        lemma_look_at(e, kids, lo, hi, i);
        let j = lemma_others_stay(e, k, p, value, i);
        lemma_look_at(n, kids, lo, hi, j);
    } else {
        assert forall|i: int| 0 <= i < n.len() implies (#[trigger] n[i]).0 != x by {
            if n[i].0 == x { let j = lemma_others_were(e, k, p, value, i); assert(e[j].0 == x); }
        }
        lemma_look_nothing(n, kids, x);
        lemma_look_nothing(e, kids, x);
    }
}

// ---------------------------------------------------- Changes further up

/// What comes out of a change: the tree is gone, or there is a new one, or two, and then the key
/// where the second one begins.
pub open spec fn out_ok(ts: Seq<Tree>, second: Key, h: nat, lo: Key, hi: Option<Key>) -> bool {
    &&& ts.len() <= 2
    &&& ts.len() == 1 ==> shape(ts[0], h, lo, hi)
    &&& ts.len() == 2 ==> less(lo, second) && inside(second, lo, hi) && second.len() <= LONGEST_KEY
            && shape(ts[0], h, lo, Some(second)) && shape(ts[1], h, second, hi)
}

pub open spec fn find_in(ts: Seq<Tree>, second: Key, h: nat, k: Key) -> Option<Value> {
    if ts.len() == 0 { None } else if ts.len() == 1 || less(k, second) { find(ts[0], h, k) } else { find(ts[1], h, k) }
}

/// Entry `i` leads to one other tree.
proof fn lemma_replace(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, i: int, v: Value, t: Tree)
    requires
        in_order(e, kids, h, lo, hi), h > 0, 0 <= i < e.len(), points_to(v, t),
        shape(t, (h - 1) as nat, low(e, i, lo), high(e, i, hi)),
    ensures ({
        let (n, ks) = (e.update(i, (e[i].0, v)), kids.update(i, t));
        &&& in_order(n, ks, h, lo, hi)
        &&& forall|k: Key| #[trigger] look(n, ks, h, k) == if route(e, k, e.len()) == i { find(t, (h - 1) as nat, k) } else { look(e, kids, h, k) }
    }),
{
    let (n, ks) = (e.update(i, (e[i].0, v)), kids.update(i, t));
    assert forall|j: int| 0 <= j < n.len() implies (#[trigger] n[j]).0 == e[j].0 by {}
    assert(ordered(n, 1, lo, hi)) by {
        assert forall|a: int, b: int| 1 <= a < b < n.len() implies less((#[trigger] n[a]).0, (#[trigger] n[b]).0) by {
            assert(less(e[a].0, e[b].0));
        }
        assert forall|a: int| 1 <= a < n.len() implies inside((#[trigger] n[a]).0, lo, hi) && less(lo, n[a].0) by {
            assert(inside(e[a].0, lo, hi));
        }
    }
    assert(leads_to(n, ks)) by {
        assert forall|j: int| 0 <= j < n.len() implies #[trigger] points_to(n[j].1, ks[j]) by {
            if j != i { assert(points_to(e[j].1, kids[j])); }
        }
    }
    assert forall|j: int| 0 <= j < ks.len() implies shape(#[trigger] ks[j], (h - 1) as nat, low(n, j, lo), high(n, j, hi)) by {
        if j != i { assert(shape(kids[j], (h - 1) as nat, low(e, j, lo), high(e, j, hi))); }
    }
    assert forall|k: Key| #[trigger] look(n, ks, h, k)
        == if route(e, k, e.len()) == i { find(t, (h - 1) as nat, k) } else { look(e, kids, h, k) } by {
        lemma_route(e, k, e.len());
        let r = route(e, k, e.len());
        lemma_route_is(n, k, r, lo, hi);
        assert(ks[r] == if r == i { t } else { kids[r] });
    }
}

/// Entry `i` is gone. (There are others.)
proof fn lemma_take_out(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, i: int)
    requires in_order(e, kids, h, lo, hi), h > 0, 0 <= i < e.len(), e.len() > 1,
    ensures ({
        let (n, ks) = (e.remove(i), kids.remove(i));
        &&& in_order(n, ks, h, lo, hi)
        &&& forall|k: Key| inside(k, lo, hi) ==> #[trigger] look(n, ks, h, k) == if route(e, k, e.len()) == i { None } else { look(e, kids, h, k) }
    }),
{
    let (n, ks) = (e.remove(i), kids.remove(i));
    let old = |j: int| if j < i { j } else { j + 1 };
    assert forall|j: int| 0 <= j < n.len() implies #[trigger] n[j] == e[old(j)] && ks[j] == kids[old(j)] by {}
    assert(ordered(n, 1, lo, hi)) by {
        assert forall|a: int, b: int| 1 <= a < b < n.len() implies less((#[trigger] n[a]).0, (#[trigger] n[b]).0) by {
            assert(less(e[old(a)].0, e[old(b)].0));
        }
        assert forall|a: int| 1 <= a < n.len() implies inside((#[trigger] n[a]).0, lo, hi) && less(lo, n[a].0) by {
            assert(inside(e[old(a)].0, lo, hi));
        }
    }
    assert(leads_to(n, ks)) by {
        assert forall|j: int| 0 <= j < n.len() implies #[trigger] points_to(n[j].1, ks[j]) by {
            assert(points_to(e[old(j)].1, kids[old(j)]));
        }
    }
    assert forall|j: int| 0 <= j < ks.len() implies shape(#[trigger] ks[j], (h - 1) as nat, low(n, j, lo), high(n, j, hi)) by {
        let q = old(j);
        let t = kids[q];
        assert(ks[j] == t);
        assert(shape(t, (h - 1) as nat, low(e, q, lo), high(e, q, hi)));
        if j == i - 1 {
            // It now covers what the one that is gone did.
            lemma_end_later(t.entries, t.kids, (h - 1) as nat, low(e, q, lo), high(e, q, hi), high(n, j, hi));
        } else if i == 0 && j == 0 {
            assert(less(lo, e[1].0));
            lemma_begin_earlier(t.entries, t.kids, (h - 1) as nat, e[1].0, high(e, q, hi), lo);
        }
    }
    assert forall|k: Key| inside(k, lo, hi) implies #[trigger] look(n, ks, h, k)
        == if route(e, k, e.len()) == i { None } else { look(e, kids, h, k) } by {
        lemma_route_bounds(e, k, lo, hi);
        let r = route(e, k, e.len());
        if r == i {
            let q = if i == 0 { 0int } else { i - 1 };
            if i > 0 && q > 0 { assert(less(e[q].0, e[i].0)); lemma_less_or_same(e[q].0, e[i].0, k); lemma_not_less_twice(e[q].0, e[i].0); }
            if i + 1 < e.len() { assert(less(k, e[i + 1].0)); }
            assert(n[q] == e[old(q)]);
            if q + 1 < n.len() { assert(n[q + 1] == e[old(q + 1)]); if i == 0 { lemma_less(k, e[1].0, e[2].0); } }
            lemma_route_is(n, k, q, lo, hi);
            // That tree has nothing there.
            let t = kids[old(q)];
            assert(ks[q] == t);
            assert(shape(t, (h - 1) as nat, low(e, old(q), lo), high(e, old(q), hi)));
            if find(t, (h - 1) as nat, k) is Some {
                lemma_found_inside(t.entries, t.kids, (h - 1) as nat, low(e, old(q), lo), high(e, old(q), hi), k);
            }
        } else {
            let q = if r < i { r } else { r - 1 };
            assert(old(q) == r);
            assert(n[q] == e[r]);
            if q + 1 < n.len() {
                assert(n[q + 1] == e[old(q + 1)]);
                if r + 1 == i { lemma_less(k, e[i].0, e[i + 1].0); }
            }
            lemma_route_is(n, k, q, lo, hi);
            assert(ks[q] == kids[r]);
        }
    }
}

/// If less is to the right of a tree, it can end later.
proof fn lemma_end_later(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, later: Option<Key>)
    requires in_order(e, kids, h, lo, hi), hi is Some, later matches Some(l) ==> less(hi->0, l),
    ensures in_order(e, kids, h, lo, later),
    decreases h,
{
    let from = if h == 0 { 0int } else { 1 };
    assert forall|i: int| from <= i < e.len() implies inside((#[trigger] e[i]).0, lo, later) by {
        assert(inside(e[i].0, lo, hi));
        if let Some(l) = later { lemma_less(e[i].0, hi->0, l); }
    }
    if h > 0 {
        let q = e.len() - 1;
        let t = kids[q];
        assert(shape(t, (h - 1) as nat, low(e, q, lo), hi));
        lemma_end_later(t.entries, t.kids, (h - 1) as nat, low(e, q, lo), hi, later);
        assert forall|i: int| 0 <= i < kids.len() implies
            shape(#[trigger] kids[i], (h - 1) as nat, low(e, i, lo), high(e, i, later))
        by { assert(shape(kids[i], (h - 1) as nat, low(e, i, lo), high(e, i, hi))); }
    }
}

/// Entry `i` leads to a tree that ends earlier, and after it comes a new one.
proof fn lemma_put_in(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, i: int, second: Key, v: Value, t: Tree, w: Value, u: Tree)
    requires
        in_order(e, kids, h, lo, hi), h > 0, 0 <= i < e.len(), points_to(v, t), points_to(w, u),
        less(low(e, i, lo), second), inside(second, low(e, i, lo), high(e, i, hi)),
        shape(t, (h - 1) as nat, low(e, i, lo), Some(second)), shape(u, (h - 1) as nat, second, high(e, i, hi)),
    ensures ({
        let (n, ks) = (e.update(i, (e[i].0, v)).insert(i + 1, (second, w)), kids.update(i, t).insert(i + 1, u));
        &&& in_order(n, ks, h, lo, hi)
        &&& forall|k: Key| #[trigger] look(n, ks, h, k) == if route(e, k, e.len()) != i { look(e, kids, h, k) }
                else if less(k, second) { find(t, (h - 1) as nat, k) } else { find(u, (h - 1) as nat, k) }
    }),
{
    let (n, ks) = (e.update(i, (e[i].0, v)).insert(i + 1, (second, w)), kids.update(i, t).insert(i + 1, u));
    let old = |j: int| if j <= i { j } else { j - 1 };
    assert forall|j: int| 0 <= j < n.len() && j != i + 1 implies (#[trigger] n[j]).0 == e[old(j)].0 by {}
    assert(n[i + 1] == (second, w));
    lemma_kid_bounds(e, i, lo, hi, second);
    lemma_less_or_same(lo, low(e, i, lo), second);
    if i > 0 { assert(less(lo, e[i].0)); lemma_less(lo, e[i].0, second); } 
    assert(ordered(n, 1, lo, hi)) by {
        assert forall|a: int, b: int| 1 <= a < b < n.len() implies less((#[trigger] n[a]).0, (#[trigger] n[b]).0) by {
            if a == i + 1 {
                if b > i + 2 { assert(less(e[i + 1].0, e[b - 1].0)); lemma_less(second, e[i + 1].0, e[b - 1].0); }
            } else if b == i + 1 {
                if a < i { assert(less(e[a].0, e[i].0)); lemma_less(e[a].0, e[i].0, second); }
            } else {
                assert(less(e[old(a)].0, e[old(b)].0));
            }
        }
        assert forall|a: int| 1 <= a < n.len() implies inside((#[trigger] n[a]).0, lo, hi) && less(lo, n[a].0) by {
            if a != i + 1 { assert(inside(e[old(a)].0, lo, hi)); }
        }
    }
    assert(leads_to(n, ks)) by {
        assert forall|j: int| 0 <= j < n.len() implies #[trigger] points_to(n[j].1, ks[j]) by {
            if j != i && j != i + 1 { assert(points_to(e[old(j)].1, kids[old(j)])); assert(ks[j] == kids[old(j)]); }
        }
    }
    assert forall|j: int| 0 <= j < ks.len() implies shape(#[trigger] ks[j], (h - 1) as nat, low(n, j, lo), high(n, j, hi)) by {
        if j != i && j != i + 1 {
            assert(ks[j] == kids[old(j)]);
            assert(shape(kids[old(j)], (h - 1) as nat, low(e, old(j), lo), high(e, old(j), hi)));
        }
    }
    assert forall|k: Key| #[trigger] look(n, ks, h, k) == if route(e, k, e.len()) != i { look(e, kids, h, k) }
        else if less(k, second) { find(t, (h - 1) as nat, k) } else { find(u, (h - 1) as nat, k) } by {
        lemma_route(e, k, e.len());
        let r = route(e, k, e.len());
        if r == i {
            let q = if less(k, second) { i } else { i + 1 };
            if q + 1 < n.len() { assert(n[q + 1].0 == if q == i { second } else { e[i + 1].0 }); }
            lemma_route_is(n, k, q, lo, hi);
            assert(ks[q] == if q == i { t } else { u });
        } else {
            let q = if r < i { r } else { r + 1 };
            if q + 1 < n.len() { assert(n[q + 1].0 == e[r + 1].0); }
            lemma_route_is(n, k, q, lo, hi);
            assert(ks[q] == kids[r]);
        }
    }
}

// ------------------------------------------------------------ Trees together

/// Parts of a list of trees, and what is between them.
proof fn lemma_all_parts(m: Map<int, Block>, ts: Seq<Tree>, h: nat, n: int)
    requires all_on(m, ts, h), 0 <= n <= ts.len(),
    ensures
        all_on(m, ts.take(n), h), all_on(m, ts.skip(n), h),
        forall|x: int| #[trigger] any_has(ts, h, x) <==> any_has(ts.take(n), h, x) || any_has(ts.skip(n), h, x),
        forall|x: int| !(#[trigger] any_has(ts.take(n), h, x) && any_has(ts.skip(n), h, x)),
{
    let (a, b) = (ts.take(n), ts.skip(n));
    assert(forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == ts[i]);
    assert(forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] == ts[n + i]);
    assert forall|x: int| #[trigger] any_has(ts, h, x) <==> any_has(a, h, x) || any_has(b, h, x) by {
        if any_has(ts, h, x) {
            let i = choose|i: int| 0 <= i < ts.len() && has_block(#[trigger] ts[i], h, x);
            if i < n { assert(has_block(a[i], h, x)); } else { assert(has_block(b[i - n], h, x)); }
        }
        if any_has(a, h, x) {
            let i = choose|i: int| 0 <= i < a.len() && has_block(#[trigger] a[i], h, x);
            assert(has_block(ts[i], h, x));
        }
        if any_has(b, h, x) {
            let i = choose|i: int| 0 <= i < b.len() && has_block(#[trigger] b[i], h, x);
            assert(has_block(ts[n + i], h, x));
        }
    }
    assert forall|x: int| !(#[trigger] any_has(a, h, x) && any_has(b, h, x)) by {
        if any_has(a, h, x) && any_has(b, h, x) {
            let i = choose|i: int| 0 <= i < a.len() && has_block(#[trigger] a[i], h, x);
            let j = choose|j: int| 0 <= j < b.len() && has_block(#[trigger] b[j], h, x);
            assert(has_block(ts[i], h, x) && has_block(ts[n + j], h, x));
        }
    }
    assert forall|i: int, j: int, x: int| 0 <= i < j < b.len() implies
        !(#[trigger] has_block(b[i], h, x) && #[trigger] has_block(b[j], h, x))
    by { assert(!(has_block(ts[n + i], h, x) && has_block(ts[n + j], h, x))); }
}

proof fn lemma_all_joined(m: Map<int, Block>, a: Seq<Tree>, b: Seq<Tree>, h: nat)
    requires all_on(m, a, h), all_on(m, b, h), forall|x: int| !(#[trigger] any_has(a, h, x) && any_has(b, h, x)),
    ensures
        all_on(m, a + b, h),
        forall|x: int| #[trigger] any_has(a + b, h, x) <==> any_has(a, h, x) || any_has(b, h, x),
{
    let (ts, n) = (a + b, a.len() as int);
    assert(forall|i: int| 0 <= i < n ==> ts[i] == #[trigger] a[i]);
    assert(forall|i: int| 0 <= i < b.len() ==> ts[n + i] == #[trigger] b[i]);
    assert forall|x: int| #[trigger] any_has(ts, h, x) <==> any_has(a, h, x) || any_has(b, h, x) by {
        if any_has(ts, h, x) {
            let i = choose|i: int| 0 <= i < ts.len() && has_block(#[trigger] ts[i], h, x);
            if i < n { assert(has_block(a[i], h, x)); } else { assert(has_block(b[i - n], h, x)); }
        }
        if any_has(a, h, x) {
            let i = choose|i: int| 0 <= i < a.len() && has_block(#[trigger] a[i], h, x);
            assert(has_block(ts[i], h, x));
        }
        if any_has(b, h, x) {
            let i = choose|i: int| 0 <= i < b.len() && has_block(#[trigger] b[i], h, x);
            assert(has_block(ts[n + i], h, x));
        }
    }
    assert forall|i: int| 0 <= i < ts.len() implies is_on(m, #[trigger] ts[i], h) by {
        if i < n { assert(is_on(m, a[i], h)); } else { assert(is_on(m, b[i - n], h)); }
    }
    assert forall|i: int, j: int, x: int| 0 <= i < j < ts.len() implies
        !(#[trigger] has_block(ts[i], h, x) && #[trigger] has_block(ts[j], h, x))
    by {
        if has_block(ts[i], h, x) && has_block(ts[j], h, x) {
            if j < n { assert(has_block(a[i], h, x) && has_block(a[j], h, x)); }
            else if i >= n { assert(has_block(b[i - n], h, x) && has_block(b[j - n], h, x)); }
            else {
                assert(has_block(a[i], h, x) && has_block(b[j - n], h, x));
                assert(any_has(a, h, x) && any_has(b, h, x));
            }
        }
    }
}

proof fn lemma_all_have(m: Map<int, Block>, ts: Seq<Tree>, h: nat, x: int)
    requires all_on(m, ts, h), any_has(ts, h, x),
    ensures m.contains_key(x),
{
    let i = choose|i: int| 0 <= i < ts.len() && has_block(#[trigger] ts[i], h, x);
    lemma_on_has(m, ts[i], h, x);
}

proof fn lemma_total_joined(a: Seq<Pair>, b: Seq<Pair>)
    ensures total(a + b) == total(a) + total(b),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_total_joined(a, b.drop_last());
    }
}

proof fn lemma_total_one(p: Pair)
    ensures total(seq![p]) == size_of(p),
{
    reveal_with_fuel(total, 2);
    assert(seq![p].drop_last() =~= seq![]);
    assert(seq![p].last() == p);
}

/// How much room it takes to change, add or remove an entry.
proof fn lemma_total_changes(e: Seq<Pair>, i: int, p: Pair)
    requires 0 <= i <= e.len(),
    ensures
        total(e.insert(i, p)) == total(e) + size_of(p),
        i < e.len() ==> total(e.update(i, p)) == total(e) - size_of(e[i]) + size_of(p),
        i < e.len() ==> total(e.remove(i)) == total(e) - size_of(e[i]),
{
    let (a, b) = (e.take(i), e.skip(i));
    lemma_total_one(p);
    assert(e =~= a + b);
    lemma_total_joined(a, b);
    assert(e.insert(i, p) =~= a + (seq![p] + b));
    lemma_total_joined(seq![p], b);
    lemma_total_joined(a, seq![p] + b);
    if i < e.len() {
        let c = e.skip(i + 1);
        lemma_total_one(e[i]);
        assert(b =~= seq![e[i]] + c);
        lemma_total_joined(seq![e[i]], c);
        assert(e.update(i, p) =~= a + (seq![p] + c));
        lemma_total_joined(seq![p], c);
        lemma_total_joined(a, seq![p] + c);
        assert(e.remove(i) =~= a + c);
        lemma_total_joined(a, c);
    }
}

// --------------------------------------------------------------- 4. Code

/// The most that a change adds to a node.
pub const LARGEST: usize = 4 + LONGEST_KEY + LONGEST_VALUE;

/// What has become of a tree: the blocks where the new ones begin, and the first key of the second.
pub enum Out {
    Nothing,
    One(Ptr),
    Two(Ptr, Vec<u8>, Ptr),
}

impl Out {
    pub open spec fn second(self) -> Key {
        match self { Out::Two(_, k, _) => k@, _ => seq![] }
    }

    pub open spec fn is(self, ts: Seq<Tree>) -> bool {
        match self {
            Out::Nothing => ts.len() == 0,
            Out::One(b) => ts.len() == 1 && begins_at(ts[0], b),
            Out::Two(b, _, c) => ts.len() == 2 && begins_at(ts[0], b) && begins_at(ts[1], c),
        }
    }
}

fn push_word(v: &mut Vec<u8>, b: u64)
    ensures
        final(v)@.len() == old(v)@.len() + 8, final(v)@.take(old(v)@.len() as int) == old(v)@,
        word(final(v)@, old(v)@.len() as int) == b,
{
    v.push(b as u8);
    v.push((b >> 8) as u8);
    v.push((b >> 16) as u8);
    v.push((b >> 24) as u8);
    v.push((b >> 32) as u8);
    v.push((b >> 40) as u8);
    v.push((b >> 48) as u8);
    v.push((b >> 56) as u8);
    assert(b == (b as u8) as u64 | (((b >> 8) as u8) as u64) << 8 | (((b >> 16) as u8) as u64) << 16
        | (((b >> 24) as u8) as u64) << 24 | (((b >> 32) as u8) as u64) << 32 | (((b >> 40) as u8) as u64) << 40
        | (((b >> 48) as u8) as u64) << 48 | (((b >> 56) as u8) as u64) << 56) by (bit_vector);
    assert(v@.take(old(v)@.len() as int) =~= old(v)@);
}

pub fn read_word(v: &Vec<u8>, at: usize) -> (b: u64)
    requires at + 8 <= v@.len(),
    ensures b == word(v@, at as int),
{
    let count = v.len();
    assert(at + 8 <= count);
    v[at] as u64 | (v[at + 1] as u64) << 8 | (v[at + 2] as u64) << 16 | (v[at + 3] as u64) << 24
        | (v[at + 4] as u64) << 32 | (v[at + 5] as u64) << 40 | (v[at + 6] as u64) << 48 | (v[at + 7] as u64) << 56
}

pub fn pointer(p: Ptr) -> (v: Vec<u8>)
    ensures v@.len() == 16, word(v@, 0) == p.block, word(v@, 8) == p.sum,
{
    let mut v = Vec::with_capacity(16);
    push_word(&mut v, p.block);
    let ghost first = v@;
    push_word(&mut v, p.sum);
    proof { assert forall|i: int| 0 <= i < 8 implies v@[i] == first[i] by { assert(v@.take(8)[i] == v@[i]); } }
    v
}

pub fn read_pointer(v: &Vec<u8>) -> (p: Ptr)
    requires v@.len() == 16,
    ensures p.block == word(v@, 0), p.sum == word(v@, 8),
{
    Ptr { block: read_word(v, 0), sum: read_word(v, 8) }
}

/// The errors are the same everywhere: after `Disk`, nothing works any more. After `Full`, one has
/// to `undo`.
pub open spec fn error_ok<D: Device>(e: Problem, new: Store<D>) -> bool {
    e != Problem::Format && (e == Problem::Disk <==> new.failed)
}

/// Read a node of a tree.
fn load<D: Device>(store: &mut Store<D>, p: Ptr, e: Ghost<Seq<Pair>>) -> (r: Result<Vec<Entry>, Problem>)
    requires
        old(store).ok(), !old(store).failed, old(store).live().contains_key(p.block as int),
        parse(old(store).live()[p.block as int]) == Some(e@), sum_of(old(store).live()[p.block as int]) == p.sum,
    ensures
        final(store).ok(), is_later(*final(store), *old(store)), final(store).live() == old(store).live(),
        r matches Ok(v) ==> !final(store).failed && pairs(v@) == e@ && final(store).log == old(store).log,
        r matches Err(p) ==> p == Problem::Disk && final(store).failed,
{
    let mut block = [0u8; BLOCK];
    store.read(p.block, &mut block)?;
    if checksum(&block) == p.sum {
        if let Some(v) = read_node(&block) { return Ok(v); }
    }
    // According to our model of disks, this cannot happen. But real ones break. Then we stop at
    // once, before we do more harm.
    assert(false);
    store.failed = true;
    Err(Problem::Disk)
}

/// Write one node, which leads to `kids`.
fn add_node<D: Device>(store: &mut Store<D>, v: &Vec<Entry>, from: usize, to: usize,
    kids: Ghost<Seq<Tree>>, h: Ghost<nat>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<(Ptr, Ghost<Tree>), Problem>)
    requires
        old(store).ok(), !old(store).failed, from <= to <= v@.len(), ({
            let e = pairs(v@).subrange(from as int, to as int);
            fits(e) && in_order(e, kids@, h@, lo@, hi@)
        }),
        h@ > 0 ==> all_on(old(store).live(), kids@, (h@ - 1) as nat),
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((b, t)) ==> {
            &&& !final(store).failed && !old(store).uses(b.block as int)
            &&& t@ == (Tree { block: b.block as int, sum: b.sum, entries: pairs(v@).subrange(from as int, to as int), kids: kids@ })
            &&& shape(t@, h@, lo@, hi@) && is_on(final(store).live(), t@, h@)
            &&& final(store).live().dom() == old(store).live().dom().insert(b.block as int)
            &&& forall|x: int| #[trigger] old(store).live().contains_key(x) ==> final(store).live()[x] == old(store).live()[x]
        },
{
    let block = write_node(v, from, to);
    let b = store.add(&block)?;
    let sum = checksum(&block);
    let ghost t = Tree { block: b as int, sum, entries: pairs(v@).subrange(from as int, to as int), kids: kids@ };
    proof {
        let (m, n) = (old(store).live(), store.live());
        assert(!m.contains_key(b as int)) by { if m.contains_key(b as int) { assert(old(store).uses(b as int)); } }
        if h@ > 0 {
            let g = (h@ - 1) as nat;
            assert forall|x: int| #[trigger] any_has(kids@, g, x) implies n.contains_key(x) && n[x] == m[x] by {
                lemma_all_have(m, kids@, g, x);
            }
            lemma_all_stay(m, n, kids@, g);
            if any_has(kids@, g, b as int) { lemma_all_have(m, kids@, g, b as int); }
        }
    }
    Ok((Ptr { block: b, sum }, Ghost(t)))
}

/// What `emit` promises.
pub open spec fn emitted<D: Device>(new: Store<D>, old: Store<D>, e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key,
    hi: Option<Key>, out: Out, ts: Seq<Tree>) -> bool
{
    &&& !new.failed && out.is(ts) && out_ok(ts, out.second(), h, lo, hi) && all_on(new.live(), ts, h)
    &&& forall|x: int| #[trigger] any_has(ts, h, x) ==> h > 0 && any_has(kids, (h - 1) as nat, x) || !old.uses(x)
    &&& h > 0 ==> forall|x: int| #[trigger] any_has(kids, (h - 1) as nat, x) ==> any_has(ts, h, x)
    &&& forall|x: int| #[trigger] new.live().contains_key(x) <==> old.live().contains_key(x) || any_has(ts, h, x)
    &&& forall|k: Key| #[trigger] find_in(ts, out.second(), h, k) == look(e, kids, h, k)
}

/// How many bytes do these entries need?
fn size_of_all(v: &Vec<Entry>) -> (size: usize)
    requires 2 + total(pairs(v@)) <= BLOCK + LARGEST,
    ensures size == total(pairs(v@)),
{
    let ghost e = pairs(v@);
    let (mut size, mut i) = (0usize, 0usize);
    assert(e.take(0) =~= seq![]);
    while i < v.len()
        invariant
            i <= v@.len(), e == pairs(v@), size == total(e.take(i as int)), 2 + total(e) <= BLOCK + LARGEST,
        decreases v@.len() - i,
    {
        proof { lemma_total(e, i as int); }
        size = size + 4 + v[i].key.len() + v[i].value.len();
        i += 1;
    }
    assert(e.take(i as int) =~= e);
    size
}

/// Where to cut, so that both parts fit: after half of the bytes.
fn middle_of(v: &Vec<Entry>, size: usize) -> (m: usize)
    requires are_short(pairs(v@)), size == total(pairs(v@)), BLOCK < 2 + size <= BLOCK + LARGEST,
    ensures 0 < m < v@.len(), fits(pairs(v@).take(m as int)), fits(pairs(v@).skip(m as int)),
{
    let ghost e = pairs(v@);
    let (half, mut m, mut left) = (size / 2, 0usize, 0usize);
    assert(e.take(0) =~= seq![]);
    assert(e.take(e.len() as int) =~= e);
    while left < half
        invariant
            m <= v@.len(), e == pairs(v@), left == total(e.take(m as int)), size == total(e), half == size / 2,
            are_short(e), left <= half + LARGEST, BLOCK < 2 + size <= BLOCK + LARGEST, left < half ==> m < v@.len(),
            m == 0 ==> left == 0, e.take(e.len() as int) == e,
        decreases v@.len() - m,
    {
        proof { lemma_total(e, m as int); assert(e[m as int].0.len() <= LONGEST_KEY); }
        let count = v.len();
        assert(m < count);
        left = left + 4 + v[m].key.len() + v[m].value.len();
        m += 1;
    }
    proof {
        assert(e =~= e.take(m as int) + e.skip(m as int));
        lemma_total_joined(e.take(m as int), e.skip(m as int));
        assert(are_short(e.take(m as int)) && are_short(e.skip(m as int)));
    }
    m
}

/// Where to cut if the entry with this key is new: right after it, or before it, if there is at least half of it all on
/// the left. So when a file grows at its end, the blocks before that are full.
fn before_new(v: &Vec<Entry>, size: usize, middle: usize, key: &Vec<u8>) -> (m: usize)
    requires
        are_short(pairs(v@)), size == total(pairs(v@)), size <= BLOCK + LARGEST,
        0 < middle < v@.len(), fits(pairs(v@).take(middle as int)), fits(pairs(v@).skip(middle as int)),
    ensures 0 < m < v@.len(), fits(pairs(v@).take(m as int)), fits(pairs(v@).skip(m as int)),
{
    let ghost e = pairs(v@);
    let (mut m, mut left) = (0usize, 0usize);
    assert(e.take(0) =~= seq![]);
    while m < v.len() && !is_same(&v[m].key, key)
        invariant m <= v@.len(), e == pairs(v@), left == total(e.take(m as int)), are_short(e), size == total(e), left <= size <= BLOCK + LARGEST,
        decreases v@.len() - m,
    {
        proof {
            lemma_total(e, m as int);
            assert(e[m as int].0.len() <= LONGEST_KEY);
            assert(e =~= e.take(m + 1) + e.skip(m + 1));
            lemma_total_joined(e.take(m + 1), e.skip(m + 1));
        }
        left = left + 4 + v[m].key.len() + v[m].value.len();
        m += 1;
    }
    if m < v.len() && v.len() - m > 1 && left >= size / 2 {
        proof { lemma_total(e, m as int); assert(e[m as int].0.len() <= LONGEST_KEY); }
        let with_it = left + 4 + v[m].key.len() + v[m].value.len();
        proof {
            assert(e =~= e.take(m + 1) + e.skip(m + 1));
            lemma_total_joined(e.take(m + 1), e.skip(m + 1));
            assert(are_short(e.take(m + 1)) && are_short(e.skip(m + 1)));
        }
        if 2 + with_it <= BLOCK && 2 + (size - with_it) <= BLOCK { return m + 1; }
    }
    if m == 0 || m == v.len() || left < size / 2 || 2 + left > BLOCK || 2 + (size - left) > BLOCK { return middle; }
    proof {
        assert(e =~= e.take(m as int) + e.skip(m as int));
        lemma_total_joined(e.take(m as int), e.skip(m as int));
        assert(are_short(e.take(m as int)) && are_short(e.skip(m as int)));
    }
    m
}

/// Write these entries as two nodes, the second one beginning with entry `m`.
fn emit_two<D: Device>(store: &mut Store<D>, v: Vec<Entry>, m: usize,
    kids: Ghost<Seq<Tree>>, h: Ghost<nat>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<(Out, Ghost<Seq<Tree>>), Problem>)
    requires
        old(store).ok(), !old(store).failed, are_short(pairs(v@)), in_order(pairs(v@), kids@, h@, lo@, hi@),
        0 < m < v@.len(), fits(pairs(v@).take(m as int)), fits(pairs(v@).skip(m as int)),
        h@ > 0 ==> all_on(old(store).live(), kids@, (h@ - 1) as nat),
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((out, ts)) ==> emitted(*final(store), *old(store), pairs(v@), kids@, h@, lo@, hi@, out, ts@),
{
    hide(Store::ok);
    hide(is_later);
    hide(less);
    hide(fits);
    let ghost e = pairs(v@);
    let ghost g = (h@ - 1) as nat;
    proof {
        assert(e.subrange(0, m as int) =~= e.take(m as int));
        assert(e.subrange(m as int, e.len() as int) =~= e.skip(m as int));
    }
    let ghost second = e[m as int].0;
    let ghost (left_kids, right_kids) = if h@ == 0 { (kids@, kids@) } else { (kids@.take(m as int), kids@.skip(m as int)) };
    proof {
        if h@ == 0 {
            lemma_cut_keys(e, 0, lo@, hi@, m as int);
        } else {
            lemma_cut_keys(e, 1, lo@, hi@, m as int);
            lemma_cut_kids(e, kids@, h@, lo@, hi@, m as int);
            lemma_all_parts(store.live(), kids@, g, m as int);
        }
    }
    let (b, t) = add_node(store, &v, 0, m, Ghost(left_kids), h, lo, Ghost(Some(second)))?;
    let ghost middle = *store;
    proof {
        if h@ > 0 {
            assert forall|x: int| #[trigger] any_has(right_kids, g, x) implies
                middle.live().contains_key(x) && middle.live()[x] == old(store).live()[x]
            by { lemma_all_have(old(store).live(), right_kids, g, x); }
            lemma_all_stay(old(store).live(), middle.live(), right_kids, g);
        }
    }
    let (c, u) = match add_node(store, &v, m, v.len(), Ghost(right_kids), h, Ghost(second), hi) {
        Ok(x) => x,
        Err(p) => {
            proof { lemma_later(*store, middle, *old(store)); }
            return Err(p);
        }
    };
    let k = copy_of(v[m].key.as_slice(), 0, v[m].key.len());
    let ghost ts = seq![t@, u@];
    proof {
        lemma_later(*store, middle, *old(store));
        assert(k@ =~= second);
        lemma_two_nodes(*store, middle, *old(store), e, kids@, h@, m as int, t@, u@);
        lemma_two_nodes_look(e, kids@, h@, lo@, hi@, m as int, t@, u@, ts);
        assert(second.len() <= LONGEST_KEY);
    }
    Ok((Out::Two(b, k, c), Ghost(ts)))
}

/// Write these entries as one node, or as two if they need more room. The one with the key `new` was not there before.
fn emit<D: Device>(store: &mut Store<D>, v: Vec<Entry>, new: &Vec<u8>,
    kids: Ghost<Seq<Tree>>, h: Ghost<nat>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<(Out, Ghost<Seq<Tree>>), Problem>)
    requires
        old(store).ok(), !old(store).failed, v@.len() > 0, are_short(pairs(v@)),
        2 + total(pairs(v@)) <= BLOCK + LARGEST, in_order(pairs(v@), kids@, h@, lo@, hi@),
        h@ > 0 ==> all_on(old(store).live(), kids@, (h@ - 1) as nat),
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((out, ts)) ==> emitted(*final(store), *old(store), pairs(v@), kids@, h@, lo@, hi@, out, ts@),
{
    let ghost e = pairs(v@);
    let ghost g = (h@ - 1) as nat;
    let size = size_of_all(&v);
    if 2 + size <= BLOCK {
        assert(e.subrange(0, e.len() as int) =~= e);
        let (b, t) = add_node(store, &v, 0, v.len(), kids, h, lo, hi)?;
        let ghost ts = seq![t@];
        proof { lemma_one_node(*store, *old(store), e, kids@, h@, b.block as int, t@); }
        return Ok((Out::One(b), Ghost(ts)));
    }
    let mut m = middle_of(&v, size);
    m = before_new(&v, size, m, new);
    emit_two(store, v, m, kids, h, lo, hi)
}

proof fn lemma_one_node<D: Device>(new: Store<D>, old: Store<D>, e: Seq<Pair>, kids: Seq<Tree>, h: nat, b: int, t: Tree)
    requires
        t == (Tree { block: b, sum: t.sum, entries: e, kids }), is_on(new.live(), t, h), !old.uses(b),
        new.live().dom() == old.live().dom().insert(b), h > 0 ==> all_on(old.live(), kids, (h - 1) as nat),
    ensures ({
        let ts = seq![t];
        &&& all_on(new.live(), ts, h)
        &&& forall|x: int| #[trigger] any_has(ts, h, x) <==> x == b || h > 0 && any_has(kids, (h - 1) as nat, x)
        &&& forall|x: int| #[trigger] new.live().contains_key(x) <==> old.live().contains_key(x) || any_has(ts, h, x)
    }),
{
    let ts = seq![t];
    assert forall|x: int| #[trigger] any_has(ts, h, x) <==> x == b || h > 0 && any_has(kids, (h - 1) as nat, x) by {
        if x == b || h > 0 && any_has(kids, (h - 1) as nat, x) { assert(has_block(ts[0], h, x)); }
    }
    assert forall|x: int| #[trigger] new.live().contains_key(x) <==> old.live().contains_key(x) || any_has(ts, h, x) by {
        assert(new.live().contains_key(x) <==> new.live().dom().contains(x));
        if x != b && any_has(ts, h, x) { lemma_all_have(old.live(), kids, (h - 1) as nat, x); }
    }
}

proof fn lemma_two_nodes<D: Device>(new: Store<D>, middle: Store<D>, old: Store<D>, e: Seq<Pair>, kids: Seq<Tree>,
    h: nat, m: int, t: Tree, u: Tree)
    requires
        old.ok(), middle.ok(), !old.failed, !middle.failed, is_later(middle, old),
        0 < m < e.len(), h > 0 ==> kids.len() == e.len() && all_on(old.live(), kids, (h - 1) as nat),
        t == (Tree { block: t.block, sum: t.sum, entries: e.take(m), kids: if h == 0 { kids } else { kids.take(m) } }),
        u == (Tree { block: u.block, sum: u.sum, entries: e.skip(m), kids: if h == 0 { kids } else { kids.skip(m) } }),
        is_on(middle.live(), t, h), is_on(new.live(), u, h), !old.uses(t.block), !middle.uses(u.block),
        middle.live().dom() == old.live().dom().insert(t.block),
        new.live().dom() == middle.live().dom().insert(u.block),
        forall|x: int| #[trigger] middle.live().contains_key(x) ==> new.live()[x] == middle.live()[x],
    ensures ({
        let ts = seq![t, u];
        &&& all_on(new.live(), ts, h)
        &&& forall|x: int| #[trigger] any_has(ts, h, x) ==> h > 0 && any_has(kids, (h - 1) as nat, x) || !old.uses(x)
        &&& h > 0 ==> forall|x: int| #[trigger] any_has(kids, (h - 1) as nat, x) ==> any_has(ts, h, x)
        &&& forall|x: int| #[trigger] new.live().contains_key(x) <==> old.live().contains_key(x) || any_has(ts, h, x)
    }),
{
    let ts = seq![t, u];
    let g = (h - 1) as nat;
    if h > 0 { lemma_all_parts(old.live(), kids, g, m); }
    assert forall|x: int| old.uses(x) implies #[trigger] middle.uses(x) by {
        lemma_in_use_grows(middle.saved@.blocks.dom(), middle.log@, old.log@.len() as int, x);
    }
    assert(middle.live().dom().contains(t.block));
    assert(middle.live().contains_key(t.block));
    assert(middle.uses(t.block));
    assert(!old.uses(u.block));
    assert forall|x: int| #[trigger] old.live().contains_key(x) implies old.uses(x) by {}
    // Which blocks both have.
    assert forall|x: int| #[trigger] has_block(t, h, x) <==> x == t.block || h > 0 && any_has(kids.take(m), g, x) by {}
    assert forall|x: int| #[trigger] has_block(u, h, x) <==> x == u.block || h > 0 && any_has(kids.skip(m), g, x) by {}
    assert forall|x: int| h > 0 && #[trigger] any_has(kids, g, x) implies old.live().contains_key(x) by {
        lemma_all_have(old.live(), kids, g, x);
    }
    assert forall|x: int| !(#[trigger] has_block(t, h, x) && has_block(u, h, x)) by {
        if h > 0 { assert(any_has(kids, g, x) <==> any_has(kids.take(m), g, x) || any_has(kids.skip(m), g, x)); }
    }
    assert forall|x: int| #[trigger] has_block(t, h, x) implies
        new.live().contains_key(x) && new.live()[x] == middle.live()[x]
    by {
        lemma_on_has(middle.live(), t, h, x);
        assert(new.live().dom().contains(x));
    }
    lemma_on_stays(middle.live(), new.live(), t, h);
    assert forall|x: int| #[trigger] any_has(ts, h, x) <==> has_block(t, h, x) || has_block(u, h, x) by {
        if has_block(t, h, x) { assert(has_block(ts[0], h, x)); }
        if has_block(u, h, x) { assert(has_block(ts[1], h, x)); }
    }
    assert forall|x: int| #[trigger] new.live().contains_key(x) <==> old.live().contains_key(x) || any_has(ts, h, x) by {
        assert(new.live().contains_key(x) <==> new.live().dom().contains(x));
        assert(middle.live().contains_key(x) <==> middle.live().dom().contains(x));
        if h > 0 { assert(any_has(kids, g, x) <==> any_has(kids.take(m), g, x) || any_has(kids.skip(m), g, x)); }
    }
    assert forall|x: int| #[trigger] any_has(ts, h, x) implies h > 0 && any_has(kids, g, x) || !old.uses(x) by {
        if h > 0 { assert(any_has(kids, g, x) <==> any_has(kids.take(m), g, x) || any_has(kids.skip(m), g, x)); }
    }
}

proof fn lemma_two_nodes_look(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, m: int, t: Tree, u: Tree, ts: Seq<Tree>)
    requires
        ts == seq![t, u],
        in_order(e, kids, h, lo, hi), 0 < m < e.len(),
        t == (Tree { block: t.block, sum: t.sum, entries: e.take(m), kids: if h == 0 { kids } else { kids.take(m) } }),
        u == (Tree { block: u.block, sum: u.sum, entries: e.skip(m), kids: if h == 0 { kids } else { kids.skip(m) } }),
    ensures forall|k: Key| #[trigger] find_in(ts, e[m].0, h, k) == look(e, kids, h, k),
{
    assert forall|k: Key| #[trigger] find_in(ts, e[m].0, h, k) == look(e, kids, h, k) by {
        if h == 0 { lemma_cut_leaf(e, kids, lo, hi, m, k); } else { lemma_cut_look(e, kids, h, lo, hi, m, k); }
    }
}

// ---------------------------------------------------------------- Changing

fn route_to(v: &Vec<Entry>, key: &Vec<u8>) -> (i: usize)
    requires v@.len() > 0,
    ensures i == route(pairs(v@), key@, v@.len()), i < v@.len(),
{
    let mut n = v.len();
    while n > 1
        invariant 1 <= n <= v@.len(), route(pairs(v@), key@, v@.len()) == route(pairs(v@), key@, n as nat),
        decreases n,
    {
        if !is_less(key.as_slice(), v[n - 1].key.as_slice()) { return n - 1; }
        n -= 1;
    }
    0
}

/// Where in a node at the bottom is the first key that is not less?
fn place_of(v: &Vec<Entry>, key: &Vec<u8>, lo: Ghost<Key>, hi: Ghost<Option<Key>>) -> (p: usize)
    requires ordered(pairs(v@), 0, lo@, hi@),
    ensures is_place(pairs(v@), key@, p as int),
{
    let ghost e = pairs(v@);
    let mut p: usize = 0;
    while p < v.len()
        invariant
            p <= v@.len(), e == pairs(v@), ordered(e, 0, lo@, hi@),
            forall|i: int| 0 <= i < p ==> less((#[trigger] e[i]).0, key@),
        decreases v@.len() - p,
    {
        if !is_less(v[p].key.as_slice(), key.as_slice()) {
            assert forall|i: int| p <= i < e.len() implies !less((#[trigger] e[i]).0, key@) by {
                if i > p {
                    assert(less(e[p as int].0, e[i].0));
                    if less(e[i].0, key@) { lemma_less(e[p as int].0, e[i].0, key@); }
                }
            }
            return p;
        }
        assert(e[p as int].0 == v[p as int].key@);
        p += 1;
    }
    p
}

fn is_same(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub open spec fn wanted(value: &Option<Vec<u8>>) -> Option<Value> {
    match value { Some(v) => Some(v@), None => None }
}

/// What a change of a tree promises.
pub open spec fn changed<D: Device>(new: Store<D>, old: Store<D>, t: Tree, h: nat, lo: Key, hi: Option<Key>,
    key: Key, value: Option<Value>, out: Out, ts: Seq<Tree>) -> bool
{
    &&& !new.failed && out.is(ts) && out_ok(ts, out.second(), h, lo, hi) && all_on(new.live(), ts, h)
    // The new trees consist of parts of the old one, and of blocks that were free.
    &&& forall|x: int| #[trigger] any_has(ts, h, x) ==> has_block(t, h, x) || !old.uses(x)
    // Everything else is still there, and nothing is lost.
    &&& forall|x: int| #[trigger] new.live().contains_key(x) <==>
            old.live().contains_key(x) && !has_block(t, h, x) || any_has(ts, h, x)
    &&& forall|k: Key| inside(k, lo, hi) ==>
            #[trigger] find_in(ts, out.second(), h, k) == if k == key { value } else { find(t, h, k) }
}

/// The entries of a node at the bottom after a change.
fn change_entries(v: &mut Vec<Entry>, key: &Vec<u8>, value: &Option<Vec<u8>>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (p: Ghost<int>)
    requires
        fits(pairs(old(v)@)), ordered(pairs(old(v)@), 0, lo@, hi@), inside(key@, lo@, hi@),
        key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE,
    ensures
        is_place(pairs(old(v)@), key@, p@), pairs(final(v)@) == leaf_after(pairs(old(v)@), key@, p@, wanted(value)),
        ordered(pairs(final(v)@), 0, lo@, hi@), are_short(pairs(final(v)@)), 2 + total(pairs(final(v)@)) <= BLOCK + LARGEST,
{
    let ghost e = pairs(v@);
    let p = place_of(v, key, lo, hi);
    let found = p < v.len() && is_same(&v[p].key, key);
    assert(found == is_there(e, key@, p as int));
    let ghost n = leaf_after(e, key@, p as int, wanted(value));
    proof {
        lemma_leaf_order(e, lo@, hi@, key@, p as int, wanted(value));
        if value is Some { lemma_total_changes(e, p as int, (key@, wanted(value)->0)); }
        if p < e.len() { lemma_total_changes(e, p as int, e[p as int]); }
    }
    match value {
        Some(x) => {
            let x = copy_of(x.as_slice(), 0, x.len());
            if found {
                let k = copy_of(key.as_slice(), 0, key.len());
                v[p] = Entry { key: k, value: x };
            } else {
                let k = copy_of(key.as_slice(), 0, key.len());
                v.insert(p, Entry { key: k, value: x });
            }
        }
        None => {
            if found { v.remove(p); }
        }
    }
    proof {
        assert(key@.subrange(0, key@.len() as int) =~= key@);
        if value is Some { assert(value->0@.subrange(0, value->0@.len() as int) =~= value->0@); }
        assert(pairs(v@) =~= n);
        assert(are_short(n)) by {
            assert forall|i: int| 0 <= i < n.len() implies
                (#[trigger] n[i]).0.len() <= LONGEST_KEY && n[i].1.len() <= LONGEST_VALUE
            by {
                if n[i].0 == key@ && value is Some && i == p {} else if n[i].0 != key@ {
                    let j = lemma_others_were(e, key@, p as int, wanted(value), i);
                    assert(e[j] == n[i]);
                } else {
                    let j = if value is Some && !found && i > p { i - 1 } else if value is None && found && i >= p { i + 1 } else { i };
                    assert(e[j] == n[i]);
                }
            }
        }
    }
    Ghost(p as int)
}

/// Put the entry at the bottom.
fn change_leaf<D: Device>(store: &mut Store<D>, ptr: Ptr, key: &Vec<u8>, value: &Option<Vec<u8>>,
    t: Ghost<Tree>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<(Out, Ghost<Seq<Tree>>), Problem>)
    requires
        old(store).ok(), !old(store).failed, begins_at(t@, ptr), shape(t@, 0, lo@, hi@), is_on(old(store).live(), t@, 0),
        inside(key@, lo@, hi@), key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE,
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((out, ts)) ==> changed(*final(store), *old(store), t@, 0, lo@, hi@, key@, wanted(value), out, ts@),
{
    let ghost e = t@.entries;
    let b = ptr.block;
    let mut v = load(store, ptr, Ghost(e))?;
    let ghost s1 = *store;
    let p = change_entries(&mut v, key, value, lo, hi);
    let ghost p = p@;
    let ghost n = leaf_after(e, key@, p, wanted(value));
    let ghost ts0: Seq<Tree> = seq![];
    if v.len() == 0 {
        store.release(b);
        proof {
            lemma_later(*store, s1, *old(store));
            assert forall|k: Key| inside(k, lo@, hi@) implies
                #[trigger] find_in(ts0, seq![], 0, k) == if k == key@ { wanted(value) } else { find(t@, 0, k) }
            by {
                lemma_leaf_look(e, t@.kids, lo@, hi@, key@, p, wanted(value), k);
                lemma_look_nothing(n, t@.kids, k);
            }
            assert(all_on(store.live(), ts0, 0));
        }
        return Ok((Out::Nothing, Ghost(ts0)));
    }
    let (out, ts) = match emit(store, v, key, Ghost(t@.kids), Ghost(0), lo, hi) {
        Ok(x) => x,
        Err(p) => {
            proof { lemma_later(*store, s1, *old(store)); }
            return Err(p);
        }
    };
    let ghost s2 = *store;
    proof {
        assert(old(store).uses(b as int));
        assert(s1.uses(b as int));
        assert(!any_has(ts@, 0, b as int));
    }
    store.release(b);
    proof {
        lemma_later(s2, s1, *old(store));
        lemma_later(*store, s2, *old(store));
        lemma_all_stay(s2.live(), store.live(), ts@, 0);
        assert forall|k: Key| inside(k, lo@, hi@) implies
            #[trigger] find_in(ts@, out.second(), 0, k) == if k == key@ { wanted(value) } else { find(t@, 0, k) }
        by { lemma_leaf_look(e, t@.kids, lo@, hi@, key@, p, wanted(value), k); }
    }
    Ok((out, ts))
}

/// The list of trees, with `ts` in the place of tree `i`.
pub open spec fn swapped(kids: Seq<Tree>, i: int, ts: Seq<Tree>) -> Seq<Tree> { kids.take(i) + (ts + kids.skip(i + 1)) }

/// What this means for the blocks: `m` is the disk before, `n` afterwards.
proof fn lemma_swapped<D: Device>(old: Store<D>, new: Store<D>, kids: Seq<Tree>, h: nat, i: int, ts: Seq<Tree>)
    requires
        old.ok(), new.ok(), !old.failed, !new.failed, is_later(new, old),
        all_on(old.live(), kids, h), 0 <= i < kids.len(), all_on(new.live(), ts, h),
        forall|x: int| #[trigger] any_has(ts, h, x) ==> has_block(kids[i], h, x) || !old.uses(x),
        forall|x: int| #[trigger] new.live().contains_key(x) <==>
            old.live().contains_key(x) && !has_block(kids[i], h, x) || any_has(ts, h, x),
    ensures ({
        let ks = swapped(kids, i, ts);
        &&& all_on(new.live(), ks, h)
        &&& forall|x: int| #[trigger] any_has(ks, h, x) ==> any_has(kids, h, x) || !old.uses(x)
        &&& forall|x: int| #[trigger] any_has(kids, h, x) && !has_block(kids[i], h, x) ==> any_has(ks, h, x)
        &&& forall|x: int| #[trigger] any_has(ts, h, x) ==> any_has(ks, h, x)
        &&& forall|x: int| #[trigger] any_has(ks, h, x) ==> new.live().contains_key(x)
    }),
{
    let (a, rest) = (kids.take(i), kids.skip(i));
    let (one, b) = (rest.take(1), rest.skip(1));
    let m = old.live();
    lemma_all_parts(m, kids, h, i);
    lemma_all_parts(m, rest, h, 1);
    assert(b =~= kids.skip(i + 1));
    assert(one[0] == kids[i]);
    assert forall|x: int| #[trigger] any_has(one, h, x) <==> has_block(kids[i], h, x) by {
        if has_block(kids[i], h, x) { assert(has_block(one[0], h, x)); }
    }
    assert forall|x: int| #[trigger] m.contains_key(x) implies old.uses(x) by {}
    // The others are still there.
    assert forall|x: int| #[trigger] any_has(a, h, x) implies
        new.live().contains_key(x) && new.live()[x] == m[x] && !any_has(ts, h, x)
    by {
        lemma_all_have(m, a, h, x);
        assert(!any_has(rest, h, x));
        assert(!any_has(one, h, x));
        assert(old.uses(x));
    }
    assert forall|x: int| #[trigger] any_has(b, h, x) implies
        new.live().contains_key(x) && new.live()[x] == m[x] && !any_has(ts, h, x)
    by {
        lemma_all_have(m, b, h, x);
        assert(!any_has(one, h, x));
        assert(old.uses(x));
    }
    lemma_all_stay(m, new.live(), a, h);
    lemma_all_stay(m, new.live(), b, h);
    lemma_all_joined(new.live(), ts, b, h);
    assert forall|x: int| !(#[trigger] any_has(a, h, x) && any_has(ts + b, h, x)) by {
        if any_has(a, h, x) && any_has(ts + b, h, x) { assert(any_has(b, h, x)); assert(any_has(rest, h, x)); }
    }
    lemma_all_joined(new.live(), a, ts + b, h);
    let ks = swapped(kids, i, ts);
    assert forall|x: int| #[trigger] any_has(kids, h, x) && !has_block(kids[i], h, x) implies any_has(ks, h, x) by {
        if any_has(rest, h, x) { assert(any_has(one, h, x) || any_has(b, h, x)); }
        if any_has(b, h, x) { assert(any_has(ts + b, h, x)); }
    }
    assert forall|x: int| #[trigger] any_has(ts, h, x) implies any_has(ks, h, x) by { assert(any_has(ts + b, h, x)); }
    assert forall|x: int| #[trigger] any_has(ks, h, x) implies any_has(kids, h, x) || !old.uses(x) by {
        if any_has(ts + b, h, x) && any_has(b, h, x) { assert(any_has(rest, h, x)); }
        if any_has(ts, h, x) && has_block(kids[i], h, x) { assert(any_has(one, h, x)); assert(any_has(rest, h, x)); }
    }
    assert forall|x: int| #[trigger] any_has(ks, h, x) implies new.live().contains_key(x) by {
        lemma_all_have(new.live(), ks, h, x);
    }
}

/// The entries of a node after its tree `i` has changed.
pub open spec fn node_after(e: Seq<Pair>, i: int, out: Out, v: Value, w: Value) -> Seq<Pair> {
    match out {
        Out::Nothing => e.remove(i),
        Out::One(_) => e.update(i, (e[i].0, v)),
        Out::Two(_, k, _) => e.update(i, (e[i].0, v)).insert(i + 1, (k@, w)),
    }
}

/// All about the entries: they are in order, there is room for them, and one finds the right thing.
proof fn lemma_node_after(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, i: int, out: Out, ts: Seq<Tree>,
    v: Value, w: Value, key: Key, value: Option<Value>)
    requires
        h > 0, fits(e), in_order(e, kids, h, lo, hi), inside(key, lo, hi), i == route(e, key, e.len()),
        out.is(ts), out_ok(ts, out.second(), (h - 1) as nat, low(e, i, lo), high(e, i, hi)),
        ts.len() > 0 ==> points_to(v, ts[0]), ts.len() == 2 ==> points_to(w, ts[1]),
        forall|k: Key| inside(k, low(e, i, lo), high(e, i, hi)) ==> #[trigger] find_in(ts, out.second(), (h - 1) as nat, k)
            == if k == key { value } else { find(kids[i], (h - 1) as nat, k) },
    ensures ({
        let (n, ks) = (node_after(e, i, out, v, w), swapped(kids, i, ts));
        &&& are_short(n) && total(n) <= total(e) + LARGEST
        &&& n.len() > 0 ==> in_order(n, ks, h, lo, hi)
        &&& n.len() > 0 ==> forall|k: Key| inside(k, lo, hi) ==>
                #[trigger] look(n, ks, h, k) == if k == key { value } else { look(e, kids, h, k) }
        &&& n.len() == 0 ==> ts.len() == 0 && forall|k: Key| inside(k, lo, hi) ==>
                None::<Value> == if k == key { value } else { #[trigger] look(e, kids, h, k) }
    }),
{
    let g = (h - 1) as nat;
    let (n, ks) = (node_after(e, i, out, v, w), swapped(kids, i, ts));
    lemma_route(e, key, e.len());
    assert(shape(kids[i], g, low(e, i, lo), high(e, i, hi)));
    assert(points_to(e[i].1, kids[i]));
    lemma_total_changes(e, i, (e[i].0, v));
    // For keys that belong into this part, the new trees decide, and for others nothing changes.
    assert forall|k: Key| inside(k, lo, hi) && route(e, k, e.len()) == i implies
        #[trigger] find_in(ts, out.second(), g, k) == if k == key { value } else { look(e, kids, h, k) }
    by { lemma_route_bounds(e, k, lo, hi); }
    match out {
        Out::Nothing => {
            assert(ks =~= kids.remove(i));
            if e.len() > 1 {
                lemma_take_out(e, kids, h, lo, hi, i);
                assert forall|k: Key| inside(k, lo, hi) implies
                    #[trigger] look(n, ks, h, k) == if k == key { value } else { look(e, kids, h, k) }
                by { if route(e, k, e.len()) == i { assert(find_in(ts, out.second(), g, k) is None); } }
            } else {
                assert forall|k: Key| inside(k, lo, hi) implies
                    None::<Value> == if k == key { value } else { #[trigger] look(e, kids, h, k) }
                by { lemma_route(e, k, e.len()); assert(find_in(ts, out.second(), g, k) is None); }
            }
            assert(forall|j: int| 0 <= j < n.len() ==> #[trigger] n[j] == e[if j < i { j } else { j + 1 }]);
        }
        Out::One(_) => {
            assert(ks =~= kids.update(i, ts[0]));
            lemma_replace(e, kids, h, lo, hi, i, v, ts[0]);
            assert forall|k: Key| inside(k, lo, hi) implies
                #[trigger] look(n, ks, h, k) == if k == key { value } else { look(e, kids, h, k) }
            by { if route(e, k, e.len()) == i { assert(find_in(ts, out.second(), g, k) == find(ts[0], g, k)); } }
            assert(forall|j: int| 0 <= j < n.len() && j != i ==> #[trigger] n[j] == e[j]);
        }
        Out::Two(_, second, _) => {
            assert(ks =~= kids.update(i, ts[0]).insert(i + 1, ts[1]));
            lemma_put_in(e, kids, h, lo, hi, i, second@, v, ts[0], w, ts[1]);
            assert forall|k: Key| inside(k, lo, hi) implies
                #[trigger] look(n, ks, h, k) == if k == key { value } else { look(e, kids, h, k) }
            by {
                if route(e, k, e.len()) == i {
                    assert(find_in(ts, out.second(), g, k) == if less(k, second@) { find(ts[0], g, k) } else { find(ts[1], g, k) });
                }
            }
            let u = e.update(i, (e[i].0, v));
            lemma_total_changes(u, i + 1, (second@, w));
            assert(forall|j: int| 0 <= j < n.len() && j != i && j != i + 1 ==> #[trigger] n[j] == e[if j < i { j } else { j - 1 }]);
        }
    }
}

/// Put what has come out of a change into the node above.
fn replace_entry(v: &mut Vec<Entry>, i: usize, out: &Out, ts: Ghost<Seq<Tree>>) -> (values: Ghost<(Value, Value)>)
    requires i < old(v)@.len(), out.is(ts@),
    ensures
        pairs(final(v)@) == node_after(pairs(old(v)@), i as int, *out, values@.0, values@.1),
        ts@.len() > 0 ==> points_to(values@.0, ts@[0]), ts@.len() == 2 ==> points_to(values@.1, ts@[1]),
{
    let ghost e = pairs(v@);
    let ghost mut x: Value = seq![];
    let ghost mut y: Value = seq![];
    match out {
        Out::Nothing => { v.remove(i); }
        Out::One(c) => {
            let (c, k) = (pointer(*c), copy_of(v[i].key.as_slice(), 0, v[i].key.len()));
            proof { x = c@; assert(k@ =~= e[i as int].0); }
            v[i] = Entry { key: k, value: c };
        }
        Out::Two(c, k2, d) => {
            let (c, k) = (pointer(*c), copy_of(v[i].key.as_slice(), 0, v[i].key.len()));
            let (d, k2) = (pointer(*d), copy_of(k2.as_slice(), 0, k2.len()));
            proof { x = c@; y = d@; assert(k@ =~= e[i as int].0); assert(k2@ =~= out.second()); }
            v[i] = Entry { key: k, value: c };
            let count = v.len();
            assert(i < count);
            v.insert(i + 1, Entry { key: k2, value: d });
        }
    }
    proof { assert(pairs(v@) =~= node_after(e, i as int, *out, x, y)); }
    let ghost values = (x, y);
    Ghost(values)
}

/// Tree `i` below has changed, with the store going from `s1` to `s2`.
pub open spec fn kid_changed<D: Device>(s2: Store<D>, s1: Store<D>, t: Tree, h: nat, i: int, ts: Seq<Tree>) -> bool {
    let (g, ks) = ((h - 1) as nat, swapped(t.kids, i, ts));
    &&& forall|x: int| #[trigger] any_has(ts, g, x) ==> has_block(t.kids[i], g, x) || !s1.uses(x)
    &&& forall|x: int| #[trigger] s2.live().contains_key(x) <==>
            s1.live().contains_key(x) && !has_block(t.kids[i], g, x) || any_has(ts, g, x)
    &&& forall|x: int| #[trigger] any_has(ks, g, x) ==> any_has(t.kids, g, x) || !s1.uses(x)
    &&& forall|x: int| #[trigger] any_has(t.kids, g, x) && !has_block(t.kids[i], g, x) ==> any_has(ks, g, x)
    &&& forall|x: int| #[trigger] any_has(ts, g, x) ==> any_has(ks, g, x)
}

/// Write the node, with entries `v`, after its tree `i` has changed. `s0` is the store before that.
fn write_above<D: Device>(store: &mut Store<D>, b: u64, v: Vec<Entry>, t: Ghost<Tree>, h: Ghost<nat>,
    lo: Ghost<Key>, hi: Ghost<Option<Key>>, i: Ghost<int>, ts: Ghost<Seq<Tree>>, s1: Ghost<Store<D>>, s0: Ghost<Store<D>>)
    -> (r: Result<(Out, Ghost<Seq<Tree>>), Problem>)
    requires
        h@ > 0, old(store).ok(), !old(store).failed, s0@.ok(), s1@.ok(), !s0@.failed, !s1@.failed,
        is_later(s1@, s0@), is_later(*old(store), s1@), is_later(*old(store), s0@),
        s1@.live() == s0@.live(), s1@.log == s0@.log,
        t@.block == b, is_on(s0@.live(), t@, h@), 0 <= i@ < t@.kids.len(),
        kid_changed(*old(store), s1@, t@, h@, i@, ts@), old(store).live().contains_key(b as int),
        !any_has(swapped(t@.kids, i@, ts@), (h@ - 1) as nat, b as int),
        all_on(old(store).live(), swapped(t@.kids, i@, ts@), (h@ - 1) as nat),
        v@.len() > 0, are_short(pairs(v@)), 2 + total(pairs(v@)) <= BLOCK + LARGEST,
        in_order(pairs(v@), swapped(t@.kids, i@, ts@), h@, lo@, hi@),
    ensures
        final(store).ok(), is_later(*final(store), s0@),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((out, us)) ==> {
            &&& !final(store).failed && out.is(us@) && out_ok(us@, out.second(), h@, lo@, hi@)
            &&& all_on(final(store).live(), us@, h@)
            &&& forall|x: int| #[trigger] any_has(us@, h@, x) ==> has_block(t@, h@, x) || !s0@.uses(x)
            &&& forall|x: int| #[trigger] final(store).live().contains_key(x) <==>
                    s0@.live().contains_key(x) && !has_block(t@, h@, x) || any_has(us@, h@, x)
            &&& forall|k: Key| #[trigger] find_in(us@, out.second(), h@, k)
                    == look(pairs(v@), swapped(t@.kids, i@, ts@), h@, k)
        },
{
    let ghost s2 = *store;
    let ghost ks = swapped(t@.kids, i@, ts@);
    let nothing: Vec<u8> = Vec::new();
    let (out, us) = match emit(store, v, &nothing, Ghost(ks), h, lo, hi) {
        Ok(x) => x,
        Err(p) => {
            proof { lemma_later(*store, s2, s0@); }
            return Err(p);
        }
    };
    let ghost s3 = *store;
    proof {
        assert(s2.uses(b as int));
        assert(!any_has(us@, h@, b as int));
        assert(s3.live().contains_key(b as int));
    }
    store.release(b);
    proof {
        lemma_later(s3, s2, s0@);
        lemma_later(*store, s3, s0@);
        lemma_all_stay(s3.live(), store.live(), us@, h@);
        lemma_changed_above(*store, s3, s2, s1@, s0@, t@, h@, i@, ts@, us@);
    }
    Ok((out, us))
}

/// The same if nothing is left in the node.
fn drop_node<D: Device>(store: &mut Store<D>, b: u64, t: Ghost<Tree>, h: Ghost<nat>, ts: Ghost<Seq<Tree>>,
    s1: Ghost<Store<D>>, s0: Ghost<Store<D>>)
    requires
        h@ > 0, old(store).ok(), !old(store).failed, s0@.ok(), !s0@.failed, is_later(*old(store), s0@),
        s1@.live() == s0@.live(), t@.block == b, t@.kids.len() == 1, ts@.len() == 0,
        kid_changed(*old(store), s1@, t@, h@, 0, ts@), old(store).live().contains_key(b as int),
    ensures
        final(store).ok(), is_later(*final(store), s0@), !final(store).failed,
        forall|x: int| #[trigger] final(store).live().contains_key(x) <==> s0@.live().contains_key(x) && !has_block(t@, h@, x),
{
    let ghost (s2, g) = (*store, (h@ - 1) as nat);
    store.release(b);
    proof {
        lemma_later(*store, s2, s0@);
        assert forall|x: int| #[trigger] has_block(t@, h@, x) <==> x == b || has_block(t@.kids[0], g, x) by {}
        assert(forall|x: int| !#[trigger] any_has(ts@, g, x));
        assert forall|x: int| #[trigger] store.live().contains_key(x) <==> s0@.live().contains_key(x) && !has_block(t@, h@, x) by {
            assert(store.live().contains_key(x) <==> x != b && s2.live().contains_key(x));
        }
    }
}

/// Change the entry for this key: `None` removes it.
fn change<D: Device>(store: &mut Store<D>, ptr: Ptr, h: u64, key: &Vec<u8>, value: &Option<Vec<u8>>,
    t: Ghost<Tree>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<(Out, Ghost<Seq<Tree>>), Problem>)
    requires
        old(store).ok(), !old(store).failed, begins_at(t@, ptr), shape(t@, h as nat, lo@, hi@),
        is_on(old(store).live(), t@, h as nat),
        inside(key@, lo@, hi@), key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE,
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((out, ts)) ==>
            changed(*final(store), *old(store), t@, h as nat, lo@, hi@, key@, wanted(value), out, ts@),
    decreases h,
{
    hide(is_later);
    hide(Store::ok);
    hide(less);
    if h == 0 { return change_leaf(store, ptr, key, value, t, lo, hi); }
    let ghost (s0, e, kids, g) = (*old(store), t@.entries, t@.kids, (h - 1) as nat);
    let b = ptr.block;
    let mut v = load(store, ptr, Ghost(e))?;
    let ghost s1 = *store;
    let i = route_to(&v, key);
    let ghost (low, high) = (low(e, i as int, lo@), high(e, i as int, hi@));
    proof {
        lemma_route_bounds(e, key@, lo@, hi@);
        assert(shape(kids[i as int], g, low, high));
        assert(points_to(e[i as int].1, kids[i as int]));
        assert(pairs(v@)[i as int] == v@[i as int].pair());
        assert(is_on(s1.live(), kids[i as int], g));
    }
    let kid = read_pointer(&v[i].value);
    let (out, ts) = match change(store, kid, h - 1, key, value, Ghost(kids[i as int]), Ghost(low), Ghost(high)) {
        Ok(x) => x,
        Err(p) => {
            proof { lemma_later(*store, s1, s0); }
            return Err(p);
        }
    };
    let ghost s2 = *store;
    let ghost ks = swapped(kids, i as int, ts@);
    let values = replace_entry(&mut v, i, &out, ts);
    let ghost n = pairs(v@);
    proof {
        lemma_node_after(e, kids, h as nat, lo@, hi@, i as int, out, ts@, values@.0, values@.1, key@, wanted(value));
        lemma_later(s2, s1, s0);
        lemma_swapped(s1, s2, kids, g, i as int, ts@);
        lemma_own_block(s0, s1, s2, t@, h as nat, i as int, ts@);
        assert(kid_changed(s2, s1, t@, h as nat, i as int, ts@));
        assert(n.len() == v@.len());
    }
    if v.len() == 0 {
        assert(kids.len() == 1 && i == 0);
        drop_node(store, b, t, Ghost(h as nat), ts, Ghost(s1), Ghost(s0));
        let ghost ts0: Seq<Tree> = seq![];
        proof {
            assert forall|k: Key| inside(k, lo@, hi@) implies #[trigger] find_in(ts0, seq![], h as nat, k)
                == if k == key@ { wanted(value) } else { find(t@, h as nat, k) }
            by { assert(find(t@, h as nat, k) == look(e, kids, h as nat, k)); }
            assert(all_on(store.live(), ts0, h as nat));
            assert(forall|x: int| !#[trigger] any_has(ts0, h as nat, x));
        }
        return Ok((Out::Nothing, Ghost(ts0)));
    }
    let (out2, us) = write_above(store, b, v, t, Ghost(h as nat), lo, hi, Ghost(i as int), ts, Ghost(s1), Ghost(s0))?;
    proof {
        assert forall|k: Key| inside(k, lo@, hi@) implies #[trigger] find_in(us@, out2.second(), h as nat, k)
            == if k == key@ { wanted(value) } else { find(t@, h as nat, k) }
        by {
            assert(find_in(us@, out2.second(), h as nat, k) == look(n, ks, h as nat, k));
            assert(find(t@, h as nat, k) == look(e, kids, h as nat, k));
        }
    }
    Ok((out2, us))
}

/// The node itself is still there after its tree `i` has changed, and is not a part of the others.
proof fn lemma_own_block<D: Device>(s0: Store<D>, s1: Store<D>, s2: Store<D>, t: Tree, h: nat, i: int, ts: Seq<Tree>)
    requires
        h > 0, s1.live() == s0.live(), is_on(s0.live(), t, h), 0 <= i < t.kids.len(),
        s1.ok(), !s1.failed,
        forall|x: int| #[trigger] any_has(swapped(t.kids, i, ts), (h - 1) as nat, x) ==> any_has(t.kids, (h - 1) as nat, x) || !s1.uses(x),
        forall|x: int| #[trigger] s2.live().contains_key(x) <==>
            s1.live().contains_key(x) && !has_block(t.kids[i], (h - 1) as nat, x) || any_has(ts, (h - 1) as nat, x),
    ensures s2.live().contains_key(t.block), !any_has(swapped(t.kids, i, ts), (h - 1) as nat, t.block),
{
    let g = (h - 1) as nat;
    if has_block(t.kids[i], g, t.block) { assert(any_has(t.kids, g, t.block)); }
    assert(s1.live().contains_key(t.block));
    assert(s1.uses(t.block));
}

/// The blocks after a change, put together from the steps.
proof fn lemma_changed_above<D: Device>(s4: Store<D>, s3: Store<D>, s2: Store<D>, s1: Store<D>, s0: Store<D>,
    t: Tree, h: nat, i: int, ts: Seq<Tree>, us: Seq<Tree>)
    requires
        h > 0, s0.ok(), s1.ok(), s2.ok(), !s0.failed, !s1.failed, !s2.failed,
        is_later(s1, s0), is_later(s2, s1), is_later(s2, s0), s1.live() == s0.live(), s1.log == s0.log,
        is_on(s0.live(), t, h), 0 <= i < t.kids.len(),
        s4.live() == s3.live().remove(t.block),
        !any_has(us, h, t.block),
        ({
            let (g, ks) = ((h - 1) as nat, swapped(t.kids, i, ts));
            &&& forall|x: int| #[trigger] any_has(ts, g, x) ==> has_block(t.kids[i], g, x) || !s1.uses(x)
            &&& forall|x: int| #[trigger] s2.live().contains_key(x) <==>
                    s1.live().contains_key(x) && !has_block(t.kids[i], g, x) || any_has(ts, g, x)
            &&& forall|x: int| #[trigger] any_has(ks, g, x) ==> any_has(t.kids, g, x) || !s1.uses(x)
            &&& forall|x: int| #[trigger] any_has(t.kids, g, x) && !has_block(t.kids[i], g, x) ==> any_has(ks, g, x)
            &&& forall|x: int| #[trigger] any_has(ts, g, x) ==> any_has(ks, g, x)
            &&& forall|x: int| #[trigger] any_has(us, h, x) ==> any_has(ks, g, x) || !s2.uses(x)
            &&& forall|x: int| #[trigger] any_has(ks, g, x) ==> any_has(us, h, x)
            &&& forall|x: int| #[trigger] s3.live().contains_key(x) <==> s2.live().contains_key(x) || any_has(us, h, x)
        }),
    ensures
        forall|x: int| #[trigger] any_has(us, h, x) ==> has_block(t, h, x) || !s0.uses(x),
        forall|x: int| #[trigger] s4.live().contains_key(x) <==>
            s0.live().contains_key(x) && !has_block(t, h, x) || any_has(us, h, x),
{
    let (g, ks) = ((h - 1) as nat, swapped(t.kids, i, ts));
    assert forall|x: int| #[trigger] has_block(t, h, x) <==> x == t.block || any_has(t.kids, g, x) by {}
    assert forall|x: int| #[trigger] has_block(t.kids[i], g, x) implies any_has(t.kids, g, x) by {}
    assert forall|x: int| s1.uses(x) == #[trigger] s0.uses(x) by {}
    assert forall|x: int| #[trigger] s0.uses(x) implies s2.uses(x) by {
        lemma_in_use_grows(s2.saved@.blocks.dom(), s2.log@, s0.log@.len() as int, x);
    }
    assert forall|x: int| #[trigger] any_has(us, h, x) implies has_block(t, h, x) || !s0.uses(x) by {
        if s0.uses(x) { assert(s2.uses(x)); assert(any_has(ks, g, x)); assert(s1.uses(x)); }
    }
    assert forall|x: int| #[trigger] s4.live().contains_key(x) <==>
        s0.live().contains_key(x) && !has_block(t, h, x) || any_has(us, h, x)
    by {
        assert(s4.live().contains_key(x) <==> x != t.block && s3.live().contains_key(x));
        if s0.live().contains_key(x) { assert(s0.uses(x)); }
        if s2.live().contains_key(x) && x != t.block && has_block(t, h, x) {
            assert(any_has(t.kids, g, x));
            if has_block(t.kids[i], g, x) { assert(any_has(ts, g, x)); }
            assert(any_has(ks, g, x));
        }
    }
}

// ---------------------------------------------------------------- Finding

/// The first entry whose key is `key` or comes after it.
pub open spec fn is_first(r: Option<Pair>, e: Seq<Pair>, kids: Seq<Tree>, h: nat, key: Key) -> bool {
    match r {
        Some((k, v)) => !less(k, key) && look(e, kids, h, k) == Some(v)
            && forall|x: Key| !less(x, key) && less(x, k) ==> #[trigger] look(e, kids, h, x) is None,
        None => forall|x: Key| !less(x, key) ==> #[trigger] look(e, kids, h, x) is None,
    }
}

pub open spec fn pair_of(r: Option<Entry>) -> Option<Pair> { match r { Some(x) => Some(x.pair()), None => None } }

proof fn lemma_first_at_bottom(e: Seq<Pair>, kids: Seq<Tree>, lo: Key, hi: Option<Key>, key: Key, p: int)
    requires ordered(e, 0, lo, hi), is_place(e, key, p),
    ensures is_first(if p < e.len() { Some(e[p]) } else { None }, e, kids, 0, key),
{
    if p < e.len() { lemma_look_at(e, kids, lo, hi, p); }
    assert forall|x: Key| !less(x, key) && (p < e.len() ==> less(x, e[p].0)) implies #[trigger] look(e, kids, 0, x) is None by {
        assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).0 != x by {
            if i >= p {
                lemma_not_less_itself(x);
                if i > p { assert(less(e[p].0, e[i].0)); lemma_less(x, e[p].0, e[i].0); }
            }
        }
        lemma_look_nothing(e, kids, x);
    }
}

/// The tree where this key would be has nothing, and neither do those up to `j`.
proof fn lemma_first_above(e: Seq<Pair>, kids: Seq<Tree>, h: nat, lo: Key, hi: Option<Key>, key: Key, i: int, j: int, r: Option<Pair>)
    requires
        h > 0, in_order(e, kids, h, lo, hi), i == route(e, key, e.len()), i <= j < e.len(),
        forall|q: int, x: Key| i <= q < j && !less(x, key) ==> #[trigger] find(kids[q], (h - 1) as nat, x) is None,
        is_first(r, kids[j].entries, kids[j].kids, (h - 1) as nat, key),
        r is Some || j == e.len() - 1,
    ensures is_first(r, e, kids, h, key),
{
    let g = (h - 1) as nat;
    let t = kids[j];
    lemma_route(e, key, e.len());
    assert(shape(t, g, low(e, j, lo), high(e, j, hi)));
    if let Some((k, v)) = r {
        lemma_found_inside(t.entries, t.kids, g, low(e, j, lo), high(e, j, hi), k);
        lemma_kid_bounds(e, j, lo, hi, k);
    }
    assert forall|x: Key| !less(x, key) && (r matches Some((k, _)) ==> less(x, k)) implies #[trigger] look(e, kids, h, x) is None by {
        lemma_route(e, x, e.len());
        let q = route(e, x, e.len());
        if q < i {
            // x < e[i] <= key
            assert(less(x, e[i].0));
            lemma_less_or_same(x, e[i].0, key);
        }
        if q > j {
            // k < e[j + 1] <= x
            let (k, _) = r->0;
            assert(less(k, e[j + 1].0));
            if q > j + 1 { assert(less(e[j + 1].0, e[q].0)); lemma_less(k, e[j + 1].0, e[q].0); }
            lemma_less_or_same(k, e[q].0, x);
            lemma_not_less_twice(k, x);
        }
        if q < j { assert(find(kids[q], g, x) is None); } else { assert(look(t.entries, t.kids, g, x) is None); }
    }
}

/// Read a node of a tree, to search in it.
fn load_spans<D: Device>(store: &mut Store<D>, p: Ptr, e: Ghost<Seq<Pair>>) -> (r: Result<([u8; BLOCK], Vec<Span>), Problem>)
    requires
        old(store).ok(), !old(store).failed, old(store).live().contains_key(p.block as int),
        parse(old(store).live()[p.block as int]) == Some(e@), sum_of(old(store).live()[p.block as int]) == p.sum,
    ensures
        final(store).ok(), is_later(*final(store), *old(store)), final(store).live() == old(store).live(),
        r matches Ok((s, v)) ==> !final(store).failed && span_pairs(s@, v@) == e@ && spans_ok(v@) && final(store).log == old(store).log,
        r matches Err(p) ==> p == Problem::Disk && final(store).failed,
{
    let mut block = [0u8; BLOCK];
    store.read(p.block, &mut block)?;
    if checksum(&block) == p.sum {
        if let Some(v) = find_entries(&block) { return Ok((block, v)); }
    }
    // See `load`.
    assert(false);
    store.failed = true;
    Err(Problem::Disk)
}

fn route_in(s: &[u8; BLOCK], v: &Vec<Span>, key: &Vec<u8>) -> (i: usize)
    requires v@.len() > 0, spans_ok(v@),
    ensures i == route(span_pairs(s@, v@), key@, v@.len()), i < v@.len(),
{
    let ghost e = span_pairs(s@, v@);
    let mut n = v.len();
    while n > 1
        invariant 1 <= n <= v@.len(), spans_ok(v@), e == span_pairs(s@, v@), route(e, key@, v@.len()) == route(e, key@, n as nat),
        decreases n,
    {
        let x = &v[n - 1];
        assert(e[n - 1] == x.pair(s@) && v@[n - 1].ok());
        if !is_less(key.as_slice(), vstd::slice::slice_subrange(s, x.key, x.value)) { return n - 1; }
        n -= 1;
    }
    0
}

fn place_in(s: &[u8; BLOCK], v: &Vec<Span>, key: &Vec<u8>, lo: Ghost<Key>, hi: Ghost<Option<Key>>) -> (p: usize)
    requires ordered(span_pairs(s@, v@), 0, lo@, hi@), spans_ok(v@),
    ensures is_place(span_pairs(s@, v@), key@, p as int),
{
    let ghost e = span_pairs(s@, v@);
    let mut p: usize = 0;
    while p < v.len()
        invariant
            p <= v@.len(), e == span_pairs(s@, v@), ordered(e, 0, lo@, hi@), spans_ok(v@),
            forall|i: int| 0 <= i < p ==> less((#[trigger] e[i]).0, key@),
        decreases v@.len() - p,
    {
        let x = &v[p];
        assert(e[p as int] == x.pair(s@) && v@[p as int].ok());
        if !is_less(vstd::slice::slice_subrange(s, x.key, x.value), key.as_slice()) {
            assert forall|i: int| p <= i < e.len() implies !less((#[trigger] e[i]).0, key@) by {
                if i > p {
                    assert(less(e[p as int].0, e[i].0));
                    if less(e[i].0, key@) { lemma_less(e[p as int].0, e[i].0, key@); }
                }
            }
            return p;
        }
        p += 1;
    }
    p
}

fn first_from<D: Device>(store: &mut Store<D>, ptr: Ptr, h: u64, key: &Vec<u8>, t: Ghost<Tree>, lo: Ghost<Key>, hi: Ghost<Option<Key>>)
    -> (r: Result<Option<Entry>, Problem>)
    requires
        old(store).ok(), !old(store).failed, begins_at(t@, ptr), shape(t@, h as nat, lo@, hi@),
        is_on(old(store).live(), t@, h as nat),
    ensures
        final(store).ok(), is_later(*final(store), *old(store)), final(store).live() == old(store).live(),
        r matches Err(p) ==> p == Problem::Disk && final(store).failed,
        r matches Ok(x) ==> !final(store).failed && final(store).log == old(store).log
            && is_first(pair_of(x), t@.entries, t@.kids, h as nat, key@),
    decreases h,
{
    let ghost (e, kids, g) = (t@.entries, t@.kids, (h - 1) as nat);
    let (block, v) = load_spans(store, ptr, Ghost(e))?;
    let ghost b = block@;
    if h == 0 {
        let p = place_in(&block, &v, key, lo, hi);
        proof { lemma_first_at_bottom(e, kids, lo@, hi@, key@, p as int); }
        if p == v.len() { return Ok(None); }
        let x = &v[p];
        assert(x.ok() && span_pairs(b, v@)[p as int] == x.pair(b));
        return Ok(Some(Entry { key: copy_of(&block, x.key, x.value), value: copy_of(&block, x.value, x.end) }));
    }
    let i = route_in(&block, &v, key);
    let mut j = i;
    let ghost s1 = *store;
    loop
        invariant
            h > 0, g == h - 1, store.ok(), !store.failed, is_later(*store, *old(store)), old(store).ok(), !old(store).failed,
            store.live() == old(store).live(), store.log == old(store).log,
            i == route(e, key@, e.len()), i <= j < v@.len(), span_pairs(b, v@) == e, spans_ok(v@), b == block@, e == t@.entries, kids == t@.kids,
            shape(t@, h as nat, lo@, hi@), is_on(old(store).live(), t@, h as nat),
            forall|q: int, x: Key| i <= q < j && !less(x, key@) ==> #[trigger] find(kids[q], g, x) is None,
        decreases v@.len() - j,
    {
        proof {
            assert(shape(kids[j as int], g, low(e, j as int, lo@), high(e, j as int, hi@)));
            assert(points_to(e[j as int].1, kids[j as int]));
            assert(span_pairs(b, v@)[j as int] == v@[j as int].pair(b) && v@[j as int].ok());
            assert(is_on(old(store).live(), kids[j as int], g));
        }
        let ghost before = *store;
        let x = &v[j];
        let kid = read_pointer(&copy_of(&block, x.value, x.end));
        let r = match first_from(store, kid, h - 1, key, Ghost(kids[j as int]), Ghost(low(e, j as int, lo@)), Ghost(high(e, j as int, hi@))) {
            Ok(r) => r,
            Err(p) => {
                proof { lemma_later(*store, before, *old(store)); }
                return Err(p);
            }
        };
        proof { lemma_later(*store, before, *old(store)); }
        if r.is_some() || j == v.len() - 1 {
            proof { lemma_first_above(e, kids, h as nat, lo@, hi@, key@, i as int, j as int, pair_of(r)); }
            return Ok(r);
        }
        assert forall|q: int, x: Key| i <= q < j + 1 && !less(x, key@) implies #[trigger] find(kids[q], g, x) is None by {
            if q == j { assert(look(kids[q].entries, kids[q].kids, g, x) is None); }
        }
        j += 1;
    }
}

// --------------------------------------------------------------- The table

pub struct Table<D: Device> {
    pub store: Store<D>,
    pub top: Ptr,
    pub height: u64,
    pub tree: Ghost<Tree>,
    /// The same, as it was after the last commit.
    pub saved: Ghost<Tree>,
}

/// This is what comes back after a power failure.
pub open spec fn holds(s: Saved, t: Tree) -> bool {
    let h = s.root.height as nat;
    s.root.height <= HIGHEST && begins_at(t, s.root.top) && whole(t, h) && is_on(s.blocks, t, h)
}

/// Trees are never as high as this.
pub const HIGHEST: u64 = 60;

pub open spec fn whole(t: Tree, h: nat) -> bool { shape(t, h, seq![], None) }

impl<D: Device> Table<D> {
    pub open spec fn ok(self) -> bool {
        &&& self.store.ok()
        &&& !self.store.failed ==> {
            &&& self.height <= HIGHEST && begins_at(self.tree@, self.top) && whole(self.tree@, self.height as nat)
            &&& is_on(self.store.live(), self.tree@, self.height as nat)
            &&& holds(self.store.saved@, self.saved@)
        }
    }

    /// What is in the table.
    pub open spec fn at(self, k: Key) -> Option<Value> { find(self.tree@, self.height as nat, k) }

    /// The blocks of the table itself.
    pub open spec fn owns(self, x: int) -> bool { has_block(self.tree@, self.height as nat, x) }

    /// Is all the same as before?
    pub open spec fn same(self, old: Table<D>) -> bool {
        &&& self.tree == old.tree && self.height == old.height && self.top == old.top
        &&& self.store.live() == old.store.live() && self.store.log@ == old.store.log@
    }

    /// The first entry whose key is this one or comes after it.
    pub fn first(&mut self, key: &Vec<u8>) -> (r: Result<Option<Entry>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).ok(), is_later(final(self).store, old(self).store), final(self).saved == old(self).saved,
            r matches Err(p) ==> p == Problem::Disk && final(self).store.failed,
            r matches Ok(x) ==> !old(self).store.failed && !final(self).store.failed && final(self).same(*old(self)) && match x {
                Some(x) => !less(x.key@, key@) && old(self).at(x.key@) == Some(x.value@)
                    && forall|k: Key| !less(k, key@) && less(k, x.key@) ==> #[trigger] old(self).at(k) is None,
                None => forall|k: Key| !less(k, key@) ==> #[trigger] old(self).at(k) is None,
            },
    {
        if self.store.failed {
            proof { lemma_same_store(self.store); }
            return Err(Problem::Disk);
        }
        first_from(&mut self.store, self.top, self.height, key, self.tree, Ghost(Seq::empty()), Ghost(None))
    }

    pub fn get(&mut self, key: &Vec<u8>) -> (r: Result<Option<Vec<u8>>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).ok(), is_later(final(self).store, old(self).store), final(self).saved == old(self).saved,
            r matches Err(p) ==> p == Problem::Disk && final(self).store.failed,
            r matches Ok(x) ==> !old(self).store.failed && !final(self).store.failed && final(self).same(*old(self))
                && wanted(&x) == old(self).at(key@),
    {
        let r = self.first(key)?;
        proof { lemma_not_less_itself(key@); }
        match r {
            Some(e) => {
                if is_same(&e.key, key) { return Ok(Some(e.value)); }
                proof { lemma_one_is_less(e.key@, key@); }
                Ok(None)
            }
            None => Ok(None),
        }
    }

    /// Give this key a value, or remove it with `None`. If the disk is full, then nothing happens.
    pub fn set(&mut self, key: &Vec<u8>, value: &Option<Vec<u8>>) -> (r: Result<(), Problem>)
        requires old(self).ok(), key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE,
        ensures
            final(self).ok(), is_later(final(self).store, old(self).store), final(self).saved == old(self).saved,
            r matches Err(p) ==> error_ok(p, final(self).store) && (p == Problem::Full ==> final(self).same(*old(self))),
            r is Ok ==> {
                &&& !old(self).store.failed && !final(self).store.failed
                &&& forall|k: Key| #[trigger] final(self).at(k) == if k == key@ { wanted(value) } else { old(self).at(k) }
                &&& forall|x: int| #[trigger] final(self).owns(x) ==> old(self).owns(x) || !old(self).store.uses(x)
                &&& forall|x: int| #[trigger] final(self).store.live().contains_key(x) <==>
                        old(self).store.live().contains_key(x) && !old(self).owns(x) || final(self).owns(x)
            },
    {
        if self.store.failed {
            proof { lemma_same_store(self.store); }
            return Err(Problem::Disk);
        }
        let ghost s0 = self.store;
        let n = self.store.log.len();
        match change_top(&mut self.store, self.top, self.height, key, value, self.tree) {
            Ok((top, height, tree)) => {
                self.top = top;
                self.height = height;
                self.tree = tree;
                Ok(())
            }
            Err(Problem::Full) => {
                self.store.undo(n, Ghost(s0));
                Err(Problem::Full)
            }
            Err(p) => Err(p),
        }
    }
}

proof fn lemma_same_store<D: Device>(s: Store<D>)
    ensures is_later(s, s),
{
    assert(s.log@.take(s.log@.len() as int) =~= s.log@);
    assert(s.disk.history().take(s.disk.history().len() as int) =~= s.disk.history());
}

proof fn lemma_all_inside(k: Key)
    ensures inside(k, seq![], None),
{
}

/// Two trees below a new top.
proof fn lemma_new_top(e: Seq<Pair>, ts: Seq<Tree>, second: Key, h: nat)
    requires
        out_ok(ts, second, h, seq![], None), ts.len() == 2, e.len() == 2, e[0].0.len() == 0, e[1].0 == second,
        points_to(e[0].1, ts[0]), points_to(e[1].1, ts[1]),
    ensures
        in_order(e, ts, h + 1, seq![], None), fits(e),
        forall|k: Key| #[trigger] look(e, ts, h + 1, k) == find_in(ts, second, h, k),
{
    reveal_with_fuel(total, 3);
    assert(e.drop_last().drop_last() =~= seq![]);
    assert(e.drop_last().last() == e[0]);
    assert forall|i: int| 0 <= i < ts.len() implies
        shape(#[trigger] ts[i], ((h + 1) - 1) as nat, low(e, i, seq![]), high(e, i, None))
    by {}
    assert forall|k: Key| #[trigger] look(e, ts, h + 1, k) == find_in(ts, second, h, k) by {
        reveal_with_fuel(route, 3);
        assert(route(e, k, 2) == if less(k, second) { 0int } else { 1 });
    }
}

/// Change the tree, and give it a new top if that is necessary.
fn change_top<D: Device>(store: &mut Store<D>, top: Ptr, height: u64, key: &Vec<u8>, value: &Option<Vec<u8>>, t: Ghost<Tree>)
    -> (r: Result<(Ptr, u64, Ghost<Tree>), Problem>)
    requires
        old(store).ok(), !old(store).failed, begins_at(t@, top), whole(t@, height as nat), height <= HIGHEST,
        is_on(old(store).live(), t@, height as nat),
        key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE,
    ensures
        final(store).ok(), is_later(*final(store), *old(store)),
        r matches Err(p) ==> error_ok(p, *final(store)),
        r matches Ok((top2, height2, u)) ==> {
            let (h, g) = (height as nat, height2 as nat);
            &&& !final(store).failed && height2 <= HIGHEST && begins_at(u@, top2) && whole(u@, g) && is_on(final(store).live(), u@, g)
            &&& forall|k: Key| #[trigger] find(u@, g, k) == if k == key@ { wanted(value) } else { find(t@, h, k) }
            &&& forall|x: int| #[trigger] has_block(u@, g, x) ==> has_block(t@, h, x) || !old(store).uses(x)
            &&& forall|x: int| #[trigger] final(store).live().contains_key(x) <==>
                    old(store).live().contains_key(x) && !has_block(t@, h, x) || has_block(u@, g, x)
        },
{
    let ghost (s0, h) = (*store, height as nat);
    let (out, ts) = change(store, top, height, key, value, t, Ghost(Seq::empty()), Ghost(None))?;
    let ghost s1 = *store;
    proof {
        assert forall|k: Key| #[trigger] find_in(ts@, out.second(), h, k)
            == if k == key@ { wanted(value) } else { find(t@, h, k) } by { lemma_all_inside(k); }
    }
    match out {
        Out::One(b) => {
            let ghost u = ts@[0];
            proof {
                assert forall|x: int| #[trigger] any_has(ts@, h, x) <==> has_block(u, h, x) by {
                    if has_block(u, h, x) { assert(has_block(ts@[0], h, x)); }
                }
                assert forall|x: int| #[trigger] has_block(u, h, x) implies any_has(ts@, h, x) by {}
                assert forall|k: Key| #[trigger] find(u, h, k) == if k == key@ { wanted(value) } else { find(t@, h, k) } by {
                    assert(find_in(ts@, out.second(), h, k) == find(u, h, k));
                }
            }
            Ok((b, height, Ghost(u)))
        }
        Out::Nothing => {
            let v: Vec<Entry> = Vec::new();
            let ghost none: Seq<Tree> = seq![];
            assert(pairs(v@).subrange(0, 0) =~= seq![]);
            let (b, u) = match add_node(store, &v, 0, 0, Ghost(none), Ghost(0), Ghost(Seq::empty()), Ghost(None)) {
                Ok(x) => x,
                Err(p) => {
                    proof { lemma_later(*store, s1, s0); }
                    return Err(p);
                }
            };
            proof {
                lemma_later(*store, s1, s0);
                lemma_new_blocks(*store, s1, s0, b.block as int);
                assert forall|k: Key| #[trigger] find(u@, 0, k) == if k == key@ { wanted(value) } else { find(t@, h, k) } by {
                    lemma_look_nothing(u@.entries, u@.kids, k);
                    assert(find_in(ts@, out.second(), h, k) is None);
                }
                assert(forall|x: int| !#[trigger] any_has(ts@, h, x));
            }
            Ok((b, 0, u))
        }
        Out::Two(b, k2, c) => {
            if height == HIGHEST { return Err(Problem::Full); }
            let mut v: Vec<Entry> = Vec::new();
            v.push(Entry { key: Vec::new(), value: pointer(b) });
            let k = copy_of(k2.as_slice(), 0, k2.len());
            assert(k@ =~= k2@);
            v.push(Entry { key: k, value: pointer(c) });
            proof {
                assert(pairs(v@).subrange(0, 2) =~= pairs(v@));
                lemma_new_top(pairs(v@), ts@, out.second(), h);
            }
            let (d, u) = match add_node(store, &v, 0, 2, ts, Ghost(h + 1), Ghost(Seq::empty()), Ghost(None)) {
                Ok(x) => x,
                Err(p) => {
                    proof { lemma_later(*store, s1, s0); }
                    return Err(p);
                }
            };
            proof {
                lemma_later(*store, s1, s0);
                lemma_new_blocks(*store, s1, s0, d.block as int);
                assert forall|x: int| #[trigger] has_block(u@, h + 1, x) <==> x == d.block || any_has(ts@, h, x) by {}
                assert forall|x: int| #[trigger] any_has(ts@, h, x) implies s1.live().contains_key(x) by {
                    lemma_all_have(s1.live(), ts@, h, x);
                }
                assert forall|k: Key| #[trigger] find(u@, h + 1, k) == if k == key@ { wanted(value) } else { find(t@, h, k) } by {
                    assert(look(u@.entries, u@.kids, h + 1, k) == find_in(ts@, out.second(), h, k));
                }
            }
            Ok((d, height + 1, u))
        }
    }
}

proof fn lemma_new_blocks<D: Device>(s2: Store<D>, s1: Store<D>, s0: Store<D>, b: int)
    requires
        s0.ok(), s1.ok(), !s0.failed, !s1.failed, is_later(s1, s0), !s1.uses(b),
        s2.live().dom() == s1.live().dom().insert(b),
    ensures
        !s0.uses(b),
        forall|x: int| #[trigger] s2.live().contains_key(x) <==> s1.live().contains_key(x) || x == b,
{
    if s0.uses(b) { lemma_in_use_grows(s1.saved@.blocks.dom(), s1.log@, s0.log@.len() as int, b); }
    assert forall|x: int| #[trigger] s2.live().contains_key(x) <==> s1.live().contains_key(x) || x == b by {
        assert(s2.live().contains_key(x) <==> s2.live().dom().contains(x));
        assert(s1.live().contains_key(x) <==> s1.live().dom().contains(x));
    }
}

// ---------------------------------------------------------------- Opening

/// All blocks of a disk.
pub open spec fn blocks_of(s: Seq<Block>) -> Map<int, Block> {
    Map::new(vstd::set_lib::set_int_range(0, s.len() as int), |b: int| s[b])
}

proof fn lemma_blocks_of(s: Seq<Block>, b: int)
    ensures blocks_of(s).contains_key(b) <==> 0 <= b < s.len(), blocks_of(s).contains_key(b) ==> blocks_of(s)[b] == s[b],
{
    vstd::set_lib::lemma_int_range(0, s.len() as int);
}

/// Are these keys sorted, and inside? For entries from a disk that we do not trust.
fn check_order(v: &Vec<Entry>, from: usize, lo: &Vec<u8>, hi: &Option<Vec<u8>>) -> (r: bool)
    requires from <= 1,
    ensures r == ordered(pairs(v@), from as int, lo@, wanted(hi)),
{
    let ghost e = pairs(v@);
    let mut i = from;
    while i < v.len()
        invariant
            from <= i, from <= 1, e == pairs(v@), i <= v@.len() || i == from,
            forall|a: int, b: int| from <= a < b < i && b < e.len() ==> less((#[trigger] e[a]).0, (#[trigger] e[b]).0),
            forall|a: int| from <= a < i && a < e.len() ==> inside((#[trigger] e[a]).0, lo@, wanted(hi)) && (from > 0 ==> less(lo@, e[a].0)),
        decreases v@.len() - i,
    {
        let key = &v[i].key;
        assert(e[i as int].0 == key@);
        if is_less(key.as_slice(), lo.as_slice()) { return false; }
        if from > 0 && !is_less(lo.as_slice(), key.as_slice()) { return false; }
        if let Some(h) = hi {
            if !is_less(key.as_slice(), h.as_slice()) { return false; }
        }
        if i > from {
            assert(e[i - 1].0 == v@[i - 1].key@);
            if !is_less(v[i - 1].key.as_slice(), key.as_slice()) { return false; }
            assert forall|a: int| from <= a < i implies less((#[trigger] e[a]).0, e[i as int].0) by {
                if a < i - 1 { lemma_less(e[a].0, e[i - 1].0, e[i as int].0); }
            }
        }
        i += 1;
    }
    true
}

fn check_room(v: &Vec<Entry>) -> (r: bool)
    ensures r == fits(pairs(v@)),
{
    let ghost e = pairs(v@);
    let (mut i, mut size) = (0usize, 0usize);
    assert(e.take(0) =~= seq![]);
    while i < v.len()
        invariant
            i <= v@.len(), e == pairs(v@), size == total(e.take(i as int)), 2 + size <= BLOCK,
            forall|j: int| 0 <= j < i ==> (#[trigger] e[j]).0.len() <= LONGEST_KEY && e[j].1.len() <= LONGEST_VALUE,
        decreases v@.len() - i,
    {
        let (k, l) = (v[i].key.len(), v[i].value.len());
        assert(e[i as int] == v@[i as int].pair());
        if k > LONGEST_KEY || l > LONGEST_VALUE { return false; }
        proof { lemma_total(e, i as int); }
        size = size + 4 + k + l;
        if 2 + size > BLOCK { return false; }
        i += 1;
    }
    assert(e.take(i as int) =~= e);
    true
}

/// If there is a proper tree, then it is this one.
pub open spec fn is_wanted(want: Option<Tree>, m: Map<int, Block>, p: Ptr, h: nat, lo: Key, hi: Option<Key>, used: Bits) -> bool {
    want matches Some(w) ==> begins_at(w, p) && shape(w, h, lo, hi) && is_on(m, w, h)
        && forall|x: int| #[trigger] has_block(w, h, x) ==> !used.has(x)
}

/// Go through a tree on a disk, check everything, and mark its blocks as used. Whatever is on the
/// disk, this ends without harm. `want` is for the proof: if a tree is there, we find it.
fn walk<D: Device>(disk: &mut D, used: &mut Bits, ptr: Ptr, h: u64, lo: &Vec<u8>, hi: &Option<Vec<u8>>, want: Ghost<Option<Tree>>)
    -> (r: Result<Ghost<Tree>, Problem>)
    requires
        old(disk).ok(), old(used).ok(), old(used).size == old(disk).history().last().now.len(),
        is_wanted(want@, blocks_of(old(disk).history().last().now), ptr, h as nat, lo@, wanted(hi), *old(used)),
    ensures
        final(disk).ok(), final(disk).history() == old(disk).history(), final(used).ok(), final(used).size == old(used).size,
        r matches Err(p) ==> p != Problem::Full && (p == Problem::Format ==> want@ is None),
        r matches Ok(t) ==> {
            let m = blocks_of(old(disk).history().last().now);
            &&& begins_at(t@, ptr) && shape(t@, h as nat, lo@, wanted(hi)) && is_on(m, t@, h as nat)
            &&& forall|x: int| #[trigger] final(used).has(x) <==> old(used).has(x) || has_block(t@, h as nat, x)
            &&& forall|x: int| #[trigger] has_block(t@, h as nat, x) ==> !old(used).has(x)
            &&& want@ matches Some(w) ==> w == t@
        },
    decreases h,
{
    let b = ptr.block;
    let ghost (s, u0) = (disk.history().last().now, *used);
    let ghost m = blocks_of(s);
    proof {
        disk.is_ok();
        lemma_blocks_of(s, b as int);
        if let Some(w) = want@ { assert(has_block(w, h as nat, b as int)); }
    }
    if b >= used.size || used.get(b) { return Err(Problem::Format); }
    let mut block = [0u8; BLOCK];
    if !disk.read(b, &mut block) { return Err(Problem::Disk); }
    if checksum(&block) != ptr.sum { return Err(Problem::Format); }
    let Some(v) = read_node(&block) else { return Err(Problem::Format) };
    let ghost e = pairs(v@);
    if !check_room(&v) || !check_order(&v, if h == 0 { 0 } else { 1 }, lo, hi) { return Err(Problem::Format); }
    used.set(b, true);
    let ghost mut kids: Seq<Tree> = seq![];
    if h == 0 {
        let ghost t = Tree { block: b as int, sum: ptr.sum, entries: e, kids };
        proof { if let Some(w) = want@ { assert(w.kids =~= kids); } }
        return Ok(Ghost(t));
    }
    if v.len() == 0 { return Err(Problem::Format); }
    let ghost g = (h - 1) as nat;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            h > 0, g == h - 1, b == ptr.block, u0 == *old(used), i <= v@.len(), e == pairs(v@), v@.len() > 0, s == disk.history().last().now, m == blocks_of(s),
            disk.ok(), disk.history() == old(disk).history(), used.ok(), used.size == u0.size, u0.size == s.len(), !u0.has(b as int),
            kids.len() == i, all_on(m, kids, g),
            forall|j: int| 0 <= j < i ==> #[trigger] points_to(e[j].1, kids[j]),
            forall|j: int| 0 <= j < i ==> shape(#[trigger] kids[j], g, low(e, j, lo@), high(e, j, wanted(hi))),
            forall|x: int| #[trigger] used.has(x) <==> u0.has(x) || x == b || any_has(kids, g, x),
            forall|x: int| #[trigger] any_has(kids, g, x) ==> !u0.has(x) && x != b,
            is_wanted(want@, m, ptr, h as nat, lo@, wanted(hi), u0),
            want@ matches Some(w) ==> w.entries == e && w.kids.len() == e.len() && forall|j: int| 0 <= j < i ==> #[trigger] kids[j] == w.kids[j],
        decreases v@.len() - i,
    {
        let ghost before = *used;
        assert(e[i as int] == v@[i as int].pair());
        proof { if let Some(w) = want@ { assert(points_to(w.entries[i as int].1, w.kids[i as int])); } }
        if v[i].value.len() != 16 { return Err(Problem::Format); }
        let kid = read_pointer(&v[i].value);
        let next = if i + 1 < v.len() { Some(copy_of(v[i + 1].key.as_slice(), 0, v[i + 1].key.len())) } else {
            match hi { Some(k) => Some(copy_of(k.as_slice(), 0, k.len())), None => None }
        };
        let first = if i == 0 { copy_of(lo.as_slice(), 0, lo.len()) } else { copy_of(v[i].key.as_slice(), 0, v[i].key.len()) };
        let ghost w2 = match want@ { Some(w) => Some(w.kids[i as int]), None => None };
        proof {
            assert(first@ =~= low(e, i as int, lo@));
            if i + 1 < v@.len() { assert(e[i + 1].0 == v@[i + 1].key@); assert(next->0@ =~= e[i + 1].0); }
            else if let Some(k) = hi { assert(next->0@ =~= k@); }
            assert(wanted(&next) == high(e, i as int, wanted(hi)));
            if let Some(w) = want@ {
                assert(shape(w.kids[i as int], g, low(e, i as int, lo@), high(e, i as int, wanted(hi))));
                assert(is_on(m, w.kids[i as int], g));
                assert forall|x: int| #[trigger] has_block(w.kids[i as int], g, x) implies !used.has(x) by {
                    assert(has_block(w, h as nat, x));
                    assert(any_has(w.kids, g, x));
                    if any_has(kids, g, x) {
                        let j = choose|j: int| 0 <= j < kids.len() && has_block(#[trigger] kids[j], g, x);
                        assert(has_block(w.kids[j], g, x));
                    }
                }
            }
        }
        let t = walk(disk, used, kid, h - 1, &first, &next, Ghost(w2))?;
        proof {
            let one = seq![t@];
            assert forall|x: int| #[trigger] any_has(one, g, x) <==> has_block(t@, g, x) by {
                if has_block(t@, g, x) { assert(has_block(one[0], g, x)); }
            }
            assert(all_on(m, one, g));
            assert forall|x: int| !(#[trigger] any_has(kids, g, x) && any_has(one, g, x)) by {
                if any_has(kids, g, x) { assert(before.has(x)); }
            }
            lemma_all_joined(m, kids, one, g);
            let all = kids + one;
            assert(all =~= kids.push(t@));
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] points_to(e[j].1, all[j]) by {
                if j < i { assert(points_to(e[j].1, kids[j])); }
            }
            assert forall|j: int| 0 <= j < i + 1 implies shape(#[trigger] all[j], g, low(e, j, lo@), high(e, j, wanted(hi))) by {
                if j < i { assert(shape(kids[j], g, low(e, j, lo@), high(e, j, wanted(hi)))); }
            }
            assert forall|x: int| #[trigger] any_has(all, g, x) implies !u0.has(x) && x != b by {
                if has_block(t@, g, x) { assert(!before.has(x)); }
            }
            kids = all;
        }
        i += 1;
    }
    let ghost t = Tree { block: b as int, sum: ptr.sum, entries: e, kids };
    proof {
        if let Some(w) = want@ { assert(w.kids =~= kids); }
        assert(in_order(e, kids, h as nat, lo@, wanted(hi)));
        assert(g == (h as nat - 1) as nat);
        lemma_has_block(t, h as nat);
        assert(is_on(m, t, h as nat));
    }
    Ok(Ghost(t))
}

/// The blocks of a tree, with what they have.
pub open spec fn part_of_disk(m: Map<int, Block>, t: Tree, h: nat) -> Map<int, Block> {
    Map::new(m.dom().filter(|x: int| has_block(t, h, x)), |x: int| m[x])
}

impl<D: Device> Table<D> {
    /// Go on with the table on this disk. If the disk has nothing sensible, then we notice. `want`
    /// is for the proof: if the disk has all of a proper table, this finds exactly that.
    pub fn open(disk: D, want: Ghost<Option<(Saved, Tree)>>) -> (r: Result<Table<D>, Problem>)
        requires
            disk.ok(),
            want@ matches Some((s, t)) ==> has(disk.history().last().now, s) && holds(s, t)
                && !s.blocks.contains_key(0) && !s.blocks.contains_key(1),
        ensures
            r matches Err(p) ==> p != Problem::Full && (p == Problem::Format ==> want@ is None),
            r matches Ok(t) ==> {
                &&& t.ok() && !t.store.failed && t.saved == t.tree && t.store.log@.len() == 0
                &&& forall|x: int| #[trigger] t.store.live().contains_key(x) <==> t.owns(x)
                &&& t.store.now().now == disk.history().last().now && is_clear(t.store.now().now)
                &&& t.height == t.store.root.height && t.store.saved@.root == t.store.root
                &&& t.store.disk.history() == disk.history().push(disk.history().last().flush())
                &&& survives(t.store.now(), t.store.saved@, t.store.saved@)
                &&& want@ matches Some((s, w)) ==> t.tree@ == w && t.store.root == s.root
            },
    {
        let mut disk = disk;
        let ghost s = disk.history().last().now;
        let (root, place) = find_root(&mut disk)?;
        proof { disk.is_ok(); }
        let mut used = Bits::new(disk.size());
        used.set(0, true);
        used.set(1, true);
        if root.height > HIGHEST { return Err(Problem::Format); }
        let ghost m = blocks_of(s);
        let ghost h = root.height as nat;
        let ghost w = match want@ { Some((_, t)) => Some(t), None => None };
        proof {
            if let Some((saved, t)) = want@ {
                assert forall|x: int| #[trigger] has_block(t, h, x) implies m.contains_key(x) && m[x] == saved.blocks[x] && !used.has(x) by {
                    lemma_on_has(saved.blocks, t, h, x);
                    lemma_blocks_of(s, x);
                }
                lemma_on_stays(saved.blocks, m, t, h);
            }
        }
        let nothing: Vec<u8> = Vec::new();
        assert(nothing@ =~= Seq::empty());
        let t = walk(&mut disk, &mut used, root.top, root.height, &nothing, &None, Ghost(w))?;
        let ghost blocks = part_of_disk(m, t@, h);
        proof {
            assert forall|x: int| #[trigger] blocks.contains_key(x) <==> has_block(t@, h, x) by {
                if has_block(t@, h, x) { lemma_on_has(m, t@, h, x); }
            }
            assert forall|x: int| #[trigger] blocks.contains_key(x) implies 2 <= x < s.len() && s[x] == blocks[x] by {
                lemma_blocks_of(s, x);
            }
            lemma_on_stays(m, blocks, t@, h);
        }
        let store = Store::start(disk, root, place, used, Ghost(blocks));
        Ok(Table { store, top: root.top, height: root.height, tree: t, saved: t })
    }

    /// Begin with an empty table. Everything on the disk is lost.
    pub fn create(disk: D, next: u64) -> (r: Result<Table<D>, Problem>)
        requires disk.ok(),
        ensures
            r matches Ok(t) ==> {
                &&& t.ok() && !t.store.failed && t.store.log@.len() == 0 && t.store.root.next == next && t.saved == t.tree
                &&& t.height == t.store.root.height && t.store.saved@.root == t.store.root
                &&& forall|x: int| #[trigger] t.store.live().contains_key(x) <==> t.owns(x)
                &&& forall|k: Key| #[trigger] t.at(k) is None
            },
    {
        let mut disk = disk;
        if disk.size() < 3 { return Err(Problem::Full); }
        proof { disk.is_ok(); }
        let v: Vec<Entry> = Vec::new();
        assert(pairs(v@).subrange(0, 0) =~= seq![]);
        let block = write_node(&v, 0, 0);
        if !disk.write(2, &block) { return Err(Problem::Disk); }
        proof { disk.is_ok(); }
        let top = Ptr { block: 2, sum: checksum(&block) };
        let root = Root { number: 1, top, height: 0, next };
        format(&mut disk, root)?;
        proof { disk.is_ok(); }
        let ghost d = disk.history().last();
        let ghost t = Tree { block: 2, sum: top.sum, entries: seq![], kids: seq![] };
        let ghost blocks = Map::<int, Block>::empty().insert(2, block@);
        proof {
            assert(is_on(blocks, t, 0));
            assert(root_in(d.now[0]) == Some(root));
            assert(d.now[2] == block@);
        }
        let mut used = Bits::new(disk.size());
        used.set(0, true);
        used.set(1, true);
        used.set(2, true);
        let store = Store::start(disk, root, 0, used, Ghost(blocks));
        proof {
            assert forall|k: Key| #[trigger] find(t, 0, k) is None by { lemma_look_nothing(t.entries, t.kids, k); }
        }
        Ok(Table { store, top, height: 0, tree: Ghost(t), saved: Ghost(t) })
    }

    /// Go back to how it was `before`, when the log had `n` entries.
    pub fn undo(&mut self, n: usize, top: Ptr, height: u64, before: Ghost<Table<D>>)
        requires
            old(self).ok(), before@.ok(), is_later(old(self).store, before@.store), !old(self).store.failed,
            !before@.store.failed, n == before@.store.log@.len(), top == before@.top, height == before@.height,
            old(self).saved == before@.saved,
        ensures
            final(self).ok(), final(self).same(before@), is_later(final(self).store, before@.store),
            !final(self).store.failed, final(self).saved == before@.saved,
    {
        self.store.undo(n, Ghost(before@.store));
        self.top = top;
        self.height = height;
        self.tree = Ghost(before@.tree@);
    }

    /// What a commit makes valid.
    pub open spec fn next_saved(self, next: u64) -> Saved {
        let number = (self.store.root.number + 1) as u64;
        Saved { root: Root { number, top: self.top, height: self.height, next }, blocks: self.store.live() }
    }

    /// Make everything that has happened since the last time valid at once. If the power fails, then
    /// all of it is there afterwards, or nothing.
    pub fn commit(&mut self, next: u64) -> (r: Result<(), Problem>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).tree == old(self).tree, final(self).height == old(self).height,
            final(self).store.disk.history().take(old(self).store.disk.history().len() as int) == old(self).store.disk.history(),
            !old(self).store.failed ==> !old(self).store.live().contains_key(0) && !old(self).store.live().contains_key(1),
            old(self).store.disk.history().len() <= final(self).store.disk.history().len(),
            // This is for every moment since the start of this function.
            !old(self).store.failed ==> {
                let new = old(self).next_saved(next);
                &&& holds(new, old(self).tree@)
                &&& always_survives(final(self).store.disk.history(), old(self).store.disk.history().len() as int,
                        old(self).store.saved@, new)
                &&& r is Ok ==> survives(final(self).store.now(), new, new) && final(self).store.saved@ == new
            },
            r is Ok ==> !old(self).store.failed && !final(self).store.failed && final(self).saved == old(self).tree
                && final(self).store.live() == old(self).store.live() && final(self).store.root.next == next,
            r matches Err(p) ==> final(self).store.failed && p == Problem::Disk,
    {
        proof {
            lemma_same_store(self.store);
            if !self.store.failed {
                let (start, log) = (self.store.saved@.blocks.dom(), self.store.log@);
                if self.store.live().contains_key(0) { lemma_not_a_root(start, log, 0); }
                if self.store.live().contains_key(1) { lemma_not_a_root(start, log, 1); }
            }
        }
        if self.store.failed { return Err(Problem::Disk); }
        // This never happens: it would take centuries.
        if self.store.root.number == u64::MAX {
            self.store.failed = true;
            return Err(Problem::Disk);
        }
        let r = self.store.commit(self.top, self.height, next);
        if r.is_ok() { self.saved = self.tree; }
        r
    }
}

/// AFTER A POWER FAILURE. Suppose that `d` is any state that the disk has gone through, of which
/// the functions above say that it survives, and the power fails then. Whatever is left on the disk,
/// `open` finds one of the two tables, with everything that was in it.
pub proof fn theorem_power_failure(d: Disk, after: Seq<Block>, one: Saved, t: Tree, other: Saved, u: Tree)
    requires survives(d, one, other), holds(one, t), holds(other, u), can_remain(d, after),
    ensures
        has(after, one) && holds(one, t) || has(after, other) && holds(other, u),
{
}

} // verus!
