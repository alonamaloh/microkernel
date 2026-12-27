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
pub open spec fn points_to(v: Value, t: Tree) -> bool { v.len() == 8 && word(v, 0) == t.block }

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
    &&& m.contains_key(t.block) && parse(m[t.block]) == Some(t.entries)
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

} // verus!
