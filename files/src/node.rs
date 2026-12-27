//! A block with a sorted list of entries: a key and a value each, both of any length up to a
//! limit. What is proved: whatever we write, we read back, and nonsense is noticed.
//!
//! A block begins with the number of entries (2 bytes). Each entry is the length of its key and
//! of its value (2 bytes each, the lower one first), then the key, then the value.

use alloc::vec::Vec;
use crate::disk::BLOCK;
use vstd::prelude::*;

verus! {

pub type Key = Seq<u8>;
pub type Value = Seq<u8>;
pub type Pair = (Key, Value);

pub const LONGEST_KEY: usize = 264;
pub const LONGEST_VALUE: usize = 1024;

// -------------------------------------------------------------- The order

/// As in a dictionary.
pub open spec fn less(a: Key, b: Key) -> bool
    decreases a.len(),
{
    b.len() > 0 && (a.len() == 0 || a[0] < b[0] || a[0] == b[0] && less(a.skip(1), b.skip(1)))
}

pub proof fn lemma_not_less_itself(a: Key)
    ensures !less(a, a),
    decreases a.len(),
{
    if a.len() > 0 { lemma_not_less_itself(a.skip(1)); }
}

pub proof fn lemma_less(a: Key, b: Key, c: Key)
    requires less(a, b), less(b, c),
    ensures less(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] { lemma_less(a.skip(1), b.skip(1), c.skip(1)); }
}

/// Of two different keys, one is less.
pub proof fn lemma_one_is_less(a: Key, b: Key)
    ensures less(a, b) || less(b, a) || a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_one_is_less(a.skip(1), b.skip(1));
        if a.skip(1) == b.skip(1) {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                if i > 0 { assert(a.skip(1)[i - 1] == a[i] && b.skip(1)[i - 1] == b[i]); }
            }
            assert(a.len() == a.skip(1).len() + 1 && b.len() == b.skip(1).len() + 1);
            assert(a =~= b);
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

pub fn is_less(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == less(a@, b@),
{
    let mut i: usize = 0;
    assert(a@.skip(0) =~= a@ && b@.skip(0) =~= b@);
    loop
        invariant i <= a@.len(), i <= b@.len(), less(a@, b@) == less(a@.skip(i as int), b@.skip(i as int)),
        decreases a@.len() - i,
    {
        if i == b.len() { return false; }
        if i == a.len() { return true; }
        if a[i] != b[i] { return a[i] < b[i]; }
        assert(a@.skip(i as int).skip(1) =~= a@.skip(i + 1));
        assert(b@.skip(i as int).skip(1) =~= b@.skip(i + 1));
        i += 1;
    }
}

// ----------------------------------------------------------- What a block says

pub open spec fn short(s: Seq<u8>, at: int) -> int { s[at] as int + 256 * s[at + 1] as int }

/// `count` entries from this place on, if that is possible.
pub open spec fn parse_from(s: Seq<u8>, at: int, count: nat) -> Option<Seq<Pair>>
    decreases count,
{
    if count == 0 { Some(seq![]) }
    else if at + 4 > s.len() { None }
    else {
        let (k, v) = (short(s, at), short(s, at + 2));
        if at + 4 + k + v > s.len() || k > LONGEST_KEY || v > LONGEST_VALUE { None } else {
            match parse_from(s, at + 4 + k + v, (count - 1) as nat) {
                Some(rest) => Some(seq![(s.subrange(at + 4, at + 4 + k), s.subrange(at + 4 + k, at + 4 + k + v))] + rest),
                None => None,
            }
        }
    }
}

pub open spec fn parse(s: Seq<u8>) -> Option<Seq<Pair>> { parse_from(s, 2, short(s, 0) as nat) }

pub open spec fn size_of(p: Pair) -> int { 4 + p.0.len() as int + p.1.len() as int }

/// How many bytes this needs, without the number at the start.
pub open spec fn total(e: Seq<Pair>) -> int
    decreases e.len(),
{
    if e.len() == 0 { 0 } else { total(e.drop_last()) + size_of(e.last()) }
}

pub open spec fn are_short(e: Seq<Pair>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).0.len() <= LONGEST_KEY && e[i].1.len() <= LONGEST_VALUE
}

/// Can this be in one block?
pub open spec fn fits(e: Seq<Pair>) -> bool { are_short(e) && 2 + total(e) <= BLOCK }

// ------------------------------------------------------------------ Entries

pub struct Entry {
    pub key: Vec<u8>,
    pub value: Vec<u8>,
}

impl Entry {
    pub open spec fn pair(self) -> Pair { (self.key@, self.value@) }
}

pub open spec fn pairs(v: Seq<Entry>) -> Seq<Pair> { Seq::new(v.len(), |i: int| v[i].pair()) }

pub fn copy_of(s: &[u8], from: usize, to: usize) -> (r: Vec<u8>)
    requires from <= to <= s@.len(),
    ensures r@ == s@.subrange(from as int, to as int),
{
    let mut r: Vec<u8> = Vec::with_capacity(to - from);
    r.extend_from_slice(vstd::slice::slice_subrange(s, from, to));
    assert(r@ =~= s@.subrange(from as int, to as int));
    r
}

/// Two bytes, as a number.
fn get_short(s: &[u8; BLOCK], at: usize) -> (n: usize)
    requires at + 2 <= BLOCK,
    ensures n == short(s@, at as int),
{
    s[at] as usize + 256 * s[at + 1] as usize
}

/// What is in this block? `None` if it is nonsense.
pub fn read_node(s: &[u8; BLOCK]) -> (r: Option<Vec<Entry>>)
    ensures match r {
        Some(v) => parse(s@) == Some(pairs(v@)),
        None => parse(s@) is None,
    },
{
    let count = get_short(s, 0);
    let mut v: Vec<Entry> = Vec::with_capacity(count);
    let mut at: usize = 2;
    let mut i: usize = 0;
    assert(parse_from(s@, 2, count as nat) matches Some(x) ==> pairs(v@) + x =~= x);
    while i < count
        invariant
            i <= count, count == short(s@, 0), 2 <= at <= BLOCK, s@.len() == BLOCK,
            match (parse(s@), parse_from(s@, at as int, (count - i) as nat)) {
                (Some(all), Some(rest)) => all == pairs(v@) + rest,
                (None, None) => true,
                _ => false,
            },
        decreases count - i,
    {
        if at + 4 > BLOCK { return None; }
        let (k, l) = (get_short(s, at), get_short(s, at + 2));
        if k > LONGEST_KEY || l > LONGEST_VALUE || at + 4 + k + l > BLOCK { return None; }
        let e = Entry { key: copy_of(s, at + 4, at + 4 + k), value: copy_of(s, at + 4 + k, at + 4 + k + l) };
        let ghost before = v@;
        v.push(e);
        proof {
            assert(pairs(v@) =~= pairs(before).push(e.pair()));
            if let Some(rest) = parse_from(s@, at + 4 + k + l, (count - i - 1) as nat) {
                assert(pairs(before) + (seq![e.pair()] + rest) =~= pairs(v@) + rest);
            }
        }
        at = at + 4 + k + l;
        i += 1;
    }
    assert(pairs(v@) + Seq::<Pair>::empty() =~= pairs(v@));
    Some(v)
}

/// Where an entry is in a block: the key begins at `key`, the value at `value`, and ends at `end`.
pub struct Span {
    pub key: usize,
    pub value: usize,
    pub end: usize,
}

impl Span {
    pub open spec fn ok(self) -> bool { self.key <= self.value <= self.end <= BLOCK }

    pub open spec fn pair(self, s: Seq<u8>) -> Pair {
        (s.subrange(self.key as int, self.value as int), s.subrange(self.value as int, self.end as int))
    }
}

pub open spec fn span_pairs(s: Seq<u8>, v: Seq<Span>) -> Seq<Pair> { Seq::new(v.len(), |i: int| v[i].pair(s)) }

pub open spec fn spans_ok(v: Seq<Span>) -> bool { forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).ok() }

/// The same as `read_node`, but this only says where everything is. It is much faster.
pub fn find_entries(s: &[u8; BLOCK]) -> (r: Option<Vec<Span>>)
    ensures match r {
        Some(v) => parse(s@) == Some(span_pairs(s@, v@)) && spans_ok(v@),
        None => parse(s@) is None,
    },
{
    let count = get_short(s, 0);
    let mut v: Vec<Span> = Vec::with_capacity(count);
    let mut at: usize = 2;
    let mut i: usize = 0;
    assert(parse_from(s@, 2, count as nat) matches Some(x) ==> span_pairs(s@, v@) + x =~= x);
    while i < count
        invariant
            i <= count, count == short(s@, 0), 2 <= at <= BLOCK, s@.len() == BLOCK, spans_ok(v@),
            match (parse(s@), parse_from(s@, at as int, (count - i) as nat)) {
                (Some(all), Some(rest)) => all == span_pairs(s@, v@) + rest,
                (None, None) => true,
                _ => false,
            },
        decreases count - i,
    {
        if at + 4 > BLOCK { return None; }
        let (k, l) = (get_short(s, at), get_short(s, at + 2));
        if k > LONGEST_KEY || l > LONGEST_VALUE || at + 4 + k + l > BLOCK { return None; }
        let e = Span { key: at + 4, value: at + 4 + k, end: at + 4 + k + l };
        let ghost before = v@;
        v.push(e);
        proof {
            assert(span_pairs(s@, v@) =~= span_pairs(s@, before).push(e.pair(s@)));
            if let Some(rest) = parse_from(s@, at + 4 + k + l, (count - i - 1) as nat) {
                assert(span_pairs(s@, before) + (seq![e.pair(s@)] + rest) =~= span_pairs(s@, v@) + rest);
            }
        }
        at = at + 4 + k + l;
        i += 1;
    }
    assert(span_pairs(s@, v@) + Seq::<Pair>::empty() =~= span_pairs(s@, v@));
    Some(v)
}

// ------------------------------------------------------------------ Writing

/// Is this entry at this place?
spec fn is_at(s: Seq<u8>, at: int, p: Pair) -> bool {
    &&& 0 <= at && at + size_of(p) <= s.len()
    &&& short(s, at) == p.0.len() && short(s, at + 2) == p.1.len()
    &&& s.subrange(at + 4, at + 4 + p.0.len()) == p.0
    &&& s.subrange(at + 4 + p.0.len(), at + size_of(p)) == p.1
}

pub proof fn lemma_total(e: Seq<Pair>, i: int)
    requires 0 <= i < e.len(),
    ensures total(e.take(i + 1)) == total(e.take(i)) + size_of(e[i]), 0 <= total(e.take(i)), total(e.take(i + 1)) <= total(e),
    decreases e.len(),
{
    assert(e.take(i + 1).drop_last() =~= e.take(i));
    lemma_total_positive(e.take(i));
    if i + 1 < e.len() {
        lemma_total(e.drop_last(), i);
        assert(e.drop_last().take(i + 1) =~= e.take(i + 1));
    } else {
        assert(e.take(i + 1) =~= e);
    }
}

pub proof fn lemma_total_positive(e: Seq<Pair>)
    ensures total(e) >= 4 * e.len(),
    decreases e.len(),
{
    if e.len() > 0 { lemma_total_positive(e.drop_last()); }
}

/// If every entry is where it should be, then this is what one reads.
proof fn lemma_parse(s: Seq<u8>, e: Seq<Pair>, i: int)
    requires
        0 <= i <= e.len(), are_short(e),
        forall|j: int| 0 <= j < e.len() ==> is_at(s, 2 + #[trigger] total(e.take(j)), e[j]),
    ensures parse_from(s, 2 + total(e.take(i)), (e.len() - i) as nat) == Some(e.skip(i)),
    decreases e.len() - i,
{
    if i < e.len() {
        lemma_parse(s, e, i + 1);
        lemma_total(e, i);
        assert(is_at(s, 2 + total(e.take(i)), e[i]));
        assert(seq![e[i]] + e.skip(i + 1) =~= e.skip(i));
        assert((e[i].0, e[i].1) == e[i]);
    } else {
        assert(e.skip(i) =~= seq![]);
    }
}

fn put_short(s: &mut [u8; BLOCK], at: usize, n: usize)
    requires at + 2 <= BLOCK, n < 65536,
    ensures
        short(final(s)@, at as int) == n,
        forall|i: int| 0 <= i < BLOCK && i != at && i != at + 1 ==> #[trigger] final(s)@[i] == old(s)@[i],
{
    s[at] = (n % 256) as u8;
    s[at + 1] = (n / 256) as u8;
}

fn put_bytes(s: &mut [u8; BLOCK], at: usize, data: &[u8])
    requires at + data@.len() <= BLOCK,
    ensures
        final(s)@.subrange(at as int, at + data@.len()) == data@,
        forall|i: int| 0 <= i < BLOCK && !(at <= i < at + data@.len()) ==> #[trigger] final(s)@[i] == old(s)@[i],
{
    let mut i: usize = 0;
    while i < data.len()
        invariant
            i <= data@.len(), at + data@.len() <= BLOCK,
            forall|j: int| 0 <= j < i ==> s@[at + j] == data@[j],
            forall|j: int| 0 <= j < BLOCK && !(at <= j < at + data@.len()) ==> #[trigger] s@[j] == old(s)@[j],
        decreases data@.len() - i,
    {
        s[at + i] = data[i];
        i += 1;
    }
    assert(s@.subrange(at as int, at + data@.len()) =~= data@);
}

proof fn lemma_is_at_stays(s: Seq<u8>, t: Seq<u8>, at: int, p: Pair)
    requires is_at(s, at, p), s.len() == t.len(), forall|i: int| at <= i < at + size_of(p) ==> s[i] == t[i],
    ensures is_at(t, at, p),
{
    assert(t.subrange(at + 4, at + 4 + p.0.len()) =~= p.0) by {
        assert forall|i: int| 0 <= i < p.0.len() implies t[at + 4 + i] == p.0[i] by {
            assert(s.subrange(at + 4, at + 4 + p.0.len())[i] == p.0[i]);
        }
    }
    let m = at + 4 + p.0.len();
    assert(t.subrange(m, at + size_of(p)) =~= p.1) by {
        assert forall|i: int| 0 <= i < p.1.len() implies t[m + i] == p.1[i] by {
            assert(s.subrange(m, at + size_of(p))[i] == p.1[i]);
        }
    }
}

/// The block for the entries `from..to`.
pub fn write_node(v: &Vec<Entry>, from: usize, to: usize) -> (s: [u8; BLOCK])
    requires from <= to <= v@.len(), fits(pairs(v@).subrange(from as int, to as int)),
    ensures parse(s@) == Some(pairs(v@).subrange(from as int, to as int)),
{
    let ghost e = pairs(v@).subrange(from as int, to as int);
    proof { lemma_total_positive(e); }
    let mut s = [0u8; BLOCK];
    put_short(&mut s, 0, to - from);
    let mut at: usize = 2;
    let mut i = from;
    assert(e.take(0) =~= seq![]);
    while i < to
        invariant
            from <= i <= to <= v@.len(), e == pairs(v@).subrange(from as int, to as int), fits(e),
            short(s@, 0) == to - from, at == 2 + total(e.take(i - from)), at <= BLOCK,
            forall|j: int| 0 <= j < i - from ==> is_at(s@, 2 + #[trigger] total(e.take(j)), e[j]),
        decreases to - i,
    {
        let entry = &v[i];
        let ghost (n, p, before) = (i - from, e[i - from], s@);
        proof {
            lemma_total(e, n);
            assert(p == entry.pair());
        }
        let (k, l) = (entry.key.len(), entry.value.len());
        put_short(&mut s, at, k);
        put_short(&mut s, at + 2, l);
        put_bytes(&mut s, at + 4, entry.key.as_slice());
        let ghost middle = s@;
        put_bytes(&mut s, at + 4 + k, entry.value.as_slice());
        proof {
            assert(s@.subrange(at + 4, at + 4 + k) =~= p.0) by {
                assert(middle.subrange(at + 4, at + 4 + k) =~= s@.subrange(at + 4, at + 4 + k));
            }
            assert(is_at(s@, at as int, p));
            assert forall|j: int| 0 <= j < n + 1 implies is_at(s@, 2 + #[trigger] total(e.take(j)), e[j]) by {
                if j < n {
                    lemma_total(e, j);
                    lemma_total_order(e, j + 1, n);
                    lemma_is_at_stays(before, s@, 2 + total(e.take(j)), e[j]);
                }
            }
        }
        at = at + 4 + k + l;
        i += 1;
    }
    proof {
        lemma_parse(s@, e, 0);
        assert(e.take(0) =~= seq![]);
        assert(e.skip(0) =~= e);
    }
    s
}

pub proof fn lemma_total_order(e: Seq<Pair>, i: int, j: int)
    requires 0 <= i <= j <= e.len(),
    ensures total(e.take(i)) <= total(e.take(j)),
    decreases j - i,
{
    if i < j {
        lemma_total_order(e, i, j - 1);
        lemma_total(e, j - 1);
    }
}

} // verus!
