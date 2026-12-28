//! Blocks on a disk that change all at once, or not at all, even if the power fails.
//!
//! Blocks 0 and 1 are for the *root*: a few numbers that say where everything else begins. A
//! change writes only to blocks that nobody uses, and when all of these are safe, it writes a new
//! root to the place that does not have the current one. The root with the highest number counts.
//!
//! What is proved: `survives` is true for every state that the disk ever goes through. After a
//! power failure, exactly what was there after the last `commit` is there again, or, while
//! `commit` runs, what will be there afterwards. And no space is ever lost.

use alloc::vec::Vec;
use crate::disk::*;
use vstd::prelude::*;

verus! {

// --------------------------------------------------------------- The root

/// Our format, and its version.
pub const MAGIC: u64 = 0x3353_454c_4946_5556;

/// Where a block is, and the checksum of what it should have.
#[derive(Clone, Copy)]
pub struct Ptr {
    pub block: u64,
    pub sum: u64,
}

#[derive(Clone, Copy)]
pub struct Root {
    /// Each root has a higher number than the one before.
    pub number: u64,
    /// For whoever uses this: where to begin, with the checksum of that block.
    pub top: Ptr,
    pub height: u64,
    pub next: u64,
}

pub open spec fn word(s: Seq<u8>, at: int) -> u64 {
    s[at] as u64 | (s[at + 1] as u64) << 8 | (s[at + 2] as u64) << 16 | (s[at + 3] as u64) << 24
        | (s[at + 4] as u64) << 32 | (s[at + 5] as u64) << 40 | (s[at + 6] as u64) << 48 | (s[at + 7] as u64) << 56
}

/// A checksum notices when a disk returns something else than what we have written. It is not made
/// against people who change the disk on purpose.
pub open spec fn mix(h: u64, w: u64) -> u64 { (h ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29) }

/// The checksum of the first `n` words.
pub open spec fn sum_from(c: Block, n: nat) -> u64
    decreases n,
{
    if n == 0 { 1 } else { mix(sum_from(c, (n - 1) as nat), word(c, 8 * (n - 1))) }
}

#[verifier::opaque]
pub open spec fn sum_of(c: Block) -> u64 { sum_from(c, 512) }

/// What this block says, if it is a root. It has a checksum too, of the first 7 words.
pub open spec fn root_in(c: Block) -> Option<Root> {
    if word(c, 0) == MAGIC && word(c, 56) == sum_from(c, 7) {
        Some(Root {
            number: word(c, 8), top: Ptr { block: word(c, 16), sum: word(c, 24) }, height: word(c, 32), next: word(c, 40),
        })
    } else {
        None
    }
}

/// Which place has the current root?
pub open spec fn current(s: Seq<Block>) -> Option<int> {
    match (root_in(s[0]), root_in(s[1])) {
        (Some(a), Some(b)) => Some(if b.number > a.number { 1 } else { 0 }),
        (Some(_), None) => Some(0),
        (None, Some(_)) => Some(1),
        (None, None) => None,
    }
}

// --------------------------------------------------------------- Promises

/// Something that is complete on a disk: a root, and all blocks that belong to it.
pub ghost struct Saved {
    pub root: Root,
    pub blocks: Map<int, Block>,
}

/// Is there a root that is clearly the current one?
pub open spec fn is_clear(s: Seq<Block>) -> bool {
    s.len() >= 2 && (current(s) matches Some(place) && {
        root_in(s[1 - place]) matches Some(other) ==> other.number < root_in(s[place])->0.number
    })
}

/// Is all of it there, and does the disk say that it is current?
pub open spec fn has(s: Seq<Block>, saved: Saved) -> bool {
    &&& is_clear(s) && root_in(s[current(s)->0]) == Some(saved.root)
    &&& forall|b: int| #[trigger] saved.blocks.contains_key(b) ==> 0 <= b < s.len() && s[b] == saved.blocks[b]
}

/// If the power fails now, then afterwards the disk has one or the other.
pub open spec fn survives(d: Disk, one: Saved, other: Saved) -> bool {
    forall|after: Seq<Block>| #[trigger] can_remain(d, after) ==> has(after, one) || has(after, other)
}

/// The same for everything that has happened since `from`.
pub open spec fn always_survives(history: Seq<Disk>, from: int, one: Saved, other: Saved) -> bool {
    forall|i: int| from <= i < history.len() ==> survives(#[trigger] history[i], one, other)
}

// ------------------------------------------------------------- Free blocks

pub open spec fn bit(words: Seq<u64>, b: int) -> bool {
    words[b / 64] & (1u64 << ((b % 64) as u64)) != 0
}

/// A bit for each block of the disk.
pub struct Bits {
    pub words: Vec<u64>,
    pub size: u64,
}

impl Bits {
    pub open spec fn ok(self) -> bool { self.words@.len() == (self.size + 63) / 64 }

    pub open spec fn has(self, b: int) -> bool { 0 <= b < self.size && bit(self.words@, b) }

    pub fn new(size: u64) -> (r: Bits)
        ensures r.ok(), r.size == size, forall|b: int| !#[trigger] r.has(b),
    {
        let count = size / 64 + if size % 64 == 0 { 0 } else { 1 };
        let mut words: Vec<u64> = Vec::new();
        let mut i: u64 = 0;
        while i < count
            invariant i <= count, words@.len() == i, forall|j: int| 0 <= j < i ==> words@[j] == 0,
            decreases count - i,
        {
            words.push(0);
            i += 1;
        }
        let r = Bits { words, size };
        assert forall|b: int| !#[trigger] r.has(b) by {
            if 0 <= b < size {
                let k = (b % 64) as u64;
                assert(0u64 & (1u64 << k) == 0) by (bit_vector);
            }
        }
        r
    }

    pub fn get(&self, b: u64) -> (r: bool)
        requires self.ok(), b < self.size,
        ensures r == self.has(b as int),
    {
        // So the number of the word fits into a `usize`.
        let count = self.words.len();
        assert(b / 64 < count);
        self.words[(b / 64) as usize] & (1u64 << (b % 64)) != 0
    }

    pub fn set(&mut self, b: u64, value: bool)
        requires old(self).ok(), b < old(self).size,
        ensures
            final(self).ok(), final(self).size == old(self).size,
            forall|i: int| #[trigger] final(self).has(i) == if i == b { value } else { old(self).has(i) },
    {
        let count = self.words.len();
        assert(b / 64 < count);
        let (i, k) = ((b / 64) as usize, b % 64);
        let old_word = self.words[i];
        let new_word = if value { old_word | (1u64 << k) } else { old_word & !(1u64 << k) };
        self.words[i] = new_word;
        assert forall|j: int| #[trigger] self.has(j) == if j == b { value } else { old(self).has(j) } by {
            if 0 <= j < self.size && j / 64 == i {
                let l = (j % 64) as u64;
                assert(k < 64 && l < 64 ==> ((old_word | (1u64 << k)) & (1u64 << l) != 0) == (l == k || old_word & (1u64 << l) != 0)) by (bit_vector);
                assert(k < 64 && l < 64 ==> ((old_word & !(1u64 << k)) & (1u64 << l) != 0) == (l != k && old_word & (1u64 << l) != 0)) by (bit_vector);
                assert(l == k <==> j == b);
            }
        }
    }
}

// ------------------------------------------------- After a power failure

/// If there is only one possibility for a block, then that is there.
proof fn lemma_only_one(c: Block, x: Block)
    requires is_mix(c, set![x]), x.len() == BLOCK,
    ensures c == x,
{
    assert forall|i: int| 0 <= i < BLOCK implies c[i] == x[i] by {
        let k = i / 512;
        assert(is_from(sector(c, k), k, set![x]));
        assert(sector(c, k) == sector(x, k));
        assert(sector(c, k)[i - 512 * k] == c[i]);
        assert(sector(x, k)[i - 512 * k] == x[i]);
    }
    assert(c =~= x);
}

/// Everything that a root says is in the first sector.
proof fn lemma_root_in_first(c: Block, x: Block)
    requires sector(c, 0) == sector(x, 0), c.len() == BLOCK, x.len() == BLOCK,
    ensures root_in(c) == root_in(x),
{
    assert forall|i: int| 0 <= i < 512 implies c[i] == x[i] by {
        assert(sector(c, 0)[i] == c[i]);
        assert(sector(x, 0)[i] == x[i]);
    }
    lemma_same_sum(c, x, 7);
}

/// The checksum only depends on these words.
proof fn lemma_same_sum(c: Block, x: Block, n: nat)
    requires c.len() == BLOCK, x.len() == BLOCK, n <= 512, forall|i: int| 0 <= i < 8 * n ==> c[i] == x[i],
    ensures sum_from(c, n) == sum_from(x, n),
    decreases n,
{
    if n > 0 { lemma_same_sum(c, x, (n - 1) as nat); }
}

proof fn lemma_safe_remains(d: Disk, after: Seq<Block>, b: int, c: Block)
    requires d.ok(), can_remain(d, after), is_safe(d, b, c),
    ensures after[b] == c,
{
    assert(is_mix(after[b], d.maybe[b]));
    assert(d.now[b].len() == BLOCK);
    lemma_only_one(after[b], c);
}

proof fn lemma_survives(d: Disk, place: int, saved: Saved)
    requires
        d.ok(), d.now.len() >= 2, place == 0 || place == 1,
        is_safe(d, place, d.now[place]), root_in(d.now[place]) == Some(saved.root),
        is_safe(d, 1 - place, d.now[1 - place]),
        root_in(d.now[1 - place]) matches Some(r) ==> r.number < saved.root.number,
        forall|b: int| #[trigger] saved.blocks.contains_key(b) ==> is_safe(d, b, saved.blocks[b]),
    ensures survives(d, saved, saved),
{
    assert forall|after: Seq<Block>| #[trigger] can_remain(d, after) implies has(after, saved) by {
        lemma_safe_remains(d, after, place, d.now[place]);
        lemma_safe_remains(d, after, 1 - place, d.now[1 - place]);
        assert forall|b: int| #[trigger] saved.blocks.contains_key(b) implies
            0 <= b < after.len() && after[b] == saved.blocks[b]
        by { lemma_safe_remains(d, after, b, saved.blocks[b]); }
    }
}

/// While we write the new root, the disk has the old one or the new one.
proof fn lemma_survives_both(d: Disk, place: int, saved: Saved, new: Saved, before: Block, written: Block)
    requires
        d.ok(), d.now.len() >= 2, place == 0 || place == 1,
        is_safe(d, place, d.now[place]), root_in(d.now[place]) == Some(saved.root),
        d.maybe[1 - place] == set![before].insert(written), before.len() == BLOCK, written.len() == BLOCK,
        root_in(before) matches Some(r) ==> r.number < saved.root.number,
        root_in(written) == Some(new.root), saved.root.number < new.root.number,
        forall|b: int| #[trigger] saved.blocks.contains_key(b) ==> is_safe(d, b, saved.blocks[b]),
        forall|b: int| #[trigger] new.blocks.contains_key(b) ==> is_safe(d, b, new.blocks[b]),
    ensures survives(d, saved, new),
{
    assert forall|after: Seq<Block>| #[trigger] can_remain(d, after) implies has(after, saved) || has(after, new) by {
        lemma_safe_remains(d, after, place, d.now[place]);
        let c = after[1 - place];
        assert(is_mix(c, d.maybe[1 - place]));
        assert(is_from(sector(c, 0), 0, d.maybe[1 - place]));
        let o = choose|o: Block| #[trigger] d.maybe[1 - place].contains(o) && sector(c, 0) == sector(o, 0);
        assert(d.maybe[1 - place].contains(o) && sector(c, 0) == sector(o, 0));
        lemma_root_in_first(c, o);
        assert forall|b: int| #[trigger] saved.blocks.contains_key(b) implies
            0 <= b < after.len() && after[b] == saved.blocks[b]
        by { lemma_safe_remains(d, after, b, saved.blocks[b]); }
        assert forall|b: int| #[trigger] new.blocks.contains_key(b) implies
            0 <= b < after.len() && after[b] == new.blocks[b]
        by { lemma_safe_remains(d, after, b, new.blocks[b]); }
        if o == written { assert(has(after, new)); } else { assert(has(after, saved)); }
    }
}

// ----------------------------------------------------------- Bytes and words

pub fn get(s: &[u8; BLOCK], at: usize) -> (v: u64)
    requires at + 8 <= BLOCK,
    ensures v == word(s@, at as int),
{
    s[at] as u64 | (s[at + 1] as u64) << 8 | (s[at + 2] as u64) << 16 | (s[at + 3] as u64) << 24
        | (s[at + 4] as u64) << 32 | (s[at + 5] as u64) << 40 | (s[at + 6] as u64) << 48 | (s[at + 7] as u64) << 56
}

pub fn put(s: &mut [u8; BLOCK], at: usize, v: u64)
    requires at + 8 <= BLOCK,
    ensures
        word(final(s)@, at as int) == v,
        forall|i: int| 0 <= i < BLOCK && !(at <= i < at + 8) ==> #[trigger] final(s)@[i] == old(s)@[i],
{
    s[at] = v as u8;
    s[at + 1] = (v >> 8) as u8;
    s[at + 2] = (v >> 16) as u8;
    s[at + 3] = (v >> 24) as u8;
    s[at + 4] = (v >> 32) as u8;
    s[at + 5] = (v >> 40) as u8;
    s[at + 6] = (v >> 48) as u8;
    s[at + 7] = (v >> 56) as u8;
    assert(v == (v as u8) as u64
        | (((v >> 8) as u8) as u64) << 8
        | (((v >> 16) as u8) as u64) << 16
        | (((v >> 24) as u8) as u64) << 24
        | (((v >> 32) as u8) as u64) << 32
        | (((v >> 40) as u8) as u64) << 40
        | (((v >> 48) as u8) as u64) << 48
        | (((v >> 56) as u8) as u64) << 56) by (bit_vector);
}

// --------------------------------------------------------------- The store

/// Why something did not work.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Problem {
    /// The disk has failed. From then on, nothing can change any more.
    Disk,
    Full,
    /// This disk has nothing of ours, or it is damaged.
    Format,
}

/// What has happened to a block since the last commit. It is either new, or nobody needs it any
/// more once there is a new root.
#[derive(Clone, Copy)]
pub struct Event {
    pub block: u64,
    pub is_new: bool,
}

pub struct Store<D: Device> {
    pub disk: D,
    pub root: Root,
    /// Which of the two places has it.
    pub place: u64,
    /// These blocks are in use, or will be free after the next commit.
    pub used: Bits,
    /// Everything since the last commit. So we can undo it, step by step.
    pub log: Vec<Event>,
    /// We look for free blocks from here on.
    pub hint: u64,
    /// About how many are free. The proofs do not rely on this: it only tells us when to refuse
    /// new files, so that there is always enough room to remove some.
    pub free: u64,
    pub failed: bool,
    /// What is there after a power failure.
    pub saved: Ghost<Saved>,
}

/// What this block has is safe.
pub open spec fn is_safe(d: Disk, b: int, c: Block) -> bool {
    0 <= b < d.now.len() && d.now[b] == c && d.maybe[b] == set![c]
}

/// Which blocks belong to somebody after all this?
pub open spec fn replay(start: Set<int>, log: Seq<Event>) -> Set<int>
    decreases log.len(),
{
    if log.len() == 0 { start } else {
        let (before, e) = (replay(start, log.drop_last()), log.last());
        if e.is_new { before.insert(e.block as int) } else { before.remove(e.block as int) }
    }
}

pub open spec fn is_released(log: Seq<Event>, b: int) -> bool {
    exists|i: int| 0 <= i < log.len() && !(#[trigger] log[i]).is_new && log[i].block == b
}

/// We must not write to these blocks.
pub open spec fn in_use(start: Set<int>, log: Seq<Event>, b: int) -> bool {
    b == 0 || b == 1 || start.contains(b) || replay(start, log).contains(b) || is_released(log, b)
}

/// Only free blocks become new, and only those that belong to somebody can be released.
pub open spec fn log_ok(start: Set<int>, log: Seq<Event>) -> bool
    decreases log.len(),
{
    log.len() == 0 || log_ok(start, log.drop_last()) && {
        let (before, e) = (log.drop_last(), log.last());
        if e.is_new { !in_use(start, before, e.block as int) } else { replay(start, before).contains(e.block as int) }
    }
}

proof fn lemma_released_push(log: Seq<Event>, e: Event)
    ensures forall|b: int| #[trigger] is_released(log.push(e), b) <==> is_released(log, b) || !e.is_new && e.block == b,
{
    let new = log.push(e);
    assert forall|b: int| #[trigger] is_released(new, b) <==> is_released(log, b) || !e.is_new && e.block == b by {
        if is_released(log, b) {
            let i = choose|i: int| 0 <= i < log.len() && !(#[trigger] log[i]).is_new && log[i].block == b;
            assert(new[i] == log[i]);
        }
        if !e.is_new && e.block == b { assert(new[log.len() as int] == e); }
        if is_released(new, b) {
            let i = choose|i: int| 0 <= i < new.len() && !(#[trigger] new[i]).is_new && new[i].block == b;
            if i < log.len() { assert(log[i] == new[i]); }
        }
    }
}

/// What has been released belongs to nobody, and it was somebody's or new before.
proof fn lemma_log(start: Set<int>, log: Seq<Event>)
    requires log_ok(start, log),
    ensures
        forall|b: int| #[trigger] is_released(log, b) ==> !replay(start, log).contains(b),
        forall|b: int| #[trigger] start.contains(b) ==> replay(start, log).contains(b) || is_released(log, b),
    decreases log.len(),
{
    if log.len() > 0 {
        let before = log.drop_last();
        lemma_log(start, before);
        assert(before.push(log.last()) =~= log);
        lemma_released_push(before, log.last());
    }
}

/// Everything that a longer log has in use, a shorter one that it begins with has too.
pub proof fn lemma_in_use_grows(start: Set<int>, log: Seq<Event>, n: int, b: int)
    requires 0 <= n <= log.len(), log_ok(start, log), in_use(start, log.take(n), b),
    ensures in_use(start, log, b), log_ok(start, log.take(n)),
    decreases log.len() - n,
{
    if n < log.len() {
        let before = log.drop_last();
        assert(before.take(n) =~= log.take(n));
        lemma_in_use_grows(start, before, n, b);
        assert(before.push(log.last()) =~= log);
        lemma_released_push(before, log.last());
    } else {
        assert(log.take(n) =~= log);
    }
}

/// The two places for roots never belong to anybody.
pub proof fn lemma_not_a_root(start: Set<int>, log: Seq<Event>, b: int)
    requires log_ok(start, log), !start.contains(0), !start.contains(1), replay(start, log).contains(b),
    ensures b != 0, b != 1,
    decreases log.len(),
{
    if log.len() > 0 && replay(start, log.drop_last()).contains(b) { lemma_not_a_root(start, log.drop_last(), b); }
}

/// Everything that is released was somebody's just before, so nothing is released twice.
proof fn lemma_released_once(start: Set<int>, log: Seq<Event>)
    requires log_ok(start, log),
    ensures
        forall|j: int, k: int| 0 <= j < k < log.len() && !(#[trigger] log[j]).is_new
            && !(#[trigger] log[k]).is_new ==> log[j].block != log[k].block,
        forall|b: int| #[trigger] is_released(log, b) && !start.contains(0) && !start.contains(1) ==> b != 0 && b != 1,
    decreases log.len(),
{
    if log.len() > 0 {
        let (before, e) = (log.drop_last(), log.last());
        lemma_released_once(start, before);
        lemma_log(start, before);
        assert(before.push(e) =~= log);
        lemma_released_push(before, e);
        assert forall|j: int, k: int| 0 <= j < k < log.len() && !(#[trigger] log[j]).is_new
            && !(#[trigger] log[k]).is_new implies log[j].block != log[k].block
        by {
            assert(before[j] == log[j]);
            if k == before.len() { assert(is_released(before, log[j].block as int)); } else { assert(before[k] == log[k]); }
        }
        if !e.is_new && !start.contains(0) && !start.contains(1) { lemma_not_a_root(start, before, e.block as int); }
    }
}

proof fn lemma_push(start: Set<int>, log: Seq<Event>, e: Event)
    requires
        log_ok(start, log),
        if e.is_new { !in_use(start, log, e.block as int) } else { replay(start, log).contains(e.block as int) },
    ensures
        log_ok(start, log.push(e)),
        replay(start, log.push(e)) == if e.is_new { replay(start, log).insert(e.block as int) }
            else { replay(start, log).remove(e.block as int) },
        forall|b: int| #[trigger] in_use(start, log.push(e), b) <==> in_use(start, log, b) || e.is_new && b == e.block,
{
    assert(log.push(e).drop_last() =~= log);
    lemma_released_push(log, e);
}

/// The checksum of the first `n` words.
fn sum_words(s: &[u8; BLOCK], n: usize) -> (h: u64)
    requires n <= 512,
    ensures h == sum_from(s@, n as nat),
{
    let (mut h, mut i) = (1u64, 0usize);
    while i < n
        invariant i <= n <= 512, h == sum_from(s@, i as nat),
        decreases n - i,
    {
        h = (h ^ get(s, 8 * i)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
        i += 1;
    }
    h
}

pub fn checksum(s: &[u8; BLOCK]) -> (h: u64)
    ensures h == sum_of(s@),
{
    reveal(sum_of);
    sum_words(s, 512)
}

/// The block for a root.
fn block_for(root: Root) -> (block: [u8; BLOCK])
    ensures root_in(block@) == Some(root),
{
    let mut block = [0u8; BLOCK];
    put(&mut block, 0, MAGIC);
    put(&mut block, 8, root.number);
    put(&mut block, 16, root.top.block);
    put(&mut block, 24, root.top.sum);
    put(&mut block, 32, root.height);
    put(&mut block, 40, root.next);
    let sum = sum_words(&block, 7);
    let ghost before = block@;
    put(&mut block, 56, sum);
    proof { lemma_same_sum(before, block@, 7); }
    block
}

fn read_root(block: &[u8; BLOCK]) -> (r: Option<Root>)
    ensures r == root_in(block@),
{
    if get(block, 0) != MAGIC || get(block, 56) != sum_words(block, 7) { return None; }
    let top = Ptr { block: get(block, 16), sum: get(block, 24) };
    Some(Root { number: get(block, 8), top, height: get(block, 32), next: get(block, 40) })
}

/// The machine has started. Which root is the current one, and where is it? The first `flush` is
/// for what an earlier system has written before it stopped.
pub fn find_root<D: Device>(disk: &mut D) -> (r: Result<(Root, u64), Problem>)
    requires old(disk).ok(),
    ensures
        final(disk).ok(), final(disk).history().last().now == old(disk).history().last().now,
        final(disk).history().last().now.len() == old(disk).history().last().now.len(),
        r matches Err(p) ==> p != Problem::Full && (p == Problem::Format ==> !is_clear(old(disk).history().last().now)),
        r matches Ok((root, place)) ==> {
            let d = final(disk).history().last();
            &&& final(disk).history() == old(disk).history().push(d) && d == old(disk).history().last().flush() && d.now.len() >= 2 && place < 2
            &&& current(d.now) == Some(place as int) && root_in(d.now[place as int]) == Some(root)
            &&& root_in(d.now[1 - place]) matches Some(other) ==> other.number < root.number
        },
{
    if disk.size() < 2 { return Err(Problem::Format); }
    if !disk.flush() { return Err(Problem::Disk); }
    let (mut first, mut second) = ([0u8; BLOCK], [0u8; BLOCK]);
    if !disk.read(0, &mut first) || !disk.read(1, &mut second) { return Err(Problem::Disk); }
    match (read_root(&first), read_root(&second)) {
        (Some(a), Some(b)) =>
            if a.number > b.number { Ok((a, 0)) }
            else if b.number > a.number { Ok((b, 1)) }
            // We never write two with the same number.
            else { Err(Problem::Format) },
        (Some(a), None) => Ok((a, 0)),
        (None, Some(b)) => Ok((b, 1)),
        (None, None) => Err(Problem::Format),
    }
}

/// Begin with an empty disk. Everything on it is lost.
pub fn format<D: Device>(disk: &mut D, root: Root) -> (r: Result<(), Problem>)
    requires old(disk).ok(),
    ensures
        final(disk).ok(),
        r is Ok ==> {
            let d = final(disk).history().last();
            &&& d.now.len() == old(disk).history().last().now.len() >= 2 && d == d.flush()
            &&& root_in(d.now[0]) == Some(root) && root_in(d.now[1]) is None
            &&& forall|b: int| 2 <= b < d.now.len() ==> #[trigger] d.now[b] == old(disk).history().last().now[b]
        },
{
    if disk.size() < 2 { return Err(Problem::Full); }
    proof { disk.is_ok(); }
    // First the second place, so that no old root there can count.
    let nothing = [0u8; BLOCK];
    assert(root_in(nothing@) is None) by {
        assert(0u64 | 0u64 << 8 | 0u64 << 16 | 0u64 << 24 | 0u64 << 32 | 0u64 << 40 | 0u64 << 48 | 0u64 << 56 == 0) by (bit_vector);
    }
    if !disk.write(1, &nothing) || !disk.flush() { return Err(Problem::Disk); }
    proof { disk.is_ok(); }
    let block = block_for(root);
    if !disk.write(0, &block) || !disk.flush() { return Err(Problem::Disk); }
    proof {
        let d = disk.history().last();
        assert(d.flush().maybe =~= d.maybe);
    }
    Ok(())
}

/// Nothing in here has been lost or changed. (After a failure, nothing changes on the disk any
/// more, but we may not know what is there.)
pub open spec fn is_later<D: Device>(new: Store<D>, old: Store<D>) -> bool {
    &&& new.root == old.root && new.saved == old.saved
    &&& old.failed ==> new.failed && new.disk.history() == old.disk.history()
    &&& old.disk.history().len() <= new.disk.history().len()
    &&& new.disk.history().take(old.disk.history().len() as int) == old.disk.history()
    &&& !old.failed ==> always_survives(new.disk.history(), old.disk.history().len() as int, old.saved@, old.saved@)
    &&& !new.failed ==> {
        &&& old.log@.len() <= new.log@.len() && new.log@.take(old.log@.len() as int) == old.log@
        &&& new.now().now.len() == old.now().now.len()
        &&& forall|b: int| #[trigger] old.uses(b) ==> new.now().now[b] == old.now().now[b]
    }
}

pub proof fn lemma_later<D: Device>(c: Store<D>, b: Store<D>, a: Store<D>)
    requires is_later(c, b), is_later(b, a), a.ok(), b.ok(), c.ok(),
    ensures is_later(c, a),
{
    let (ha, hb, hc) = (a.disk.history(), b.disk.history(), c.disk.history());
    assert(hc.take(ha.len() as int) =~= hb.take(ha.len() as int)) by {
        assert forall|i: int| 0 <= i < ha.len() implies hc[i] == hb[i] by {
            assert(hc.take(hb.len() as int)[i] == hb[i]);
        }
    }
    if !a.failed {
        assert forall|i: int| ha.len() <= i < hc.len() implies survives(#[trigger] hc[i], a.saved@, a.saved@) by {
            if i < hb.len() { assert(hc.take(hb.len() as int)[i] == hb[i]); }
        }
    }
    if !c.failed {
        let n = a.log@.len() as int;
        assert(c.log@.take(n) =~= b.log@.take(n)) by {
            assert forall|i: int| 0 <= i < n implies c.log@[i] == b.log@[i] by {
                assert(c.log@.take(b.log@.len() as int)[i] == b.log@[i]);
            }
        }
        assert forall|x: int| #[trigger] a.uses(x) implies c.now().now[x] == a.now().now[x] by {
            lemma_in_use_grows(a.saved@.blocks.dom(), b.log@, n, x);
            assert(b.uses(x));
        }
    }
}

impl<D: Device> Store<D> {
    pub open spec fn now(self) -> Disk { self.disk.history().last() }

    pub open spec fn uses(self, b: int) -> bool { in_use(self.saved@.blocks.dom(), self.log@, b) }

    /// All blocks that belong to somebody, with what they have.
    pub open spec fn live(self) -> Map<int, Block> {
        Map::new(replay(self.saved@.blocks.dom(), self.log@), |b: int| self.now().now[b])
    }

    /// What is on the disk is what we think.
    pub open spec fn disk_ok(self) -> bool {
        let (d, saved) = (self.now(), self.saved@);
        &&& self.disk.ok() && d.now.len() >= 2 && self.place < 2
        &&& saved.root == self.root
        &&& is_safe(d, self.place as int, d.now[self.place as int])
        &&& root_in(d.now[self.place as int]) == Some(self.root)
        &&& is_safe(d, 1 - self.place, d.now[1 - self.place])
        &&& root_in(d.now[1 - self.place]) matches Some(r) ==> r.number < self.root.number
        &&& forall|b: int| #[trigger] saved.blocks.contains_key(b) ==> b >= 2 && is_safe(d, b, saved.blocks[b])
    }

    /// We know what is free.
    pub open spec fn free_ok(self) -> bool {
        &&& self.used.ok() && self.used.size == self.now().now.len()
        &&& log_ok(self.saved@.blocks.dom(), self.log@)
        &&& forall|b: int| #[trigger] self.used.has(b) <==> self.uses(b)
    }

    pub open spec fn ok(self) -> bool {
        &&& self.disk.ok()
        &&& !self.failed ==> self.disk_ok() && self.free_ok()
    }

    /// Go on with what is on the disk. Whoever calls this has found out which blocks the root
    /// leads to: these are `blocks`, and `used` has them and the two for the roots.
    pub fn start(disk: D, root: Root, place: u64, used: Bits, blocks: Ghost<Map<int, Block>>) -> (s: Store<D>)
        requires
            disk.ok(), ({
                let d = disk.history().last();
                &&& d == d.flush() && d.now.len() >= 2 && place < 2
                &&& root_in(d.now[place as int]) == Some(root)
                &&& root_in(d.now[1 - place]) matches Some(other) ==> other.number < root.number
                &&& used.ok() && used.size == d.now.len()
                &&& forall|b: int| #[trigger] used.has(b) <==> b == 0 || b == 1 || blocks@.contains_key(b)
                &&& forall|b: int| #[trigger] blocks@.contains_key(b) ==> 2 <= b < d.now.len() && d.now[b] == blocks@[b]
            }),
        ensures
            s.ok(), !s.failed, s.root == root, s.live() == blocks@, s.log@.len() == 0, s.saved@ == (Saved { root, blocks: blocks@ }),
            s.disk == disk, survives(s.now(), s.saved@, s.saved@),
    {
        let (mut free, mut i) = (0u64, 0u64);
        while i < used.size
            invariant i <= used.size, used.ok(), free <= i,
            decreases used.size - i,
        {
            if !used.get(i) { free += 1; }
            i += 1;
        }
        let s = Store {
            disk, root, place, used, log: Vec::new(), hint: 2, free, failed: false,
            saved: Ghost(Saved { root, blocks: blocks@ }),
        };
        proof {
            s.disk.is_ok();
            let d = s.now();
            assert forall|b: int| 0 <= b < d.now.len() implies #[trigger] d.maybe[b] == set![d.now[b]] by {
                assert(d.flush().maybe[b] == set![d.now[b]]);
            }
            lemma_survives(d, place as int, s.saved@);
            assert(s.live() =~= blocks@);
        }
        s
    }

    /// Read a block that belongs to somebody.
    pub fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> (r: Result<(), Problem>)
        requires old(self).ok(), !old(self).failed ==> old(self).live().contains_key(b as int),
        ensures
            final(self).ok(), is_later(*final(self), *old(self)), final(self).live() == old(self).live(),
            r is Ok ==> !final(self).failed && final(self).log == old(self).log && final(to)@ == old(self).live()[b as int],
            r is Err ==> final(self).failed && r == Err::<(), _>(Problem::Disk),
    {
        proof {
            assert(!self.failed ==> self.uses(b as int));
            assert(!self.failed ==> self.used.has(b as int));
            assert(self.log@.take(self.log@.len() as int) =~= self.log@);
            assert(self.disk.history().take(self.disk.history().len() as int) =~= self.disk.history());
        }
        if self.failed { return Err(Problem::Disk); }
        if self.disk.read(b, to) { return Ok(()); }
        self.failed = true;
        Err(Problem::Disk)
    }

    /// Find a block that nobody uses.
    fn find_free(&self) -> (r: Option<u64>)
        requires self.ok(), !self.failed,
        ensures
            r matches Some(b) ==> 2 <= b < self.used.size && !self.used.has(b as int),
            r is None ==> forall|b: int| 0 <= b < self.used.size ==> self.used.has(b),
    {
        let size = self.used.size;
        let start = if self.hint < size { self.hint } else { 0 };
        let mut i = start;
        while i < size
            invariant
                self.ok(), !self.failed, start <= i <= size, size == self.used.size,
                forall|b: int| start <= b < i ==> self.used.has(b),
            decreases size - i,
        {
            // Skip 64 at a time if they are all in use.
            let count = self.used.words.len();
            assert(i / 64 < count);
            if i % 64 == 0 && size - i >= 64 && self.used.words[(i / 64) as usize] == u64::MAX {
                assert forall|b: int| i <= b < i + 64 implies self.used.has(b) by {
                    let k = (b % 64) as u64;
                    assert(b / 64 == i / 64);
                    assert(k < 64 ==> 0xffff_ffff_ffff_ffffu64 & (1u64 << k) != 0) by (bit_vector);
                }
                i += 64;
                continue;
            }
            if !self.used.get(i) {
                assert(self.used.has(0) && self.used.has(1));
                return Some(i);
            }
            i += 1;
        }
        i = 0;
        while i < start
            invariant
                self.ok(), !self.failed, 0 <= i <= start <= size, size == self.used.size,
                forall|b: int| start <= b < size ==> self.used.has(b),
                forall|b: int| 0 <= b < i ==> self.used.has(b),
            decreases start - i,
        {
            if !self.used.get(i) {
                assert(self.used.has(0) && self.used.has(1));
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Put this into a free block.
    pub fn add(&mut self, data: &[u8; BLOCK]) -> (r: Result<u64, Problem>)
        requires old(self).ok(),
        ensures
            final(self).ok(), is_later(*final(self), *old(self)),
            r matches Ok(b) ==> !final(self).failed && !old(self).uses(b as int)
                && final(self).live() == old(self).live().insert(b as int, data@),
            r matches Err(e) ==> (final(self).failed <==> e == Problem::Disk) && e != Problem::Format,
            r == Err::<u64, _>(Problem::Full) ==> *final(self) == *old(self),
    {
        proof {
            assert(self.log@.take(self.log@.len() as int) =~= self.log@);
            assert(self.disk.history().take(self.disk.history().len() as int) =~= self.disk.history());
        }
        if self.failed { return Err(Problem::Disk); }
        let Some(b) = self.find_free() else { return Err(Problem::Full) };
        proof { self.disk.is_ok(); }
        let done = self.disk.write(b, data);
        proof {
            self.disk.is_ok();
            assert(!old(self).uses(b as int));
            assert(!old(self).saved@.blocks.contains_key(b as int));
            lemma_survives(self.now(), self.place as int, self.saved@);
            let (h, h2) = (old(self).disk.history(), self.disk.history());
            assert(h2.take(h.len() as int) =~= h) by { assert(h2.drop_last() =~= h2.take(h.len() as int)); }
        }
        if !done {
            self.failed = true;
            return Err(Problem::Disk);
        }
        let e = Event { block: b, is_new: true };
        proof { lemma_push(self.saved@.blocks.dom(), self.log@, e); }
        self.log.push(e);
        self.used.set(b, true);
        self.free = self.free.wrapping_sub(1);
        self.hint = b + 1;
        proof {
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            assert(self.live() =~= old(self).live().insert(b as int, data@));
        }
        Ok(b)
    }

    /// Nobody needs this block any more, once the next root is there.
    pub fn release(&mut self, b: u64)
        requires old(self).ok(), !old(self).failed, old(self).live().contains_key(b as int),
        ensures
            final(self).ok(), is_later(*final(self), *old(self)), !final(self).failed,
            final(self).live() == old(self).live().remove(b as int),
            final(self).disk == old(self).disk,
    {
        let e = Event { block: b, is_new: false };
        proof { lemma_push(self.saved@.blocks.dom(), self.log@, e); }
        self.log.push(e);
        proof {
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            assert(self.disk.history().take(self.disk.history().len() as int) =~= self.disk.history());
            assert(self.live() =~= old(self).live().remove(b as int));
        }
    }

    /// Go back to the state `before`, when the log had `n` entries. This works because nothing has
    /// been overwritten since then.
    pub fn undo(&mut self, n: usize, before: Ghost<Store<D>>)
        requires
            old(self).ok(), before@.ok(), is_later(*old(self), before@), !old(self).failed,
            n == before@.log@.len(), !before@.failed,
        ensures
            final(self).ok(), is_later(*final(self), before@), !final(self).failed,
            final(self).live() == before@.live(), final(self).log@ == before@.log@,
            final(self).disk == old(self).disk,
    {
        let ghost start = self.saved@.blocks.dom();
        while self.log.len() > n
            invariant
                self.ok(), !self.failed, n <= self.log@.len() <= old(self).log@.len(), n == before@.log@.len(),
                self.log@ == old(self).log@.take(self.log@.len() as int),
                self.disk == old(self).disk, self.saved == old(self).saved, self.root == old(self).root,
                self.place == old(self).place, start == self.saved@.blocks.dom(),
                is_later(*old(self), before@),
            decreases self.log@.len(),
        {
            let ghost (all, last) = (self.log@, *self);
            let e = self.log.pop().unwrap();
            proof {
                let rest = self.log@;
                assert(rest =~= all.drop_last() && all.last() == e);
                assert(rest =~= old(self).log@.take(rest.len() as int));
                assert(rest.push(e) =~= all);
                lemma_push(start, rest, e);
                lemma_log(start, all);
            }
            if e.is_new {
                proof {
                    assert(last.uses(e.block as int));
                    assert(last.used.has(e.block as int));
                }
                self.used.set(e.block, false);
                self.free = self.free.wrapping_add(1);
                if e.block < self.hint { self.hint = e.block; }
            }
        }
        proof {
            assert(self.log@ =~= before@.log@);
            assert(self.live() =~= before@.live()) by {
                assert forall|b: int| before@.live().contains_key(b) implies self.now().now[b] == before@.now().now[b] by {
                    assert(before@.uses(b));
                }
            }
            assert(self.log@.take(n as int) =~= self.log@);
        }
    }

    /// Make all changes valid at once. From now on, they survive a power failure.
    pub fn commit(&mut self, top: Ptr, height: u64, next: u64) -> (r: Result<(), Problem>)
        requires old(self).ok(), old(self).root.number < u64::MAX,
        ensures
            final(self).ok(),
            r is Ok ==> final(self).live() == old(self).live() && final(self).log@.len() == 0,
            old(self).failed ==> r is Err && final(self).disk.history() == old(self).disk.history(),
            old(self).disk.history().len() <= final(self).disk.history().len(),
            final(self).disk.history().take(old(self).disk.history().len() as int) == old(self).disk.history(),
            ({
                let number = (old(self).root.number + 1) as u64;
                let new = Saved { root: Root { number, top, height, next }, blocks: old(self).live() };
                &&& !old(self).failed ==> always_survives(final(self).disk.history(),
                        old(self).disk.history().len() as int, old(self).saved@, new)
                &&& r is Ok ==> !final(self).failed && final(self).saved@ == new && final(self).root == new.root
                        && survives(final(self).now(), new, new)
                &&& r is Err ==> final(self).failed && r == Err::<(), _>(Problem::Disk)
            }),
    {
        proof { assert(self.disk.history().take(self.disk.history().len() as int) =~= self.disk.history()); }
        if self.failed { return Err(Problem::Disk); }
        let root = Root { number: self.root.number + 1, top, height, next };
        let ghost new = Saved { root, blocks: self.live() };
        proof {
            // All of these are still as they were written.
            assert forall|b: int| #[trigger] new.blocks.contains_key(b) implies b >= 2 && b < self.now().now.len() by {
                assert(self.used.has(b));
                lemma_not_a_root(self.saved@.blocks.dom(), self.log@, b);
            }
        }
        let ghost (h0, saved, place) = (self.disk.history(), self.saved@, self.place as int);
        proof { self.disk.is_ok(); }
        // First all that the new root leads to.
        if !self.disk.flush() {
            self.failed = true;
            return Err(Problem::Disk);
        }
        let ghost h1 = self.disk.history();
        proof {
            self.disk.is_ok();
            lemma_survives(h1.last(), place, saved);
        }
        let block = block_for(root);
        let done = self.disk.write(1 - self.place, &block);
        let ghost h2 = self.disk.history();
        proof {
            self.disk.is_ok();
            assert(h2.last().maybe[1 - place] == set![h1.last().now[1 - place]].insert(block@));
            lemma_survives_both(h2.last(), place, saved, new, h1.last().now[1 - place], block@);
            assert(h2.drop_last() == h1);
            assert(h1.take(h0.len() as int) =~= h0);
            assert(h2.take(h0.len() as int) =~= h0) by { assert(h2.drop_last().take(h0.len() as int) =~= h2.take(h0.len() as int)); }
            assert(h2.push(h2.last().flush()).take(h0.len() as int) =~= h0);
            assert forall|i: int| h0.len() <= i < h2.len() implies survives(#[trigger] h2[i], saved, new) by {
                if i < h1.len() { assert(h2[i] == h2.drop_last()[i]); }
            }
        }
        if !done {
            self.failed = true;
            return Err(Problem::Disk);
        }
        if !self.disk.flush() {
            self.failed = true;
            return Err(Problem::Disk);
        }
        self.root = root;
        self.place = 1 - self.place;
        self.saved = Ghost(new);
        proof {
            self.disk.is_ok();
            lemma_survives(self.now(), self.place as int, new);
        }
        // Now the old ones are free.
        let ghost start = saved.blocks.dom();
        let ghost log = self.log@;
        proof {
            lemma_log(start, log);
            lemma_released_once(start, log);
            assert(new.blocks.dom() =~= replay(start, log));
            assert(log.skip(0) =~= log);
            assert(!saved.blocks.contains_key(0) && !saved.blocks.contains_key(1));
            assert forall|b: int| #[trigger] is_released(log, b) implies
                !new.blocks.contains_key(b) && 2 <= b < self.used.size
            by { assert(old(self).used.has(b) <==> old(self).uses(b)); }
            assert forall|b: int| #[trigger] self.used.has(b) <==> b == 0 || b == 1 || new.blocks.contains_key(b)
                || is_released(log, b)
            by {
                assert(old(self).used.has(b) <==> old(self).uses(b));
                assert(start.contains(b) ==> replay(start, log).contains(b) || is_released(log, b));
            }
        }
        let mut i: usize = 0;
        while i < self.log.len()
            invariant
                self.disk_ok(), !self.failed, self.saved@ == new, self.root == new.root, self.log@ == log,
                self.disk.history() == h2.push(h2.last().flush()), survives(self.now(), new, new),
                i <= log.len(), new.blocks.dom() == replay(start, log), self.used.ok(),
                self.used.size == self.now().now.len(),
                forall|b: int| #[trigger] is_released(log, b) ==> !new.blocks.contains_key(b) && 2 <= b < self.used.size,
                forall|j: int, k: int| 0 <= j < k < log.len() && !(#[trigger] log[j]).is_new
                    && !(#[trigger] log[k]).is_new ==> log[j].block != log[k].block,
                forall|b: int| #[trigger] self.used.has(b) <==> b == 0 || b == 1 || new.blocks.contains_key(b)
                    || is_released(log.skip(i as int), b),
            decreases log.len() - i,
        {
            let e = self.log[i];
            let ghost (rest, all) = (log.skip(i as int + 1), log.skip(i as int));
            assert(all[0] == e);
            if !e.is_new {
                assert(is_released(log, e.block as int));
                self.used.set(e.block, false);
                self.free = self.free.wrapping_add(1);
                if e.block < self.hint { self.hint = e.block; }
            }
            proof {
                assert forall|b: int| #[trigger] is_released(rest, b) <==> is_released(all, b) && (e.is_new || b != e.block) by {
                    if is_released(rest, b) {
                        let k = choose|k: int| 0 <= k < rest.len() && !(#[trigger] rest[k]).is_new && rest[k].block == b;
                        assert(all[k + 1] == rest[k]);
                        assert(log[i as int] == e && log[i + 1 + k] == rest[k]);
                    }
                    if is_released(all, b) && (e.is_new || b != e.block) {
                        let k = choose|k: int| 0 <= k < all.len() && !(#[trigger] all[k]).is_new && all[k].block == b;
                        assert(rest[k - 1] == all[k]);
                    }
                }
            }
            i += 1;
        }
        self.log = Vec::new();
        proof {
            assert(!exists|b: int| is_released(log.skip(i as int), b));
            assert(self.live() =~= new.blocks);
        }
        Ok(())
    }
}

} // verus!
