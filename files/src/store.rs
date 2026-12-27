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
pub const MAGIC: u64 = 0x3153_454c_4946_5556;

#[derive(Clone, Copy)]
pub struct Root {
    /// Each root has a higher number than the one before.
    pub number: u64,
    /// For whoever uses this: where to begin.
    pub top: u64,
    pub height: u64,
    pub next: u64,
}

pub open spec fn word(s: Seq<u8>, at: int) -> u64 {
    s[at] as u64 | (s[at + 1] as u64) << 8 | (s[at + 2] as u64) << 16 | (s[at + 3] as u64) << 24
        | (s[at + 4] as u64) << 32 | (s[at + 5] as u64) << 40 | (s[at + 6] as u64) << 48 | (s[at + 7] as u64) << 56
}

/// What this block says, if it is a root.
pub open spec fn root_in(c: Block) -> Option<Root> {
    if word(c, 0) == MAGIC {
        Some(Root { number: word(c, 8), top: word(c, 16), height: word(c, 24), next: word(c, 32) })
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

/// Is all of it there, and does the disk say that it is current?
pub open spec fn has(s: Seq<Block>, saved: Saved) -> bool {
    &&& current(s) matches Some(place) && root_in(s[place]) == Some(saved.root)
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
        let o = choose|o: Block| d.maybe[1 - place].contains(o) && #[trigger] sector(c, 0) == sector(o, 0);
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

pub struct Store<D: Device> {
    pub disk: D,
    pub root: Root,
    /// Which of the two places has it.
    pub place: u64,
    /// These blocks are in use, or will be free after the next commit.
    pub used: Bits,
    /// Those that will be free.
    pub released: Vec<u64>,
    /// We look for free blocks from here on.
    pub hint: u64,
    pub failed: bool,
    /// What is there after a power failure.
    pub saved: Ghost<Saved>,
    /// What there is now, for whoever uses this.
    pub live: Ghost<Map<int, Block>>,
}

/// What this block has is safe.
pub open spec fn is_safe(d: Disk, b: int, c: Block) -> bool {
    0 <= b < d.now.len() && d.now[b] == c && d.maybe[b] == set![c]
}

/// The block for a root.
fn block_for(root: Root) -> (block: [u8; BLOCK])
    ensures root_in(block@) == Some(root),
{
    let mut block = [0u8; BLOCK];
    put(&mut block, 0, MAGIC);
    put(&mut block, 8, root.number);
    put(&mut block, 16, root.top);
    put(&mut block, 24, root.height);
    put(&mut block, 32, root.next);
    block
}

fn read_root(block: &[u8; BLOCK]) -> (r: Option<Root>)
    ensures r == root_in(block@),
{
    if get(block, 0) != MAGIC { return None; }
    Some(Root { number: get(block, 8), top: get(block, 16), height: get(block, 24), next: get(block, 32) })
}

/// The machine has started. Which root is the current one, and where is it? The first `flush` is
/// for what an earlier system has written before it stopped.
pub fn find_root<D: Device>(disk: &mut D) -> (r: Result<(Root, u64), Problem>)
    requires old(disk).ok(),
    ensures
        final(disk).ok(), final(disk).history().last().now == old(disk).history().last().now,
        r matches Ok((root, place)) ==> {
            let d = final(disk).history().last();
            &&& d == old(disk).history().last().flush() && d.now.len() >= 2 && place < 2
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

impl<D: Device> Store<D> {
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
            s.ok(), !s.failed, s.root == root, s.live == blocks, s.saved@ == (Saved { root, blocks: blocks@ }),
            s.disk == disk, survives(s.now(), s.saved@, s.saved@),
    {
        let s = Store {
            disk, root, place, used, released: Vec::new(), hint: 2, failed: false,
            saved: Ghost(Saved { root, blocks: blocks@ }), live: blocks,
        };
        proof {
            s.disk.is_ok();
            let d = s.now();
            assert forall|b: int| 0 <= b < d.now.len() implies #[trigger] d.maybe[b] == set![d.now[b]] by {
                assert(d.flush().maybe[b] == set![d.now[b]]);
            }
            lemma_survives(d, place as int, s.saved@);
        }
        s
    }

    pub open spec fn now(self) -> Disk { self.disk.history().last() }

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
        &&& forall|b: int| #[trigger] self.live@.contains_key(b) ==> 2 <= b < d.now.len() && d.now[b] == self.live@[b]
    }

    /// We know what is free.
    pub open spec fn free_ok(self) -> bool {
        &&& self.used.ok() && self.used.size == self.now().now.len()
        &&& forall|b: int| #[trigger] self.used.has(b) <==> b == 0 || b == 1 || self.live@.contains_key(b)
                || self.released@.contains(b as u64) && 0 <= b < self.used.size
        &&& forall|b: int| #[trigger] self.saved@.blocks.contains_key(b) ==> self.used.has(b)
        &&& self.released@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.released@.len() ==>
                2 <= #[trigger] self.released@[i] < self.used.size && !self.live@.contains_key(self.released@[i] as int)
    }

    pub open spec fn ok(self) -> bool {
        &&& self.disk.ok()
        &&& !self.failed ==> self.disk_ok() && self.free_ok()
    }

    /// Read a block that is in use.
    pub fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> (r: Result<(), Problem>)
        requires old(self).ok(), old(self).live@.contains_key(b as int),
        ensures
            final(self).ok(), final(self).live == old(self).live, final(self).saved == old(self).saved,
            final(self).disk.history() == old(self).disk.history(), final(self).root == old(self).root,
            r is Ok ==> !old(self).failed && final(to)@ == old(self).live@[b as int],
            !old(self).failed && final(self).failed ==> r is Err,
    {
        if self.failed { return Err(Problem::Disk); }
        if self.disk.read(b, to) { Ok(()) } else { Err(Problem::Disk) }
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
            final(self).ok(), final(self).saved == old(self).saved, final(self).root == old(self).root,
            r is Err ==> final(self).live == old(self).live,
            r matches Ok(b) ==> !old(self).failed && !final(self).failed && b >= 2 && !old(self).live@.contains_key(b as int)
                && final(self).live@ == old(self).live@.insert(b as int, data@),
            r == Err::<u64, _>(Problem::Full) ==> final(self).failed == old(self).failed,
            old(self).disk.history().len() <= final(self).disk.history().len(),
            !old(self).failed ==> always_survives(final(self).disk.history(), old(self).disk.history().len() as int,
                old(self).saved@, old(self).saved@),
            old(self).failed ==> final(self).disk.history() == old(self).disk.history(),
    {
        if self.failed { return Err(Problem::Disk); }
        let Some(b) = self.find_free() else { return Err(Problem::Full) };
        let ghost before = self.now();
        proof { self.disk.is_ok(); }
        let done = self.disk.write(b, data);
        proof {
            self.disk.is_ok();
            assert(!old(self).saved@.blocks.contains_key(b as int));
            lemma_survives(self.now(), self.place as int, self.saved@);
        }
        if !done {
            self.failed = true;
            return Err(Problem::Disk);
        }
        self.used.set(b, true);
        self.hint = b + 1;
        self.live = Ghost(self.live@.insert(b as int, data@));
        Ok(b)
    }

    /// Nobody needs this block any more, once the next root is there.
    pub fn release(&mut self, b: u64)
        requires old(self).ok(), old(self).live@.contains_key(b as int),
        ensures
            final(self).ok(), final(self).saved == old(self).saved, final(self).failed == old(self).failed,
            final(self).live@ == old(self).live@.remove(b as int), final(self).root == old(self).root,
            final(self).disk == old(self).disk,
    {
        self.live = Ghost(self.live@.remove(b as int));
        self.released.push(b);
        proof {
            let (o, n) = (old(self).released@, self.released@);
            assert(n.last() == b && n.len() > 0);
            assert(n.contains(b)) by { assert(n[n.len() - 1] == b); }
            assert forall|x: u64| #[trigger] n.contains(x) <==> o.contains(x) || x == b by {
                if o.contains(x) {
                    let i = choose|i: int| 0 <= i < o.len() && o[i] == x;
                    assert(n[i] == x);
                }
            }
        }
    }

    /// Make all changes valid at once. From now on, they survive a power failure.
    pub fn commit(&mut self, top: u64, height: u64, next: u64) -> (r: Result<(), Problem>)
        requires old(self).ok(), old(self).root.number < u64::MAX,
        ensures
            final(self).ok(), final(self).live == old(self).live,
            old(self).failed ==> r is Err && final(self).disk.history() == old(self).disk.history(),
            old(self).disk.history().len() <= final(self).disk.history().len(),
            ({
                let number = (old(self).root.number + 1) as u64;
                let new = Saved { root: Root { number, top, height, next }, blocks: old(self).live@ };
                &&& !old(self).failed ==> always_survives(final(self).disk.history(),
                        old(self).disk.history().len() as int, old(self).saved@, new)
                &&& r is Ok ==> !final(self).failed && final(self).saved@ == new && final(self).root == new.root
                        && survives(final(self).now(), new, new)
                &&& r is Err ==> final(self).failed
            }),
    {
        if self.failed { return Err(Problem::Disk); }
        let root = Root { number: self.root.number + 1, top, height, next };
        let ghost new = Saved { root, blocks: self.live@ };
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
        let ghost (used, released) = (self.used, self.released@);
        while self.released.len() > 0
            invariant
                self.disk_ok(), !self.failed, self.saved@ == new, self.live@ == new.blocks, self.root == new.root,
                self.disk.history() == h2.push(h2.last().flush()), self.free_ok(),
                survives(self.now(), new, new),
            decreases self.released@.len(),
        {
            let ghost all = self.released@;
            let b = self.released.pop().unwrap();
            let ghost rest = self.released@;
            assert(all == rest.push(b));
            assert(all[all.len() - 1] == b);
            self.used.set(b, false);
            proof {
                assert forall|x: u64| #[trigger] all.contains(x) <==> rest.contains(x) || x == b by {
                    if all.contains(x) && x != b {
                        let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
                        assert(rest[i] == x);
                    }
                    if rest.contains(x) {
                        let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
                        assert(all[i] == x);
                    }
                }
                assert(!rest.contains(b)) by {
                    if rest.contains(b) {
                        let i = choose|i: int| 0 <= i < rest.len() && rest[i] == b;
                        assert(all[i] == b);
                    }
                }
                assert forall|i: int| 0 <= i < rest.len() implies
                    2 <= #[trigger] rest[i] < self.used.size && !self.live@.contains_key(rest[i] as int)
                by { assert(rest[i] == all[i]); }
            }
            if b < self.hint { self.hint = b; }
        }
        Ok(())
    }
}

} // verus!
