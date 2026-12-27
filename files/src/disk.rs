//! What we rely on about disks. This is a model, so there is nothing to prove here: one has to
//! read it, and compare it with real disks.
//!
//! A disk may keep what we write in its own memory for a while, and write it in any order. Only
//! `flush` makes it safe. When the power fails before that, any part of it may be missing. But
//! a disk writes each sector of 512 bytes completely, or not at all.

use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// We only use blocks of 8 sectors.
pub const BLOCK: usize = 4096;
pub const SECTOR: usize = 512;

pub type Block = Seq<u8>;

pub ghost struct Disk {
    /// What one reads from each block.
    pub now: Seq<Block>,
    /// What could be there after a power failure: what was safe, and all that came later.
    pub maybe: Seq<Set<Block>>,
}

impl Disk {
    pub open spec fn ok(self) -> bool {
        &&& self.now.len() == self.maybe.len()
        &&& forall|b: int| 0 <= b < self.now.len() ==> (#[trigger] self.now[b]).len() == BLOCK
        &&& forall|b: int, c: Block| 0 <= b < self.now.len() && #[trigger] self.maybe[b].contains(c) ==> c.len() == BLOCK
    }

    pub open spec fn write(self, b: int, data: Block) -> Disk {
        Disk { now: self.now.update(b, data), maybe: self.maybe.update(b, self.maybe[b].insert(data)) }
    }

    /// Several blocks at once, beginning with block `b`. This is not one step for the disk: after a
    /// power failure, any part of it can be there.
    pub open spec fn write_run(self, b: int, data: Seq<u8>) -> Disk {
        let n = data.len() / BLOCK as nat;
        Disk {
            now: Seq::new(self.now.len(), |i: int| if b <= i < b + n { block_in(data, i - b) } else { self.now[i] }),
            maybe: Seq::new(self.now.len(), |i: int| if b <= i < b + n { self.maybe[i].insert(block_in(data, i - b)) } else { self.maybe[i] }),
        }
    }

    pub open spec fn flush(self) -> Disk {
        Disk { now: self.now, maybe: Seq::new(self.now.len(), |b: int| set![self.now[b]]) }
    }
}

/// The `i`th block of these bytes.
pub open spec fn block_in(data: Seq<u8>, i: int) -> Block { data.subrange(BLOCK * i, BLOCK * (i + 1)) }

pub open spec fn sector(c: Block, i: int) -> Seq<u8> { c.subrange(SECTOR * i, SECTOR * (i + 1)) }

/// Is this sector `i` of one of these blocks?
pub open spec fn is_from(part: Seq<u8>, i: int, of: Set<Block>) -> bool { exists|o: Block| #[trigger] of.contains(o) && part == sector(o, i) }

/// Every sector of `c` is from one of these.
pub open spec fn is_mix(c: Block, of: Set<Block>) -> bool {
    c.len() == BLOCK && forall|i: int| 0 <= i < 8 ==> #[trigger] is_from(sector(c, i), i, of)
}

/// The power fails now. Can this be on the disk afterwards?
pub open spec fn can_remain(d: Disk, after: Seq<Block>) -> bool {
    after.len() == d.now.len() && forall|b: int| 0 <= b < after.len() ==> is_mix(#[trigger] after[b], d.maybe[b])
}

/// A disk that somebody else has to provide, together with everything that has happened to it.
pub trait Device: Sized {
    /// All states of the disk so far. The last one is now.
    spec fn history(&self) -> Seq<Disk>;

    spec fn ok(&self) -> bool;

    proof fn is_ok(&self)
        requires self.ok(),
        ensures self.history().len() > 0, self.history().last().ok(), self.history().last().now.len() <= u64::MAX;

    /// How many blocks there are.
    fn size(&self) -> (n: u64)
        requires self.ok(),
        ensures n == self.history().last().now.len();

    /// All of these return whether that worked.
    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> (done: bool)
        requires old(self).ok(), b < old(self).history().last().now.len(),
        ensures
            final(self).ok(), final(self).history() == old(self).history(),
            done ==> final(to)@ == old(self).history().last().now[b as int];

    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> (done: bool)
        requires old(self).ok(), b < old(self).history().last().now.len(),
        ensures
            final(self).ok(),
            final(self).history().len() == old(self).history().len() + 1,
            final(self).history().drop_last() == old(self).history(),
            ({
                let (before, after) = (old(self).history().last(), final(self).history().last());
                let written = before.write(b as int, data@);
                // If this fails, then we do not know what is in this block now.
                &&& after.maybe == written.maybe && after.now.len() == before.now.len()
                &&& done ==> after == written
                &&& forall|i: int| 0 <= i < after.now.len() && i != b ==> #[trigger] after.now[i] == before.now[i]
            });

    fn flush(&mut self) -> (done: bool)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            !done ==> final(self).history() == old(self).history(),
            done ==> final(self).history() == old(self).history().push(old(self).history().last().flush());
}

/// The most blocks in one request. More would be several requests, and several steps for the disk.
pub const LONGEST_RUN: usize = 64;

/// A disk that can also write several blocks with one request, which is much faster.
pub trait Runs: Device {
    fn write_run(&mut self, b: u64, data: &Vec<u8>) -> (done: bool)
        requires
            old(self).ok(), data@.len() % BLOCK as nat == 0, 0 < data@.len() <= LONGEST_RUN * BLOCK,
            b + data@.len() / BLOCK as nat <= old(self).history().last().now.len(),
        ensures
            final(self).ok(),
            final(self).history().len() == old(self).history().len() + 1,
            final(self).history().drop_last() == old(self).history(),
            ({
                let (before, after) = (old(self).history().last(), final(self).history().last());
                let written = before.write_run(b as int, data@);
                &&& after.maybe == written.maybe && after.now.len() == before.now.len()
                &&& done ==> after == written
                &&& forall|i: int| 0 <= i < after.now.len() && !(b <= i < b + data@.len() / BLOCK as nat) ==> #[trigger] after.now[i] == before.now[i]
            });
}

} // verus!
