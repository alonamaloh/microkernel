//! From blocks to the disk, and back: the file server's side, the messages in between, and the driver's
//! side. What is proved: a block that the file system reads or writes is the right one on the disk,
//! and nothing else is touched.
//!
//! Disks follow the virtio standard. One puts a few numbers into memory that both can see, and the disk
//! does what they say. `order_in` is our reading of the standard: how the disk understands these
//! numbers. That real disks do the same is what we rely on.
//!
//! Read it in this order:
//!   1. Operations  what a disk can do
//!   2. Orders      how one tells it to
//!   3. The driver
//!   4. The client  which makes it a `Device`

use alloc::vec::Vec;
use crate::disk::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------- 1. Operations

/// The most sectors in one request, and how many bytes that is. Each of the two buffers has this size.
pub const MOST_SECTORS: u64 = 512;
pub const MOST_BYTES: usize = 262144;

/// So many blocks, beginning with block `b`.
pub ghost enum Op {
    Read { b: int, n: int },
    Write { b: int, n: int },
    Flush,
}

pub const READING: u64 = 0;
pub const WRITING: u64 = 1;
pub const FLUSHING: u64 = 4;

/// What it means to do this with so many sectors. We only say something about whole blocks: nobody
/// but the server for the second disk asks for anything else.
pub open spec fn op_of(kind: int, first: int, count: int) -> Option<Op> {
    if kind == FLUSHING { Some(Op::Flush) }
    else if first % 8 != 0 || count % 8 != 0 { None }
    else if kind == READING { Some(Op::Read { b: first / 8, n: count / 8 }) }
    else if kind == WRITING { Some(Op::Write { b: first / 8, n: count / 8 }) }
    else { None }
}

/// The disk and the two buffers.
pub ghost struct All {
    /// All states of the disk so far.
    pub history: Seq<Disk>,
    /// What the disk writes, and the client reads.
    pub input: Seq<u8>,
    /// The other direction.
    pub output: Seq<u8>,
}

impl All {
    pub open spec fn ok(self, sectors: u64) -> bool {
        &&& self.history.len() > 0 && self.history.last().ok() && self.history.last().now.len() == sectors / 8
        &&& self.input.len() == MOST_BYTES && self.output.len() == MOST_BYTES
    }
}

/// Has the disk done this, or failed?
pub open spec fn has_run(op: Op, new: All, old: All, done: bool) -> bool {
    let before = old.history.last();
    let after = new.history.last();
    new.output == old.output && match op {
        Op::Read { b, n } => new.history == old.history
            && (done ==> forall|i: int| 0 <= i < n ==> #[trigger] block_in(new.input, i) == before.now[b + i]),
        Op::Write { b, n } => {
            let written = before.write_run(b, old.output.take(n * BLOCK));
            &&& new.input == old.input && new.history.len() == old.history.len() + 1 && new.history.drop_last() == old.history
            // If this fails, then we do not know what is in these blocks now.
            &&& after.maybe == written.maybe && after.now.len() == before.now.len() && (done ==> after == written)
            &&& forall|i: int| 0 <= i < after.now.len() && !(b <= i < b + n) ==> #[trigger] after.now[i] == before.now[i]
        }
        Op::Flush => new.input == old.input && new.history == if done { old.history.push(before.flush()) } else { old.history },
    }
}

// -------------------------------------------------------------- 2. Orders

// Where things are in the page that we write and the disk reads, in units of 8 bytes.
pub const WORDS: usize = 512;
pub const AVAILABLE: usize = 32;
pub const HEADER: usize = 64;

// Where the disk sees the memory that we lend it.
pub const REQUESTS_AT: u64 = 0x1_0000_0000;
pub const ANSWERS_AT: u64 = 0x2_0000_0000;
pub const INPUT_AT: u64 = 0x4_0000_0000;
pub const OUTPUT_AT: u64 = 0x5_0000_0000;
pub const HEADER_AT: u64 = 0x1_0000_0200;
pub const STATUS_AT: u64 = 0x2_0000_0100;

/// A descriptor: a piece of memory, which the disk may write or only read, and which one comes next.
pub ghost struct Piece {
    pub address: int,
    pub length: int,
    pub flags: int,
    pub next: int,
}

pub open spec fn piece(words: Seq<u64>, i: int) -> Piece {
    let w = words[2 * i + 1] as int;
    Piece { address: words[2 * i] as int, length: w % 0x1_0000_0000, flags: w / 0x1_0000_0000 % 0x1_0000, next: w / 0x1_0000_0000_0000 }
}

pub const MORE: u64 = 1; // another piece follows
pub const FOR_DISK: u64 = 2; // the disk writes there

pub ghost struct Order {
    pub kind: int,
    pub first: int,
    /// Address and length of the data, and whether the disk writes there.
    pub data: Option<(int, int, bool)>,
}

/// The order that the disk finds in memory, if it is one that makes sense.
pub open spec fn order_in(words: Seq<u64>) -> Option<Order> {
    let (header, last) = (piece(words, 0), piece(words, 2));
    // All entries of the ring say that the first piece has number 0.
    if words[AVAILABLE as int] as int / 0x1_0000_0000 != 0 || words[AVAILABLE + 1] != 0 { None }
    else if header != (Piece { address: HEADER_AT as int, length: 16, flags: MORE as int, next: header.next }) { None }
    else if last.address != STATUS_AT || last.length != 1 || last.flags != FOR_DISK { None }
    else {
        let (kind, first) = (words[HEADER as int] as int % 0x1_0000_0000, words[HEADER + 1] as int);
        if header.next == 2 { Some(Order { kind, first, data: None }) }
        else if header.next == 1 {
            let d = piece(words, 1);
            if d.next == 2 && d.flags == MORE { Some(Order { kind, first, data: Some((d.address, d.length, false)) }) }
            else if d.next == 2 && d.flags == MORE + FOR_DISK { Some(Order { kind, first, data: Some((d.address, d.length, true)) }) }
            else { None }
        } else { None }
    }
}

/// So many sectors, from the right buffer or to the right one, and all of them exist.
pub open spec fn is_safe(o: Order, sectors: int) -> bool {
    match o.data {
        None => o.kind == FLUSHING,
        Some((address, length, for_disk)) => {
            &&& length % 512 == 0 && 0 < length <= MOST_BYTES && o.first + length / 512 <= sectors
            &&& o.kind == READING && address == INPUT_AT && for_disk || o.kind == WRITING && address == OUTPUT_AT && !for_disk
        }
    }
}

pub open spec fn op_in(o: Order) -> Option<Op> { op_of(o.kind, o.first, match o.data { Some((_, length, _)) => length / 512, None => 0 }) }

/// The driver's connection to the disk.
pub trait Wires: Sized {
    spec fn ok(&self) -> bool;

    spec fn all(&self) -> All;

    /// What we have written for the disk.
    spec fn words(&self) -> Seq<u64>;

    /// How many orders it has carried out.
    spec fn done(&self) -> nat;

    spec fn size(&self) -> u64;

    proof fn is_ok(&self)
        requires self.ok(),
        ensures self.all().ok(self.size()), self.words().len() == WORDS;

    fn sectors(&self) -> (n: u64)
        requires self.ok(),
        ensures n == self.size();

    fn store(&mut self, i: usize, word: u64)
        requires old(self).ok(), i < WORDS,
        ensures
            final(self).ok(), final(self).all() == old(self).all(), final(self).size() == old(self).size(), final(self).done() == old(self).done(),
            final(self).words() == old(self).words().update(i as int, word);

    /// Tell the disk that there is a new order, and wait until it is done. Returns the number that the disk
    /// has written into the last piece, or `None` if it does not answer.
    fn go(&mut self) -> (status: Option<u8>)
        requires
            old(self).ok(), order_in(old(self).words()) matches Some(o) && is_safe(o, old(self).size() as int),
            // It looks at this counter, which has 16 bits.
            old(self).words()[AVAILABLE as int] as int / 0x1_0000 == (old(self).done() + 1) % 0x1_0000,
        ensures
            final(self).ok(), final(self).size() == old(self).size(), final(self).words() == old(self).words(),
            final(self).done() == old(self).done() + 1,
            op_in(order_in(old(self).words())->0) matches Some(op) ==> has_run(op, final(self).all(), old(self).all(), status == Some(0u8));
}

// ----------------------------------------------------------- 3. The driver

// What the client asks. The kind is in the upper 4 bits. The next 12 bits say how many sectors, and
// the others which is the first.
pub const SIZE: u64 = 0;
pub const READ: u64 = 3;
pub const WRITE: u64 = 4;
pub const FLUSH: u64 = 5;
/// The answer if something went wrong. Otherwise, it is 0, or the size.
pub const FAILED: u64 = 0xffff_ffff_ffff_ffff;

pub ghost struct Asked {
    pub kind: int,
    pub count: int,
    pub first: int,
}

pub open spec fn asked(message: u64) -> Asked {
    let m = message as int;
    Asked { kind: m / 0x1000_0000_0000_0000, count: m / 0x1_0000_0000_0000 % 0x1000, first: m % 0x1_0000_0000_0000 }
}

pub open spec fn is_possible(q: Asked, sectors: int) -> bool { 0 < q.count <= MOST_SECTORS && q.first + q.count <= sectors }

/// What a message asks the disk to do.
pub open spec fn op_asked(q: Asked, sectors: int) -> Option<Op> {
    if q.kind == FLUSH { Some(Op::Flush) }
    else if !is_possible(q, sectors) { None }
    else if q.kind == READ { op_of(READING as int, q.first, q.count) }
    else if q.kind == WRITE { op_of(WRITING as int, q.first, q.count) }
    else { None }
}

/// THE RIGHT ANSWER of the driver, and what has happened to the disk and the buffers.
pub open spec fn is_answered(message: u64, answer: u64, new: All, old: All, sectors: u64) -> bool {
    let q = asked(message);
    &&& q.kind == SIZE ==> answer == sectors && new == old
    &&& op_asked(q, sectors as int) matches Some(op) ==> has_run(op, new, old, answer == 0)
}

/// The driver. (`made` counts its orders.)
pub struct Driver {
    pub made: u16,
}

impl Driver {
    /// Nothing that we never write has to be zero but this, and the counter has to be right.
    pub open spec fn ok<W: Wires>(self, w: W) -> bool { w.ok() && w.words()[AVAILABLE + 1] == 0 && self.made == w.done() % 0x1_0000 }

    /// Do what this message says, and return the answer.
    pub fn serve<W: Wires>(&mut self, wires: &mut W, message: u64) -> (answer: u64)
        requires old(self).ok(*old(wires)),
        ensures
            final(self).ok(*final(wires)), final(wires).size() == old(wires).size(),
            is_answered(message, answer, final(wires).all(), old(wires).all(), old(wires).size()),
    {
        let sectors = wires.sectors();
        let kind = message / 0x1000_0000_0000_0000;
        let count = message / 0x1_0000_0000_0000 % 0x1000;
        let first = message % 0x1_0000_0000_0000;
        let is_good = 0 < count && count <= MOST_SECTORS && first < sectors && count <= sectors - first;
        if kind == SIZE { return sectors; }
        let status = if kind == READ && is_good {
            self.order(wires, READING, first, INPUT_AT, count * 512)
        } else if kind == WRITE && is_good {
            self.order(wires, WRITING, first, OUTPUT_AT, count * 512)
        } else if kind == FLUSH {
            self.order(wires, FLUSHING, 0, 0, 0)
        } else {
            return FAILED;
        };
        match status { Some(0) => 0, _ => FAILED }
    }

    /// Have the disk do something with so many bytes at this address.
    pub fn order<W: Wires>(&mut self, wires: &mut W, kind: u64, first: u64, address: u64, length: u64) -> (status: Option<u8>)
        requires
            old(self).ok(*old(wires)), kind == READING || kind == WRITING || kind == FLUSHING,
            is_safe(Order { kind: kind as int, first: first as int, data: if length == 0 { None } else { Some((address as int, length as int, kind == READING)) } },
                old(wires).size() as int),
        ensures
            final(self).ok(*final(wires)), final(wires).size() == old(wires).size(),
            op_of(kind as int, first as int, length as int / 512) matches Some(op)
                ==> has_run(op, final(wires).all(), old(wires).all(), status == Some(0u8)),
    {
        proof { wires.is_ok(); }
        // The data is in piece 1. Without any, piece 2 follows at once.
        let next: u64 = if length == 0 { 2 } else { 1 };
        let flags: u64 = if kind == READING { 3 } else { 1 };
        wires.store(0, HEADER_AT);
        wires.store(1, 16 + 0x1_0000_0000 + next * 0x1_0000_0000_0000);
        wires.store(2, address);
        wires.store(3, length + flags * 0x1_0000_0000 + 0x2_0000_0000_0000);
        wires.store(4, STATUS_AT);
        wires.store(5, 1 + 0x2_0000_0000);
        wires.store(HEADER, kind);
        wires.store(HEADER + 1, first);
        self.made = if self.made == 0xffff { 0 } else { self.made + 1 };
        wires.store(AVAILABLE, self.made as u64 * 0x1_0000);
        proof {
            let words = wires.words();
            let made = self.made as int;
            assert(words[1] == 16 + 0x1_0000_0000 + next * 0x1_0000_0000_0000);
            assert(words[3] == length + flags * 0x1_0000_0000 + 0x2_0000_0000_0000);
            assert(words[5] == 0x2_0000_0001);
            assert(words[AVAILABLE as int] == made * 0x1_0000);
            assert(piece(words, 0) == (Piece { address: HEADER_AT as int, length: 16, flags: 1, next: next as int }));
            assert(piece(words, 1) == (Piece { address: address as int, length: length as int, flags: flags as int, next: 2 }));
            assert(piece(words, 2) == (Piece { address: STATUS_AT as int, length: 1, flags: 2, next: 0 }));
            assert(order_in(words) == Some(Order {
                kind: kind as int, first: first as int, data: if length == 0 { None } else { Some((address as int, length as int, kind == READING)) },
            }));
        }
        wires.go()
    }
}

// ----------------------------------------------------------- 4. The client

/// The client's connection to the driver.
pub trait Line: Sized {
    spec fn ok(&self) -> bool;

    spec fn all(&self) -> All;

    spec fn size(&self) -> u64;

    proof fn is_ok(&self)
        requires self.ok(),
        ensures self.all().ok(self.size());

    /// Send this, and wait for the answer. If there is none, then this returns `FAILED`: what the driver
    /// has done until then is among what can happen when something fails.
    fn ask(&mut self, message: u64) -> (answer: u64)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).size() == old(self).size(),
            is_answered(message, answer, final(self).all(), old(self).all(), old(self).size());

    /// Copy the beginning of what the disk has written.
    fn get(&self, to: &mut [u8; BLOCK])
        requires self.ok(),
        ensures final(to)@ == block_in(self.all().input, 0);

    /// Put this at the beginning of what the disk reads.
    fn put(&mut self, data: &[u8])
        requires old(self).ok(), data@.len() <= MOST_BYTES,
        ensures
            final(self).ok(), final(self).size() == old(self).size(), final(self).all().history == old(self).all().history,
            final(self).all().input == old(self).all().input, final(self).all().output.take(data@.len() as int) == data@;
}

/// A disk, for the file system.
pub struct Client<L: Line> {
    line: L,
    blocks: u64,
}

impl<L: Line> Client<L> {
    pub closed spec fn inside(self) -> L { self.line }

    /// `None` if the disk is too large for our messages, which would take 128 petabytes.
    pub fn new(line: L) -> (r: Option<Client<L>>)
        requires line.ok(),
        ensures r matches Some(c) ==> c.ok() && c.history().len() > 0,
    {
        let mut line = line;
        proof { line.is_ok(); }
        let sectors = line.ask(0);
        proof {
            assert(asked(0).kind == SIZE);
            line.is_ok();
        }
        if sectors >= 0x1_0000_0000_0000 { return None; }
        Some(Client { line, blocks: sectors / 8 })
    }

    fn request(&mut self, kind: u64, b: u64, n: u64) -> (done: bool)
        requires
            old(self).ok(), kind == READ || kind == WRITE, 0 < n <= 64, b + n <= old(self).history().last().now.len(),
        ensures
            final(self).ok(),
            has_run(if kind == READ { Op::Read { b: b as int, n: n as int } } else { Op::Write { b: b as int, n: n as int } },
                final(self).line.all(), old(self).line.all(), done),
    {
        proof { self.line.is_ok(); }
        let message = kind * 0x1000_0000_0000_0000 + n * 8 * 0x1_0000_0000_0000 + b * 8;
        let answer = self.line.ask(message);
        proof {
            self.line.is_ok();
            let q = asked(message);
            assert(q.kind == kind && q.count == n * 8 && q.first == b * 8);
            assert(op_asked(q, old(self).line.size() as int) == Some(if kind == READ { Op::Read { b: b as int, n: n as int } } else { Op::Write { b: b as int, n: n as int } }));
        }
        answer == 0
    }
}

impl<L: Line> Device for Client<L> {
    closed spec fn history(&self) -> Seq<Disk> { self.line.all().history }

    closed spec fn ok(&self) -> bool { self.line.ok() && self.blocks == self.line.size() / 8 && self.line.size() < 0x1_0000_0000_0000 }

    proof fn is_ok(&self) { self.line.is_ok(); }

    fn size(&self) -> (n: u64) {
        proof { self.line.is_ok(); }
        self.blocks
    }

    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> (done: bool) {
        proof { self.line.is_ok(); }
        let ghost before = self.history().last();
        if !self.request(READ, b, 1) { return false; }
        self.line.get(to);
        assert(block_in(self.line.all().input, 0) == before.now[b + 0]);
        true
    }

    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> (done: bool) {
        self.line.put(data);
        proof { self.line.is_ok(); }
        let ghost before = self.history().last();
        let done = self.request(WRITE, b, 1);
        proof { lemma_one_block(before, b as int, data@); }
        done
    }

    fn flush(&mut self) -> (done: bool) {
        assert(asked(0x5000_0000_0000_0000).kind == FLUSH);
        self.line.ask(0x5000_0000_0000_0000) == 0
    }
}

impl<L: Line> Runs for Client<L> {
    fn write_run(&mut self, b: u64, data: &Vec<u8>) -> (done: bool) {
        self.line.put(data.as_slice());
        proof { self.line.is_ok(); }
        let n = (data.len() / BLOCK) as u64;
        assert(data@.len() == n * BLOCK);
        self.request(WRITE, b, n)
    }
}

/// A run of one block is that block.
proof fn lemma_one_block(d: Disk, b: int, data: Block)
    requires d.ok(), 0 <= b < d.now.len(), data.len() == BLOCK,
    ensures d.write_run(b, data) == d.write(b, data),
{
    assert(block_in(data, 0) =~= data);
    assert(d.write_run(b, data).now =~= d.write(b, data).now);
    assert(d.write_run(b, data).maybe =~= d.write(b, data).maybe);
}

} // verus!
