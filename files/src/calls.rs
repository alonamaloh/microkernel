//! What system calls do, as a program sees it: what is in its slots and in its memory, and which messages came and
//! went. Programs like the file server are verified with this: see `mail.rs`. `whole/src/calls.rs`
//! proves that the kernel does this to our slots and to the memory in them, for each call that we make, and `between.rs`
//! next to it that others change nothing of that between two of our calls, not even one byte.
//!
//! This is only about what such programs need: memory that they own, lend, and take back; an endpoint of their own;
//! and capabilities for answering, each for once.

use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// What is in a slot.
pub ghost enum Held {
    /// Our own endpoint, where clients send their messages.
    Endpoint,
    /// Memory that we own. If it is `alone`, then nobody else has it: what is in there is `bytes`, and stays that
    /// until we change it. Otherwise, somebody may have it. `at` is the page where we see it, if we do.
    Memory { alone: bool, bytes: Seq<u8>, at: Option<int> },
    /// For answering this message, by its number.
    Answer(int),
}

/// A message that has come.
#[derive(Clone, Copy)]
pub struct Got {
    pub value: u64,
    pub badge: u64,
    /// Did a capability for the answer come with it?
    pub gift: bool,
}

/// What goes with an answer: a copy of what is in our slot. `rights` is the sum of those below.
#[derive(Clone, Copy)]
pub struct Gift {
    pub slot: u64,
    pub rights: u64,
    /// The badge on the copy, if it is for our endpoint.
    pub badge: Option<u64>,
}

pub const SEND: u64 = 1;
pub const RECEIVE: u64 = 2;
pub const GRANT: u64 = 4;

/// Signals from the kernel have this badge.
pub const NEWS: u64 = u64::MAX;

pub const PAGE: usize = 4096;

/// An answer that we have sent.
pub ghost struct Sent {
    /// The number of the message that it is for.
    pub to: int,
    pub value: u64,
    pub gift: Option<Gift>,
}

/// All that a program sees of the system.
pub ghost struct Mine {
    pub slots: Map<int, Held>,
    pub got: Seq<Got>,
    pub sent: Seq<Sent>,
}

/// Can a capability that comes with a message go there? It replaces what was there.
pub open spec fn is_free(m: Mine, slot: u64) -> bool { !m.slots.contains_key(slot as int) || m.slots[slot as int] is Answer }

/// May we send this? Memory only if we have it alone and do not see it, and then all of it, to write there. And from
/// our endpoint only the right to send, with a badge of our choice.
pub open spec fn is_proper(m: Mine, g: Gift) -> bool {
    m.slots.contains_key(g.slot as int) && match m.slots[g.slot as int] {
        Held::Memory { alone, at, .. } => alone && at is None && g.rights == SEND + RECEIVE && g.badge is None,
        Held::Endpoint => (g.rights == SEND || g.rights == SEND + GRANT) && (g.badge matches Some(b) && b != NEWS),
        Held::Answer(_) => false,
    }
}

/// This message has come. The capability for the answer goes to slot `into`.
pub open spec fn with_message(m: Mine, g: Got, into: u64) -> Mine {
    Mine { got: m.got.push(g), slots: if g.gift { m.slots.insert(into as int, Held::Answer(m.got.len() as int)) } else { m.slots }, ..m }
}

/// We have sent this answer. Memory that went with it is no longer ours alone. (Perhaps the client did not take it. We
/// do not know.)
pub open spec fn with_answer(m: Mine, to: u64, value: u64, gift: Option<Gift>) -> Mine {
    let sent = m.sent.push(Sent { to: m.slots[to as int]->Answer_0, value, gift });
    match gift {
        Some(g) => match m.slots[g.slot as int] {
            Held::Memory { bytes, at, .. } => Mine { sent, slots: m.slots.insert(g.slot as int, Held::Memory { alone: false, bytes, at }), ..m },
            _ => Mine { sent, ..m },
        },
        None => Mine { sent, ..m },
    }
}

/// Is there memory of ours in this slot that nobody else has, so that we see it?
pub open spec fn is_visible(m: Mine, slot: u64) -> bool {
    m.slots.contains_key(slot as int) && (m.slots[slot as int] matches Held::Memory { alone, at, .. } && alone && at is Some)
}

pub open spec fn bytes_of(m: Mine, slot: u64) -> Seq<u8> { m.slots[slot as int]->Memory_bytes }

pub open spec fn with_bytes(m: Mine, slot: u64, bytes: Seq<u8>) -> Mine {
    Mine { slots: m.slots.insert(slot as int, Held::Memory { alone: true, bytes, at: m.slots[slot as int]->Memory_at }), ..m }
}

/// Do these pieces of memory not lie on top of each other?
pub open spec fn is_room(m: Mine, slot: u64, place: int) -> bool {
    forall|s: int| #[trigger] m.slots.contains_key(s) && s != slot ==> (m.slots[s] matches Held::Memory { at: Some(p), bytes, .. } ==>
        place + bytes_of(m, slot).len() / PAGE as nat <= p || p + bytes.len() / PAGE as nat <= place)
}

pub trait Calls: Sized {
    // (These have a meaning only so that programs, which are not verified, can leave them out.)
    closed spec fn ok(&self) -> bool { arbitrary() }

    closed spec fn mine(&self) -> Mine { arbitrary() }

    /// Wait for a message at our endpoint in slot `at`. `None` if nobody can send us anything any more.
    fn receive(&mut self, at: u64, into: u64) -> (r: Option<Got>)
        requires old(self).ok(), old(self).mine().slots.contains_key(at as int), old(self).mine().slots[at as int] is Endpoint, is_free(old(self).mine(), into),
        ensures final(self).ok(), r matches Some(g) ==> final(self).mine() == with_message(old(self).mine(), g, into), r is None ==> final(self).mine() == old(self).mine();

    /// Answer with the capability in slot `to`, and then wait for the next message. If whoever asked does not wait for
    /// the answer, then it is lost. The answer can only be sent once: the slot is for the next one.
    fn answer(&mut self, at: u64, to: u64, value: u64, gift: Option<Gift>) -> (r: Option<Got>)
        requires
            old(self).ok(), old(self).mine().slots.contains_key(at as int), old(self).mine().slots[at as int] is Endpoint,
            old(self).mine().slots.contains_key(to as int), old(self).mine().slots[to as int] is Answer, gift matches Some(g) ==> is_proper(old(self).mine(), g),
        ensures
            final(self).ok(),
            ({
                let answered = with_answer(old(self).mine(), to, value, gift);
                match r { Some(g) => final(self).mine() == with_message(answered, g, to), None => final(self).mine() == answered }
            });

    /// Take memory back that we own, also if somebody still has it. What is in there now, they have written.
    fn take_back(&mut self, slot: u64)
        requires old(self).ok(), old(self).mine().slots.contains_key(slot as int), old(self).mine().slots[slot as int] matches Held::Memory { at, .. } && at is None,
        ensures
            final(self).ok(), bytes_of(final(self).mine(), slot).len() == bytes_of(old(self).mine(), slot).len(),
            final(self).mine() == with_bytes(old(self).mine(), slot, bytes_of(final(self).mine(), slot));

    /// See it from this page on.
    fn map(&mut self, slot: u64, place: usize)
        requires
            old(self).ok(), old(self).mine().slots.contains_key(slot as int), old(self).mine().slots[slot as int] matches Held::Memory { alone, at, .. } && alone && at is None,
            is_room(old(self).mine(), slot, place as int),
        ensures
            final(self).ok(),
            final(self).mine() == (Mine { slots: old(self).mine().slots.insert(slot as int, Held::Memory { alone: true, bytes: bytes_of(old(self).mine(), slot), at: Some(place as int) }), ..old(self).mine() });

    fn unmap(&mut self, slot: u64)
        requires old(self).ok(), is_visible(old(self).mine(), slot),
        ensures
            final(self).ok(),
            final(self).mine() == (Mine { slots: old(self).mine().slots.insert(slot as int, Held::Memory { alone: true, bytes: bytes_of(old(self).mine(), slot), at: None }), ..old(self).mine() });

    // No system calls: ordinary instructions, for memory that we see.

    fn read(&self, slot: u64, from: usize, to: usize) -> (r: Vec<u8>)
        requires self.ok(), is_visible(self.mine(), slot), from <= to <= bytes_of(self.mine(), slot).len(),
        ensures r@ == bytes_of(self.mine(), slot).subrange(from as int, to as int);

    /// Write this at the beginning.
    fn write(&mut self, slot: u64, data: &Vec<u8>)
        requires old(self).ok(), is_visible(old(self).mine(), slot), data@.len() <= bytes_of(old(self).mine(), slot).len(),
        ensures final(self).ok(), final(self).mine() == with_bytes(old(self).mine(), slot, data@ + bytes_of(old(self).mine(), slot).skip(data@.len() as int));

    /// Fill it with zeros.
    fn clear(&mut self, slot: u64)
        requires old(self).ok(), is_visible(old(self).mine(), slot),
        ensures final(self).ok(), final(self).mine() == with_bytes(old(self).mine(), slot, Seq::new(bytes_of(old(self).mine(), slot).len(), |i: int| 0u8));
}

} // verus!
