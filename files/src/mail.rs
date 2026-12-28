//! The file server's connection to its clients: this makes system calls, and gives what `front.rs` relies on
//! (`Post`). What is proved, besides that: every answer goes to whoever has sent the latest message, and nobody ever
//! gets anything else from us than a buffer that we have to ourselves, or the right to send with a new badge.

use alloc::vec::Vec;
use crate::calls::*;
use crate::front::{self, Message, Post, BUFFER};
use vstd::prelude::*;

verus! {

/// Our slots: our endpoint, and where the capability for the next answer goes. The buffers begin with this one.
pub const CLIENTS: u64 = 1;
pub const CLIENT: u64 = 7;
pub const FIRST_BUFFER: u64 = 16;

/// Each buffer has a place of its own, where we see it while it is ours: this is the page of the first one.
pub const BUFFER_AT: usize = 4096;
pub const BUFFER_PAGES: usize = 16;
pub const MOST: usize = 1024;

pub struct Mail<C: Calls> {
    pub calls: C,
    /// Which buffers have we taken back?
    pub ours: Vec<bool>,
    /// Does somebody wait for an answer?
    pub waiting: bool,
}

pub open spec fn slot_of(c: int) -> int { FIRST_BUFFER + c }

pub open spec fn place_of(c: int) -> int { BUFFER_AT + c * BUFFER_PAGES }

/// Is buffer `c` as it should be?
pub open spec fn is_buffer(m: Mine, c: int, ours: bool) -> bool {
    &&& m.slots.contains_key(slot_of(c))
    &&& m.slots[slot_of(c)] matches Held::Memory { alone, bytes, at } && bytes.len() == BUFFER && at == (if ours { Some(place_of(c)) } else { None }) && (ours ==> alone)
}

/// Does this message need an answer?
pub open spec fn is_question(g: Got) -> bool { g.gift && g.badge != NEWS }

/// Message `n` is the last one that needed an answer, among the first `count`.
pub open spec fn is_latest(got: Seq<Got>, n: int, count: int) -> bool {
    &&& 0 <= n < count <= got.len() && is_question(got[n])
    &&& forall|k: int| n < k < count ==> !is_question(#[trigger] got[k])
}

/// EVERY ANSWER GOES TO WHOEVER HAS ASKED LAST. (`when` says for each how many messages had come before.)
pub open spec fn is_orderly(m: Mine, when: Seq<int>) -> bool {
    &&& when.len() == m.sent.len()
    &&& forall|i: int| 0 <= i < m.sent.len() ==> is_latest(m.got, (#[trigger] m.sent[i]).to, when[i])
}

/// AND BRINGS NOTHING ELSE: at most a buffer, all of it, or the right to send with a badge that we have chosen.
pub open spec fn is_harmless(g: Gift, count: int) -> bool {
    ||| slot_of(0) <= g.slot < slot_of(count) && g.rights == SEND + RECEIVE && g.badge is None
    ||| g.slot == CLIENTS && g.rights == SEND + GRANT && (g.badge matches Some(b) && b != NEWS)
}

impl<C: Calls> Mail<C> {
    /// What is always true.
    pub open spec fn inv(&self) -> bool {
        let m = self.calls.mine();
        &&& self.calls.ok() && self.ours@.len() <= MOST
        &&& m.slots.contains_key(CLIENTS as int) && m.slots[CLIENTS as int] is Endpoint && is_free(m, CLIENT)
        &&& forall|c: int| 0 <= c < self.ours@.len() ==> #[trigger] is_buffer(m, c, self.ours@[c])
        // We see nothing else.
        &&& forall|s: int| #[trigger] m.slots.contains_key(s) && !(slot_of(0) <= s < slot_of(self.ours@.len() as int)) ==> !(m.slots[s] is Memory)
        &&& exists|when: Seq<int>| #[trigger] is_orderly(m, when)
        &&& forall|i: int| 0 <= i < m.sent.len() ==> ((#[trigger] m.sent[i]).gift matches Some(g) ==> is_harmless(g, self.ours@.len() as int))
        &&& self.waiting ==> self.can_answer()
    }

    /// Have we got a message that we have to answer? Then its capability is there.
    pub open spec fn can_answer(&self) -> bool {
        let m = self.calls.mine();
        m.slots.contains_key(CLIENT as int) && (m.slots[CLIENT as int] matches Held::Answer(n) && is_latest(m.got, n, m.got.len() as int))
    }
}

/// A new message changes nothing about the answers so far.
proof fn lemma_new_message(m: Mine, g: Got, into: u64, when: Seq<int>)
    requires is_orderly(m, when),
    ensures is_orderly(with_message(m, g, into), when),
{
    let new = with_message(m, g, into);
    assert forall|i: int| 0 <= i < new.sent.len() implies is_latest(new.got, (#[trigger] new.sent[i]).to, when[i]) by {
        assert(is_latest(m.got, m.sent[i].to, when[i]));
        assert forall|k: int| new.sent[i].to < k < when[i] implies !is_question(#[trigger] new.got[k]) by { assert(new.got[k] == m.got[k]); }
    }
}

proof fn lemma_new_answer(m: Mine, to: u64, value: u64, gift: Option<Gift>, when: Seq<int>)
    requires is_orderly(m, when), m.slots[to as int] matches Held::Answer(n) && is_latest(m.got, n, m.got.len() as int),
    ensures is_orderly(with_answer(m, to, value, gift), when.push(m.got.len() as int)),
{
    let (new, after) = (with_answer(m, to, value, gift), when.push(m.got.len() as int));
    assert forall|i: int| 0 <= i < new.sent.len() implies is_latest(new.got, (#[trigger] new.sent[i]).to, after[i]) by {
        if i < m.sent.len() { assert(new.sent[i] == m.sent[i]); }
    }
}

/// Every buffer has a place of its own.
proof fn lemma_places(c: int, d: int)
    requires 0 <= c, 0 <= d, c != d,
    ensures place_of(c) + BUFFER_PAGES <= place_of(d) || place_of(d) + BUFFER_PAGES <= place_of(c),
{
    assert(place_of(c) + BUFFER_PAGES <= place_of(d) || place_of(d) + BUFFER_PAGES <= place_of(c)) by (nonlinear_arith)
        requires 0 <= c, 0 <= d, c != d, place_of(c) == BUFFER_AT + c * BUFFER_PAGES, place_of(d) == BUFFER_AT + d * BUFFER_PAGES, BUFFER_PAGES == 16;
}

impl<C: Calls> Mail<C> {
    /// At the beginning, we have all buffers, but do not see them.
    pub fn new(calls: C, count: usize) -> (r: Mail<C>)
        requires
            calls.ok(), count <= MOST, calls.mine().sent.len() == 0,
            calls.mine().slots.contains_key(CLIENTS as int), calls.mine().slots[CLIENTS as int] is Endpoint, is_free(calls.mine(), CLIENT),
            forall|c: int| 0 <= c < count ==> #[trigger] is_buffer(calls.mine(), c, false),
            forall|s: int| #[trigger] calls.mine().slots.contains_key(s) && !(slot_of(0) <= s < slot_of(count as int)) ==> !(calls.mine().slots[s] is Memory),
        ensures r.ok(), r.count() == count,
    {
        let mut ours: Vec<bool> = Vec::new();
        while ours.len() < count
            invariant ours@.len() <= count, forall|c: int| 0 <= c < ours@.len() ==> !(#[trigger] ours@[c]),
            decreases count - ours@.len(),
        { ours.push(false); }
        proof { assert(is_orderly(calls.mine(), Seq::empty())); }
        Mail { calls, ours, waiting: false }
    }

    /// After a message has come: skip those that we cannot answer, and the kernel's news, which are for nobody.
    fn message(&mut self, first: Option<Got>) -> (r: Option<Message>)
        requires
            old(self).inv(), !old(self).waiting,
            first matches Some(g) ==> {
                let m = old(self).calls.mine();
                m.got.len() > 0 && m.got.last() == g && (g.gift ==> m.slots.contains_key(CLIENT as int) && m.slots[CLIENT as int] == Held::Answer(m.got.len() - 1))
            },
        ensures
            final(self).inv(), final(self).ours == old(self).ours, r is Some ==> final(self).waiting,
            forall|c: int| 0 <= c < old(self).ours@.len() ==> #[trigger] final(self).calls.mine().slots[slot_of(c)] == old(self).calls.mine().slots[slot_of(c)],
    {
        let mut next = first;
        // For the proof, as in `run`: this ends after 2^64 messages.
        let mut left = u64::MAX;
        while left > 0
            invariant
                self.inv(), !self.waiting, self.ours == old(self).ours,
                forall|c: int| 0 <= c < old(self).ours@.len() ==> #[trigger] self.calls.mine().slots[slot_of(c)] == old(self).calls.mine().slots[slot_of(c)],
                next matches Some(g) ==> {
                    let m = self.calls.mine();
                    m.got.len() > 0 && m.got.last() == g && (g.gift ==> m.slots.contains_key(CLIENT as int) && m.slots[CLIENT as int] == Held::Answer(m.got.len() - 1))
                },
            decreases left,
        {
            left -= 1;
            let Some(g) = next else { return None };
            if g.gift && g.badge != NEWS {
                self.waiting = true;
                return Some(Message { value: g.value, badge: g.badge });
            }
            next = self.next();
        }
        None
    }

    fn next(&mut self) -> (r: Option<Got>)
        requires old(self).inv(), !old(self).waiting,
        ensures
            final(self).inv(), !final(self).waiting, final(self).ours == old(self).ours,
            forall|c: int| 0 <= c < old(self).ours@.len() ==> #[trigger] final(self).calls.mine().slots[slot_of(c)] == old(self).calls.mine().slots[slot_of(c)],
            r matches Some(g) ==> {
                let m = final(self).calls.mine();
                m.got.len() > 0 && m.got.last() == g && (g.gift ==> m.slots.contains_key(CLIENT as int) && m.slots[CLIENT as int] == Held::Answer(m.got.len() - 1))
            },
    {
        let ghost m = self.calls.mine();
        let r = self.calls.receive(CLIENTS, CLIENT);
        proof {
            if let Some(g) = r { lemma_new_message(m, g, CLIENT, choose|when: Seq<int>| #[trigger] is_orderly(m, when)); }
            assert forall|c: int| 0 <= c < self.ours@.len() implies #[trigger] is_buffer(self.calls.mine(), c, self.ours@[c]) by { assert(is_buffer(m, c, self.ours@[c])); }
        }
        r
    }

    /// Only this buffer has changed.
    proof fn lemma_one_buffer(new: Self, old: Self, c: int)
        requires
            old.inv(), new.calls.ok(), 0 <= c < old.ours@.len(), new.ours@.len() == old.ours@.len(), new.waiting == old.waiting,
            forall|d: int| 0 <= d < old.ours@.len() && d != c ==> new.ours@[d] == old.ours@[d],
            is_buffer(new.calls.mine(), c, new.ours@[c]),
            new.calls.mine() == (Mine { slots: old.calls.mine().slots.insert(slot_of(c), new.calls.mine().slots[slot_of(c)]), ..old.calls.mine() }),
        ensures
            new.inv(), new.count() == old.count(), forall|d: int| d != c ==> #[trigger] new.buffer(d) == old.buffer(d),
    {
        let (m, n) = (old.calls.mine(), new.calls.mine());
        assert(is_orderly(n, choose|when: Seq<int>| #[trigger] is_orderly(m, when)));
        assert forall|d: int| 0 <= d < new.ours@.len() implies #[trigger] is_buffer(n, d, new.ours@[d]) by { assert(is_buffer(m, d, old.ours@[d])); }
    }

    /// To lend it, it must not be mapped.
    fn hide_buffer(&mut self, c: usize)
        requires old(self).inv(), c < old(self).ours@.len(), old(self).ours@[c as int],
        ensures
            final(self).inv(), final(self).waiting == old(self).waiting, final(self).ours@ == old(self).ours@.update(c as int, false),
            final(self).calls.mine().slots[slot_of(c as int)]->alone,
            forall|d: int| d != c ==> #[trigger] final(self).buffer(d) == old(self).buffer(d),
    {
        proof { assert(is_buffer(self.calls.mine(), c as int, true)); }
        self.calls.unmap(FIRST_BUFFER + c as u64);
        self.ours[c] = false;
        proof { Self::lemma_one_buffer(*self, *old(self), c as int); }
    }
}

impl<C: Calls> Post for Mail<C> {
    open spec fn ok(&self) -> bool { self.inv() }

    open spec fn count(&self) -> nat { self.ours@.len() }

    open spec fn buffer(&self, c: int) -> Option<Seq<u8>> {
        if 0 <= c < self.ours@.len() && self.ours@[c] { Some(self.calls.mine().slots[slot_of(c)]->Memory_bytes) } else { None }
    }

    fn take(&mut self, c: usize) {
        proof { assert(is_buffer(self.calls.mine(), c as int, self.ours@[c as int])); }
        // We have it already if nobody has got it since then.
        if self.ours[c] { return; }
        let slot = FIRST_BUFFER + c as u64;
        self.calls.take_back(slot);
        proof {
            let m = self.calls.mine();
            assert forall|s: int| #[trigger] m.slots.contains_key(s) && s != slot implies (m.slots[s] matches Held::Memory { at: Some(p), bytes, .. } ==>
                place_of(c as int) + bytes_of(m, slot).len() / PAGE as nat <= p || p + bytes.len() / PAGE as nat <= place_of(c as int)) by {
                if m.slots[s] is Memory {
                    let d = s - FIRST_BUFFER;
                    assert(old(self).calls.mine().slots.contains_key(s));
                    assert(is_buffer(old(self).calls.mine(), d, self.ours@[d]));
                    lemma_places(c as int, d);
                }
            }
        }
        self.calls.map(slot, BUFFER_AT + c * BUFFER_PAGES);
        self.ours[c] = true;
        proof {
            let (m, n) = (old(self).calls.mine(), self.calls.mine());
            assert(n.slots =~= m.slots.insert(slot as int, n.slots[slot as int]));
        }
        proof { Self::lemma_one_buffer(*self, *old(self), c as int); }
    }

    fn read(&self, c: usize, from: usize, to: usize) -> (r: Vec<u8>) {
        proof { assert(is_buffer(self.calls.mine(), c as int, true)); }
        self.calls.read(FIRST_BUFFER + c as u64, from, to)
    }

    fn write(&mut self, c: usize, data: &Vec<u8>) {
        proof { assert(is_buffer(self.calls.mine(), c as int, true)); }
        self.calls.write(FIRST_BUFFER + c as u64, data);
        proof { Self::lemma_one_buffer(*self, *old(self), c as int); }
    }

    fn clear(&mut self, c: usize) {
        proof { assert(is_buffer(self.calls.mine(), c as int, true)); }
        self.calls.clear(FIRST_BUFFER + c as u64);
        proof { Self::lemma_one_buffer(*self, *old(self), c as int); }
    }

    fn receive(&mut self) -> (r: Option<Message>) {
        self.waiting = false;
        let next = self.next();
        self.message(next)
    }

    fn answer(&mut self, value: u64, gift: front::Gift) -> (r: Option<Message>) {
        let with = match gift {
            front::Gift::Nothing => None,
            front::Gift::Buffer(c) => {
                self.hide_buffer(c);
                Some(Gift { slot: FIRST_BUFFER + c as u64, rights: SEND + RECEIVE, badge: None })
            }
            // Whoever gets this may pass it on.
            front::Gift::Badge(badge) => {
                if badge == NEWS { return None; }
                Some(Gift { slot: CLIENTS, rights: SEND + GRANT, badge: Some(badge) })
            }
        };
        if !self.waiting { return None; }
        let ghost (m, was) = (self.calls.mine(), *self);
        self.waiting = false;
        proof {
            if let front::Gift::Buffer(c) = gift { assert(is_buffer(m, c as int, self.ours@[c as int])); }
        }
        let next = self.calls.answer(CLIENTS, CLIENT, value, with);
        proof {
            let when = choose|when: Seq<int>| #[trigger] is_orderly(m, when);
            let answered = with_answer(m, CLIENT, value, with);
            lemma_new_answer(m, CLIENT, value, with, when);
            if let Some(g) = next { lemma_new_message(answered, g, CLIENT, when.push(m.got.len() as int)); }
            let n = self.calls.mine();
            assert forall|c: int| 0 <= c < self.ours@.len() implies #[trigger] is_buffer(n, c, self.ours@[c]) by { assert(is_buffer(m, c, self.ours@[c])); }
            assert forall|i: int| 0 <= i < n.sent.len() implies ((#[trigger] n.sent[i]).gift matches Some(g) ==> is_harmless(g, self.ours@.len() as int)) by {
                if i < m.sent.len() { assert(n.sent[i] == m.sent[i]); }
            }
        }
        let ghost middle = *self;
        let r = self.message(next);
        proof {
            assert forall|d: int| #[trigger] self.buffer(d) == was.buffer(d) by {
                if 0 <= d < was.ours@.len() && was.ours@[d] {
                    assert(self.calls.mine().slots[slot_of(d)] == middle.calls.mine().slots[slot_of(d)]);
                }
            }
        }
        r
    }
}

} // verus!
