//! From messages to requests, and back. This decides for each message who has sent it, what it asks
//! for, and what the answer is. What is proved: `is_right` is true for every single answer. So
//! nobody gets anything that belongs to another badge.
//!
//! Only `Post` remains for the unverified program, user/src/bin/files.rs: it makes system calls. What
//! `Post` promises, the kernel guarantees: see kernel/src/promises.rs. What follows for programs is in `together.rs`.
//!
//! Read it in this order:
//!   1. Post       what we rely on
//!   2. Requests   what the bytes in a buffer mean
//!   3. Answers    which ones are right
//!   4. Code

use alloc::vec::Vec;
use crate::disk::Device;
use crate::handles::*;
use crate::node::copy_of;
use crate::server::*;
use crate::store::Problem;
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::store::word;
use crate::tree::read_word;
#[cfg(verus_keep_ghost)]
use crate::tree::wanted;
use crate::volume::*;
use crate::{Answer, Name, Outside, Request};
#[cfg(verus_keep_ghost)]
use crate::{serve_by};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- 1. Post

/// Each client has a buffer of so many bytes.
pub const BUFFER: usize = 65536;

pub struct Message {
    pub value: u64,
    /// The kernel fills this in: only somebody who has been given this badge can have sent it.
    pub badge: u64,
}

/// What an answer can bring besides a number.
#[derive(Clone, Copy)]
pub enum Gift {
    Nothing,
    /// This client may use its buffer again, and we may not.
    Buffer(usize),
    /// The right to send messages with this badge.
    Badge(u64),
}

/// Our connection to everybody else.
pub trait Post: Sized {
    spec fn ok(&self) -> bool;

    /// How many buffers there are.
    spec fn count(&self) -> nat;

    /// What is in buffer `c`, while only we have it. As long as this is not `None`, nobody else can
    /// read it or change it.
    spec fn buffer(&self, c: int) -> Option<Seq<u8>>;

    /// Take buffer `c` back, whether or not the client likes that.
    fn take(&mut self, c: usize)
        requires old(self).ok(), c < old(self).count(),
        ensures
            final(self).ok(), final(self).count() == old(self).count(),
            final(self).buffer(c as int) matches Some(s) && s.len() == BUFFER,
            forall|d: int| d != c ==> #[trigger] final(self).buffer(d) == old(self).buffer(d);

    fn read(&self, c: usize, from: usize, to: usize) -> (r: Vec<u8>)
        requires self.ok(), c < self.count(), self.buffer(c as int) is Some, from <= to <= BUFFER,
        ensures r@ == self.buffer(c as int)->0.subrange(from as int, to as int);

    /// Write this at the beginning.
    fn write(&mut self, c: usize, data: &Vec<u8>)
        requires old(self).ok(), c < old(self).count(), old(self).buffer(c as int) is Some, data@.len() <= BUFFER,
        ensures
            final(self).ok(), final(self).count() == old(self).count(),
            final(self).buffer(c as int) == Some(data@ + old(self).buffer(c as int)->0.skip(data@.len() as int)),
            forall|d: int| d != c ==> #[trigger] final(self).buffer(d) == old(self).buffer(d);

    /// Fill it with zeros.
    fn clear(&mut self, c: usize)
        requires old(self).ok(), c < old(self).count(), old(self).buffer(c as int) is Some,
        ensures
            final(self).ok(), final(self).count() == old(self).count(),
            final(self).buffer(c as int) == Some(Seq::new(BUFFER as nat, |i: int| 0u8)),
            forall|d: int| d != c ==> #[trigger] final(self).buffer(d) == old(self).buffer(d);

    /// Wait for the first message.
    fn receive(&mut self) -> (r: Option<Message>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).count() == old(self).count(),
            forall|d: int| #[trigger] final(self).buffer(d) == old(self).buffer(d);

    /// Answer whoever has sent the latest message, and nobody else. Then wait for the next one.
    fn answer(&mut self, value: u64, gift: Gift) -> (r: Option<Message>)
        requires
            old(self).ok(), gift matches Gift::Buffer(c) ==> c < old(self).count() && old(self).buffer(c as int) is Some,
        ensures
            final(self).ok(), final(self).count() == old(self).count(),
            forall|d: int| #[trigger] final(self).buffer(d) == if gift == Gift::Buffer(d as usize) && 0 <= d < old(self).count() { None } else { old(self).buffer(d) };
}

// ------------------------------------------------------------ 2. Requests

// Values of the message itself.
pub const CONNECT: u64 = 0;
pub const REQUEST: u64 = 1;
pub const COLLECT: u64 = 2;

// What a request in the buffer begins with.
pub const LOOK: u64 = 0;
pub const READ: u64 = 1;
pub const LIST: u64 = 2;
pub const BEGIN: u64 = 3;
pub const APPEND: u64 = 4;
pub const COMMIT: u64 = 5;
pub const REMOVE: u64 = 6;
pub const MAKE_FOLDER: u64 = 7;
pub const NARROW: u64 = 8;
pub const WITHDRAW: u64 = 9;
/// The new path comes after the old one, and the second number is its length.
pub const MOVE: u64 = 10;
pub const PATH_AT: usize = 32;

/// Larger answers are errors. These are the same numbers as in `FileError`.
pub const FAILED: u64 = 0x8000_0000_0000_0000;
pub const DISK: u64 = 0x8000_0000_0000_0001;
pub const NOT_FOUND: u64 = 0x8000_0000_0000_0002;
pub const WRONG_KIND: u64 = 0x8000_0000_0000_0003;
pub const BAD_REQUEST: u64 = 0x8000_0000_0000_0004;
pub const FULL: u64 = 0x8000_0000_0000_0006;
pub const BAD_NAME: u64 = 0x8000_0000_0000_0007;
pub const NOT_ALLOWED: u64 = 0x8000_0000_0000_0008;
pub const TOO_MANY: u64 = 0x8000_0000_0000_0009;

/// Four numbers of 8 bytes: what it is, two more for that, and the length of a path. Then comes the
/// path, and for `LIST` perhaps a name, or for `MOVE` another path.
pub struct Asked {
    pub what: u64,
    pub a: u64,
    pub b: u64,
    pub path: Vec<u8>,
    pub after: Option<Vec<u8>>,
}

pub open spec fn path_in(s: Seq<u8>) -> Seq<u8> { s.subrange(PATH_AT as int, PATH_AT + word(s, 24)) }

pub open spec fn has_path(s: Seq<u8>) -> bool { word(s, 24) <= s.len() - PATH_AT }

pub open spec fn after_in(s: Seq<u8>) -> Option<Name> {
    let from = PATH_AT + word(s, 24);
    if (word(s, 0) == LIST && word(s, 8) == 1 || word(s, 0) == MOVE) && word(s, 16) <= s.len() - from { Some(s.subrange(from, from + word(s, 16))) } else { None }
}

impl Asked {
    /// Is this what the buffer says?
    pub open spec fn is_in(self, s: Seq<u8>) -> bool {
        &&& self.what == word(s, 0) && self.a == word(s, 8) && self.b == word(s, 16)
        &&& has_path(s) && self.path@ == path_in(s) && wanted(&self.after) == after_in(s)
    }
}

// ------------------------------------------------------------- 3. Answers

pub open spec fn problem_number(p: Problem) -> u64 { if p == Problem::Full { FULL } else { DISK } }

/// Do this number and this buffer say what the reply is?
pub open spec fn says(value: u64, s: Seq<u8>, r: Result<Reply, Problem>) -> bool {
    match r {
        Ok(Reply::Done) => value == 0,
        Ok(Reply::Is(None)) => value == 1,
        Ok(Reply::Is(Some(n))) => value == 0 && word(s, 0) == n,
        Ok(Reply::Data(d)) => value == d@.len() && d@.len() <= s.len() && s.take(d@.len() as int) == d@,
        Ok(Reply::NotFound) => value == NOT_FOUND,
        Ok(Reply::BadName) => value == BAD_NAME,
        Ok(Reply::WrongKind) => value == WRONG_KIND,
        Ok(Reply::NotAllowed) => value == NOT_ALLOWED,
        Err(p) => value == problem_number(p),
    }
}

/// How one entry of a folder looks in the buffer.
pub open spec fn entry_bytes(f: Found) -> Seq<u8> {
    seq![if f.size is None { 1u8 } else { 0 }, f.name@.len() as u8, 0, 0] + le(match f.size { Some(n) => n, None => 0 }) + f.name@
}

pub open spec fn list_bytes(l: Seq<Found>) -> Seq<u8>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else { list_bytes(l.drop_last()) + entry_bytes(l.last()) }
}

/// The name before entry `i` of this list.
pub open spec fn before(l: Seq<Found>, after: Option<Name>, i: int) -> Option<Name> { if i == 0 { after } else { Some(l[i - 1].name@) } }

/// Are these the entries that come after that name, one after the other? If there are none, then it
/// was the last.
pub open spec fn is_part_of(l: Seq<Found>, e: IMap<Name, Outside>, after: Option<Name>) -> bool {
    &&& forall|i: int| 0 <= i < l.len() ==> is_next_entry(e, before(l, after, i), found(Some(#[trigger] l[i])))
    &&& l.len() == 0 ==> is_next_entry(e, after, None)
}

/// Did the withdrawal only end what comes from the handle with this badge?
pub open spec fn ended_only_below(new: Table, old: Table, badge: u64) -> bool {
    new@.next == old@.next && forall|k: int| 0 <= k < SIZE ==> #[trigger] new@.handles[k] == old@.handles[k] || !new@.handles[k].live()
        && old@.handles[k].live() && exists|i: int| #[trigger] old.is_at(badge, i) && i != k && is_from(old@, k, i)
}

/// Is this the number of a new handle, made from the one with this badge, and with no more rights?
pub open spec fn is_made_from(new: Table, old: Table, badge: u64, path: Seq<u8>, may_change: bool, may_share: bool, made: u64) -> bool {
    let j = made as int % SIZE as int;
    let h = new@.handles[j];
    // Nobody has ever had this number.
    &&& h.serial() == old@.next && new@.next == old@.next + 1
    &&& new.is_at(made, j) && !old@.handles[j].live() && new@.handles == old@.handles.update(j, h)
    &&& exists|i: int| #[trigger] old.is_at(badge, i) && h.above() == i && h.place() == join(old@.handles[i].place(), path)
            && h.changes() == may_change && (may_change ==> old@.handles[i].changes())
            // Nothing is made from a final handle.
            && h.shares() == may_share && old@.handles[i].shares()
}

/// What we know about somebody who has a buffer.
pub struct Client {
    /// The badge of its handle, or `None` if nobody has this buffer.
    pub badge: Option<u64>,
    /// The number of the handle that it has just made.
    pub made: Option<u64>,
}

pub struct Front<D: Device> {
    pub server: Server<D>,
    pub clients: Vec<Client>,
}

/// Does the buffer have entries of the right folder now, in their order, and this is how many?
pub open spec fn has_listed<D: Device>(was: Server<D>, badge: u64, s: Seq<u8>, s2: Seq<u8>, value: u64) -> bool {
    forall|i: int| #[trigger] was.table.is_at(badge, i) ==> {
        let answer = serve_by(was.files(), was.table@.handles[i], path_in(s), Request::List, true).1;
        answer matches Answer::Entries(e) && exists|l: Seq<Found>| #[trigger] is_part_of(l, e, after_in(s)) && value == l.len()
            && list_bytes(l).len() <= s2.len() && s2.take(list_bytes(l).len() as int) == list_bytes(l)
    }
}

impl<D: Device> Front<D> {
    pub open spec fn is_client(self, c: int, badge: u64) -> bool { 0 <= c < self.clients@.len() && self.clients@[c].badge == Some(badge) }

    pub open spec fn ok(self) -> bool {
        let t = self.server.table;
        &&& self.server.ok() && self.clients@.len() == self.server.news@.len()
        // Everybody has one buffer at most, and a handle.
        &&& forall|c: int, d: int, b: u64| #[trigger] self.is_client(c, b) && #[trigger] self.is_client(d, b) ==> c == d
        &&& forall|c: int, b: u64| #[trigger] self.is_client(c, b) ==> exists|i: int| #[trigger] t.is_at(b, i)
        // What it has made comes from its own handle. (If it still exists: numbers are never used again.)
        &&& forall|c: int| 0 <= c < self.clients@.len() ==> self.made_ok(c)
        // Nobody finds the unfinished file of somebody else.
        &&& !self.server.failed() ==> forall|c: int| 0 <= c < self.clients@.len() && (#[trigger] self.clients@[c]).badge is None
                ==> self.server.news@[c] is None
    }

    pub open spec fn made_ok(self, c: int) -> bool {
        let t = self.server.table;
        self.clients@[c].made matches Some(m) ==> self.clients@[c].badge matches Some(b)
            && m as int / (SIZE as int) < t@.next
            && forall|j: int, i: int| #[trigger] t.is_at(m, j) && #[trigger] t.is_at(b, i) ==> is_from(t@, j, i)
    }

    /// Nothing has happened, except that somebody may have got a buffer.
    pub open spec fn same_server(self, old: Front<D>) -> bool { self.server == old.server && self.clients@.len() == old.clients@.len() }

    /// The answer to a request in the buffer of client `c`, which said `s` before, and says `s2` now.
    pub open spec fn carried_out(self, old: Front<D>, c: int, badge: u64, s: Seq<u8>, s2: Seq<u8>, value: u64) -> bool {
        let (new, was) = (self.server, old.server);
        let (what, a, b, path) = (word(s, 0), word(s, 8), word(s, 16), path_in(s));
        let plain = |q: Request| exists|r: Result<Reply, Problem>| #[trigger] new.answers(was, badge, path, q, r) && says(value, s2, r);
        &&& self.clients@.len() == old.clients@.len()
        // Whatever others are writing stays as it is, unless they lose their right to that.
        &&& forall|d: int| 0 <= d < was.news@.len() && d != c ==> #[trigger] new.news@[d] == was.news@[d]
                || what == WITHDRAW && old.clients@[d].badge is Some && self.clients@[d].badge is None
        &&& what != NARROW && what != WITHDRAW ==> new.table@ == was.table@ && self.clients == old.clients
        &&& if !has_path(s) { new.quiet(was) && value == BAD_REQUEST }
            else if what == LOOK { plain(Request::Look) }
            else if what == READ { plain(Request::Read { from: a as nat, count: if b < BUFFER { b as nat } else { BUFFER as nat } }) }
            else if what == REMOVE { plain(Request::Remove) }
            else if what == MAKE_FOLDER { plain(Request::MakeFolder) }
            else if what == MOVE { match after_in(s) { Some(to) => plain(Request::Move { to }), None => new.quiet(was) && value == BAD_REQUEST } }
            else if what == BEGIN { new.quiet(was) && (value == 0 ==> (new.news@[c] matches Some(n) && n.data@.len() == 0)) }
            else if what == APPEND { new.quiet(was) && (value == 0 ==> was.news@[c] is Some && (new.news@[c] matches Some(n) && n.data@ == was.news@[c]->0.data@ + path)) }
            else if what == COMMIT { match was.news@[c] { Some(n) => plain(Request::Write { data: n.data@ }), None => new.quiet(was) && value != 0 } }
            else if what == LIST {
                new.quiet(was) && (value < FAILED ==> has_listed(was, badge, s, s2, value))
            }
            // These change only rights. The files stay as they are.
            else if what == NARROW {
                new.volume.quiet(was.volume) && if value < FAILED { is_made_from(new.table, was.table, badge, path, a == 1 || a == 3, a == 2 || a == 3, value) } else { new.table@ == was.table@ }
            }
            else if what == WITHDRAW { new.volume.quiet(was.volume) && ended_only_below(new.table, was.table, badge) }
            else { new.quiet(was) && value == BAD_REQUEST }
    }
}

/// THE RIGHT ANSWER to message `m`, with what is in the buffers before and after.
pub open spec fn is_right<D: Device, P: Post>(new: Front<D>, old: Front<D>, now: P, was: P, m: Message, value: u64, gift: Gift) -> bool {
    // Only the client itself gets its buffer.
    &&& gift matches Gift::Buffer(c) ==> old.is_client(c as int, m.badge) || new.is_client(c as int, m.badge)
    // And a badge only if it was made with this one, so that it allows nothing more.
    &&& gift matches Gift::Badge(b) ==> exists|c: int| old.is_client(c, m.badge) && #[trigger] old.made_ok(c) && old.clients@[c].made == Some(b)
    &&& if forall|i: int| !#[trigger] old.server.table.is_at(m.badge, i) {
            // Nobody has given out this badge, or it has been withdrawn.
            new == old && value == NOT_ALLOWED && gift == Gift::Nothing
        } else if m.value == CONNECT {
            // Whoever gets a buffer finds nothing in it.
            &&& new.same_server(old)
            &&& gift matches Gift::Buffer(c) ==> now.buffer(c as int) == Some(Seq::new(BUFFER as nat, |i: int| 0u8))
        } else if m.value == COLLECT {
            new.same_server(old)
        } else {
            match gift {
                Gift::Buffer(c) => exists|s: Seq<u8>| s.len() == BUFFER && now.buffer(c as int) is Some
                    && #[trigger] new.carried_out(old, c as int, m.badge, s, now.buffer(c as int)->0, value),
                _ => new == old,
            }
        }
}

/// One message, and the answer to it, with everything before and after.
pub ghost struct Round<D: Device, P: Post> {
    pub m: Message,
    pub value: u64,
    pub gift: Gift,
    pub old: Front<D>,
    pub new: Front<D>,
    pub was: P,
    pub now: P,
}

impl<D: Device, P: Post> Round<D, P> {
    pub open spec fn ok(self) -> bool { self.old.ok() && self.new.ok() && is_right(self.new, self.old, self.now, self.was, self.m, self.value, self.gift) }
}

/// EVERYTHING THAT THE SERVER EVER DOES looks like this: `run` proves it.
pub open spec fn is_log<D: Device, P: Post>(log: Seq<Round<D, P>>) -> bool {
    &&& forall|r: int| 0 <= r < log.len() ==> (#[trigger] log[r]).ok()
    &&& forall|r: int| 0 < r < log.len() ==> (#[trigger] log[r]).old == log[r - 1].new
}

// ---------------------------------------------------------------- 4. Code

impl<D: Device> Front<D> {
    pub fn new(server: Server<D>, count: usize) -> (f: Front<D>)
        requires server.ok(), server.news@.len() == count, forall|c: int| 0 <= c < count ==> (#[trigger] server.news@[c]) is None,
        ensures f.ok(), f.clients@.len() == count, f.server == server,
    {
        let mut clients: Vec<Client> = Vec::new();
        while clients.len() < count
            invariant
                clients@.len() <= count,
                forall|c: int| 0 <= c < clients@.len() ==> (#[trigger] clients@[c]).badge is None && clients@[c].made is None,
            decreases count - clients@.len(),
        {
            clients.push(Client { badge: None, made: None });
        }
        Front { server, clients }
    }

    fn client_with(&self, badge: u64) -> (r: Option<usize>)
        requires self.ok(),
        ensures match r { Some(c) => self.is_client(c as int, badge), None => forall|c: int| !#[trigger] self.is_client(c, badge) },
    {
        let mut c: usize = 0;
        while c < self.clients.len()
            invariant c <= self.clients@.len(), forall|d: int| 0 <= d < c ==> !#[trigger] self.is_client(d, badge),
            decreases self.clients@.len() - c,
        {
            if let Some(b) = self.clients[c].badge {
                if b == badge { return Some(c); }
            }
            c += 1;
        }
        None
    }

    fn free_place(&self) -> (r: Option<usize>)
        ensures r matches Some(c) ==> c < self.clients@.len() && self.clients@[c as int].badge is None,
    {
        let mut c: usize = 0;
        while c < self.clients.len()
            invariant c <= self.clients@.len(),
            decreases self.clients@.len() - c,
        {
            if self.clients[c].badge.is_none() { return Some(c); }
            c += 1;
        }
        None
    }

    /// Do what this message asks for. Returns the answer.
    pub fn serve<P: Post>(&mut self, post: &mut P, m: &Message) -> (r: (u64, Gift))
        requires old(self).ok(), old(post).ok(), old(post).count() == old(self).clients@.len(),
        ensures
            final(self).ok(), final(post).ok(), final(post).count() == old(post).count(),
            final(self).clients@.len() == old(self).clients@.len(),
            is_right(*final(self), *old(self), *final(post), *old(post), *m, r.0, r.1),
            r.1 matches Gift::Buffer(c) ==> c < final(post).count() && final(post).buffer(c as int) is Some,
    {
        // Without a valid handle, there is nothing to talk about.
        let Some(i) = self.server.table.find(m.badge) else { return (NOT_ALLOWED, Gift::Nothing) };
        assert(self.server.table.is_at(m.badge, i as int));
        if m.value == CONNECT { return self.meet(post, m, i); }
        let Some(c) = self.client_with(m.badge) else { return (BAD_REQUEST, Gift::Nothing) };
        if m.value == COLLECT {
            let ghost old_self = *self;
            assert(old_self.made_ok(c as int));
            let made = self.clients[c].made;
            self.clients[c] = Client { badge: Some(m.badge), made: None };
            proof { lemma_clients_same(*self, old_self); }
            return match made { Some(b) => (0, Gift::Badge(b)), None => (BAD_REQUEST, Gift::Nothing) };
        }
        post.take(c);
        let ghost s = post.buffer(c as int)->0;
        let value = match read_request(post, c) {
            Some(q) => self.request(post, c, m.badge, &q),
            None => {
                proof { lemma_nothing_happened(self.server.volume); }
                BAD_REQUEST
            }
        };
        assert(self.carried_out(*old(self), c as int, m.badge, s, post.buffer(c as int)->0, value));
        (value, Gift::Buffer(c))
    }

    /// Whoever has this handle meets us, perhaps not for the first time.
    fn meet<P: Post>(&mut self, post: &mut P, m: &Message, i: usize) -> (r: (u64, Gift))
        requires
            old(self).ok(), old(post).ok(), old(post).count() == old(self).clients@.len(), m.value == CONNECT,
            old(self).server.table.is_at(m.badge, i as int),
        ensures
            final(self).ok(), final(post).ok(), final(post).count() == old(post).count(),
            final(self).clients@.len() == old(self).clients@.len(),
            is_right(*final(self), *old(self), *final(post), *old(post), *m, r.0, r.1),
            r.1 matches Gift::Buffer(c) ==> c < final(post).count() && final(post).buffer(c as int) is Some,
    {
        let ghost old_self = *self;
        let c = match self.client_with(m.badge) {
            Some(c) => c,
            None => match self.free_place() { Some(c) => c, None => return (TOO_MANY, Gift::Nothing) },
        };
        self.clients[c] = Client { badge: Some(m.badge), made: None };
        // A new client must not see what an older one left there.
        post.take(c);
        post.clear(c);
        proof {
            assert forall|d: int, b: u64| #[trigger] self.is_client(d, b) implies if d == c { b == m.badge } else { old_self.is_client(d, b) } by {}
            assert forall|d: int| 0 <= d < self.clients@.len() implies self.made_ok(d) by { assert(old_self.made_ok(d)); }
            assert(self.is_client(c as int, m.badge));
        }
        (0, Gift::Buffer(c))
    }
}

/// The same clients, except that some may have lost what they had made.
proof fn lemma_clients_same<D: Device>(new: Front<D>, old: Front<D>)
    requires
        old.ok(), new.server == old.server, new.clients@.len() == old.clients@.len(),
        forall|c: int| 0 <= c < old.clients@.len() ==> (#[trigger] new.clients@[c]).badge == old.clients@[c].badge
            && (new.clients@[c].made is Some ==> new.clients@[c].made == old.clients@[c].made),
    ensures new.ok(),
{
    assert forall|c: int, b: u64| #[trigger] new.is_client(c, b) implies old.is_client(c, b) by {}
    assert forall|c: int| 0 <= c < new.clients@.len() implies new.made_ok(c) by { assert(old.made_ok(c)); }
}

/// What does the client want? `None` if that makes no sense.
fn read_request<P: Post>(post: &P, c: usize) -> (r: Option<Asked>)
    requires post.ok(), c < post.count(), post.buffer(c as int) matches Some(s) && s.len() == BUFFER,
    ensures match r { Some(q) => q.is_in(post.buffer(c as int)->0), None => !has_path(post.buffer(c as int)->0) },
{
    let ghost s = post.buffer(c as int)->0;
    let head = post.read(c, 0, PATH_AT);
    assert(forall|i: int| 0 <= i < 32 ==> head@[i] == s[i]);
    let (what, a, b, length) = (read_word(&head, 0), read_word(&head, 8), read_word(&head, 16), read_word(&head, 24));
    if length > (BUFFER - PATH_AT) as u64 { return None; }
    let end = PATH_AT + length as usize;
    let path = post.read(c, PATH_AT, end);
    let after = if (what == LIST && a == 1 || what == MOVE) && b <= (BUFFER - end) as u64 { Some(post.read(c, end, end + b as usize)) } else { None };
    Some(Asked { what, a, b, path, after })
}

/// Buffer `c` may have changed, but only we have it.
pub open spec fn still_ours<P: Post>(new: P, old: P, c: int) -> bool {
    new.ok() && new.count() == old.count() && (new.buffer(c) matches Some(s) && s.len() == BUFFER)
}

/// Say what the reply is.
fn put_reply<P: Post>(post: &mut P, c: usize, r: &Result<Reply, Problem>) -> (value: u64)
    requires old(post).ok(), c < old(post).count(), old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER,
        r matches Ok(Reply::Data(d)) ==> d@.len() <= BUFFER,
    ensures still_ours(*final(post), *old(post), c as int), says(value, final(post).buffer(c as int)->0, *r),
{
    match r {
        Ok(Reply::Done) => 0,
        Ok(Reply::Is(None)) => 1,
        Ok(Reply::Is(Some(n))) => {
            let mut v: Vec<u8> = Vec::new();
            push_number(&mut v, *n);
            assert(v@ =~= le(*n));
            post.write(c, &v);
            proof {
                lemma_le(*n, 0);
                let s = post.buffer(c as int)->0;
                assert forall|i: int| 0 <= i < 8 implies s[i] == le(*n)[i] by {}
            }
            0
        }
        Ok(Reply::Data(d)) => {
            post.write(c, d);
            assert(post.buffer(c as int)->0.take(d@.len() as int) =~= d@);
            d.len() as u64
        }
        Ok(Reply::NotFound) => NOT_FOUND,
        Ok(Reply::BadName) => BAD_NAME,
        Ok(Reply::WrongKind) => WRONG_KIND,
        Ok(Reply::NotAllowed) => NOT_ALLOWED,
        Err(Problem::Full) => FULL,
        Err(_) => DISK,
    }
}

/// What `collect` has found is what `list` has to say.
proof fn lemma_listed<D: Device>(was: Server<D>, badge: u64, s: Seq<u8>, s2: Seq<u8>, count: u64, place: int, l: Seq<Found>)
    requires
        was.table.is_at(badge, place), count == l.len(), list_bytes(l).len() <= s2.len(), s2.take(list_bytes(l).len() as int) == list_bytes(l),
        ({
            let answer = serve_by(was.files(), was.table@.handles[place], path_in(s), Request::List, true).1;
            begins(l, answer, after_in(s)) && (count == 0 ==> (answer matches Answer::Entries(e) && is_next_entry(e, after_in(s), None)))
        }),
        inv(was.table@),
    ensures has_listed(was, badge, s, s2, count),
{
    hide(serve_by);
    reveal(is_chain);
    lemma_one_place(was.table, badge, place);
    let e = serve_by(was.files(), was.table@.handles[place], path_in(s), Request::List, true).1->Entries_0;
    assert(is_part_of(l, e, after_in(s)));
}

/// Nobody gets more than they have asked for.
proof fn lemma_data_is_short(t: crate::Tree, h: Handle, path: Seq<u8>, q: Request)
    ensures serve_by(t, h, path, q, true).1 matches Answer::Data(d) ==> q matches Request::Read { count, .. } && d.len() <= count,
{
}

/// The server has done something for client `c`, but nobody's rights have changed.
proof fn lemma_still_ok<D: Device>(new: Front<D>, old: Front<D>, c: int, badge: u64)
    requires
        old.ok(), new.clients == old.clients, old.is_client(c, badge), new.server.ok(), new.server.only(old.server, c),
        new.server.table@ == old.server.table@, old.server.failed() ==> new.server.failed(),
    ensures new.ok(),
{
    let (t, u) = (old.server.table, new.server.table);
    assert forall|b: u64, i: int| u.is_at(b, i) == #[trigger] t.is_at(b, i) by {}
    assert forall|b: u64, i: int| #[trigger] u.is_at(b, i) == t.is_at(b, i) by {}
    assert forall|d: int, b: u64| #[trigger] new.is_client(d, b) == old.is_client(d, b) by {}
    assert forall|d: int, b: u64| #[trigger] new.is_client(d, b) implies exists|i: int| #[trigger] u.is_at(b, i) by {
        assert(old.is_client(d, b));
        let i = choose|i: int| #[trigger] t.is_at(b, i);
        assert(u.is_at(b, i));
    }
    assert forall|d: int| 0 <= d < new.clients@.len() implies new.made_ok(d) by { assert(old.made_ok(d)); }
    if !new.server.failed() {
        assert forall|d: int| 0 <= d < new.clients@.len() && (#[trigger] new.clients@[d]).badge is None implies new.server.news@[d] is None by {
            assert(old.clients@[d].badge is None);
            assert(new.server.news@[d] == old.server.news@[d]);
        }
    }
}

impl<D: Device> Front<D> {
    /// Do what is in the buffer of client `c`, which has this badge.
    fn request<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s),
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        if q.what == LIST { return self.list(post, c, badge, q); }
        if q.what == NARROW { return self.narrow(post, c, badge, q); }
        if q.what == WITHDRAW { return self.withdraw(post, c, badge, q); }
        if q.what == MOVE { return self.give_place(post, c, badge, q); }
        self.plain(post, c, badge, q)
    }

    /// Something gets another place.
    fn give_place<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s), q.what == MOVE,
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        let ghost (f0, s) = (*self, post.buffer(c as int)->0);
        let Some(to) = &q.after else {
            proof { lemma_nothing_happened(self.server.volume); }
            return BAD_REQUEST;
        };
        let to = copy_of(to.as_slice(), 0, to.len());
        assert(to@ =~= after_in(s)->0);
        let r = self.server.ask(badge, q.path.as_slice(), &Ask::Move { to });
        proof {
            lemma_still_ok(*self, f0, c as int, badge);
            let i = choose|i: int| #[trigger] f0.server.table.is_at(badge, i);
            assert(f0.is_client(c as int, badge) && f0.server.table.is_at(badge, i));
            if r is Ok && r->Ok_0 is Data {
                lemma_data_is_short(f0.server.files(), f0.server.table@.handles[i], path_in(s), Request::Move { to: after_in(s)->0 });
            }
        }
        let value = put_reply(post, c, &r);
        proof {
            let done = post.buffer(c as int)->0;
            assert(says(value, done, r));
            assert(self.carried_out(f0, c as int, badge, s, done, value));
        }
        value
    }

    fn plain<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s),
            q.what != LIST, q.what != NARROW, q.what != WITHDRAW, q.what != MOVE,
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        let ghost (f0, s) = (*self, post.buffer(c as int)->0);
        let path = q.path.as_slice();
        let r = if q.what == LOOK { self.server.ask(badge, path, &Ask::Look) }
            else if q.what == READ {
                let count = if q.b < BUFFER as u64 { q.b as usize } else { BUFFER };
                self.server.ask(badge, path, &Ask::Read { from: q.a, count })
            }
            else if q.what == REMOVE { self.server.ask(badge, path, &Ask::Remove) }
            else if q.what == MAKE_FOLDER { self.server.ask(badge, path, &Ask::MakeFolder) }
            else if q.what == BEGIN { self.server.begin(c, badge) }
            else if q.what == APPEND { self.server.append(c, badge, path) }
            else if q.what == COMMIT { self.server.finish(c, badge, path) }
            else {
                proof { lemma_nothing_happened(self.server.volume); }
                return BAD_REQUEST;
            };
        proof { lemma_still_ok(*self, f0, c as int, badge); }
        if q.what == BEGIN || q.what == APPEND {
            return match r { Ok(Reply::Done) => 0, Err(Problem::Full) => FULL, Err(_) => DISK, _ => NOT_ALLOWED };
        }
        proof {
            let i = choose|i: int| #[trigger] f0.server.table.is_at(badge, i);
            assert(f0.is_client(c as int, badge) && f0.server.table.is_at(badge, i));
            if r is Ok && r->Ok_0 is Data {
                let h = f0.server.table@.handles[i];
                let data = f0.server.news@[c as int]->0.data@;
                let request = if q.what == LOOK { Request::Look }
                    else if q.what == READ { Request::Read { from: q.a as nat, count: if q.b < BUFFER { q.b as nat } else { BUFFER as nat } } }
                    else if q.what == REMOVE { Request::Remove } else if q.what == MAKE_FOLDER { Request::MakeFolder } else { Request::Write { data } };
                lemma_data_is_short(f0.server.files(), h, path@, request);
            }
        }
        let value = put_reply(post, c, &r);
        proof {
            let done = post.buffer(c as int)->0;
            assert(says(value, done, r));
            if q.what == COMMIT && f0.server.news@[c as int] is None { assert(value != 0); }
            assert(self.carried_out(f0, c as int, badge, s, done, value));
        }
        value
    }
}

/// These entries come after that name, one after the other.
#[verifier::opaque]
pub open spec fn is_chain(l: Seq<Found>, e: IMap<Name, Outside>, after: Option<Name>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> is_next_entry(e, before(l, after, i), found(Some(#[trigger] l[i])))
}

proof fn lemma_chain(l: Seq<Found>, e: IMap<Name, Outside>, after: Option<Name>, f: Found)
    requires is_chain(l, e, after), is_next_entry(e, if l.len() == 0 { after } else { Some(l.last().name@) }, found(Some(f))),
    ensures is_chain(l.push(f), e, after),
{
    reveal(is_chain);
    let m = l.push(f);
    assert forall|i: int| 0 <= i < m.len() implies is_next_entry(e, before(m, after, i), found(Some(#[trigger] m[i]))) by {
        if i < l.len() { assert(m[i] == l[i]); assert(before(m, after, i) == before(l, after, i)); }
    }
}

fn push_entry(bytes: &mut Vec<u8>, f: &Found, l: Ghost<Seq<Found>>)
    requires f.name@.len() <= 255, old(bytes)@ == list_bytes(l@), old(bytes)@.len() <= BUFFER - 300,
    ensures final(bytes)@ == list_bytes(l@.push(*f)), final(bytes)@.len() <= BUFFER,
{
    bytes.push(if f.size.is_none() { 1 } else { 0 });
    bytes.push(f.name.len() as u8);
    bytes.push(0);
    bytes.push(0);
    push_number(bytes, match f.size { Some(n) => n, None => 0 });
    push_all(bytes, f.name.as_slice());
    proof {
        assert(l@.push(*f).drop_last() =~= l@);
        assert(bytes@ =~= list_bytes(l@) + entry_bytes(*f));
    }
}

/// Are these the first entries of that answer after this name?
pub open spec fn begins(l: Seq<Found>, answer: Answer, after: Option<Name>) -> bool {
    l.len() > 0 ==> (answer matches Answer::Entries(e) && is_chain(l, e, after))
}

impl<D: Device> Front<D> {
    /// As many entries as there is room for. `Err` is the number of an error.
    fn collect(&mut self, c: usize, badge: u64, path: &[u8], after: Option<Vec<u8>>, place: Ghost<int>)
        -> (r: Result<(Vec<u8>, u64, Ghost<Seq<Found>>), u64>)
        requires old(self).ok(), old(self).is_client(c as int, badge), old(self).server.table.is_at(badge, place@),
        ensures
            final(self).ok(), final(self).clients == old(self).clients, final(self).server.quiet(old(self).server),
            final(self).server.news == old(self).server.news,
            r matches Err(e) ==> e >= FAILED,
            r matches Ok((bytes, count, l)) ==> bytes@ == list_bytes(l@) && bytes@.len() <= BUFFER && count == l@.len() && count <= 200 && {
                let answer = serve_by(old(self).server.files(), old(self).server.table@.handles[place@], path@, Request::List, true).1;
                begins(l@, answer, wanted(&after)) && (count == 0 ==> (answer matches Answer::Entries(e) && is_next_entry(e, wanted(&after), None)))
            },
    {
        let ghost f0 = *self;
        let ghost first = wanted(&after);
        let mut bytes: Vec<u8> = Vec::new();
        let mut count: u64 = 0;
        let mut last = after;
        let ghost mut l: Seq<Found> = seq![];
        let ghost answer = serve_by(f0.server.files(), f0.server.table@.handles[place@], path@, Request::List, true).1;
        proof { lemma_nothing_happened(self.server.volume); }
        loop
            invariant
                f0 == *old(self), f0.ok(), f0.is_client(c as int, badge), f0.server.table.is_at(badge, place@), self.ok(), self.clients == f0.clients,
                self.server.quiet(f0.server), self.server.news == f0.server.news, count == l.len(), count <= 200,
                bytes@ == list_bytes(l), bytes@.len() <= BUFFER,
                answer == serve_by(f0.server.files(), f0.server.table@.handles[place@], path@, Request::List, true).1,
                wanted(&last) == (if l.len() == 0 { first } else { Some(l.last().name@) }), begins(l, answer, first), first == wanted(&after),
                count == 0 ==> bytes@.len() == 0,
            ensures count > 0,
            decreases 200 - count,
        {
            // That is enough for one answer. A long name always fits.
            if count == 200 || bytes.len() > BUFFER - 300 { break; }
            match self.one_more(c, badge, path, &last, place, Ghost(f0))? {
                None => {
                    if count == 0 { return Ok((bytes, count, Ghost(l))); }
                    break;
                }
                Some(f) => {
                    push_entry(&mut bytes, &f, Ghost(l));
                    proof {
                        if l.len() == 0 { reveal(is_chain); assert(is_chain(l, answer->Entries_0, first)); }
                        lemma_chain(l, answer->Entries_0, first, f);
                        l = l.push(f);
                    }
                    last = Some(f.name);
                    count += 1;
                }
            }
        }
        Ok((bytes, count, Ghost(l)))
    }

    /// The next entry, while nothing has happened since `f0`.
    fn one_more(&mut self, c: usize, badge: u64, path: &[u8], last: &Option<Vec<u8>>, place: Ghost<int>, f0: Ghost<Front<D>>) -> (r: Result<Option<Found>, u64>)
        requires
            f0@.ok(), f0@.is_client(c as int, badge), f0@.server.table.is_at(badge, place@), old(self).ok(), old(self).clients == f0@.clients,
            old(self).server.quiet(f0@.server), old(self).server.news == f0@.server.news,
        ensures
            final(self).ok(), final(self).clients == f0@.clients, final(self).server.quiet(f0@.server), final(self).server.news == f0@.server.news,
            r matches Err(e) ==> e >= FAILED,
            r matches Ok(x) ==> (x matches Some(f) ==> f.name@.len() <= 255)
                && (serve_by(f0@.server.files(), f0@.server.table@.handles[place@], path@, Request::List, true).1 matches Answer::Entries(e)
                    && is_next_entry(e, wanted(last), found(x))),
    {
        if self.server.has_failed() { return Err(DISK); }
        let ghost f1 = *self;
        let r = self.server.next(badge, path, last);
        proof {
            lemma_quiet_joined(self.server.volume, f1.server.volume, f0@.server.volume);
            lemma_still_ok(*self, f0@, c as int, badge);
            assert(f1.server.table.is_at(badge, place@));
        }
        match r {
            Err(_) => Err(DISK),
            Ok(Err(reply)) => Err(match reply { Reply::NotFound => NOT_FOUND, Reply::WrongKind => WRONG_KIND, _ => NOT_ALLOWED }),
            Ok(Ok(None)) => Ok(None),
            Ok(Ok(Some(f))) => if f.name.len() > 255 { Err(DISK) } else { Ok(Some(f)) },
        }
    }

    fn list<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s), q.what == LIST,
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        let ghost (f0, s) = (*self, post.buffer(c as int)->0);
        let ghost place = choose|i: int| #[trigger] f0.server.table.is_at(badge, i);
        assert(f0.is_client(c as int, badge) && f0.server.table.is_at(badge, place));
        let after = match &q.after { Some(a) => Some(copy_of(a.as_slice(), 0, a.len())), None => None };
        assert(wanted(&after) == after_in(s)) by { if q.after is Some { assert(after->0@ =~= q.after->0@); } }
        match self.collect(c, badge, q.path.as_slice(), after, Ghost(place)) {
            Err(e) => e,
            Ok((bytes, count, l)) => {
                post.write(c, &bytes);
                proof {
                    let s2 = post.buffer(c as int)->0;
                    assert(s2.take(bytes@.len() as int) =~= list_bytes(l@));
                    lemma_listed(f0.server, badge, s, s2, count, place, l@);
                    assert(self.carried_out(f0, c as int, badge, s, s2, count));
                }
                count
            }
        }
    }

    /// Make a handle that allows less. The library makes sure of that. We only check that there is
    /// something, or could be: this is for the user, who may have made a mistake.
    fn narrow<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s), q.what == NARROW,
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        let ghost f0 = *self;
        let (may_change, may_share) = (q.a == 1 || q.a == 3, q.a == 2 || q.a == 3);
        if let Some(e) = self.is_missing(c, badge, q.path.as_slice(), may_change) { return e; }
        let ghost f1 = *self;
        let value = self.make_handle(c, badge, q.path.as_slice(), may_change, may_share);
        assert(value < FAILED ==> is_made_from(self.server.table, f1.server.table, badge, q.path@, may_change, may_share, value));
        proof {
            assert forall|k: u64, i: int| #[trigger] f1.server.table.is_at(k, i) == f0.server.table.is_at(k, i) by {}
        }
        value
    }

    fn make_handle(&mut self, c: usize, badge: u64, path: &[u8], may_change: bool, may_share: bool) -> (value: u64)
        requires old(self).ok(), old(self).is_client(c as int, badge),
        ensures
            final(self).ok(), final(self).clients@.len() == old(self).clients@.len(),
            final(self).server.volume == old(self).server.volume, final(self).server.news == old(self).server.news,
            value < FAILED ==> is_made_from(final(self).server.table, old(self).server.table, badge, path@, may_change, may_share, value),
            value >= FAILED ==> final(self).server.table@ == old(self).server.table@,
    {
        let ghost f1 = *self;
        let Some(i) = self.server.table.find(badge) else { return NOT_ALLOWED };
        if may_change && !self.server.table.may_change(i) || !self.server.table.may_share(i) { return NOT_ALLOWED; }
        match self.server.table.derive(i, path, may_change, may_share) {
            Some(new) => {
                self.clients[c] = Client { badge: Some(badge), made: Some(new) };
                proof {
                    lemma_made(*self, f1, c as int, badge, i as int, new);
                    assert(f1.server.table.is_at(badge, i as int));
                }
                new
            }
            None => {
                proof { lemma_still_ok(*self, f1, c as int, badge); }
                TOO_MANY
            }
        }
    }

    /// Why can there be no handle for this? `None` if there can.
    fn is_missing(&mut self, c: usize, badge: u64, path: &[u8], may_change: bool) -> (r: Option<u64>)
        requires old(self).ok(), old(self).is_client(c as int, badge),
        ensures
            final(self).ok(), final(self).clients == old(self).clients, final(self).server.quiet(old(self).server),
            final(self).server.news == old(self).server.news, r matches Some(e) ==> e >= FAILED,
    {
        let ghost f0 = *self;
        let r = self.server.ask(badge, path, &Ask::Look);
        proof { lemma_still_ok(*self, f0, c as int, badge); }
        match r {
            Ok(Reply::Is(_)) => None,
            // One can also give somebody the right to make a new file.
            Ok(Reply::NotFound) => {
                if !may_change { return Some(NOT_FOUND); }
                let end = match split(path) { Some((start, _)) => start, None => 0 };
                if self.server.has_failed() { return Some(DISK); }
                let ghost f1 = *self;
                let r = self.server.ask(badge, vstd::slice::slice_subrange(path, 0, end), &Ask::Look);
                proof {
                    lemma_quiet_joined(self.server.volume, f1.server.volume, f0.server.volume);
                    lemma_still_ok(*self, f0, c as int, badge);
                }
                match r { Ok(Reply::Is(None)) => None, _ => Some(NOT_FOUND) }
            }
            Ok(Reply::WrongKind) => Some(WRONG_KIND),
            Ok(_) => Some(NOT_ALLOWED),
            Err(_) => Some(DISK),
        }
    }

    /// End a handle that was made from ours, and all that were made from it.
    fn withdraw<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, q: &Asked) -> (value: u64)
        requires
            old(self).ok(), old(self).is_client(c as int, badge), old(post).ok(), old(post).count() == old(self).clients@.len(),
            old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER && q.is_in(s), q.what == WITHDRAW,
        ensures
            final(self).ok(), still_ours(*final(post), *old(post), c as int),
            final(self).carried_out(*old(self), c as int, badge, old(post).buffer(c as int)->0, final(post).buffer(c as int)->0, value),
    {
        let ghost f0 = *self;
        proof { lemma_nothing_happened(self.server.volume); }
        let (Some(by), Some(place)) = (self.server.table.find(badge), self.server.table.find(q.a)) else { return NOT_ALLOWED };
        let mut gone = [false; SIZE];
        let done = self.server.table.withdraw(by, place, &mut gone);
        if !done {
            proof { lemma_still_ok(*self, f0, c as int, badge); }
            return NOT_ALLOWED;
        }
        proof { lemma_ended(self.server.table, f0.server.table, badge, by as int, place as int, gone@); }
        self.drop_clients(post, c, badge, Ghost(f0));
        self.forget_files(c, badge, Ghost(f0))
    }

    /// Clients whose handles have ended lose their buffers.
    fn drop_clients<P: Post>(&mut self, post: &mut P, c: usize, badge: u64, f0: Ghost<Front<D>>)
        requires
            f0@.ok(), f0@.is_client(c as int, badge), old(self).clients == f0@.clients, has_lost(old(self).server.table, f0@.server.table),
            old(self).server.ok(), old(self).server.news == f0@.server.news, is_known(old(self).server.table, badge),
            old(post).ok(), old(post).count() == f0@.clients@.len(), old(post).buffer(c as int) matches Some(s) && s.len() == BUFFER,
        ensures
            final(self).server == old(self).server, still_ours(*final(post), *old(post), c as int),
            final(post).buffer(c as int) == old(post).buffer(c as int), final(self).is_client(c as int, badge),
            final(self).clients@.len() == f0@.clients@.len(),
            forall|d: int| 0 <= d < f0@.clients@.len() ==> #[trigger] final(self).kept_or_dropped(f0@, d),
    {
        let ghost f1 = *self;
        let mut k: usize = 0;
        while k < self.clients.len()
            invariant
                k <= self.clients@.len(), self.clients@.len() == f0@.clients@.len(), self.server == f1.server, self.server.ok(), f0@.ok(),
                f0@.is_client(c as int, badge), is_known(f1.server.table, badge),
                still_ours(*post, *old(post), c as int), post.buffer(c as int) == old(post).buffer(c as int), post.count() == f0@.clients@.len(),
                forall|d: int| 0 <= d < k ==> #[trigger] self.kept_or_dropped(f0@, d),
                forall|d: int| k <= d < self.clients@.len() ==> #[trigger] self.clients@[d] == f0@.clients@[d],
            decreases self.clients@.len() - k,
        {
            let ghost f2 = *self;
            assert(self.clients@[k as int] == f0@.clients@[k as int]);
            if let Some(b) = self.clients[k].badge {
                match self.server.table.find(b) {
                    Some(i) => { assert(self.server.table.is_at(b, i as int)); assert(is_known(self.server.table, b)); }
                    None => {
                        assert(!is_known(self.server.table, b));
                        assert(k != c);
                        post.take(k);
                        self.clients[k] = Client { badge: None, made: None };
                    }
                }
            }
            proof {
                assert forall|d: int| 0 <= d < k + 1 implies #[trigger] self.kept_or_dropped(f0@, d) by {
                    if d < k { assert(f2.kept_or_dropped(f0@, d)); }
                }
            }
            k += 1;
        }
        proof {
            assert(self.kept_or_dropped(f0@, c as int));
            assert(is_known(self.server.table, badge));
        }
    }

    /// Has this client either kept everything, or lost it because its handle has ended?
    pub open spec fn kept_or_dropped(self, old: Front<D>, d: int) -> bool {
        let (was, now) = (old.clients@[d], self.clients@[d]);
        if was.badge is Some && !is_known(self.server.table, was.badge->0) { now.badge is None && now.made is None } else { now == was }
    }

    /// Whatever they were writing goes too.
    fn forget_files(&mut self, c: usize, badge: u64, f0: Ghost<Front<D>>) -> (value: u64)
        requires
            f0@.ok(), f0@.is_client(c as int, badge), old(self).is_client(c as int, badge), old(self).server.ok(), old(self).server.news == f0@.server.news,
            old(self).server.volume == f0@.server.volume, has_lost(old(self).server.table, f0@.server.table),
            old(self).clients@.len() == f0@.clients@.len(), forall|d: int| 0 <= d < f0@.clients@.len() ==> #[trigger] old(self).kept_or_dropped(f0@, d),
        ensures
            final(self).ok(), final(self).clients == old(self).clients, final(self).server.table@ == old(self).server.table@,
            final(self).server.volume.quiet(f0@.server.volume), value < FAILED ==> value == 0,
            final(self).server.news@.len() == f0@.server.news@.len(),
            forall|d: int| 0 <= d < f0@.server.news@.len() && d != c ==> #[trigger] final(self).server.news@[d] == f0@.server.news@[d]
                || f0@.clients@[d].badge is Some && final(self).clients@[d].badge is None,
    {
        let ghost f1 = *self;
        let mut k: usize = 0;
        proof { lemma_nothing_happened(self.server.volume); }
        if self.server.has_failed() {
            proof { lemma_after_withdraw(*self, f1, f0@); }
            return DISK;
        }
        while k < self.clients.len()
            invariant
                k <= self.clients@.len(), self.clients == f1.clients, self.server.table@ == f1.server.table@, self.server.ok(), f0@.ok(),
                self.clients@.len() == f0@.clients@.len(), self.server.news@.len() == self.clients@.len(),
                self.server.volume.quiet(f0@.server.volume), has_lost(f1.server.table, f0@.server.table), f1.is_client(c as int, badge),
                f0@.is_client(c as int, badge),
                forall|d: int| 0 <= d < f0@.clients@.len() ==> #[trigger] f1.kept_or_dropped(f0@, d),
                forall|d: int| 0 <= d < k && (#[trigger] self.clients@[d]).badge is None ==> self.server.news@[d] is None,
                f1 == *old(self), !self.server.failed(), !f0@.server.failed(), f1.server.news == f0@.server.news,
                forall|d: int| 0 <= d < self.clients@.len() ==> #[trigger] self.server.news@[d] == f0@.server.news@[d]
                    || self.clients@[d].badge is None && self.server.news@[d] is None,
            decreases self.clients@.len() - k,
        {
            if self.clients[k].badge.is_none() {
                let ghost f2 = *self;
                let r = self.server.forget(k);
                proof {
                    lemma_quiet_joined(self.server.volume, f2.server.volume, f0@.server.volume);
                    let _ = f2.server.news@[k as int];
                    assert forall|d: int| 0 <= d < self.clients@.len() implies #[trigger] self.server.news@[d] == f0@.server.news@[d]
                        || self.clients@[d].badge is None && self.server.news@[d] is None by { let _ = f2.server.news@[d]; }
                }
                if r.is_err() {
                    proof {
                        lemma_after_withdraw(*self, f1, f0@);
                        lemma_news_kept(*self, f1, f0@);
                    }
                    return DISK;
                }
            }
            k += 1;
        }
        proof {
            lemma_after_withdraw(*self, f1, f0@);
            lemma_news_kept(*self, f1, f0@);
        }
        0
    }
}

proof fn lemma_news_kept<D: Device>(new: Front<D>, middle: Front<D>, old: Front<D>)
    requires
        old.ok(), !old.server.failed(), new.clients == middle.clients, new.clients@.len() == old.clients@.len(),
        forall|d: int| 0 <= d < old.clients@.len() ==> #[trigger] middle.kept_or_dropped(old, d),
        forall|d: int| 0 <= d < new.clients@.len() ==> #[trigger] new.server.news@[d] == old.server.news@[d]
            || new.clients@[d].badge is None && new.server.news@[d] is None,
    ensures
        forall|d: int| 0 <= d < old.server.news@.len() ==> #[trigger] new.server.news@[d] == old.server.news@[d]
            || old.clients@[d].badge is Some && new.clients@[d].badge is None,
{
    assert forall|d: int| 0 <= d < old.server.news@.len() implies #[trigger] new.server.news@[d] == old.server.news@[d]
        || old.clients@[d].badge is Some && new.clients@[d].badge is None
    by { assert(middle.kept_or_dropped(old, d)); let _ = old.clients@[d]; }
}

/// Everything is in order again.
proof fn lemma_after_withdraw<D: Device>(new: Front<D>, middle: Front<D>, old: Front<D>)
    requires
        old.ok(), new.server.ok(), new.clients == middle.clients, new.clients@.len() == old.clients@.len(),
        new.server.news@.len() == new.clients@.len(), has_lost(middle.server.table, old.server.table),
        new.server.table@ == middle.server.table@,
        forall|d: int| 0 <= d < old.clients@.len() ==> #[trigger] middle.kept_or_dropped(old, d),
        !new.server.failed() ==> forall|d: int| 0 <= d < new.clients@.len() && (#[trigger] new.clients@[d]).badge is None ==> new.server.news@[d] is None,
    ensures new.ok(),
{
    let (t, u) = (old.server.table, new.server.table);
    assert forall|b: u64, i: int| #[trigger] u.is_at(b, i) == middle.server.table.is_at(b, i) by {}
    assert forall|b: u64, i: int| u.is_at(b, i) == #[trigger] middle.server.table.is_at(b, i) by {}
    assert forall|d: int, b: u64| #[trigger] new.is_client(d, b) implies old.is_client(d, b) && exists|i: int| #[trigger] u.is_at(b, i) by {
        assert(middle.kept_or_dropped(old, d));
    }
    assert forall|d: int| 0 <= d < new.clients@.len() implies new.made_ok(d) by {
        assert(middle.kept_or_dropped(old, d));
        assert(old.made_ok(d));
        if new.clients@[d].made is Some {
            let (m, b) = (new.clients@[d].made->0, new.clients@[d].badge->0);
            assert forall|x: int, y: int| #[trigger] u.is_at(m, x) && #[trigger] u.is_at(b, y) implies is_from(u@, x, y) by {
                assert(u@.handles[x].live() && u@.handles[y].live());
                assert(t.is_at(m, x) && t.is_at(b, y));
                lemma_from_kept(t@, u@, x, y);
            }
        }
    }
}

/// Does this badge belong to a handle?
pub open spec fn is_known(t: Table, badge: u64) -> bool { exists|i: int| #[trigger] t.is_at(badge, i) }

/// Some handles have ended, and all others are as they were.
pub open spec fn has_lost(new: Table, old: Table) -> bool {
    inv(new@) && inv(old@) && new@.next == old@.next
        && forall|k: int| 0 <= k < SIZE && (#[trigger] new@.handles[k]).live() ==> new@.handles[k] == old@.handles[k]
}

proof fn lemma_from_kept(v: State, w: State, j: int, i: int)
    requires
        inv(v), inv(w), 0 <= j < SIZE, 0 <= i < SIZE, w.handles[j].live(), v.handles[j].live(), is_from(v, j, i),
        // Going up from there, everything is the same.
        forall|k: int| 0 <= k < SIZE && (#[trigger] v.handles[k]).live() && w.handles[k].live() ==> w.handles[k] == v.handles[k],
    ensures is_from(w, j, i),
    decreases v.handles[j].serial(),
{
    if j != i {
        let p = v.handles[j].above();
        assert(w.handles[j] == v.handles[j]);
        assert(is_narrower(w.handles[j], w.handles[p]));
        assert(is_narrower(v.handles[j], v.handles[p]));
        lemma_from_kept(v, w, p, i);
    }
}

/// Further up, numbers are smaller. And what comes from something that comes from `i` comes from `i`.
proof fn lemma_from_from(v: State, k: int, a: int, i: int)
    requires inv(v), 0 <= k < SIZE, v.handles[k].live(), is_from(v, k, a), 0 <= a < SIZE, v.handles[a].live(), is_from(v, a, i),
    ensures is_from(v, k, i), v.handles[a].serial() <= v.handles[k].serial(), k != a ==> v.handles[a].serial() < v.handles[k].serial(),
    decreases v.handles[k].serial(),
{
    if k != a {
        let p = v.handles[k].above();
        assert(is_narrower(v.handles[k], v.handles[p]));
        lemma_from_from(v, p, a, i);
    }
}

proof fn lemma_ended(new: Table, old: Table, badge: u64, by: int, a: int, gone: Seq<bool>)
    requires
        inv(new@), inv(old@), old.is_at(badge, by), 0 <= a < SIZE, old@.handles[a].live(), a != by, is_from(old@, a, by), new@.next == old@.next,
        forall|k: int| 0 <= k < SIZE ==> {
            let ends = old@.handles[k].live() && is_from(old@, k, a);
            &&& #[trigger] gone[k] == ends
            &&& new@.handles[k].live() == (old@.handles[k].live() && !ends)
            &&& !ends ==> new@.handles[k] == old@.handles[k]
        },
    ensures has_lost(new, old), ended_only_below(new, old, badge), new.is_at(badge, by),
{
    assert forall|k: int| 0 <= k < SIZE && (#[trigger] new@.handles[k]).live() implies new@.handles[k] == old@.handles[k] by { let _ = gone[k]; }
    assert forall|k: int| 0 <= k < SIZE implies #[trigger] new@.handles[k] == old@.handles[k] || !new@.handles[k].live()
        && old@.handles[k].live() && exists|i: int| #[trigger] old.is_at(badge, i) && i != k && is_from(old@, k, i)
    by {
        let _ = gone[k];
        if old@.handles[k].live() && is_from(old@, k, a) {
            lemma_from_from(old@, k, a, by);
            lemma_from_from(old@, a, by, by);
            assert(old.is_at(badge, by));
        }
    }
    let _ = gone[by];
    if is_from(old@, by, a) { lemma_from_from(old@, by, a, by); lemma_from_from(old@, a, by, a); }
}

/// Client `c` has made a new handle from its own.
proof fn lemma_made<D: Device>(new: Front<D>, old: Front<D>, c: int, badge: u64, i: int, made: u64)
    requires
        old.ok(), old.is_client(c, badge), old.server.table.is_at(badge, i), inv(new.server.table@),
        new.server.volume == old.server.volume, new.server.news == old.server.news, new.clients@.len() == old.clients@.len(),
        new.clients@ == old.clients@.update(c, new.clients@[c]), new.clients@[c].badge == Some(badge), new.clients@[c].made == Some(made),
        ({
            let (t, u, j) = (old.server.table, new.server.table, made as int % SIZE as int);
            &&& !t@.handles[j].live() && u@.handles == t@.handles.update(j, u@.handles[j]) && u.is_at(made, j)
            &&& u@.handles[j].above() == i && u@.handles[j].serial() == t@.next && u@.next == t@.next + 1
        }),
    ensures new.ok(),
{
    let (t, u, j) = (old.server.table, new.server.table, made as int % SIZE as int);
    assert(0 <= j < SIZE);
    assert forall|k: int| 0 <= k < SIZE && (#[trigger] t@.handles[k]).live() implies u@.handles[k] == t@.handles[k] by {}
    assert forall|d: int, b: u64| #[trigger] new.is_client(d, b) == old.is_client(d, b) by {}
    assert forall|d: int, b: u64| #[trigger] new.is_client(d, b) implies exists|k: int| #[trigger] u.is_at(b, k) by {
        assert(old.is_client(d, b));
        let k = choose|k: int| #[trigger] t.is_at(b, k);
        assert(u.is_at(b, k));
    }
    assert forall|d: int| 0 <= d < new.clients@.len() implies new.made_ok(d) by {
        assert(old.made_ok(d));
        if new.clients@[d].made is Some {
            let (m, b) = (new.clients@[d].made->0, new.clients@[d].badge->0);
            lemma_number(u@, j);
            assert forall|x: int, y: int| #[trigger] u.is_at(m, x) && #[trigger] u.is_at(b, y) implies is_from(u@, x, y) by {
                assert(new.is_client(d, b) && old.is_client(d, b));
                let z = choose|k: int| #[trigger] t.is_at(b, k);
                assert(u.is_at(b, z));
                lemma_one_place(u, b, z);
                if d == c {
                    lemma_one_place(u, made, j);
                    lemma_one_place(t, badge, i);
                    assert(is_from(u@, i, i));
                } else {
                    lemma_number(u@, x);
                    assert(x != j);
                    assert(t.is_at(m, x));
                    lemma_from_kept(t@, u@, x, y);
                }
            }
        }
    }
}

/// What a badge says.
proof fn lemma_number(v: State, i: int)
    requires inv(v), 0 <= i < SIZE, v.handles[i].live(),
    ensures v.handles[i].number() as int / (SIZE as int) == v.handles[i].serial(), v.handles[i].serial() < v.next,
{
    let h = v.handles[i];
    assert(h.number() == h.serial() * SIZE + i);
    assert((h.serial() * SIZE + i) / (SIZE as int) == h.serial()) by (nonlinear_arith) requires 0 <= i < SIZE, SIZE == 2048, h.serial() >= 0;
}

/// The file server: answer one message after the other. This only ends if nobody can send us
/// anything any more.
pub fn run<D: Device, P: Post>(front: &mut Front<D>, post: &mut P)
    requires old(front).ok(), old(post).ok(), old(post).count() == old(front).clients@.len(),
{
    let mut next = post.receive();
    // For the proof, this ends after 2^64 messages. That takes longer than any machine lasts.
    let mut left = u64::MAX;
    // Everything that we have done so far. `together.rs` says what this means for programs.
    let ghost mut log: Seq<Round<D, P>> = Seq::empty();
    while left > 0
        invariant
            front.ok(), post.ok(), post.count() == front.clients@.len(),
            is_log(log), log.len() > 0 ==> log.last().new == *front,
        decreases left,
    {
        left -= 1;
        let Some(m) = next else { return };
        let ghost (f, p) = (*front, *post);
        let (value, gift) = front.serve(post, &m);
        // This is all that we say, and only to whoever has sent this message.
        assert(is_right(*front, f, *post, p, m, value, gift));
        proof {
            let round = Round { m, value, gift, old: f, new: *front, was: p, now: *post };
            let before = log;
            log = before.push(round);
            assert forall|r: int| 0 < r < log.len() implies (#[trigger] log[r]).old == log[r - 1].new by { if r < before.len() { assert(before[r].old == before[r - 1].new); } }
        }
        // After an error of the disk, we would refuse everything from now on. It is better to look at the disk again, from
        // the beginning: whoever has called us does that, and tells the client.
        if front.server.has_failed() { return; }
        next = post.answer(value, gift);
    }
}

} // verus!
