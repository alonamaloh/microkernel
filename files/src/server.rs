//! What the file server does with a request. What is proved: the badge on a message decides which
//! handle counts, and the answer is exactly what lib.rs says for that. So its theorems are true
//! for this code: by a handle, nobody learns anything about other files, or changes them.
//!
//! The program that uses this, user/src/bin/files.rs, only receives messages, and sends answers.

use alloc::vec::Vec;
use crate::disk::*;
use crate::handles::*;
use crate::store::Problem;
use crate::volume::*;
use crate::{Answer, Request};
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::{entries, is_change, is_plain, is_tree, names_of, part, same_at, serve, serve_by, top, lemma_joined_names, theorem_answers,
    theorem_changes, Place};
use crate::Tree as Files;
use vstd::prelude::*;

verus! {

pub struct Server<D: Device> {
    pub table: Table,
    pub volume: Volume<D>,
    /// The file that each client is writing.
    pub news: Vec<Option<NewFile>>,
}

/// Something that does not come in parts.
pub enum Ask {
    Look,
    Read { from: u64, count: usize },
    Remove,
    MakeFolder,
    /// To this path, seen from the same handle.
    Move { to: Vec<u8> },
}

impl Ask {
    pub open spec fn request(self) -> Request {
        match self {
            Ask::Look => Request::Look,
            Ask::Read { from, count } => Request::Read { from: from as nat, count: count as nat },
            Ask::Remove => Request::Remove,
            Ask::MakeFolder => Request::MakeFolder,
            Ask::Move { to } => Request::Move { to: to@ },
        }
    }
}

impl<D: Device> Server<D> {
    pub open spec fn files(self) -> Files { self.volume.files() }

    pub open spec fn failed(self) -> bool { self.volume.failed() }

    /// All new files are there, and each belongs to one client.
    pub open spec fn news_ok(self) -> bool {
        &&& forall|c: int| 0 <= c < self.news@.len() ==> ((#[trigger] self.news@[c]) matches Some(n) ==> self.volume.has_new(n))
        &&& forall|c: int, d: int| 0 <= c < d < self.news@.len() && (#[trigger] self.news@[c]) is Some && (#[trigger] self.news@[d]) is Some
                ==> self.news@[c]->0.id != self.news@[d]->0.id
    }

    pub open spec fn ok(self) -> bool {
        inv(self.table@) && self.volume.ok() && (!self.failed() ==> self.news_ok())
    }

    /// Nothing has happened to the files, and nobody has got or lost rights.
    pub open spec fn quiet(self, old: Server<D>) -> bool {
        self.ok() && self.table@ == old.table@ && self.volume.quiet(old.volume) && self.news@.len() == old.news@.len()
    }

    /// The files that other clients are writing are still the same.
    pub open spec fn only(self, old: Server<D>, c: int) -> bool {
        self.news@.len() == old.news@.len() && forall|d: int| 0 <= d < old.news@.len() && d != c ==> #[trigger] self.news@[d] == old.news@[d]
    }

    /// THE RIGHT ANSWER for the handle with this badge, and the right files afterwards. If the power
    /// fails at any moment, then the files are the old ones, or these.
    pub open spec fn answers(self, old: Server<D>, badge: u64, path: Seq<u8>, q: Request, r: Result<Reply, Problem>) -> bool {
        &&& self.ok() && self.table@ == old.table@ && goes_on(self.volume.history(), old.volume.history())
        &&& self.news@.len() == old.news@.len()
        &&& old.failed() ==> r == Err::<Reply, _>(Problem::Disk) && self.failed()
        &&& !old.failed() && (forall|i: int| !#[trigger] old.table.is_at(badge, i)) ==>
                self.quiet(old) && if self.failed() { r == Err::<Reply, _>(Problem::Disk) } else { r == Ok::<_, Problem>(Reply::NotAllowed) }
        &&& !old.failed() ==> forall|i: int| #[trigger] old.table.is_at(badge, i) ==> {
                let h = old.table@.handles[i];
                let new = serve_by(old.files(), h, path, q, true);
                &&& always_safe(self.volume.history(), old.volume.history().len() as int, old.files(), new.0)
                &&& r matches Ok(reply) ==> !self.failed() && self.files() == new.0 && reply.answer() == new.1
                &&& r == Err::<Reply, _>(Problem::Full) ==> !self.failed() && self.files() == old.files()
                        && serve_by(old.files(), h, path, q, false) == (old.files(), Answer::Full)
                &&& r matches Err(e) ==> e != Problem::Format && (self.failed() <==> e == Problem::Disk)
            }
    }

    pub fn new(table: Table, volume: Volume<D>, clients: usize) -> (s: Server<D>)
        requires inv(table@), volume.ok(),
        ensures s.ok(), s.table == table, s.volume == volume, s.news@.len() == clients,
    {
        let mut news: Vec<Option<NewFile>> = Vec::new();
        let mut c = 0;
        while c < clients
            invariant c <= clients, news@.len() == c, forall|d: int| 0 <= d < c ==> (#[trigger] news@[d]) is None,
            decreases clients - c,
        {
            news.push(None);
            c += 1;
        }
        Server { table, volume, news }
    }

    pub fn has_failed(&self) -> (r: bool)
        ensures r == self.failed(),
    {
        self.volume.table.store.failed
    }

    /// The complete path, if this handle allows that for such a request.
    fn resolve(&self, i: usize, path: &[u8], is_change: bool, not_itself: bool) -> (r: Option<Path>)
        requires inv(self.table@), i < SIZE, self.table@.handles[i as int].live(),
        ensures ({
            let h = self.table@.handles[i as int];
            let full = join(h.place(), path@);
            let bad = !is_plain(path@) || full.len() > LONGEST || is_change && !h.changes() || names_of(full) == top(h) && not_itself;
            match r { None => bad, Some(p) => !bad && p.ok() && p@ == full }
        }),
    {
        let ghost h = self.table@.handles[i as int];
        proof {
            lemma_joined_names(h.place(), path@);
            assert((names_of(h.place()) + names_of(path@)).len() == names_of(h.place()).len() + names_of(path@).len());
            assert(names_of(path@).len() == 0 ==> names_of(h.place()) + names_of(path@) =~= names_of(h.place()));
        }
        if is_change && !self.table.may_change(i) { return None; }
        if not_itself && split(path).is_none() { return None; }
        if !check_plain(path) { return None; }
        self.table.resolve(i, path)
    }

    /// Requests that need no new file.
    pub fn ask(&mut self, badge: u64, path: &[u8], ask: &Ask) -> (r: Result<Reply, Problem>)
        requires old(self).ok(),
        ensures final(self).answers(*old(self), badge, path@, ask.request(), r), final(self).news == old(self).news,
            ask is Look || ask is Read ==> final(self).quiet(*old(self)),
    {
        proof { lemma_nothing_happened(self.volume); }
        if self.has_failed() { return Err(Problem::Disk); }
        proof { lemma_quiet_is_safe(self.volume, self.volume); }
        let ghost s0 = *self;
        let Some(i) = self.table.find(badge) else { return Ok(Reply::NotAllowed) };
        proof { lemma_one_place(self.table, badge, i as int); }
        let change = match ask { Ask::Remove | Ask::MakeFolder | Ask::Move { .. } => true, _ => false };
        let Some(full) = self.resolve(i, path, change, change) else { return Ok(Reply::NotAllowed) };
        let r = match ask {
            Ask::Look => self.volume.look_at(full.as_slice()),
            Ask::Read { from, count } => self.volume.read_at(full.as_slice(), *from, *count),
            Ask::Remove => self.volume.remove(full.as_slice()),
            Ask::MakeFolder => {
                let is_guest = !self.table.is_for_all(i);
                self.volume.make_folder(full.as_slice(), is_guest)
            }
            Ask::Move { to } => {
                let Some(to) = self.resolve(i, to.as_slice(), true, false) else { return Ok(Reply::NotAllowed) };
                self.volume.move_to(full.as_slice(), to.as_slice())
            }
        };
        proof {
            if !self.failed() {
                assert forall|c: int| 0 <= c < self.news@.len() implies ((#[trigger] self.news@[c]) matches Some(n) ==> self.volume.has_new(n)) by {
                    if let Some(n) = self.news@[c] {
                        assert(s0.volume.has_new(n));
                        if !change { lemma_same_keeps(self.volume, s0.volume, n); }
                    }
                }
            }
        }
        r
    }

    /// What comes after this name in a folder? The specification of `List` has all of them at once.
    pub fn next(&mut self, badge: u64, path: &[u8], after: &Option<Vec<u8>>) -> (r: Result<Result<Option<Found>, Reply>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).quiet(*old(self)), final(self).news == old(self).news,
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            (forall|i: int| !#[trigger] old(self).table.is_at(badge, i)) ==> r is Err || r == Ok::<Result<Option<Found>, _>, Problem>(Err(Reply::NotAllowed)),
            r matches Ok(x) ==> !final(self).failed() && !old(self).failed() && forall|i: int| #[trigger] old(self).table.is_at(badge, i) ==> {
                let answer = serve_by(old(self).files(), old(self).table@.handles[i], path@, Request::List, true).1;
                match x {
                    Ok(x) => answer matches Answer::Entries(e) && is_next_entry(e, crate::tree::wanted(after), found(x)),
                    Err(reply) => reply.answer() == answer,
                }
            },
    {
        proof { lemma_nothing_happened(self.volume); }
        if self.has_failed() { return Err(Problem::Disk); }
        let ghost s0 = *self;
        let Some(i) = self.table.find(badge) else { return Ok(Err(Reply::NotAllowed)) };
        proof { lemma_one_place(self.table, badge, i as int); }
        let Some(full) = self.resolve(i, path, false, false) else { return Ok(Err(Reply::NotAllowed)) };
        let r = self.volume.next_at(full.as_slice(), after);
        proof {
            if !self.failed() {
                assert forall|c: int| 0 <= c < self.news@.len() implies ((#[trigger] self.news@[c]) matches Some(n) ==> self.volume.has_new(n)) by {
                    if let Some(n) = self.news@[c] { assert(s0.volume.has_new(n)); lemma_same_keeps(self.volume, s0.volume, n); }
                }
            }
        }
        r
    }

    // -------------------------------------------------------- Writing

    /// Whatever this client was writing, forget it.
    pub fn forget(&mut self, c: usize) -> (r: Result<(), Problem>)
        requires old(self).ok(), c < old(self).news@.len(),
        ensures
            final(self).quiet(*old(self)), final(self).only(*old(self), c as int),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            final(self).news@[c as int] is None || final(self).news@[c as int] == old(self).news@[c as int],
            r is Ok ==> !final(self).failed() && final(self).news@[c as int] is None,
    {
        proof { lemma_nothing_happened(self.volume); }
        if self.has_failed() { return Err(Problem::Disk); }
        let ghost s0 = *self;
        let mut new: Option<NewFile> = None;
        core::mem::swap(&mut self.news[c], &mut new);
        if let Some(new) = new {
            assert(s0.news@[c as int] == Some(new));
            assert(s0.volume.has_new(new));
            let r = self.volume.clean(new.id);
            proof { lemma_others_kept(*self, s0, c as int, new.id); }
            r?;
        }
        Ok(())
    }

    /// Start with a new file. That needs the right to change something: others must not fill the disk.
    pub fn begin(&mut self, c: usize, badge: u64) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), c < old(self).news@.len(),
        ensures
            final(self).quiet(*old(self)), final(self).only(*old(self), c as int),
            r matches Ok(Reply::Done) ==> !final(self).failed() && (final(self).news@[c as int] matches Some(n) && n.data@.len() == 0),
    {
        proof { lemma_nothing_happened(self.volume); }
        let Some(i) = self.table.find(badge) else { return Ok(Reply::NotAllowed) };
        if !self.table.may_change(i) { return Ok(Reply::NotAllowed); }
        let ghost s0 = *self;
        self.forget(c)?;
        let ghost s1 = *self;
        let r = self.volume.begin(!self.table.is_for_all(i));
        proof {
            if !s0.failed() { lemma_quiet_joined(self.volume, s1.volume, s0.volume); }
            lemma_others_kept(*self, s1, c as int, s1.volume.next);
        }
        let new = r?;
        self.news[c] = Some(new);
        proof {
            assert forall|d: int| 0 <= d < self.news@.len() && d != c implies ((#[trigger] self.news@[d]) matches Some(n) ==>
                self.volume.has_new(n) && n.id != new.id) by
            {
                assert(self.news@[d] == s1.news@[d]);
                if let Some(n) = s1.news@[d] { assert(s1.volume.has_new(n)); }
            }
        }
        Ok(Reply::Done)
    }

    pub fn append(&mut self, c: usize, badge: u64, more: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), c < old(self).news@.len(),
        ensures
            final(self).quiet(*old(self)), final(self).only(*old(self), c as int),
            r matches Ok(Reply::Done) ==> !final(self).failed() && old(self).news@[c as int] is Some
                && (final(self).news@[c as int] matches Some(n) && n.data@ == old(self).news@[c as int]->0.data@ + more@),
    {
        proof { lemma_nothing_happened(self.volume); }
        if self.has_failed() { return Err(Problem::Disk); }
        // Only whoever has a handle for the whole disk can use all of it. So no program can fill it.
        let is_guest = match self.table.find(badge) { Some(i) => !self.table.is_for_all(i), None => true };
        let ghost s0 = *self;
        let mut new: Option<NewFile> = None;
        core::mem::swap(&mut self.news[c], &mut new);
        let Some(mut new) = new else { return Ok(Reply::NotAllowed) };
        assert(s0.news@[c as int] == Some(new));
        assert(s0.volume.has_new(new));
        let r = self.volume.append(&mut new, more, is_guest);
        proof { lemma_others_kept(*self, s0, c as int, new.id); }
        let ghost s1 = *self;
        self.news[c] = Some(new);
        proof {
            if !self.failed() {
                assert forall|d: int| 0 <= d < self.news@.len() implies ((#[trigger] self.news@[d]) matches Some(n) ==>
                    self.volume.has_new(n) && (d != c ==> n.id != new.id)) by
                { if d != c { assert(self.news@[d] == s1.news@[d]); assert(self.news@[d] == s0.news@[d]); } }
            }
        }
        r?;
        Ok(Reply::Done)
    }

    /// Give the new file its name. Whatever the answer is, there is no new file afterwards.
    pub fn finish(&mut self, c: usize, badge: u64, path: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), c < old(self).news@.len(),
        ensures final(self).only(*old(self), c as int), match old(self).news@[c as int] {
            Some(n) => final(self).answers(*old(self), badge, path@, Request::Write { data: n.data@ }, r),
            None => final(self).quiet(*old(self)) && (r == Ok::<_, Problem>(Reply::NotAllowed) || r is Err),
        },
    {
        proof { lemma_nothing_happened(self.volume); }
        if self.has_failed() { return Err(Problem::Disk); }
        proof { lemma_quiet_is_safe(self.volume, self.volume); }
        let ghost s0 = *self;
        if self.news[c].is_none() { return Ok(Reply::NotAllowed); }
        let Some(i) = self.table.find(badge) else { return self.refuse(c) };
        proof { lemma_one_place(self.table, badge, i as int); }
        let Some(full) = self.resolve(i, path, true, false) else { return self.refuse(c) };
        let mut new: Option<NewFile> = None;
        core::mem::swap(&mut self.news[c], &mut new);
        let Some(new) = new else { return Ok(Reply::NotAllowed) };
        assert(s0.news@[c as int] == Some(new));
        assert(s0.volume.has_new(new));
        let r = self.volume.finish_or_forget(&new, full.as_slice());
        proof { lemma_others_kept(*self, s0, c as int, new.id); }
        r
    }

    fn refuse(&mut self, c: usize) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(), c < old(self).news@.len(),
        ensures
            final(self).quiet(*old(self)), final(self).only(*old(self), c as int),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && x == Reply::NotAllowed,
            forall|f: Files| #[trigger] always_safe(final(self).volume.history(), old(self).volume.history().len() as int, old(self).files(), f),
    {
        let r = self.forget(c);
        proof { lemma_quiet_is_safe(self.volume, old(self).volume); }
        match r { Ok(()) => Ok(Reply::NotAllowed), Err(_) => Err(Problem::Disk) }
    }
}

// -------------------------------------------------------------------- Proofs

/// A badge belongs to one handle.
pub proof fn lemma_one_place(t: Table, badge: u64, i: int)
    requires inv(t@), t.is_at(badge, i),
    ensures forall|j: int| #[trigger] t.is_at(badge, j) ==> j == i,
{
    assert forall|j: int| #[trigger] t.is_at(badge, j) implies j == i by {
        let (a, b) = (t@.handles[i], t@.handles[j]);
        assert(a.number() == a.serial() * SIZE + i && b.number() == b.serial() * SIZE + j);
        assert(i == j) by (nonlinear_arith)
            requires a.serial() * SIZE + i == b.serial() * SIZE + j, 0 <= i < SIZE, 0 <= j < SIZE;
    }
}

proof fn lemma_same_keeps<D: Device>(new: Volume<D>, old: Volume<D>, n: NewFile)
    requires new.same(old), !new.failed(), old.has_new(n),
    ensures new.has_new(n),
{
}

/// The others keep their new files, if client `c` had this one, or nobody.
proof fn lemma_others_kept<D: Device>(new: Server<D>, old: Server<D>, c: int, id: u64)
    requires
        old.ok(), !old.failed(), new.volume.keeps(old.volume, id), new.news@.len() == old.news@.len(), 0 <= c < old.news@.len(),
        new.news@[c] is None, forall|d: int| 0 <= d < old.news@.len() && d != c ==> new.news@[d] == #[trigger] old.news@[d],
        old.news@[c] matches Some(n) ==> n.id == id, old.news@[c] is None ==> id >= old.volume.next || true,
        old.news@[c] is None ==> forall|d: int| 0 <= d < old.news@.len() ==> ((#[trigger] old.news@[d]) matches Some(n) ==> n.id != id),
    ensures !new.failed() ==> new.news_ok(),
{
    if !new.failed() {
        assert forall|d: int| 0 <= d < new.news@.len() implies ((#[trigger] new.news@[d]) matches Some(n) ==> new.volume.has_new(n)) by {
            if d != c {
                assert(new.news@[d] == old.news@[d]);
                if let Some(n) = old.news@[d] {
                    assert(old.volume.has_new(n));
                    if old.news@[c] is Some { assert(n.id != id); }
                }
            }
        }
        assert forall|d: int, e: int| 0 <= d < e < new.news@.len() && (#[trigger] new.news@[d]) is Some && (#[trigger] new.news@[e]) is Some
            implies new.news@[d]->0.id != new.news@[e]->0.id
        by { assert(new.news@[d] == old.news@[d] && new.news@[e] == old.news@[e]); }
    }
}

} // verus!
