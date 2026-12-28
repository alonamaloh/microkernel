//! What a file system is, and what somebody with a handle can learn and change: this file only
//! has the specification, with theorems about it. The code is growing from the other end:
//! `disk` says what we rely on, `store` changes blocks on a disk so that a power failure does no
//! harm, and `node` and `tree` make a large sorted table of that. See DESIGN.md for what is still
//! missing in between.
//!
//! What is proved: whoever has a handle for a folder or a file gets answers that depend only on
//! what is in there, and changes nothing else. There are two exceptions, which `Hint` lists.
//!
//! Read it in this order:
//!   1. Names      from the bytes of a path to a list of names
//!   2. Files      the tree of folders and files, and what one can do with it
//!   3. Handles    the same by a handle, and the theorems
//!   4. Proofs
#![allow(unused_attributes)] // `handles` is a library by itself too
// An ordinary build leaves out everything that is only for the proofs.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports, unused_variables, dead_code, unused_mut, unused_parens, unused_braces))]
#![no_std]

extern crate alloc;

use vstd::prelude::*;

/// For programs that are not verified, and still have to say something for the proofs.
pub use vstd::prelude::Ghost;

#[path = "../../handles/src/lib.rs"]
pub mod handles;
pub mod disk;
pub mod driver;
pub mod cache;
pub mod node;
pub mod store;
pub mod tree;
pub mod volume;
pub mod server;
pub mod front;
pub mod calls; // what we rely on
pub mod mail;
pub mod whole;
pub mod launch;
pub mod contract; // proofs only: what the kernel promises
pub mod together; // proofs only: the kernel and the file server

verus! {

use crate::handles::*;

// --------------------------------------------------------------- 1. Names

pub type Name = Seq<u8>;

/// Where something is: the names of all folders on the way, and then its own.
pub type Place = Seq<Name>;

/// What comes after the last slash.
pub open spec fn last_name(path: Seq<u8>) -> Name
    decreases path.len(),
{
    if path.len() == 0 || path.last() == SLASH { seq![] } else { last_name(path.drop_last()).push(path.last()) }
}

/// The names before the last slash. Several slashes together are like one.
pub open spec fn names_before(path: Seq<u8>) -> Place
    decreases path.len(), 0nat,
{
    if path.len() == 0 { seq![] }
    else if path.last() == SLASH { names_of(path.drop_last()) }
    else { names_before(path.drop_last()) }
}

pub open spec fn names_of(path: Seq<u8>) -> Place
    decreases path.len(), 1nat,
{
    if last_name(path).len() == 0 { names_before(path) } else { names_before(path).push(last_name(path)) }
}

pub const LONGEST_NAME: usize = 255;

/// Is `p` the same as `top`, or somewhere in it?
pub open spec fn is_in(top: Place, p: Place) -> bool {
    top.len() <= p.len() && p.subrange(0, top.len() as int) == top
}

// --------------------------------------------------------------- 2. Files

pub ghost enum Node {
    Folder,
    File(Seq<u8>),
}

/// Everything on the disk: finitely many things. The empty place is the folder that has all others in it.
pub type Tree = Map<Place, Node>;

/// Everything is in a folder.
pub open spec fn is_tree(t: Tree) -> bool {
    &&& t.contains_key(seq![]) && t[seq![]] is Folder
    &&& forall|p: Place| #[trigger] t.contains_key(p) && p.len() > 0 ==> is_folder(t, p.drop_last())
}

pub open spec fn is_folder(t: Tree, p: Place) -> bool { t.contains_key(p) && t[p] is Folder }

pub ghost enum Request {
    /// What is there: a folder, or a file, and how long is it?
    Look,
    /// So many bytes of a file, from this one on.
    Read { from: nat, count: nat },
    /// What is in a folder?
    List,
    /// Make this the contents of a file, all at once. It need not be there before.
    Write { data: Seq<u8> },
    /// Delete a file, or a folder with nothing in it.
    Remove,
    MakeFolder,
}

/// What one can see of something without opening it. `None` for a folder, or the length.
pub type Outside = Option<nat>;

pub open spec fn outside(n: Node) -> Outside {
    match n { Node::Folder => None, Node::File(data) => Some(data.len()) }
}

pub ghost enum Answer {
    Done,
    Is(Outside),
    Data(Seq<u8>),
    Entries(IMap<Name, Outside>),
    NotFound,
    /// Names have at most 255 bytes.
    BadName,
    /// A folder instead of a file, the other way round, or a folder that is not empty.
    WrongKind,
    /// There is no room on the disk.
    Full,
    NotAllowed,
}

/// Something directly in this folder.
pub open spec fn entries(t: Tree, p: Place) -> IMap<Name, Outside> {
    IMap::new(|n: Name| t.contains_key(p.push(n)), |n: Name| outside(t[p.push(n)]))
}

pub open spec fn is_empty(t: Tree, p: Place) -> bool { forall|n: Name| !#[trigger] t.contains_key(p.push(n)) }

pub open spec fn is_change(r: Request) -> bool { r is Write || r is Remove || r is MakeFolder }

pub open spec fn part_of(data: Seq<u8>, from: nat, count: nat) -> Seq<u8> {
    let start = if from <= data.len() { from as int } else { data.len() as int };
    let end = if start + count <= data.len() { start + count } else { data.len() as int };
    data.subrange(start, end)
}

/// The files afterwards, and the answer. A request happens completely, or not at all.
pub open spec fn serve(t: Tree, p: Place, r: Request, has_room: bool) -> (Tree, Answer) {
    if !is_change(r) {
        (t, if !t.contains_key(p) { Answer::NotFound } else {
            match (r, t[p]) {
                (Request::Look, n) => Answer::Is(outside(n)),
                (Request::Read { from, count }, Node::File(data)) => Answer::Data(part_of(data, from, count)),
                (Request::List, Node::Folder) => Answer::Entries(entries(t, p)),
                _ => Answer::WrongKind,
            }
        })
    } else if p.len() == 0 {
        (t, Answer::WrongKind)
    } else if !is_folder(t, p.drop_last()) {
        (t, Answer::NotFound)
    } else {
        match r {
            Request::Write { data } =>
                if is_folder(t, p) { (t, Answer::WrongKind) }
                else if p.last().len() > LONGEST_NAME { (t, Answer::BadName) }
                else if !has_room { (t, Answer::Full) }
                else { (t.insert(p, Node::File(data)), Answer::Done) },
            Request::MakeFolder =>
                if t.contains_key(p) { (t, Answer::WrongKind) }
                else if p.last().len() > LONGEST_NAME { (t, Answer::BadName) }
                else if !has_room { (t, Answer::Full) }
                else { (t.insert(p, Node::Folder), Answer::Done) },
            _ =>
                if !t.contains_key(p) { (t, Answer::NotFound) }
                else if is_folder(t, p) && !is_empty(t, p) { (t, Answer::WrongKind) }
                else if !has_room { (t, Answer::Full) }
                else { (t.remove(p), Answer::Done) },
        }
    }
}

// ------------------------------------------------------------- 3. Handles

/// What a handle stands for.
pub open spec fn top(h: Handle) -> Place { names_of(h.place()) }

/// All files that a handle is about, and nothing else.
pub open spec fn part(t: Tree, top: Place) -> Tree {
    Map::new(t.dom().filter(|p: Place| is_in(top, p)), |p: Place| t[p])
}

/// All that somebody can learn about the rest.
pub ghost struct Hint {
    /// Is there a place for what the handle stands for, so that one could make it?
    pub has_folder: bool,
    /// Is there enough room on the disk for this request?
    pub has_room: bool,
}

pub open spec fn hint(t: Tree, top: Place, has_room: bool) -> Hint {
    Hint { has_folder: top.len() > 0 && is_folder(t, top.drop_last()), has_room }
}

/// Somebody asks for `path`, seen from handle `h`.
pub open spec fn serve_by(t: Tree, h: Handle, path: Seq<u8>, r: Request, has_room: bool) -> (Tree, Answer) {
    let full = join(h.place(), path);
    // Nobody can take away what their own handle stands for.
    let is_itself = names_of(full) == top(h);
    if !is_plain(path) || full.len() > LONGEST || is_change(r) && !h.changes() || is_itself && (r is Remove || r is MakeFolder) {
        (t, Answer::NotAllowed)
    } else {
        serve(t, names_of(full), r, has_room)
    }
}

/// At this place, both disks have the same, or both have nothing.
pub open spec fn same_at(t: Tree, u: Tree, p: Place) -> bool {
    (t.contains_key(p) <==> u.contains_key(p)) && (t.contains_key(p) ==> t[p] == u[p])
}

/// NOTHING ELSE CHANGES. Whatever somebody asks for by handle `i`, all that is outside of any
/// handle `a` that this one was made from stays as it is. If one of these does not allow changes,
/// then everything does.
pub proof fn theorem_changes(v: State, i: int, a: int, t: Tree, path: Seq<u8>, r: Request, has_room: bool)
    requires inv(v), 0 <= i < SIZE, v.handles[i].live(), is_from(v, i, a), is_tree(t),
    ensures ({
        let after = serve_by(t, v.handles[i], path, r, has_room).0;
        &&& is_tree(after)
        &&& !v.handles[a].changes() ==> after == t
        &&& forall|p: Place| !is_in(top(v.handles[a]), p) ==>
                #[trigger] same_at(after, t, p)
    }),
{
    let (h, full) = (v.handles[i], join(v.handles[i].place(), path));
    lemma_join(h.place(), path);
    theorem_never_wider(v, i, a, full);
    lemma_names_within(v.handles[a].place(), full);
    lemma_serve_keeps_tree(t, names_of(full), r, has_room);
}

/// NOBODY LEARNS ANYTHING ELSE. Take any two disks that are the same in what handle `a` stands
/// for. Then nobody can tell them apart by a handle made from that, now or later: the answers are
/// the same, and that part is still the same afterwards.
pub proof fn theorem_answers(v: State, i: int, a: int, t: Tree, u: Tree, path: Seq<u8>, r: Request, has_room: bool)
    requires
        inv(v), 0 <= i < SIZE, v.handles[i].live(), is_from(v, i, a), is_tree(t), is_tree(u),
        part(t, top(v.handles[a])) == part(u, top(v.handles[a])),
        hint(t, top(v.handles[a]), has_room) == hint(u, top(v.handles[a]), has_room),
    ensures ({
        let (t2, answer) = serve_by(t, v.handles[i], path, r, has_room);
        let (u2, answer2) = serve_by(u, v.handles[i], path, r, has_room);
        &&& answer == answer2
        &&& part(t2, top(v.handles[a])) == part(u2, top(v.handles[a]))
        &&& hint(t2, top(v.handles[a]), has_room) == hint(u2, top(v.handles[a]), has_room)
    }),
{
    let (h, full) = (v.handles[i], join(v.handles[i].place(), path));
    lemma_join(h.place(), path);
    theorem_never_wider(v, i, a, full);
    lemma_names_within(v.handles[a].place(), full);
    lemma_same_answers(t, u, top(v.handles[a]), names_of(full), r, has_room);
}

/// NOBODY ELSE INTERFERES. If two handles stand for things that have nothing to do with each
/// other, then nothing that happens by one changes what the other is about.
pub proof fn theorem_apart(v: State, i: int, j: int, t: Tree, path: Seq<u8>, r: Request, has_room: bool)
    requires
        inv(v), 0 <= i < SIZE, v.handles[i].live(), is_tree(t),
        !is_in(top(v.handles[i]), top(v.handles[j])), !is_in(top(v.handles[j]), top(v.handles[i])),
    ensures part(serve_by(t, v.handles[i], path, r, has_room).0, top(v.handles[j])) == part(t, top(v.handles[j])),
{
    let (one, other) = (top(v.handles[i]), top(v.handles[j]));
    let after = serve_by(t, v.handles[i], path, r, has_room).0;
    theorem_changes(v, i, i, t, path, r, has_room);
    assert forall|p: Place| is_in(other, p) implies !is_in(one, p) by {
        if is_in(one, p) {
            if one.len() <= other.len() {
                assert(other.subrange(0, one.len() as int) =~= p.subrange(0, one.len() as int));
            } else {
                assert(one.subrange(0, other.len() as int) =~= p.subrange(0, other.len() as int));
            }
        }
    }
    assert(part(after, other) =~= part(t, other)) by {
        assert forall|p: Place| is_in(other, p) implies #[trigger] same_at(after, t, p) by {}
        lemma_same_part(after, t, other);
    }
}

// -------------------------------------------------------------- 4. Proofs

/// Seen from a handle, names are added to its own.
pub proof fn lemma_joined_names(place: Seq<u8>, path: Seq<u8>)
    ensures names_of(join(place, path)) == names_of(place) + names_of(path),
{
    if place.len() == 0 {
        assert(names_of(place) =~= seq![]);
        assert(names_of(place) + names_of(path) =~= names_of(path));
    } else if path.len() == 0 {
        assert(names_of(path) =~= seq![]);
        assert(names_of(place) + names_of(path) =~= names_of(place));
    } else {
        lemma_names_after_slash(place, path);
        assert(names_of(place) + names_before(path).push(last_name(path)) =~= (names_of(place) + names_before(path)).push(last_name(path)));
    }
}

/// A path begins with the path of its handle.
proof fn lemma_join(place: Seq<u8>, path: Seq<u8>)
    ensures within(place, join(place, path)),
{
    if place.len() > 0 && path.len() > 0 {
        let full = join(place, path);
        assert(full.subrange(0, place.len() as int) =~= place);
        assert(full[place.len() as int] == SLASH);
    }
}

/// Names before a slash do not depend on what comes after it.
proof fn lemma_names_after_slash(p: Seq<u8>, rest: Seq<u8>)
    ensures
        last_name(p.push(SLASH) + rest) == last_name(rest),
        names_before(p.push(SLASH) + rest) == names_of(p) + names_before(rest),
    decreases rest.len(),
{
    let q = p.push(SLASH) + rest;
    if rest.len() == 0 {
        assert(q =~= p.push(SLASH));
        assert(q.drop_last() =~= p);
        assert(names_before(q) =~= names_of(p) + names_before(rest));
    } else {
        let before = rest.drop_last();
        assert(q.drop_last() =~= p.push(SLASH) + before);
        assert(q.last() == rest.last());
        lemma_names_after_slash(p, before);
        if rest.last() == SLASH {
            assert(names_of(q.drop_last()) =~= names_of(p) + names_of(before));
        }
    }
}

/// From bytes to names: what is within a path by its bytes is in the same folder.
pub proof fn lemma_names_within(p: Seq<u8>, q: Seq<u8>)
    requires within(p, q),
    ensures is_in(names_of(p), names_of(q)),
{
    let (a, b) = (names_of(p), names_of(q));
    if p.len() == 0 {
        assert(a =~= seq![]);
        assert(b.subrange(0, 0) =~= a);
    } else if q == p {
        assert(b.subrange(0, a.len() as int) =~= a);
    } else {
        let rest = q.subrange(p.len() as int + 1, q.len() as int);
        assert(q =~= p.push(SLASH) + rest) by {
            assert(forall|i: int| 0 <= i < p.len() ==> q.subrange(0, p.len() as int)[i] == q[i]);
        }
        lemma_names_after_slash(p, rest);
        assert(b =~= a + names_of(rest));
        assert(b.subrange(0, a.len() as int) =~= a);
    }
}

/// Two disks with the same part have the same at every place there.
pub proof fn lemma_part_at(t: Tree, u: Tree, top: Place, q: Place)
    requires part(t, top) == part(u, top), is_in(top, q),
    ensures same_at(t, u, q),
{
    assert(part(t, top).contains_key(q) == t.contains_key(q));
    assert(part(u, top).contains_key(q) == u.contains_key(q));
    if t.contains_key(q) {
        assert(part(t, top)[q] == t[q]);
        assert(part(u, top)[q] == u[q]);
    }
}

pub proof fn lemma_same_part(t: Tree, u: Tree, top: Place)
    requires forall|p: Place| is_in(top, p) ==> #[trigger] same_at(t, u, p),
    ensures part(t, top) == part(u, top),
{
    assert forall|p: Place| part(t, top).contains_key(p) <==> part(u, top).contains_key(p) by {
        if is_in(top, p) { assert(same_at(t, u, p)); }
    }
    assert forall|p: Place| part(t, top).contains_key(p) implies part(t, top)[p] == part(u, top)[p] by {
        assert(same_at(t, u, p));
    }
    assert(part(t, top) =~= part(u, top));
}

pub proof fn lemma_serve_keeps_tree(t: Tree, p: Place, r: Request, has_room: bool)
    requires is_tree(t),
    ensures
        is_tree(serve(t, p, r, has_room).0),
        forall|q: Place| q != p ==> #[trigger] same_at(serve(t, p, r, has_room).0, t, q),
{
    let after = serve(t, p, r, has_room).0;
    if after != t {
        assert forall|q: Place| #[trigger] after.contains_key(q) && q.len() > 0 implies
            is_folder(after, q.drop_last())
        by {
            if q != p { assert(t.contains_key(q)); }
            assert(is_folder(t, q.drop_last()));
            if q.drop_last() == p {
                // Then `p` had something in it.
                assert(p.push(q.last()) =~= q);
                assert(!is_empty(t, p));
            }
        }
    }
}

proof fn lemma_same_answers(t: Tree, u: Tree, top: Place, p: Place, r: Request, has_room: bool)
    requires
        is_tree(t), is_tree(u), is_in(top, p), part(t, top) == part(u, top),
        hint(t, top, has_room) == hint(u, top, has_room),
    ensures ({
        let (t2, answer) = serve(t, p, r, has_room);
        let (u2, answer2) = serve(u, p, r, has_room);
        &&& answer == answer2
        &&& part(t2, top) == part(u2, top)
        &&& hint(t2, top, has_room) == hint(u2, top, has_room)
    }),
{
    assert forall|q: Place| is_in(top, q) implies #[trigger] same_at(t, u, q) by {
        assert(part(t, top).contains_key(q) == t.contains_key(q));
        assert(part(u, top).contains_key(q) == u.contains_key(q));
        if t.contains_key(q) {
            assert(part(t, top)[q] == t[q]);
            assert(part(u, top)[q] == u[q]);
        }
    }
    assert(same_at(t, u, p));
    assert forall|n: Name| is_in(top, #[trigger] p.push(n)) by {
        assert(p.push(n).subrange(0, top.len() as int) =~= p.subrange(0, top.len() as int));
    }
    assert(forall|n: Name| same_at(t, u, #[trigger] p.push(n)));
    assert(entries(t, p) =~= entries(u, p));
    assert(is_empty(t, p) == is_empty(u, p));
    if p.len() > 0 {
        if p.len() == top.len() {
            assert(p =~= top);
        } else {
            assert(p.drop_last().subrange(0, top.len() as int) =~= p.subrange(0, top.len() as int));
        }
        assert(is_in(top, p.drop_last()) ==> same_at(t, u, p.drop_last()));
        assert(is_folder(t, p.drop_last()) == is_folder(u, p.drop_last()));
    }
    let (t2, u2) = (serve(t, p, r, has_room).0, serve(u, p, r, has_room).0);
    assert forall|q: Place| is_in(top, q) implies #[trigger] same_at(t2, u2, q) by { assert(same_at(t, u, q)); }
    lemma_same_part(t2, u2, top);
    if top.len() > 0 {
        assert(!is_in(top, top.drop_last()));
    }
}

} // verus!
