//! Folders and files, in the table that `tree` keeps on the disk. What is proved: this does exactly
//! what the specification in lib.rs says, and after a power failure, exactly the files from before
//! the last change are there, or those from after it.
//!
//! Every folder and every file has a number, which is never used again. The table has
//!   - for each thing in a folder: what it is, its number, and its length
//!   - for each piece of 1 KB of a file: the contents
//!   - for each number that belongs to nothing: a note, so that we remove its pieces some time
//!
//! Read it in this order:
//!   1. Keys       and why they never get mixed up
//!   2. Meaning    which files a table stands for
//!   3. Lemmas     about changes
//!   4. Disks      what is there after a power failure
//!   5. Code

use alloc::vec::Vec;
use crate::disk::*;
use crate::node::*;
use crate::store::*;
use crate::tree::*;
use crate::{Answer, Name, Node, Outside, Place, Request, LONGEST_NAME};
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::{entries, is_change, is_empty, is_folder, is_in, is_tree, place_after, place_before, relocated, lemma_in_folder, lemma_moved_names,
    lemma_relocated, lemma_way_there, last_name, names_before, names_of, outside, part_of, serve};
use crate::handles::SLASH;
use crate::tree::Tree as Blocks;
use crate::Tree as Files;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- 1. Keys

/// A number as bytes.
pub open spec fn le(n: u64) -> Seq<u8> {
    seq![n as u8, (n >> 8) as u8, (n >> 16) as u8, (n >> 24) as u8, (n >> 32) as u8, (n >> 40) as u8,
        (n >> 48) as u8, (n >> 56) as u8]
}

/// The other way round, so that the table has the pieces of a file in their order.
pub open spec fn be(n: u64) -> Seq<u8> {
    seq![(n >> 56) as u8, (n >> 48) as u8, (n >> 40) as u8, (n >> 32) as u8, (n >> 24) as u8, (n >> 16) as u8, (n >> 8) as u8, n as u8]
}

/// What all entries of a folder begin with, and all pieces of a file.
pub open spec fn folder_prefix(id: u64) -> Key { seq![1u8] + le(id) }
pub open spec fn file_prefix(id: u64) -> Key { seq![2u8] + le(id) }

#[verifier::opaque]
pub open spec fn entry_key(folder: u64, name: Name) -> Key { folder_prefix(folder) + name }

#[verifier::opaque]
pub open spec fn piece_key(id: u64, i: u64) -> Key { file_prefix(id) + be(i) }

#[verifier::opaque]
pub open spec fn note_key(id: u64) -> Key { seq![3u8] + le(id) }

pub open spec fn starts_with(k: Key, p: Key) -> bool { k.len() >= p.len() && k.take(p.len() as int) == p }

proof fn lemma_be(n: u64, m: u64)
    ensures be(n).len() == 8, be(n) == be(m) ==> n == m,
{
    lemma_le(n, m);
    if be(n) == be(m) {
        assert forall|k: int| 0 <= k < 8 implies le(n)[k] == le(m)[k] by { assert(be(n)[7 - k] == be(m)[7 - k]); }
        assert(le(n) =~= le(m));
    }
}

pub proof fn lemma_le(n: u64, m: u64)
    ensures le(n).len() == 8, word(le(n), 0) == n, le(n) == le(m) ==> n == m,
{
    assert(n == (n as u8) as u64 | (((n >> 8) as u8) as u64) << 8 | (((n >> 16) as u8) as u64) << 16
        | (((n >> 24) as u8) as u64) << 24 | (((n >> 32) as u8) as u64) << 32 | (((n >> 40) as u8) as u64) << 40
        | (((n >> 48) as u8) as u64) << 48 | (((n >> 56) as u8) as u64) << 56) by (bit_vector);
    assert(m == (m as u8) as u64 | (((m >> 8) as u8) as u64) << 8 | (((m >> 16) as u8) as u64) << 16
        | (((m >> 24) as u8) as u64) << 24 | (((m >> 32) as u8) as u64) << 32 | (((m >> 40) as u8) as u64) << 40
        | (((m >> 48) as u8) as u64) << 48 | (((m >> 56) as u8) as u64) << 56) by (bit_vector);
    assert(word(le(n), 0) == n);
    assert(word(le(m), 0) == m);
}

/// The first byte says what it is, and the next 8 are the number.
proof fn lemma_prefix(kind: u8, id: u64, rest: Seq<u8>)
    ensures ({
        let k = seq![kind] + le(id) + rest;
        &&& k.len() == 9 + rest.len() && k[0] == kind && k.subrange(1, 9) == le(id) && k.skip(9) == rest
        &&& k.take(9) == seq![kind] + le(id)
    }),
{
    let k = seq![kind] + le(id) + rest;
    assert(k.subrange(1, 9) =~= le(id));
    assert(k.skip(9) =~= rest);
    assert(k.take(9) =~= seq![kind] + le(id));
}

/// Different things have different keys.
proof fn lemma_keys()
    ensures
        forall|f: u64, n: Name, g: u64, m: Name| #[trigger] entry_key(f, n) == #[trigger] entry_key(g, m) ==> f == g && n == m,
        forall|f: u64, i: u64, g: u64, j: u64| #[trigger] piece_key(f, i) == #[trigger] piece_key(g, j) ==> f == g && i == j,
        forall|f: u64, g: u64| #[trigger] note_key(f) == #[trigger] note_key(g) ==> f == g,
        forall|f: u64, n: Name, g: u64, i: u64| #[trigger] entry_key(f, n) != #[trigger] piece_key(g, i),
        forall|f: u64, n: Name, g: u64| #[trigger] entry_key(f, n) != #[trigger] note_key(g),
        forall|f: u64, i: u64, g: u64| #[trigger] piece_key(f, i) != #[trigger] note_key(g),
{
    reveal(entry_key);
    reveal(piece_key);
    reveal(note_key);
    assert forall|f: u64, n: Name, g: u64, m: Name| #[trigger] entry_key(f, n) == #[trigger] entry_key(g, m) implies f == g && n == m by {
        lemma_prefix(1, f, n); lemma_prefix(1, g, m); lemma_le(f, g);
    }
    assert forall|f: u64, i: u64, g: u64, j: u64| #[trigger] piece_key(f, i) == #[trigger] piece_key(g, j) implies f == g && i == j by {
        lemma_prefix(2, f, be(i)); lemma_prefix(2, g, be(j)); lemma_le(f, g); lemma_be(i, j);
    }
    assert forall|f: u64, g: u64| #[trigger] note_key(f) == #[trigger] note_key(g) implies f == g by {
        lemma_prefix(3, f, seq![]); lemma_prefix(3, g, seq![]); lemma_le(f, g);
        assert(note_key(f) =~= seq![3u8] + le(f) + seq![]);
        assert(note_key(g) =~= seq![3u8] + le(g) + seq![]);
    }
    assert forall|f: u64, n: Name, g: u64, i: u64| #[trigger] entry_key(f, n) != #[trigger] piece_key(g, i) by {
        assert(entry_key(f, n)[0] == 1 && piece_key(g, i)[0] == 2);
    }
    assert forall|f: u64, n: Name, g: u64| #[trigger] entry_key(f, n) != #[trigger] note_key(g) by {
        assert(entry_key(f, n)[0] == 1 && note_key(g)[0] == 3);
    }
    assert forall|f: u64, i: u64, g: u64| #[trigger] piece_key(f, i) != #[trigger] note_key(g) by {
        assert(piece_key(f, i)[0] == 2 && note_key(g)[0] == 3);
    }
}

/// Which keys begin with the prefix of a file?
proof fn lemma_file_prefix(id: u64, k: Key)
    requires starts_with(k, file_prefix(id)),
    ensures
        forall|f: u64, n: Name| k != #[trigger] entry_key(f, n), forall|g: u64| k != #[trigger] note_key(g),
        forall|g: u64, i: u64| k == #[trigger] piece_key(g, i) ==> g == id,
{
    reveal(entry_key);
    reveal(piece_key);
    reveal(note_key);
    assert(k[0] == k.take(9)[0]);
    assert(k[0] == 2);
    assert forall|f: u64, n: Name| k != #[trigger] entry_key(f, n) by { assert(entry_key(f, n)[0] == 1); }
    assert forall|g: u64| k != #[trigger] note_key(g) by { assert(note_key(g)[0] == 3); }
    assert forall|g: u64, i: u64| k == #[trigger] piece_key(g, i) implies g == id by {
        lemma_prefix(2, g, be(i));
        lemma_prefix(2, id, seq![]);
        assert(file_prefix(id) =~= seq![2u8] + le(id) + seq![]);
        assert(file_prefix(id).subrange(1, 9) =~= file_prefix(g).subrange(1, 9));
        assert(file_prefix(g) =~= seq![2u8] + le(g) + seq![]);
        lemma_prefix(2, g, seq![]);
        lemma_le(g, id);
    }
}

// ------------------------------------------------------------- 2. Meaning

/// What a table has.
pub type Look = spec_fn(Key) -> Option<Value>;

pub open spec fn put(t: Look, k: Key, v: Option<Value>) -> Look { |x: Key| if x == k { v } else { t(x) } }

/// A folder or a file.
#[derive(Clone, Copy)]
pub struct Item {
    pub is_folder: bool,
    pub id: u64,
    /// Of a file, in bytes.
    pub size: u64,
}

/// What the table has about it.
pub open spec fn item_in(v: Value) -> Option<Item> {
    if v.len() == 17 { Some(Item { is_folder: v[16] == 1, id: word(v, 0), size: word(v, 8) }) } else { None }
}

pub const PIECE_SIZE: usize = 1000;

/// How many bytes piece `i` has.
pub open spec fn piece_len(size: int, i: int) -> int {
    if size - 1000 * i >= 1000 { 1000 } else { size - 1000 * i }
}

/// Are all pieces there?
pub open spec fn has_pieces(t: Look, id: u64, size: u64) -> bool {
    forall|i: u64| 1000 * i < size ==> (#[trigger] t(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int))
}

pub open spec fn contents(t: Look, id: u64, size: u64) -> Seq<u8> {
    Seq::new(size as nat, |j: int| t(piece_key(id, (j / 1000) as u64))->0[j % 1000])
}

/// Which item is at which place? This is what a table is about.
pub type Items = Map<Place, Item>;

pub open spec fn good_name(n: Name) -> bool { 0 < n.len() <= LONGEST_NAME }

/// What the entry for this item says is right, and it is in a folder.
#[verifier::opaque]
pub open spec fn entry_ok(t: Look, ids: Items, p: Place) -> bool {
    let up = p.drop_last();
    &&& ids.contains_key(up) && ids[up].is_folder && good_name(p.last())
    &&& t(entry_key(ids[up].id, p.last())) matches Some(v) && item_in(v) == Some(ids[p])
}

pub open spec fn no_piece_lost(t: Look, ids: Items) -> bool {
    forall|id: u64, i: u64| (#[trigger] t(piece_key(id, i))) is Some ==> t(note_key(id)) is Some || is_file(ids, id)
}

pub open spec fn is_file(ids: Items, id: u64) -> bool { exists|p: Place| #[trigger] ids.contains_key(p) && !ids[p].is_folder && ids[p].id == id }

/// Is everything in order? All numbers so far are less than `next`.
pub open spec fn good(t: Look, ids: Items, next: u64) -> bool {
    &&& ids.contains_key(seq![]) && ids[seq![]] == (Item { is_folder: true, id: 0, size: 0 })
    &&& forall|p: Place| #[trigger] ids.contains_key(p) ==> ids[p].id < next && (p.len() > 0 ==> entry_ok(t, ids, p))
            && (!ids[p].is_folder ==> has_pieces(t, ids[p].id, ids[p].size))
    &&& forall|p: Place, q: Place| #[trigger] ids.contains_key(p) && #[trigger] ids.contains_key(q) && ids[p].id == ids[q].id ==> p == q
    // Only what has no name is to be removed.
    &&& forall|id: u64| (#[trigger] t(note_key(id))) is Some ==> id < next && is_unused(ids, id)
    // NO SPACE IS LOST: every piece belongs to something that has a name, or a note says that it
    // has to go. (New files have such a note until they get their name.)
    &&& no_piece_lost(t, ids)
    // No entry that we do not know about.
    &&& forall|f: u64, n: Name| (#[trigger] t(entry_key(f, n))) is Some ==>
            exists|p: Place| #[trigger] ids.contains_key(p) && ids[p].is_folder && ids[p].id == f && ids.contains_key(p.push(n))
}

/// The files that this table stands for.
pub open spec fn files_of(t: Look, ids: Items) -> Files {
    Map::new(ids.dom(), |p: Place| if ids[p].is_folder { Node::Folder } else { Node::File(contents(t, ids[p].id, ids[p].size)) })
}

pub open spec fn item_at(ids: Items, p: Place) -> Option<Item> { if ids.contains_key(p) { Some(ids[p]) } else { None } }

/// Does this number belong to nothing that has a name?
pub open spec fn is_unused(ids: Items, id: u64) -> bool { forall|p: Place| #[trigger] ids.contains_key(p) ==> ids[p].id != id }

// -------------------------------------------------------------- 3. Lemmas

/// What `entry_ok` says. (The solver would go up through all folders if it saw this always.)
proof fn lemma_entry(t: Look, ids: Items, p: Place)
    ensures entry_ok(t, ids, p) == ({
        let up = p.drop_last();
        &&& ids.contains_key(up) && ids[up].is_folder && good_name(p.last())
        &&& t(entry_key(ids[up].id, p.last())) matches Some(v) && item_in(v) == Some(ids[p])
    }),
{
    reveal(entry_ok);
}

pub proof fn lemma_files_are_tree(t: Look, ids: Items, next: u64)
    requires good(t, ids, next),
    ensures is_tree(files_of(t, ids)),
{
    let f = files_of(t, ids);
    assert forall|p: Place| #[trigger] f.contains_key(p) && p.len() > 0 implies is_folder(f, p.drop_last()) by {
        assert(ids.contains_key(p));
        lemma_entry(t, ids, p);
    }
}

/// What is directly in a folder.
proof fn lemma_child(t: Look, ids: Items, next: u64, p: Place, n: Name)
    requires good(t, ids, next),
    ensures
        ids.contains_key(p) && ids[p].is_folder ==> match t(entry_key(ids[p].id, n)) {
            Some(v) => ids.contains_key(p.push(n)) && item_in(v) == Some(ids[p.push(n)]) && good_name(n),
            None => !ids.contains_key(p.push(n)),
        },
        !(ids.contains_key(p) && ids[p].is_folder) ==> !ids.contains_key(p.push(n)),
        !good_name(n) ==> !ids.contains_key(p.push(n)),
{
    assert(p.push(n).drop_last() =~= p);
    assert(p.push(n).last() == n);
    if ids.contains_key(p.push(n)) { lemma_entry(t, ids, p.push(n)); }
    if ids.contains_key(p) && ids[p].is_folder && t(entry_key(ids[p].id, n)) is Some {
        let q = choose|q: Place| #[trigger] ids.contains_key(q) && ids[q].is_folder && ids[q].id == ids[p].id && ids.contains_key(q.push(n));
        assert(q == p);
        lemma_entry(t, ids, p.push(n));
    }
}

/// The table changes only in ways that nobody with a name notices.
proof fn lemma_unnoticed(t: Look, u: Look, ids: Items, next: u64, more: u64)
    requires
        good(t, ids, next), next <= more,
        forall|f: u64, n: Name| #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
        forall|f: u64, i: u64| !is_unused(ids, f) ==> #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> id < more && is_unused(ids, id), no_piece_lost(u, ids),
    ensures good(u, ids, more), files_of(u, ids) == files_of(t, ids),
{
    assert forall|p: Place| #[trigger] ids.contains_key(p) implies ids[p].id < more && (p.len() > 0 ==> entry_ok(u, ids, p))
        && (!ids[p].is_folder ==> has_pieces(u, ids[p].id, ids[p].size) && contents(u, ids[p].id, ids[p].size) == contents(t, ids[p].id, ids[p].size))
    by {
        lemma_entry(t, ids, p);
        lemma_entry(u, ids, p);
        assert(!is_unused(ids, ids[p].id));
        if !ids[p].is_folder {
            let (id, size) = (ids[p].id, ids[p].size);
            assert forall|i: u64| 1000 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
                assert(t(piece_key(id, i)) is Some);
            }
            assert(contents(u, id, size) =~= contents(t, id, size));
        }
    }
    assert forall|f: u64, n: Name| (#[trigger] u(entry_key(f, n))) is Some implies
        exists|p: Place| #[trigger] ids.contains_key(p) && ids[p].is_folder && ids[p].id == f && ids.contains_key(p.push(n))
    by { assert(t(entry_key(f, n)) is Some); }
    assert(files_of(u, ids) =~= files_of(t, ids));
}

/// Something new gets a name, or takes the place of a file.
proof fn lemma_named(t: Look, u: Look, ids: Items, next: u64, more: u64, p: Place, item: Item)
    requires
        good(t, ids, next), next <= more, item.id < more, p.len() > 0, good_name(p.last()),
        ids.contains_key(p.drop_last()), ids[p.drop_last()].is_folder, ids.contains_key(p) ==> !ids[p].is_folder,
        is_unused(ids, item.id), !item.is_folder ==> has_pieces(u, item.id, item.size),
        u(entry_key(ids[p.drop_last()].id, p.last())) matches Some(v) && item_in(v) == Some(item),
        forall|f: u64, n: Name| !(f == ids[p.drop_last()].id && n == p.last()) ==> #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
        forall|f: u64, i: u64| !is_unused(ids, f) ==> #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> id < more && is_unused(ids.insert(p, item), id),
        no_piece_lost(u, ids.insert(p, item)),
    ensures
        good(u, ids.insert(p, item), more),
        files_of(u, ids.insert(p, item)) == files_of(t, ids).insert(p,
            if item.is_folder { Node::Folder } else { Node::File(contents(u, item.id, item.size)) }),
{
    let new = ids.insert(p, item);
    let up = p.drop_last();
    assert(up != p) by { assert(up.len() < p.len()); }
    assert forall|q: Place| #[trigger] new.contains_key(q) implies new[q].id < more && (q.len() > 0 ==> entry_ok(u, new, q))
        && (!new[q].is_folder ==> has_pieces(u, new[q].id, new[q].size))
    by {
        lemma_entry(u, new, q);
        if q == p {
            assert(new[up] == ids[up]);
        } else {
            assert(ids.contains_key(q));
            if q.len() > 0 {
                let v = q.drop_last();
                lemma_entry(t, ids, q);
                // Nothing can be in a file.
                assert(v != p || ids.contains_key(p));
                assert(v != p);
                assert(new[v] == ids[v]);
                if ids[v].id == ids[up].id && q.last() == p.last() {
                    assert(v == up);
                    assert(q =~= v.push(q.last()));
                    assert(p =~= up.push(p.last()));
                }
            }
            assert(!is_unused(ids, ids[q].id));
            if !ids[q].is_folder {
                let (id, size) = (ids[q].id, ids[q].size);
                assert forall|i: u64| 1000 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
                    assert(t(piece_key(id, i)) is Some);
                }
            }
        }
    }
    assert forall|f: u64, n: Name| (#[trigger] u(entry_key(f, n))) is Some implies
        exists|q: Place| #[trigger] new.contains_key(q) && new[q].is_folder && new[q].id == f && new.contains_key(q.push(n))
    by {
        if f == ids[up].id && n == p.last() {
            assert(up.push(n) =~= p);
            assert(new.contains_key(up));
        } else {
            assert(t(entry_key(f, n)) is Some);
            let q = choose|q: Place| #[trigger] ids.contains_key(q) && ids[q].is_folder && ids[q].id == f && ids.contains_key(q.push(n));
            assert(q != p);
            assert(new.contains_key(q) && new.contains_key(q.push(n)));
        }
    }
    let (a, b) = (files_of(u, new), files_of(t, ids).insert(p,
        if item.is_folder { Node::Folder } else { Node::File(contents(u, item.id, item.size)) }));
    assert forall|q: Place| #[trigger] a.contains_key(q) implies a[q] == b[q] by {
        if q != p && !ids[q].is_folder {
            let (id, size) = (ids[q].id, ids[q].size);
            assert(!is_unused(ids, id));
            assert(has_pieces(t, id, size));
            assert(contents(u, id, size) =~= contents(t, id, size));
        }
    }
    assert(a =~= b);
}

/// A name goes away: that of a file, or of an empty folder.
proof fn lemma_unnamed(t: Look, u: Look, ids: Items, next: u64, p: Place)
    requires
        good(t, ids, next), p.len() > 0, ids.contains_key(p),
        ids[p].is_folder ==> forall|n: Name| !ids.contains_key(#[trigger] p.push(n)),
        u(entry_key(ids[p.drop_last()].id, p.last())) is None,
        forall|f: u64, n: Name| !(f == ids[p.drop_last()].id && n == p.last()) ==> #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
        forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> id < next && is_unused(ids.remove(p), id), no_piece_lost(u, ids.remove(p)),
    ensures good(u, ids.remove(p), next), files_of(u, ids.remove(p)) == files_of(t, ids).remove(p),
{
    let new = ids.remove(p);
    let up = p.drop_last();
    lemma_entry(t, ids, p);
    assert forall|q: Place| #[trigger] new.contains_key(q) implies new[q].id < next && (q.len() > 0 ==> entry_ok(u, new, q))
        && (!new[q].is_folder ==> has_pieces(u, new[q].id, new[q].size))
    by {
        assert(ids.contains_key(q));
        lemma_entry(u, new, q);
        if q.len() > 0 {
            let v = q.drop_last();
            lemma_entry(t, ids, q);
            assert(q =~= v.push(q.last()));
            assert(v != p);
            assert(new[v] == ids[v]);
            if ids[v].id == ids[up].id && q.last() == p.last() { assert(v == up); assert(p =~= up.push(p.last())); }
        }
        if !ids[q].is_folder {
            let (id, size) = (ids[q].id, ids[q].size);
            assert forall|i: u64| 1000 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
                assert(t(piece_key(id, i)) is Some);
            }
        }
    }
    assert forall|f: u64, n: Name| (#[trigger] u(entry_key(f, n))) is Some implies
        exists|q: Place| #[trigger] new.contains_key(q) && new[q].is_folder && new[q].id == f && new.contains_key(q.push(n))
    by {
        assert(t(entry_key(f, n)) is Some);
        let q = choose|q: Place| #[trigger] ids.contains_key(q) && ids[q].is_folder && ids[q].id == f && ids.contains_key(q.push(n));
        if q.push(n) == p { assert(p.drop_last() =~= q && p.last() == n); }
        assert(q != p);
        assert(new.contains_key(q) && new.contains_key(q.push(n)));
    }
    let (a, b) = (files_of(u, new), files_of(t, ids).remove(p));
    assert forall|q: Place| #[trigger] a.contains_key(q) implies a[q] == b[q] by {
        if !ids[q].is_folder { assert(contents(u, ids[q].id, ids[q].size) =~= contents(t, ids[q].id, ids[q].size)); }
    }
    assert(a =~= b);
}

/// Which item is where, after something has been moved.
pub open spec fn has_moved(new: Items, ids: Items, p: Place, to: Place) -> bool {
    &&& forall|x: Place| #[trigger] ids.contains_key(x) ==> !is_in(to, x)
    &&& forall|q: Place| #[trigger] new.contains_key(q) ==> ids.contains_key(place_before(p, to, q)) && new[q] == ids[place_before(p, to, q)]
            && (is_in(to, q) || !is_in(p, q))
    &&& forall|q: Place| #[trigger] ids.contains_key(q) ==> new.contains_key(place_after(p, to, q)) && new[place_after(p, to, q)] == ids[q]
}

proof fn lemma_has_moved(t: Look, ids: Items, next: u64, p: Place, to: Place)
    requires good(t, ids, next), !ids.contains_key(to), !is_in(p, to),
    ensures has_moved(relocated(ids, p, to), ids, p, to),
{
    lemma_files_are_tree(t, ids, next);
    assert forall|x: Place| #[trigger] ids.contains_key(x) implies !is_in(to, x) by {
        if is_in(to, x) { assert(files_of(t, ids).contains_key(x)); lemma_way_there(files_of(t, ids), to, x); }
    }
    let new = relocated(ids, p, to);
    assert forall|q: Place| #[trigger] new.contains_key(q) implies ids.contains_key(place_before(p, to, q)) && new[q] == ids[place_before(p, to, q)]
        && (is_in(to, q) || !is_in(p, q)) by { lemma_relocated(ids, p, to, q); }
    assert forall|q: Place| #[trigger] ids.contains_key(q) implies new.contains_key(place_after(p, to, q)) && new[place_after(p, to, q)] == ids[q]
        by { lemma_relocated(ids, p, to, q); lemma_relocated(ids, p, to, place_after(p, to, q)); }
}

/// Something gets another name, or into another folder. Its number stays, and so does everything in it.
proof fn lemma_moved(t: Look, u: Look, ids: Items, next: u64, p: Place, to: Place)
    requires
        good(t, ids, next), p.len() > 0, to.len() > 0, ids.contains_key(p), !ids.contains_key(to), !is_in(p, to), good_name(to.last()),
        ids.contains_key(to.drop_last()), ids[to.drop_last()].is_folder,
        u(entry_key(ids[p.drop_last()].id, p.last())) is None,
        u(entry_key(ids[to.drop_last()].id, to.last())) matches Some(v) && item_in(v) == Some(ids[p]),
        forall|f: u64, n: Name| !(f == ids[p.drop_last()].id && n == p.last()) && !(f == ids[to.drop_last()].id && n == to.last())
            ==> #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
        forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|f: u64| #[trigger] u(note_key(f)) == t(note_key(f)),
    ensures good(u, relocated(ids, p, to), next), files_of(u, relocated(ids, p, to)) == relocated(files_of(t, ids), p, to),
{
    let new = relocated(ids, p, to);
    lemma_has_moved(t, ids, next, p, to);
    assert forall|q: Place| #[trigger] new.contains_key(q) implies new[q].id < next && (q.len() > 0 ==> entry_ok(u, new, q))
        && (!new[q].is_folder ==> has_pieces(u, new[q].id, new[q].size))
    by {
        if q.len() > 0 { lemma_moved_entry(t, u, ids, next, p, to, q); }
        lemma_moved_contents(t, u, ids, next, p, to, q);
    }
    assert forall|a: Place, b: Place| #[trigger] new.contains_key(a) && #[trigger] new.contains_key(b) && new[a].id == new[b].id implies a == b by {
        assert(place_before(p, to, a) == place_before(p, to, b));
        lemma_moved_names(to, p, a);
        lemma_moved_names(to, p, b);
    }
    assert(new.contains_key(seq![]) && new[seq![]] == ids[seq![]]) by { assert(place_after(p, to, seq![]) == Seq::<Name>::empty()); }
    lemma_moved_unused(t, ids, next, p, to);
    assert forall|id: u64| (#[trigger] u(note_key(id))) is Some implies id < next && is_unused(new, id) by {
        assert(t(note_key(id)) is Some);
        assert(is_unused(ids, id));
    }
    lemma_moved_nothing_lost(t, u, ids, next, p, to);
    assert forall|f: u64, n: Name| (#[trigger] u(entry_key(f, n))) is Some implies
        exists|q: Place| #[trigger] new.contains_key(q) && new[q].is_folder && new[q].id == f && new.contains_key(q.push(n))
    by { lemma_moved_known(t, u, ids, next, p, to, f, n); }
    let (f, g) = (files_of(t, ids), files_of(u, new));
    let h = relocated(f, p, to);
    assert forall|x: Place| #[trigger] f.contains_key(x) implies !is_in(to, x) by { assert(ids.contains_key(x)); }
    assert forall|q: Place| (#[trigger] g.contains_key(q) <==> h.contains_key(q)) && (g.contains_key(q) ==> g[q] == h[q]) by {
        lemma_relocated(ids, p, to, q);
        lemma_relocated(f, p, to, q);
        if new.contains_key(q) { lemma_moved_contents(t, u, ids, next, p, to, q); }
    }
    assert(g =~= h);
}

/// The contents of files stay the same.
proof fn lemma_moved_contents(t: Look, u: Look, ids: Items, next: u64, p: Place, to: Place, q: Place)
    requires
        good(t, ids, next), has_moved(relocated(ids, p, to), ids, p, to), relocated(ids, p, to).contains_key(q),
        forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
    ensures ({
        let item = relocated(ids, p, to)[q];
        item.id < next && (!item.is_folder ==> has_pieces(u, item.id, item.size) && contents(u, item.id, item.size) == contents(t, item.id, item.size))
    }),
{
    let item = relocated(ids, p, to)[q];
    let old = place_before(p, to, q);
    assert(ids.contains_key(old) && ids[old] == item);
    if !item.is_folder {
        assert(has_pieces(t, item.id, item.size));
        assert(contents(u, item.id, item.size) =~= contents(t, item.id, item.size));
    }
}

proof fn lemma_moved_nothing_lost(t: Look, u: Look, ids: Items, next: u64, p: Place, to: Place)
    requires
        good(t, ids, next), has_moved(relocated(ids, p, to), ids, p, to),
        forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)), forall|f: u64| #[trigger] u(note_key(f)) == t(note_key(f)),
    ensures no_piece_lost(u, relocated(ids, p, to)),
{
    let new = relocated(ids, p, to);
    assert forall|f: u64, i: u64| (#[trigger] u(piece_key(f, i))) is Some implies u(note_key(f)) is Some || is_file(new, f) by {
        assert(t(piece_key(f, i)) is Some);
        if t(note_key(f)) is None {
            let q = choose|q: Place| #[trigger] ids.contains_key(q) && !ids[q].is_folder && ids[q].id == f;
            assert(new.contains_key(place_after(p, to, q)));
        }
    }
}

/// We know about every entry.
proof fn lemma_moved_known(t: Look, u: Look, ids: Items, next: u64, p: Place, to: Place, f: u64, n: Name)
    requires
        good(t, ids, next), p.len() > 0, to.len() > 0, ids.contains_key(p), !ids.contains_key(to), !is_in(p, to), good_name(to.last()),
        ids.contains_key(to.drop_last()), ids[to.drop_last()].is_folder,
        u(entry_key(ids[p.drop_last()].id, p.last())) is None,
        u(entry_key(ids[to.drop_last()].id, to.last())) matches Some(v) && item_in(v) == Some(ids[p]),
        forall|f: u64, n: Name| !(f == ids[p.drop_last()].id && n == p.last()) && !(f == ids[to.drop_last()].id && n == to.last())
            ==> #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
        forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|f: u64| #[trigger] u(note_key(f)) == t(note_key(f)),
        has_moved(relocated(ids, p, to), ids, p, to), u(entry_key(f, n)) is Some,
    ensures exists|q: Place| #[trigger] relocated(ids, p, to).contains_key(q) && relocated(ids, p, to)[q].is_folder && relocated(ids, p, to)[q].id == f
        && relocated(ids, p, to).contains_key(q.push(n)),
{
    let new = relocated(ids, p, to);
    let above = to.drop_last();
    if f == ids[above].id && n == to.last() {
        assert(above.push(n) =~= to);
        lemma_in_folder(p, to);
        assert(place_after(p, to, above) == above);
        assert(new.contains_key(above));
        assert(place_after(p, to, p) =~= to) by { assert(p.subrange(0, p.len() as int) =~= p); }
    } else {
        assert(t(entry_key(f, n)) is Some);
        let q = choose|q: Place| #[trigger] ids.contains_key(q) && ids[q].is_folder && ids[q].id == f && ids.contains_key(q.push(n));
        let x = q.push(n);
        assert(x.drop_last() =~= q && x.last() == n);
        assert(x != p);
        lemma_in_folder(p, x);
        if is_in(p, q) { assert(x.skip(p.len() as int) =~= q.skip(p.len() as int).push(n)); }
        assert(place_after(p, to, x) =~= place_after(p, to, q).push(n));
        assert(new.contains_key(place_after(p, to, q)));
    }
}

/// One entry after that. (Alone, as the solver finds this hard.)
proof fn lemma_moved_entry(t: Look, u: Look, ids: Items, next: u64, p: Place, to: Place, q: Place)
    requires
        good(t, ids, next), p.len() > 0, to.len() > 0, q.len() > 0, ids.contains_key(p), !is_in(p, to), good_name(to.last()),
        ids.contains_key(to.drop_last()), ids[to.drop_last()].is_folder, forall|x: Place| #[trigger] ids.contains_key(x) ==> !is_in(to, x),
        relocated(ids, p, to).contains_key(q),
        u(entry_key(ids[to.drop_last()].id, to.last())) matches Some(v) && item_in(v) == Some(ids[p]),
        forall|f: u64, n: Name| !(f == ids[p.drop_last()].id && n == p.last()) && !(f == ids[to.drop_last()].id && n == to.last())
            ==> #[trigger] u(entry_key(f, n)) == t(entry_key(f, n)),
    ensures entry_ok(u, relocated(ids, p, to), q),
{
    let new = relocated(ids, p, to);
    let (up, old) = (q.drop_last(), place_before(p, to, q));
    assert(!ids.contains_key(to)) by { assert(to.subrange(0, to.len() as int) =~= to); }
    lemma_relocated(ids, p, to, q);
    lemma_relocated(ids, p, to, up);
    lemma_entry(u, new, q);
    lemma_entry(t, ids, p);
    lemma_in_folder(to, q);
    lemma_in_folder(p, q);
    lemma_in_folder(p, to);
    if q == to {
        assert(!is_in(to, up)) by { if is_in(to, up) { assert(up.len() >= to.len()); } }
        assert(old =~= p) by { assert(q.skip(to.len() as int) =~= seq![]); }
        assert(is_in(to, q));
    } else {
        lemma_entry(t, ids, old);
        if is_in(to, q) {
            assert(q.skip(to.len() as int).drop_last() =~= up.skip(to.len() as int));
            assert(old.drop_last() =~= place_before(p, to, up));
            assert(old.last() == q.last());
            assert(is_in(p, old.drop_last())) by { assert(old.drop_last().subrange(0, p.len() as int) =~= p); }
            assert(old.drop_last().len() >= p.len());
        }
        // It has another key than the two that have changed.
        let there = old.drop_last();
        assert(old =~= there.push(old.last()));
        if ids[there].id == ids[p.drop_last()].id && old.last() == p.last() {
            assert(there == p.drop_last());
            assert(p =~= there.push(p.last()));
            assert(old == p);
            assert(is_in(p, p)) by { assert(p.subrange(0, p.len() as int) =~= p); }
            assert(false);
        }
        if ids[there].id == ids[to.drop_last()].id && old.last() == to.last() {
            assert(there == to.drop_last());
            assert(to =~= there.push(to.last()));
            assert(false);
        }
    }
}

/// Numbers that nobody uses stay free.
proof fn lemma_moved_unused(t: Look, ids: Items, next: u64, p: Place, to: Place)
    requires good(t, ids, next), !ids.contains_key(to), !is_in(p, to),
    ensures forall|f: u64| is_unused(ids, f) ==> #[trigger] is_unused(relocated(ids, p, to), f),
{
    lemma_files_are_tree(t, ids, next);
    assert forall|x: Place| #[trigger] ids.contains_key(x) implies !is_in(to, x) by {
        if is_in(to, x) { assert(files_of(t, ids).contains_key(x)); lemma_way_there(files_of(t, ids), to, x); }
    }
    assert forall|f: u64| is_unused(ids, f) implies #[trigger] is_unused(relocated(ids, p, to), f) by {
        assert forall|q: Place| #[trigger] relocated(ids, p, to).contains_key(q) implies relocated(ids, p, to)[q].id != f by { lemma_relocated(ids, p, to, q); }
    }
}

/// More at the end of a file: piece `i` gets longer, or is new.
proof fn lemma_longer(t: Look, id: u64, size: u64, i: u64, more: Seq<u8>, v: Value)
    requires
        has_pieces(t, id, size), i == size / 1000, size % 1000 + more.len() <= 1000, more.len() > 0, size + more.len() <= u64::MAX,
        v == (if size % 1000 == 0 { seq![] } else { t(piece_key(id, i))->0 }) + more,
    ensures ({
        let u = put(t, piece_key(id, i), Some(v));
        let new = (size + more.len()) as u64;
        &&& has_pieces(u, id, new) && contents(u, id, new) == contents(t, id, size) + more
    }),
{
    lemma_keys();
    let u = put(t, piece_key(id, i), Some(v));
    let new = (size + more.len()) as u64;
    if size % 1000 != 0 { assert(t(piece_key(id, i)) is Some); }
    assert(v.len() == size % 1000 + more.len());
    assert forall|j: u64| 1000 * j < new implies (#[trigger] u(piece_key(id, j)) matches Some(w) && w.len() == piece_len(new as int, j as int)) by {
        if j != i {
            assert(j < i);
            assert(t(piece_key(id, j)) is Some);
        }
    }
    let (a, b) = (contents(u, id, new), contents(t, id, size) + more);
    assert forall|j: int| 0 <= j < new implies a[j] == b[j] by {
        let q = j / 1000;
        if q < i {
            assert(q as u64 != i);
            assert(j < size);
        } else {
            assert(q == i);
            if j < size { assert(t(piece_key(id, i)) is Some); } else { assert(v[j % 1000] == more[j - size]); }
        }
    }
    assert(a =~= b);
}

// --------------------------------------------------------------- 4. Disks

/// All that one needs to know about a disk to find the files on it.
pub ghost struct Snap {
    pub saved: Saved,
    pub blocks: Blocks,
    pub ids: Items,
}

pub open spec fn look_of(t: Blocks, h: u64) -> Look { |k: Key| find(t, h as nat, k) }

impl Snap {
    pub open spec fn look(self) -> Look { look_of(self.blocks, self.saved.root.height) }

    pub open spec fn ok(self) -> bool {
        &&& holds(self.saved, self.blocks) && good(self.look(), self.ids, self.saved.root.next)
        &&& !self.saved.blocks.contains_key(0) && !self.saved.blocks.contains_key(1)
    }

    pub open spec fn files(self) -> Files { files_of(self.look(), self.ids) }
}

/// Are these files on a disk with these blocks? Then `Volume::open` finds them.
pub open spec fn has_files(s: Seq<Block>, f: Files) -> bool {
    exists|n: Snap| #[trigger] n.ok() && has(s, n.saved) && n.files() == f
}

/// If the power fails now, then afterwards these files are there, or the others.
pub open spec fn is_safe_for(d: Disk, one: Files, other: Files) -> bool {
    forall|after: Seq<Block>| #[trigger] can_remain(d, after) ==> has_files(after, one) || has_files(after, other)
}

/// The same for everything that has happened since `from`.
pub open spec fn always_safe(history: Seq<Disk>, from: int, one: Files, other: Files) -> bool {
    forall|i: int| from <= i < history.len() ==> is_safe_for(#[trigger] history[i], one, other)
}

pub open spec fn goes_on(new: Seq<Disk>, old: Seq<Disk>) -> bool {
    old.len() <= new.len() && new.take(old.len() as int) == old
}

proof fn lemma_goes_on(c: Seq<Disk>, b: Seq<Disk>, a: Seq<Disk>)
    requires goes_on(c, b), goes_on(b, a),
    ensures goes_on(c, a), forall|i: int| 0 <= i < b.len() ==> #[trigger] c[i] == b[i],
{
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] c[i] == b[i] by { assert(c.take(b.len() as int)[i] == b[i]); }
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

/// One part after the other.
proof fn lemma_safe_joined(c: Seq<Disk>, b: Seq<Disk>, a: Seq<Disk>, one: Files, other: Files)
    requires goes_on(c, b), goes_on(b, a), always_safe(b, a.len() as int, one, other), always_safe(c, b.len() as int, one, other),
    ensures goes_on(c, a), always_safe(c, a.len() as int, one, other),
{
    lemma_goes_on(c, b, a);
    assert forall|i: int| a.len() <= i < c.len() implies is_safe_for(#[trigger] c[i], one, other) by {
        if i < b.len() { assert(c[i] == b[i]); }
    }
}

proof fn lemma_safe_weaker(h: Seq<Disk>, from: int, one: Files, other: Files)
    requires always_safe(h, from, one, one),
    ensures always_safe(h, from, one, other),
{
    assert forall|i: int| from <= i < h.len() implies is_safe_for(#[trigger] h[i], one, other) by { assert(is_safe_for(h[i], one, one)); }
}

/// From roots and blocks to files.
proof fn lemma_survives_files(h: Seq<Disk>, from: int, one: Snap, other: Snap)
    requires always_survives(h, from, one.saved, other.saved), one.ok(), other.ok(),
    ensures always_safe(h, from, one.files(), other.files()),
{
    assert forall|i: int| from <= i < h.len() implies is_safe_for(#[trigger] h[i], one.files(), other.files()) by {
        assert(survives(h[i], one.saved, other.saved));
    }
}

proof fn lemma_safe_weaker_too(h: Seq<Disk>, from: int, one: Files, other: Files)
    requires always_safe(h, from, other, other),
    ensures always_safe(h, from, one, other),
{
    assert forall|i: int| from <= i < h.len() implies is_safe_for(#[trigger] h[i], one, other) by { assert(is_safe_for(h[i], other, other)); }
}

// ---------------------------------------------------------------- 5. Code

pub fn push_number(v: &mut Vec<u8>, n: u64)
    ensures final(v)@ == old(v)@ + le(n),
{
    v.push(n as u8);
    v.push((n >> 8) as u8);
    v.push((n >> 16) as u8);
    v.push((n >> 24) as u8);
    v.push((n >> 32) as u8);
    v.push((n >> 40) as u8);
    v.push((n >> 48) as u8);
    v.push((n >> 56) as u8);
    assert(v@ =~= old(v)@ + le(n));
}

fn prefix_of(kind: u8, id: u64) -> (v: Vec<u8>)
    ensures v@ == seq![kind] + le(id),
{
    let mut v = Vec::with_capacity(32);
    v.push(kind);
    push_number(&mut v, id);
    assert(v@ =~= seq![kind] + le(id));
    v
}

pub fn push_all(v: &mut Vec<u8>, s: &[u8])
    ensures final(v)@ == old(v)@ + s@,
{
    v.extend_from_slice(s);
    assert(v@ =~= old(v)@ + s@);
}

fn entry_key_of(folder: u64, name: &[u8]) -> (v: Vec<u8>)
    ensures v@ == entry_key(folder, name@),
{
    reveal(entry_key);
    let mut v = prefix_of(1, folder);
    push_all(&mut v, name);
    v
}

fn piece_key_of(id: u64, i: u64) -> (v: Vec<u8>)
    ensures v@ == piece_key(id, i), v@.len() <= LONGEST_KEY,
{
    reveal(piece_key);
    let mut v = prefix_of(2, id);
    let mut k = 0u64;
    while k < 8
        invariant k <= 8, v@ == file_prefix(id) + be(i).take(k as int),
        decreases 8 - k,
    {
        proof {
            let n = i;
            assert(((n >> (56 - 8 * k)) as u8) == be(n)[k as int]) by {
                if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {} else if k == 5 {} else if k == 6 {} else { assert(n >> 0u64 == n) by (bit_vector); }
            }
            assert(be(i).take(k as int).push(be(i)[k as int]) =~= be(i).take(k + 1));
        }
        v.push((i >> (56 - 8 * k)) as u8);
        assert(v@ =~= file_prefix(id) + be(i).take(k + 1));
        k += 1;
    }
    assert(be(i).take(8) =~= be(i));
    v
}

fn note_key_of(id: u64) -> (v: Vec<u8>)
    ensures v@ == note_key(id), v@.len() <= LONGEST_KEY,
{
    reveal(note_key);
    prefix_of(3, id)
}

fn item_bytes(item: Item) -> (v: Vec<u8>)
    ensures item_in(v@) == Some(item), v@.len() == 17,
{
    let mut v = Vec::with_capacity(17);
    push_number(&mut v, item.id);
    push_number(&mut v, item.size);
    v.push(if item.is_folder { 1 } else { 0 });
    proof {
        lemma_le(item.id, 0);
        lemma_le(item.size, 0);
        assert forall|i: int| 0 <= i < 8 implies v@[i] == le(item.id)[i] && v@[8 + i] == le(item.size)[i] by {}
        assert(word(v@, 0) == word(le(item.id), 0));
        assert(word(v@, 8) == word(le(item.size), 0));
    }
    v
}

fn read_item(v: &Vec<u8>) -> (r: Option<Item>)
    ensures r == item_in(v@),
{
    if v.len() != 17 { return None; }
    Some(Item { is_folder: v[16] == 1, id: read_word(v, 0), size: read_word(v, 8) })
}

/// Does this key begin like that?
fn begins_with(k: &Vec<u8>, p: &Vec<u8>) -> (r: bool)
    ensures r == starts_with(k@, p@),
{
    if k.len() < p.len() { return false; }
    let mut i: usize = 0;
    while i < p.len()
        invariant i <= p@.len() <= k@.len(), forall|j: int| 0 <= j < i ==> k@[j] == p@[j],
        decreases p@.len() - i,
    {
        if k[i] != p[i] {
            assert(k@.take(p@.len() as int)[i as int] != p@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(k@.take(p@.len() as int) =~= p@);
    true
}

/// Something to change in the table: `None` removes the entry.
pub struct Change {
    pub key: Vec<u8>,
    pub value: Option<Vec<u8>>,
}

pub open spec fn puts(t: Look, cs: Seq<Change>) -> Look
    decreases cs.len(),
{
    if cs.len() == 0 { t } else { put(puts(t, cs.drop_last()), cs.last().key@, wanted(&cs.last().value)) }
}

pub open spec fn are_small(cs: Seq<Change>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).key@.len() <= LONGEST_KEY
        && (cs[i].value matches Some(v) ==> v@.len() <= LONGEST_VALUE)
}

pub open spec fn table_look<D: Device>(t: Table<D>) -> Look { look_of(t.tree@, t.height) }

/// Make all of these changes, or none if there is not enough room.
fn apply<D: Device>(table: &mut Table<D>, cs: &Vec<Change>) -> (r: Result<(), Problem>)
    requires old(table).ok(), !old(table).store.failed, are_small(cs@),
    ensures
        final(table).ok(), is_later(final(table).store, old(table).store), final(table).saved == old(table).saved,
        r is Ok ==> !final(table).store.failed && table_look(*final(table)) == puts(table_look(*old(table)), cs@),
        r matches Err(p) ==> error_ok(p, final(table).store) && (p == Problem::Full ==> final(table).same(*old(table))),
{
    let n = table.store.log.len();
    let (top, height) = (table.top, table.height);
    let ghost t0 = *table;
    let mut i: usize = 0;
    proof {
        lemma_same_store(table.store);
        assert(cs@.take(0) =~= seq![]);
    }
    while i < cs.len()
        invariant
            i <= cs@.len(), are_small(cs@), table.ok(), !table.store.failed, is_later(table.store, t0.store), t0.ok(), !t0.store.failed,
            table.saved == t0.saved, n == t0.store.log@.len(), top == t0.top, height == t0.height, t0 == *old(table),
            table_look(*table) == puts(table_look(t0), cs@.take(i as int)),
        decreases cs@.len() - i,
    {
        let ghost t1 = *table;
        let c = &cs[i];
        assert(cs@[i as int] == c);
        let r = table.set(&c.key, &c.value);
        proof { lemma_later(table.store, t1.store, t0.store); }
        match r {
            Ok(()) => {}
            Err(Problem::Full) => {
                table.undo(n, top, height, Ghost(t0));
                return Err(Problem::Full);
            }
            Err(p) => return Err(p),
        }
        i += 1;
        proof {
            let part = cs@.take(i as int);
            assert(part.drop_last() =~= cs@.take(i - 1));
            assert(part.last() == c);
            assert forall|k: Key| #[trigger] table_look(*table)(k) == puts(table_look(t0), part)(k) by {
                assert(table.at(k) == if k == c.key@ { wanted(&c.value) } else { t1.at(k) });
                assert(t1.at(k) == table_look(t1)(k));
            }
            assert(table_look(*table) =~= puts(table_look(t0), part));
        }
    }
    assert(cs@.take(i as int) =~= cs@);
    Ok(())
}

/// A file that somebody is still writing. Only we know its number.
pub struct NewFile {
    pub id: u64,
    pub size: u64,
    pub data: Ghost<Seq<u8>>,
}

pub struct Volume<D: Device> {
    pub table: Table<D>,
    /// The number for the next folder or file.
    pub next: u64,
    pub ids: Ghost<Items>,
    /// The same, after the last commit.
    pub saved_ids: Ghost<Items>,
}

/// Commit when so much has changed: only this makes old blocks free.
const MANY: usize = 1000;

/// We need so many free blocks to be able to remove something: an eighth of a small disk.
const RESERVE: u64 = 300;

impl<D: Device> Volume<D> {
    pub open spec fn failed(self) -> bool { self.table.store.failed }

    pub open spec fn look(self) -> Look { table_look(self.table) }

    pub open spec fn history(self) -> Seq<Disk> { self.table.store.disk.history() }

    /// All files that there are.
    pub open spec fn files(self) -> Files { files_of(self.look(), self.ids@) }

    pub open spec fn snap(self) -> Snap {
        Snap { saved: self.table.store.saved@, blocks: self.table.saved@, ids: self.saved_ids@ }
    }

    pub open spec fn ok(self) -> bool {
        &&& self.table.ok()
        &&& !self.failed() ==> good(self.look(), self.ids@, self.next) && self.snap().ok() && self.snap().files() == self.files()
    }

    pub open spec fn has_new(self, n: NewFile) -> bool {
        &&& n.id < self.next && is_unused(self.ids@, n.id) && self.look()(note_key(n.id)) is Some
        &&& has_pieces(self.look(), n.id, n.size) && contents(self.look(), n.id, n.size) == n.data@
    }

    /// All other new files are still as they were.
    pub open spec fn keeps(self, old: Volume<D>, id: u64) -> bool {
        !self.failed() ==> forall|n: NewFile| #[trigger] old.has_new(n) && n.id != id ==> self.has_new(n)
    }

    /// From the old files to `new`, all at once, also if the power fails.
    pub open spec fn becomes(self, old: Volume<D>, new: Files) -> bool {
        &&& self.ok() && goes_on(self.history(), old.history())
        &&& old.failed() ==> self.failed()
        &&& !old.failed() ==> always_safe(self.history(), old.history().len() as int, old.files(), new)
        &&& !self.failed() ==> self.files() == new
    }

    /// Nobody notices anything.
    pub open spec fn quiet(self, old: Volume<D>) -> bool { self.becomes(old, old.files()) }

    pub open spec fn same(self, old: Volume<D>) -> bool {
        self.quiet(old) && (!self.failed() ==> self.look() == old.look() && self.ids == old.ids && self.next == old.next)
    }

    fn get(&mut self, key: &Vec<u8>) -> (r: Result<Option<Vec<u8>>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(x) ==> !final(self).failed() && wanted(&x) == old(self).look()(key@),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
    {
        let r = self.table.get(key);
        proof {
            lemma_later_is_quiet(*self, *old(self));
            assert(old(self).table.at(key@) == old(self).look()(key@));
        }
        r
    }

    fn first(&mut self, key: &Vec<u8>) -> (r: Result<Option<Entry>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && match x {
                Some(x) => !less(x.key@, key@) && old(self).look()(x.key@) == Some(x.value@)
                    && forall|k: Key| !less(k, key@) && less(k, x.key@) ==> (#[trigger] old(self).look()(k)) is None,
                None => forall|k: Key| !less(k, key@) ==> (#[trigger] old(self).look()(k)) is None,
            },
    {
        let r = self.table.first(key);
        proof {
            lemma_later_is_quiet(*self, *old(self));
            assert(forall|k: Key| old(self).table.at(k) == #[trigger] old(self).look()(k));
        }
        r
    }

    /// Make these changes, and make them valid.
    fn change(&mut self, cs: &Vec<Change>, next: u64, ids: Ghost<Items>) -> (r: Result<(), Problem>)
        requires
            old(self).ok(), are_small(cs@), !old(self).failed(),
            good(puts(old(self).look(), cs@), ids@, next),
        ensures
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
            r == Err::<(), _>(Problem::Full) ==> final(self).same(*old(self)),
            final(self).ok(), goes_on(final(self).history(), old(self).history()),
            always_safe(final(self).history(), old(self).history().len() as int, old(self).files(), files_of(puts(old(self).look(), cs@), ids@)),
            r is Ok ==> !final(self).failed() && final(self).look() == puts(old(self).look(), cs@)
                && final(self).ids == ids && final(self).next == next,
    {
        let ghost (v0, new) = (*self, files_of(puts(self.look(), cs@), ids@));
        let ghost s0 = v0.snap();
        let r = apply(&mut self.table, cs);
        proof {
            lemma_survives_files(self.history(), v0.history().len() as int, s0, s0);
            lemma_safe_weaker(self.history(), v0.history().len() as int, v0.files(), new);
        }
        if let Err(p) = r {
            proof { if !self.failed() { assert(self.look() =~= v0.look()); } }
            return Err(p);
        }
        let ghost v1 = *self;
        let r = self.table.commit(next);
        self.next = next;
        self.ids = ids;
        proof {
            let s1 = Snap { saved: v1.table.next_saved(next), blocks: v1.table.tree@, ids: ids@ };
            assert(s1.look() =~= v1.look());
            assert(s1.ok());
            lemma_survives_files(self.history(), v1.history().len() as int, s0, s1);
            lemma_safe_joined(self.history(), v1.history(), v0.history(), v0.files(), new);
            assert(self.look() =~= v1.look());
        }
        if r.is_ok() { self.saved_ids = ids; }
        r
    }

    /// One change that nobody with a name notices. It need not be safe at once.
    fn step(&mut self, key: Vec<u8>, value: Option<Vec<u8>>, next: u64) -> (r: Result<(), Problem>)
        requires
            old(self).ok(), key@.len() <= LONGEST_KEY, value matches Some(v) ==> v@.len() <= LONGEST_VALUE, !old(self).failed(),
            good(put(old(self).look(), key@, wanted(&value)), old(self).ids@, next),
            files_of(put(old(self).look(), key@, wanted(&value)), old(self).ids@) == old(self).files(),
        ensures
            final(self).quiet(*old(self)),
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
            r == Err::<(), _>(Problem::Full) ==> final(self).same(*old(self)),
            r is Ok ==> !final(self).failed() && final(self).look() == put(old(self).look(), key@, wanted(&value))
                && final(self).ids == old(self).ids && final(self).next == next,
    {
        let mut cs = Vec::new();
        cs.push(Change { key, value });
        let ghost v0 = *self;
        proof {
            reveal_with_fuel(puts, 2);
            assert(cs@.drop_last() =~= seq![]);
            assert(puts(v0.look(), cs@) == put(v0.look(), key@, wanted(&value)));
        }
        let count = self.table.store.log.len();
        if count >= MANY || count >= 20 && !self.has_room(false) { return self.change(&cs, next, self.ids); }
        let r = apply(&mut self.table, &cs);
        proof {
            let s0 = v0.snap();
            lemma_survives_files(self.history(), v0.history().len() as int, s0, s0);
            if r is Err && !self.failed() { assert(self.look() =~= v0.look()); }
        }
        if r.is_ok() { self.next = next; }
        r
    }

    // -------------------------------------------------------------- Finding

    /// What has this name in this folder?
    fn child(&mut self, folder: Item, name: &[u8], p: Ghost<Place>) -> (r: Result<Option<Item>, Problem>)
        requires old(self).ok(), !old(self).failed() ==> item_at(old(self).ids@, p@) == Some(folder),
        ensures
            final(self).same(*old(self)),
            r matches Ok(x) ==> !final(self).failed() && x == item_at(old(self).ids@, p@.push(name@)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
    {
        proof { if !self.failed() { lemma_child(self.look(), self.ids@, self.next, p@, name@); } }
        let r = if folder.is_folder && name.len() > 0 && name.len() <= LONGEST_NAME {
            let key = entry_key_of(folder.id, name);
            self.get(&key)?
        } else {
            let nothing: Vec<u8> = Vec::new();
            self.get(&nothing)?;
            None
        };
        match r {
            Some(v) => Ok(read_item(&v)),
            None => Ok(None),
        }
    }

    /// What is at this place?
    pub fn find(&mut self, path: &[u8]) -> (r: Result<Option<Item>, Problem>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(x) ==> !final(self).failed() && x == item_at(old(self).ids@, names_of(path@)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
    {
        let ghost (v0, s) = (*self, path@);
        let nothing: Vec<u8> = Vec::new();
        self.get(&nothing)?;
        let mut now = Some(Item { is_folder: true, id: 0, size: 0 });
        let (mut start, mut i) = (0usize, 0usize);
        assert(s.take(0) =~= seq![]);
        assert(s.subrange(0, 0) =~= seq![]);
        while i < path.len()
            invariant
                start <= i <= s.len(), s == path@, v0.ok(), !v0.failed(), !self.failed(), self.same(v0), v0 == *old(self),
                last_name(s.take(i as int)) == s.subrange(start as int, i as int),
                now == item_at(v0.ids@, names_before(s.take(i as int))),
            decreases s.len() - i,
        {
            let ghost (a, b) = (s.take(i as int), s.take(i + 1));
            assert(b.drop_last() =~= a && b.last() == s[i as int]);
            if path[i] == SLASH {
                now = self.go_down(now, path, start, i, Ghost(v0))?;
                start = i + 1;
                assert(s.subrange(i + 1, i + 1) =~= seq![]);
            } else {
                assert(s.subrange(start as int, i + 1) =~= s.subrange(start as int, i as int).push(s[i as int]));
            }
            i += 1;
        }
        assert(s.take(i as int) =~= s);
        self.go_down(now, path, start, i, Ghost(v0))
    }

    /// Go on to the name at `start..i`, if there is one.
    fn go_down(&mut self, now: Option<Item>, path: &[u8], start: usize, i: usize, v0: Ghost<Volume<D>>) -> (r: Result<Option<Item>, Problem>)
        requires
            old(self).same(v0@), v0@.ok(), !v0@.failed(), !old(self).failed(), start <= i <= path@.len(),
            last_name(path@.take(i as int)) == path@.subrange(start as int, i as int),
            now == item_at(v0@.ids@, names_before(path@.take(i as int))),
        ensures
            final(self).same(v0@),
            r matches Ok(x) ==> !final(self).failed() && x == item_at(v0@.ids@, names_of(path@.take(i as int))),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
    {
        if start == i { return Ok(now); }
        let ghost (p, n, v1) = (names_before(path@.take(i as int)), path@.subrange(start as int, i as int), *self);
        match now {
            Some(folder) => {
                let r = self.child(folder, vstd::slice::slice_subrange(path, start, i), Ghost(p));
                proof { lemma_same_joined(*self, v1, v0@); }
                r
            }
            None => {
                proof { lemma_child(v1.look(), v1.ids@, v1.next, p, n); }
                Ok(None)
            }
        }
    }

    // -------------------------------------------------------------- Reading

    /// Some bytes of a file.
    pub fn read(&mut self, file: Item, from: u64, count: usize, p: Ghost<Place>) -> (r: Result<Vec<u8>, Problem>)
        requires old(self).ok(), !old(self).failed() ==> item_at(old(self).ids@, p@) == Some(file) && !file.is_folder,
        ensures
            final(self).same(*old(self)),
            r matches Ok(v) ==> !final(self).failed()
                && v@ == part_of(contents(old(self).look(), file.id, file.size), from as nat, count as nat),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
    {
        let nothing: Vec<u8> = Vec::new();
        self.get(&nothing)?;
        let ghost (v0, data) = (*old(self), contents(old(self).look(), file.id, file.size));
        let start = if from < file.size { from } else { file.size };
        let end = if file.size - start < count as u64 { file.size } else { start + count as u64 };
        let mut out: Vec<u8> = Vec::with_capacity((end - start) as usize);
        let mut at = start;
        assert(out@ =~= data.subrange(start as int, start as int));
        while at < end
            invariant
                start <= at <= end <= file.size, self.same(v0), !self.failed(), v0.ok(), !v0.failed(), v0 == *old(self),
                item_at(v0.ids@, p@) == Some(file), !file.is_folder, data == contents(v0.look(), file.id, file.size),
                out@ == data.subrange(start as int, at as int), data.len() == file.size,
            decreases end - at,
        {
            let (i, skip) = (at / 1000, (at % 1000) as usize);
            let ghost v1 = *self;
            let key = piece_key_of(file.id, i);
            let r = self.get(&key);
            proof { lemma_same_joined(*self, v1, v0); }
            let Some(piece) = r? else {
                proof {
                    assert(v0.ids@.contains_key(p@));
                    assert(1000 * i < file.size);
                    assert(v0.look()(piece_key(file.id, i)) is Some);
                    assert(false);
                }
                return Err(Problem::Disk);
            };
            proof {
                assert(v0.ids@.contains_key(p@));
                assert(1000 * i < file.size);
                assert(v0.look()(piece_key(file.id, i)) == Some(piece@));
                assert(piece@.len() == piece_len(file.size as int, i as int));
            }
            let stop = if ((piece.len() - skip) as u64) < end - at { piece.len() } else { skip + (end - at) as usize };
            let ghost first = at;
            push_all(&mut out, vstd::slice::slice_subrange(piece.as_slice(), skip, stop));
            at += (stop - skip) as u64;
            proof {
                assert(out@ =~= data.subrange(start as int, at as int)) by {
                    assert forall|x: int| first <= x < at implies data[x] == piece@[skip + (x - first)] by {
                        assert(x / 1000 == i && x % 1000 == skip + (x - first));
                    }
                }
            }
        }
        Ok(out)
    }
}

proof fn lemma_same_store<D: Device>(s: Store<D>)
    ensures is_later(s, s),
{
    assert(s.log@.take(s.log@.len() as int) =~= s.log@);
    assert(s.disk.history().take(s.disk.history().len() as int) =~= s.disk.history());
}

/// Reading changes nothing.
proof fn lemma_later_is_quiet<D: Device>(new: Volume<D>, old: Volume<D>)
    requires
        old.ok(), new.table.ok(), is_later(new.table.store, old.table.store), new.table.saved == old.table.saved,
        new.ids == old.ids, new.next == old.next, new.saved_ids == old.saved_ids,
        !new.failed() ==> new.table.same(old.table),
    ensures new.same(old),
{
    if !old.failed() { lemma_survives_files(new.history(), old.history().len() as int, old.snap(), old.snap()); }
    if !new.failed() { assert(new.look() =~= old.look()); }
}

proof fn lemma_same_joined<D: Device>(c: Volume<D>, b: Volume<D>, a: Volume<D>)
    requires c.same(b), b.same(a), !b.failed(),
    ensures c.same(a),
{
    lemma_safe_joined(c.history(), b.history(), a.history(), a.files(), a.files());
}

// ------------------------------------------------------- The order of keys

proof fn lemma_same_start(p: Key, a: Key, b: Key)
    ensures less(p + a, p + b) == less(a, b),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + a =~= a && p + b =~= b);
    } else {
        assert((p + a).skip(1) =~= p.skip(1) + a);
        assert((p + b).skip(1) =~= p.skip(1) + b);
        lemma_same_start(p.skip(1), a, b);
    }
}

/// What is between two keys with the same beginning also has that.
proof fn lemma_between(p: Key, a: Key, b: Key, x: Key)
    requires !less(x, p + a), !less(p + b, x),
    ensures starts_with(x, p),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(x.take(0) =~= p);
    } else {
        assert((p + a).skip(1) =~= p.skip(1) + a);
        assert((p + b).skip(1) =~= p.skip(1) + b);
        assert(x.len() > 0 && x[0] == p[0]);
        lemma_between(p.skip(1), a, b, x.skip(1));
        assert(x.take(p.len() as int) =~= p) by {
            assert forall|i: int| 0 <= i < p.len() implies x[i] == p[i] by {
                if i > 0 { assert(x.skip(1).take(p.len() - 1)[i - 1] == p.skip(1)[i - 1]); }
            }
        }
    }
}

/// With one more 0 at the end, a name is the next possible one.
proof fn lemma_next_name(a: Key, n: Key)
    ensures !less(n, a.push(0)) <==> less(a, n),
    decreases a.len(),
{
    let b = a.push(0);
    if a.len() == 0 {
        if n.len() > 0 { assert(!less(n.skip(1), b.skip(1))) by { assert(b.skip(1).len() == 0); } }
    } else if n.len() > 0 {
        assert(b.skip(1) =~= a.skip(1).push(0));
        lemma_next_name(a.skip(1), n.skip(1));
    }
}

/// Which keys are entries of this folder?
proof fn lemma_folder_prefix(id: u64, k: Key)
    requires starts_with(k, folder_prefix(id)),
    ensures k.len() >= 9, k == entry_key(id, k.skip(9)),
{
    reveal(entry_key);
    assert(k =~= folder_prefix(id) + k.skip(9)) by { assert(forall|i: int| 0 <= i < 9 ==> k.take(9)[i] == k[i]); }
}

/// If the first key from here on is no piece of this file, then there are none.
proof fn lemma_no_more_pieces(t: Look, id: u64, x: Option<Key>)
    requires
        match x {
            Some(x) => !less(x, file_prefix(id)) && !starts_with(x, file_prefix(id))
                && forall|k: Key| !less(k, file_prefix(id)) && less(k, x) ==> (#[trigger] t(k)) is None,
            None => forall|k: Key| !less(k, file_prefix(id)) ==> (#[trigger] t(k)) is None,
        },
    ensures forall|i: u64| (#[trigger] t(piece_key(id, i))) is None,
{
    reveal(piece_key);
    let p = file_prefix(id);
    assert(p + seq![] =~= p);
    assert forall|i: u64| (#[trigger] t(piece_key(id, i))) is None by {
        lemma_same_start(p, be(i), seq![]);
        if let Some(x) = x {
            if !less(p + be(i), x) { lemma_between(p, seq![], be(i), x); }
        }
    }
}

/// If the first key from here on is no entry of this folder, then there are none.
proof fn lemma_no_more_entries(t: Look, id: u64, from: Name, x: Option<Key>)
    requires
        match x {
            Some(x) => !less(x, entry_key(id, from)) && !starts_with(x, folder_prefix(id))
                && forall|k: Key| !less(k, entry_key(id, from)) && less(k, x) ==> (#[trigger] t(k)) is None,
            None => forall|k: Key| !less(k, entry_key(id, from)) ==> (#[trigger] t(k)) is None,
        },
    ensures forall|n: Name| !less(n, from) ==> (#[trigger] t(entry_key(id, n))) is None,
{
    reveal(entry_key);
    let p = folder_prefix(id);
    assert forall|n: Name| !less(n, from) implies (#[trigger] t(entry_key(id, n))) is None by {
        lemma_same_start(p, n, from);
        if let Some(x) = x {
            if !less(p + n, x) { lemma_between(p, from, n, x); }
        }
    }
}

// ------------------------------------------------------------ New files

proof fn lemma_pieces_same(t: Look, u: Look, id: u64, size: u64)
    requires has_pieces(t, id, size), forall|i: u64| #[trigger] u(piece_key(id, i)) == t(piece_key(id, i)),
    ensures has_pieces(u, id, size), contents(u, id, size) == contents(t, id, size),
{
    assert forall|i: u64| 1000 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
        assert(t(piece_key(id, i)) is Some);
    }
    assert(contents(u, id, size) =~= contents(t, id, size));
}

proof fn lemma_keeps<D: Device>(new: Volume<D>, old: Volume<D>, id: u64)
    requires
        old.next <= new.next,
        forall|f: u64| f != id && f < old.next && is_unused(old.ids@, f) ==> #[trigger] is_unused(new.ids@, f),
        forall|f: u64, i: u64| f != id && f < old.next && is_unused(old.ids@, f) ==> #[trigger] new.look()(piece_key(f, i)) == old.look()(piece_key(f, i)),
        forall|f: u64| f != id && (#[trigger] old.look()(note_key(f))) is Some ==> new.look()(note_key(f)) is Some,
    ensures new.keeps(old, id),
{
    assert forall|n: NewFile| #[trigger] old.has_new(n) && n.id != id implies new.has_new(n) by {
        lemma_pieces_same(old.look(), new.look(), n.id, n.size);
    }
}

proof fn lemma_keeps_joined<D: Device>(c: Volume<D>, b: Volume<D>, a: Volume<D>, id: u64)
    requires c.keeps(b, id), b.keeps(a, id), !b.failed(),
    ensures c.keeps(a, id),
{
    if !c.failed() {
        assert forall|n: NewFile| #[trigger] a.has_new(n) && n.id != id implies c.has_new(n) by { assert(b.has_new(n)); }
    }
}

pub proof fn lemma_quiet_joined<D: Device>(c: Volume<D>, b: Volume<D>, a: Volume<D>)
    requires c.quiet(b), b.quiet(a), !b.failed(),
    ensures c.quiet(a),
{
    lemma_safe_joined(c.history(), b.history(), a.history(), a.files(), a.files());
}

/// First a change, and then nothing that anybody notices.
proof fn lemma_becomes_joined<D: Device>(c: Volume<D>, b: Volume<D>, a: Volume<D>, new: Files)
    requires c.quiet(b), b.becomes(a, new), !b.failed(), !a.failed(),
    ensures c.becomes(a, new),
{
    lemma_safe_weaker_too(c.history(), b.history().len() as int, a.files(), new);
    lemma_safe_joined(c.history(), b.history(), a.history(), a.files(), new);
}

/// How much of this can we add at the end of a file, without beginning another piece?
fn fits_in_piece(size: u64, rest: usize) -> (n: usize)
    requires 0 < rest,
    ensures 0 < n <= rest, size % 1000 + n <= 1000,
{
    let room = 1000 - (size % 1000) as usize;
    if rest < room { rest } else { room }
}

impl<D: Device> Volume<D> {
    /// The last sixteenth of the disk is only for the user: `is_guest` is about everybody else.
    fn has_room(&self, is_guest: bool) -> bool {
        let size = self.table.store.used.size;
        let reserve = if size / 8 < RESERVE { size / 8 } else { RESERVE };
        self.table.store.free > if is_guest && size / 16 > reserve { size / 16 } else { reserve }
    }

    /// Is there enough room for something new? Perhaps only after a commit.
    fn make_room(&mut self, is_guest: bool) -> (r: Result<bool, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).same(*old(self)), forall|id: u64| final(self).keeps(*old(self), id),
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
            r is Ok ==> !final(self).failed(),
    {
        proof {
            lemma_nothing_happened(*self);
            assert forall|id: u64| self.keeps(*old(self), id) by { lemma_keeps(*self, *self, id); }
        }
        if self.has_room(is_guest) { return Ok(true); }
        if self.table.store.log.len() == 0 { return Ok(false); }
        let nothing: Vec<Change> = Vec::new();
        let next = self.next;
        let r = self.change(&nothing, next, self.ids);
        proof {
            if !self.failed() {
                assert forall|id: u64| self.keeps(*old(self), id) by { lemma_keeps(*self, *old(self), id); }
            }
        }
        r?;
        Ok(self.has_room(is_guest))
    }

    /// Start with a new file. Nobody sees it until `finish`.
    pub fn begin(&mut self, is_guest: bool) -> (r: Result<NewFile, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).quiet(*old(self)),
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
            r matches Ok(n) ==> !final(self).failed() && final(self).has_new(n) && n.data@.len() == 0 && n.id == old(self).next
                && final(self).keeps(*old(self), n.id),
            !final(self).failed() ==> final(self).ids == old(self).ids && final(self).next >= old(self).next,
            r is Err ==> final(self).keeps(*old(self), old(self).next),
    {
        let ghost v0 = *self;
        let id = self.next;
        if !self.make_room(is_guest)? || id == u64::MAX { return Err(Problem::Full); }
        let ghost v1 = *self;
        let key = note_key_of(id);
        let nothing: Vec<u8> = Vec::new();
        proof {
            lemma_keys();
            lemma_unnoticed(v0.look(), put(v0.look(), key@, Some(nothing@)), v0.ids@, id, (id + 1) as u64);
        }
        let r = self.step(key, Some(nothing), id + 1);
        proof {
            lemma_quiet_joined(*self, v1, v0);
            if !self.failed() { lemma_keeps(*self, v0, id); }
        }
        r?;
        let ghost data = Seq::<u8>::empty();
        assert(contents(self.look(), id, 0) =~= data);
        Ok(NewFile { id, size: 0, data: Ghost(data) })
    }

    /// The same for what still belongs into the last piece.
    fn append_piece(&mut self, new: &mut NewFile, more: &[u8]) -> (r: Result<(), Problem>)
        requires
            old(self).ok(), !old(self).failed(), old(self).has_new(*old(new)), 0 < more@.len(), old(new).size % 1000 + more@.len() <= 1000,
        ensures
            final(self).quiet(*old(self)), final(new).id == old(new).id, final(self).keeps(*old(self), old(new).id),
            !final(self).failed() ==> final(self).has_new(*final(new)) && final(self).ids == old(self).ids && final(self).next == old(self).next,
            r is Ok ==> !final(self).failed() && final(new).data@ == old(new).data@ + more@ && final(new).size == old(new).size + more@.len(),
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
    {
        let ghost (v1, n1) = (*self, *new);
        proof { lemma_nothing_happened(v1); lemma_keeps(v1, v1, new.id); }
        let id = new.id;
        let (i, skip) = (new.size / 1000, new.size % 1000);
        if u64::MAX - new.size < more.len() as u64 { return Err(Problem::Full); }
        let key = piece_key_of(id, i);
        let mut v: Vec<u8> = Vec::with_capacity(1000);
        if skip > 0 {
            let r = self.get(&key);
            proof { if !self.failed() { lemma_keeps(*self, v1, id); } }
            assert(1000 * i < new.size);
            assert(v1.look()(piece_key(id, i)) is Some);
            match r? {
                Some(old) => { v = old; }
                None => { assert(false); }
            }
        }
        let ghost v2 = *self;
        push_all(&mut v, more);
        proof {
            let u = put(v2.look(), key@, Some(v@));
            assert(v@ =~= (if skip == 0 { seq![] } else { v1.look()(piece_key(id, i))->0 }) + more@);
            lemma_longer(v1.look(), id, new.size, i, more@, v@);
            lemma_keys();
            lemma_unnoticed(v1.look(), u, v1.ids@, v1.next, v1.next);
        }
        let next = self.next;
        let r = self.step(key, Some(v), next);
        proof {
            lemma_quiet_joined(*self, v2, v1);
            if !self.failed() { lemma_keys(); lemma_keeps(*self, v1, id); }
        }
        r?;
        new.size = new.size + more.len() as u64;
        new.data = Ghost(n1.data@ + more@);
        Ok(())
    }

    /// Make room first, if necessary.
    fn append_some(&mut self, new: &mut NewFile, more: &[u8], is_guest: bool) -> (r: Result<(), Problem>)
        requires
            old(self).ok(), !old(self).failed(), old(self).has_new(*old(new)), 0 < more@.len(), old(new).size % 1000 + more@.len() <= 1000,
        ensures
            final(self).quiet(*old(self)), final(new).id == old(new).id, final(self).keeps(*old(self), old(new).id),
            !final(self).failed() ==> final(self).has_new(*final(new)) && final(self).ids == old(self).ids && final(self).next == old(self).next,
            r is Ok ==> !final(self).failed() && final(new).data@ == old(new).data@ + more@ && final(new).size == old(new).size + more@.len(),
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
    {
        let ghost v0 = *self;
        if !self.make_room(is_guest)? { return Err(Problem::Full); }
        let ghost v1 = *self;
        proof {
            lemma_pieces_same(v0.look(), v1.look(), new.id, new.size);
            assert(v1.has_new(*new));
        }
        let ghost id = new.id;
        let r = self.append_piece(new, more);
        proof {
            lemma_quiet_joined(*self, v1, v0);
            lemma_keeps_joined(*self, v1, v0, id);
        }
        r
    }

    /// Write more at the end of a new file. If the disk is full, a part of it may be there.
    pub fn append(&mut self, new: &mut NewFile, more: &[u8], is_guest: bool) -> (r: Result<(), Problem>)
        requires old(self).ok(), !old(self).failed(), old(self).has_new(*old(new)),
        ensures
            final(self).quiet(*old(self)), final(new).id == old(new).id, final(self).keeps(*old(self), old(new).id),
            !final(self).failed() ==> final(self).has_new(*final(new)) && final(self).ids == old(self).ids && final(self).next == old(self).next,
            r is Ok ==> !final(self).failed() && final(new).data@ == old(new).data@ + more@,
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
    {
        let ghost (v0, n0) = (*self, *new);
        let mut at: usize = 0;
        proof {
            lemma_nothing_happened(v0);
            lemma_keeps(v0, v0, new.id);
            assert(n0.data@ + more@.take(0) =~= n0.data@);
        }
        while at < more.len()
            invariant
                at <= more@.len(), v0 == *old(self), n0 == *old(new), v0.ok(), !v0.failed(), !self.failed(), self.quiet(v0), self.keeps(v0, n0.id),
                n0.id == new.id, self.has_new(*new), new.data@ == n0.data@ + more@.take(at as int),
                self.ids == v0.ids, self.next == v0.next,
            decreases more@.len() - at,
        {
            let ghost v1 = *self;
            let n = fits_in_piece(new.size, more.len() - at);
            let r = self.append_some(new, vstd::slice::slice_subrange(more, at, at + n), is_guest);
            proof {
                lemma_quiet_joined(*self, v1, v0);
                lemma_keeps_joined(*self, v1, v0, n0.id);
            }
            r?;
            at += n;
            assert(new.data@ =~= n0.data@ + more@.take(at as int));
        }
        assert(more@.take(at as int) =~= more@);
        Ok(())
    }

    /// Remove what we have about this number, which belongs to nothing any more. Returns whether all
    /// is gone. Otherwise a note stays, and we go on when the system starts the next time.
    pub fn clean(&mut self, id: u64) -> (r: Result<bool, Problem>)
        requires old(self).ok(), !old(self).failed(), is_unused(old(self).ids@, id),
        ensures
            final(self).quiet(*old(self)), final(self).keeps(*old(self), id),
            !final(self).failed() ==> final(self).ids == old(self).ids && final(self).next == old(self).next,
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r is Ok ==> !final(self).failed(),
    {
        let ghost v0 = *self;
        proof { lemma_nothing_happened(v0); lemma_keeps(v0, v0, id); }
        let prefix = prefix_of(2, id);
        let mut steps = u64::MAX;
        while steps > 0
            invariant
                v0 == *old(self), v0.ok(), !v0.failed(), self.ok(), !self.failed(), self.quiet(v0), self.keeps(v0, id),
                self.ids == v0.ids, self.next == v0.next, is_unused(v0.ids@, id), prefix@ == file_prefix(id),
            decreases steps,
        {
            steps -= 1;
            let ghost v1 = *self;
            let next = self.next;
            let r = self.first(&prefix);
            proof {
                lemma_quiet_joined(*self, v1, v0);
                if !self.failed() { lemma_keeps(*self, v1, id); }
                lemma_keeps_joined(*self, v1, v0, id);
            }
            let r = r?;
            let ghost v2 = *self;
            let (key, is_last) = match &r {
                Some(e) => if begins_with(&e.key, &prefix) { (copy_of(e.key.as_slice(), 0, e.key.len()), false) } else { (note_key_of(id), true) },
                None => (note_key_of(id), true),
            };
            if key.len() > LONGEST_KEY { return Ok(false); }
            proof {
                if r is Some { assert(r->0.key@.subrange(0, r->0.key@.len() as int) =~= r->0.key@); }
                lemma_keys();
                if !is_last { lemma_file_prefix(id, key@); } else {
                    lemma_no_more_pieces(v2.look(), id, if r is Some { Some(r->0.key@) } else { None });
                }
                lemma_unnoticed(v2.look(), put(v2.look(), key@, None), v2.ids@, next, next);
            }
            let r = self.step(key, None, next);
            proof {
                lemma_quiet_joined(*self, v2, v0);
                if !self.failed() { lemma_keeps(*self, v2, id); }
                lemma_keeps_joined(*self, v2, v0, id);
            }
            match r {
                Ok(()) => if is_last { return Ok(true); },
                Err(Problem::Disk) => return Err(Problem::Disk),
                Err(_) => return Ok(false),
            }
        }
        Ok(false)
    }
}

/// Whatever loses its name gets a note.
proof fn lemma_nothing_lost(t: Look, u: Look, ids: Items, next: u64, new: Items, p: Place)
    requires
        good(t, ids, next), forall|f: u64, i: u64| #[trigger] u(piece_key(f, i)) == t(piece_key(f, i)),
        forall|q: Place| q != p && #[trigger] ids.contains_key(q) ==> new.contains_key(q) && new[q] == ids[q],
        ids.contains_key(p) && !ids[p].is_folder ==> u(note_key(ids[p].id)) is Some,
        forall|f: u64| (#[trigger] t(note_key(f))) is Some ==> u(note_key(f)) is Some || is_file(new, f),
    ensures no_piece_lost(u, new),
{
    assert forall|f: u64, i: u64| (#[trigger] u(piece_key(f, i))) is Some implies u(note_key(f)) is Some || is_file(new, f) by {
        assert(t(piece_key(f, i)) is Some);
        if t(note_key(f)) is None {
            let q = choose|q: Place| #[trigger] ids.contains_key(q) && !ids[q].is_folder && ids[q].id == f;
            if q != p { assert(new.contains_key(q) && new[q] == ids[q]); }
        }
    }
}

/// These hold for up to three changes.
proof fn lemma_puts(t: Look, cs: Seq<Change>)
    requires 1 <= cs.len() <= 3,
    ensures ({
        let one = put(t, cs[0].key@, wanted(&cs[0].value));
        &&& cs.len() == 1 ==> puts(t, cs) == one
        &&& cs.len() == 2 ==> puts(t, cs) == put(one, cs[1].key@, wanted(&cs[1].value))
        &&& cs.len() == 3 ==> puts(t, cs) == put(put(one, cs[1].key@, wanted(&cs[1].value)), cs[2].key@, wanted(&cs[2].value))
    }),
{
    reveal_with_fuel(puts, 4);
    if cs.len() >= 2 { assert(cs.drop_last().drop_last() =~= cs.take(cs.len() - 2)); }
    if cs.len() == 3 { assert(cs.drop_last().drop_last().drop_last() =~= seq![]); }
}

proof fn lemma_entry_key_len(id: u64, n: Name)
    ensures entry_key(id, n).len() == 9 + n.len(),
{
    reveal(entry_key);
}

/// If nobody notices anything, then that also is right on the way to other files.
pub proof fn lemma_quiet_is_safe<D: Device>(new: Volume<D>, old: Volume<D>)
    requires new.quiet(old), !old.failed(),
    ensures forall|f: Files| #[trigger] always_safe(new.history(), old.history().len() as int, old.files(), f),
{
    assert forall|f: Files| #[trigger] always_safe(new.history(), old.history().len() as int, old.files(), f) by {
        lemma_safe_weaker(new.history(), old.history().len() as int, old.files(), f);
    }
}

pub proof fn lemma_nothing_happened<D: Device>(v: Volume<D>)
    requires v.ok(),
    ensures v.same(v), v.quiet(v),
{
    assert(v.history().take(v.history().len() as int) =~= v.history());
}

// --------------------------------------------------------- What a request does

/// The last name in a path, and where the rest ends.
pub fn split(path: &[u8]) -> (r: Option<(usize, usize)>)
    ensures match r {
        None => names_of(path@).len() == 0,
        Some((b, c)) => b < c <= path@.len() && names_of(path@) == names_of(path@.take(b as int)).push(path@.subrange(b as int, c as int)),
    },
{
    let ghost s = path@;
    let mut c = path.len();
    assert(s.take(c as int) =~= s);
    while c > 0 && path[c - 1] == SLASH
        invariant c <= s.len(), s == path@, names_of(s) == names_of(s.take(c as int)),
        decreases c,
    {
        assert(s.take(c as int).drop_last() =~= s.take(c - 1));
        c -= 1;
    }
    if c == 0 {
        assert(s.take(0) =~= seq![]);
        return None;
    }
    let mut b = c;
    assert(s.subrange(c as int, c as int) =~= seq![]);
    assert(last_name(s.take(c as int)) + seq![] =~= last_name(s.take(c as int)));
    while b > 0 && path[b - 1] != SLASH
        invariant
            b <= c <= s.len(), s == path@, names_before(s.take(c as int)) == names_before(s.take(b as int)),
            last_name(s.take(c as int)) == last_name(s.take(b as int)) + s.subrange(b as int, c as int),
        decreases b,
    {
        let t = b - 1;
        proof {
            assert(s.take(b as int).drop_last() =~= s.take(t as int));
            assert(last_name(s.take(b as int)) + s.subrange(b as int, c as int)
                =~= last_name(s.take(t as int)) + s.subrange(t as int, c as int));
        }
        b = t;
    }
    proof {
        if b > 0 { assert(s.take(b as int).last() == SLASH); }
        assert(last_name(s.take(b as int)) =~= seq![]);
        assert(last_name(s.take(c as int)) =~= s.subrange(b as int, c as int));
        if b == c { assert(s.take(c as int).last() != SLASH); }
    }
    Some((b, c))
}

pub enum Reply {
    Done,
    /// A folder, or a file and its length.
    Is(Option<u64>),
    Data(Vec<u8>),
    NotFound,
    BadName,
    WrongKind,
    NotAllowed,
}

impl Reply {
    pub open spec fn answer(self) -> Answer {
        match self {
            Reply::Done => Answer::Done,
            Reply::Is(None) => Answer::Is(None),
            Reply::Is(Some(n)) => Answer::Is(Some(n as nat)),
            Reply::Data(v) => Answer::Data(v@),
            Reply::NotFound => Answer::NotFound,
            Reply::BadName => Answer::BadName,
            Reply::WrongKind => Answer::WrongKind,
            Reply::NotAllowed => Answer::NotAllowed,
        }
    }
}

proof fn lemma_up_is_there<D: Device>(v: Volume<D>, p: Place)
    requires v.ok(), !v.failed(), v.ids@.contains_key(p), p.len() > 0,
    ensures v.ids@.contains_key(p.drop_last()),
{
    lemma_files_are_tree(v.look(), v.ids@, v.next);
    assert(v.files().contains_key(p));
    assert(is_folder(v.files(), p.drop_last()));
}

impl<D: Device> Volume<D> {
    /// EXACTLY WHAT THE SPECIFICATION SAYS. The answer is the one from `serve`, and the files
    /// afterwards too. At every moment in between, a power failure leaves one or the other.
    pub open spec fn did(self, old: Volume<D>, p: Place, q: Request, r: Result<Reply, Problem>) -> bool {
        let new = serve(old.files(), p, q, true);
        &&& self.ok() && goes_on(self.history(), old.history())
        &&& always_safe(self.history(), old.history().len() as int, old.files(), new.0)
        &&& r matches Ok(reply) ==> !self.failed() && self.files() == new.0 && reply.answer() == new.1
        &&& r == Err::<Reply, _>(Problem::Full) ==> !self.failed() && self.files() == old.files()
                && serve(old.files(), p, q, false) == (old.files(), Answer::Full)
        &&& r matches Err(e) ==> e != Problem::Format && (self.failed() <==> e == Problem::Disk)
    }

    /// The folder that something is in, if there is one, and what is there now.
    fn find_both(&mut self, path: &[u8], b: usize, c: usize) -> (r: Result<Option<(Item, Option<Item>)>, Problem>)
        requires
            old(self).ok(), !old(self).failed(), b < c <= path@.len(),
            names_of(path@) == names_of(path@.take(b as int)).push(path@.subrange(b as int, c as int)),
        ensures
            final(self).same(*old(self)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && {
                let (ids, up) = (old(self).ids@, names_of(path@.take(b as int)));
                match x {
                    Some((folder, item)) => item_at(ids, up) == Some(folder) && folder.is_folder && item == item_at(ids, names_of(path@)),
                    None => !(ids.contains_key(up) && ids[up].is_folder),
                }
            },
    {
        let ghost v0 = *self;
        let up = self.find(vstd::slice::slice_subrange(path, 0, b))?;
        assert(path@.subrange(0, b as int) =~= path@.take(b as int));
        let ghost v1 = *self;
        match up {
            Some(folder) if folder.is_folder => {
                let r = self.child(folder, vstd::slice::slice_subrange(path, b, c), Ghost(names_of(path@.take(b as int))));
                proof { lemma_same_joined(*self, v1, v0); }
                Ok(Some((folder, r?)))
            }
            _ => Ok(None),
        }
    }

    pub fn look_at(&mut self, path: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures final(self).did(*old(self), names_of(path@), Request::Look, r), final(self).same(*old(self)),
    {
        let r = self.find(path);
        proof { lemma_quiet_is_safe(*self, *old(self)); }
        match r? {
            None => Ok(Reply::NotFound),
            Some(item) => {
                Ok(Reply::Is(if item.is_folder { None } else { Some(item.size) }))
            }
        }
    }

    pub fn read_at(&mut self, path: &[u8], from: u64, count: usize) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).did(*old(self), names_of(path@), Request::Read { from: from as nat, count: count as nat }, r),
            final(self).same(*old(self)),
    {
        let r = self.find(path);
        proof { lemma_quiet_is_safe(*self, *old(self)); }
        let ghost v1 = *self;
        match r? {
            None => Ok(Reply::NotFound),
            Some(item) => {
                if item.is_folder { return Ok(Reply::WrongKind); }
                let r = self.read(item, from, count, Ghost(names_of(path@)));
                proof {
                    lemma_same_joined(*self, v1, *old(self));
                    lemma_quiet_is_safe(*self, *old(self));
                }
                Ok(Reply::Data(r?))
            }
        }
    }

    /// Give a new file its name. If there is a file with this name, the new one takes its place.
    pub fn finish(&mut self, new: &NewFile, path: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(), old(self).has_new(*new),
        ensures
            final(self).did(*old(self), names_of(path@), Request::Write { data: new.data@ }, r),
            final(self).keeps(*old(self), new.id),
            // Otherwise we still have it.
            !final(self).failed() && !(r matches Ok(Reply::Done)) ==> final(self).has_new(*new),
    {
        let ghost (v0, p, t) = (*self, names_of(path@), self.look());
        proof { lemma_nothing_happened(v0); lemma_quiet_is_safe(v0, v0); lemma_keeps(v0, v0, new.id); }
        let Some((b, c)) = split(path) else { return Ok(Reply::WrongKind) };
        let ghost up = names_of(path@.take(b as int));
        assert(p.drop_last() =~= up && p.last() == path@.subrange(b as int, c as int));
        let r = self.find_both(path, b, c);
        let ghost v1 = *self;
        proof { lemma_quiet_is_safe(v1, v0); if !self.failed() { lemma_keeps(v1, v0, new.id); } }
        let Some((folder, old_item)) = r? else { return Ok(Reply::NotFound) };
        if let Some(old) = old_item {
            if old.is_folder { return Ok(Reply::WrongKind); }
        }
        if c - b > LONGEST_NAME { return Ok(Reply::BadName); }
        let item = Item { is_folder: false, id: new.id, size: new.size };
        let mut cs: Vec<Change> = Vec::new();
        let key = entry_key_of(folder.id, vstd::slice::slice_subrange(path, b, c));
        proof { lemma_entry_key_len(folder.id, p.last()); }
        cs.push(Change { key, value: Some(item_bytes(item)) });
        cs.push(Change { key: note_key_of(new.id), value: None });
        if let Some(old) = old_item { cs.push(Change { key: note_key_of(old.id), value: Some(Vec::new()) }); }
        let ghost ids = v0.ids@.insert(p, item);
        proof {
            let u = puts(t, cs@);
            lemma_keys();
            lemma_puts(t, cs@);
            lemma_pieces_same(t, u, new.id, new.size);
            assert forall|x: u64| (#[trigger] u(note_key(x))) is Some implies x < v0.next && is_unused(ids, x) by {
                assert(x != new.id);
                if let Some(old) = old_item {
                    if x == old.id { assert(v0.ids@.contains_key(p)); } else { assert(t(note_key(x)) is Some); }
                } else {
                    assert(t(note_key(x)) is Some);
                }
            }
            assert(ids.contains_key(p) && ids[p] == item);
            lemma_nothing_lost(t, u, v0.ids@, v0.next, ids, p);
            lemma_named(t, u, v0.ids@, v0.next, v0.next, p, item);
        }
        let next = self.next;
        let r = self.change(&cs, next, Ghost(ids));
        proof {
            lemma_safe_joined(self.history(), v1.history(), v0.history(), v0.files(), files_of(puts(t, cs@), ids));
            if !self.failed() {
                if r is Ok { lemma_keys(); lemma_puts(t, cs@); }
                lemma_keeps(*self, v0, new.id);
            }
        }
        r?;
        let ghost v2 = *self;
        if let Some(old) = old_item {
            assert(is_unused(ids, old.id)) by { assert(v0.ids@.contains_key(p)); }
            let r = self.clean(old.id);
            proof {
                lemma_becomes_joined(*self, v2, v0, files_of(puts(t, cs@), ids));
                if !self.failed() {
                    // No new file has the number of the old one.
                    assert forall|n: NewFile| #[trigger] v0.has_new(n) && n.id != new.id implies self.has_new(n) by {
                        assert(v2.has_new(n));
                        assert(n.id != old.id) by { assert(v0.ids@.contains_key(p)); }
                    }
                }
            }
            r?;
        }
        Ok(Reply::Done)
    }

    /// The same, but if that does not work, the new file is gone too.
    pub fn finish_or_forget(&mut self, new: &NewFile, path: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(), old(self).has_new(*new),
        ensures
            final(self).did(*old(self), names_of(path@), Request::Write { data: new.data@ }, r),
            final(self).keeps(*old(self), new.id),
    {
        let ghost v0 = *self;
        let r = self.finish(new, path);
        let ghost v1 = *self;
        match r { Ok(Reply::Done) => return r, Err(Problem::Disk) => return r, _ => {} }
        assert(v1.has_new(*new));
        assert(self.files() == v0.files());
        let r2 = self.clean(new.id);
        proof {
            let f = serve(v0.files(), names_of(path@), Request::Write { data: new.data@ }, true).0;
            lemma_safe_weaker(self.history(), v1.history().len() as int, v0.files(), f);
            lemma_safe_joined(self.history(), v1.history(), v0.history(), v0.files(), f);
            lemma_keeps_joined(*self, v1, v0, new.id);
        }
        r2?;
        r
    }

    pub fn make_folder(&mut self, path: &[u8], is_guest: bool) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).did(*old(self), names_of(path@), Request::MakeFolder, r), final(self).keeps(*old(self), old(self).next),
    {
        let ghost (v0, p, t) = (*self, names_of(path@), self.look());
        let id = self.next;
        proof { lemma_nothing_happened(v0); lemma_quiet_is_safe(v0, v0); lemma_keeps(v0, v0, id); }
        let Some((b, c)) = split(path) else { return Ok(Reply::WrongKind) };
        let ghost up = names_of(path@.take(b as int));
        assert(p.drop_last() =~= up && p.last() == path@.subrange(b as int, c as int));
        let r = self.find_both(path, b, c);
        let ghost v1 = *self;
        proof { lemma_quiet_is_safe(v1, v0); if !self.failed() { lemma_keeps(v1, v0, id); } }
        let Some((folder, old_item)) = r? else { return Ok(Reply::NotFound) };
        if old_item.is_some() { return Ok(Reply::WrongKind); }
        if c - b > LONGEST_NAME { return Ok(Reply::BadName); }
        let r = self.make_room(is_guest);
        let ghost v2 = *self;
        proof { lemma_same_joined(v2, v1, v0); lemma_quiet_is_safe(v2, v0); if !self.failed() { lemma_keeps(v2, v0, id); } }
        if !r? || id == u64::MAX { return Err(Problem::Full); }
        let item = Item { is_folder: true, id, size: 0 };
        let mut cs: Vec<Change> = Vec::new();
        let key = entry_key_of(folder.id, vstd::slice::slice_subrange(path, b, c));
        proof { lemma_entry_key_len(folder.id, p.last()); }
        cs.push(Change { key, value: Some(item_bytes(item)) });
        let ghost ids = v0.ids@.insert(p, item);
        proof {
            let u = puts(t, cs@);
            lemma_keys();
            lemma_puts(t, cs@);
            assert forall|x: u64| (#[trigger] u(note_key(x))) is Some implies x < id + 1 && is_unused(ids, x) by {
                assert(t(note_key(x)) is Some);
            }
            lemma_nothing_lost(t, u, v0.ids@, v0.next, ids, p);
            lemma_named(t, u, v0.ids@, id, (id + 1) as u64, p, item);
        }
        let r = self.change(&cs, id + 1, Ghost(ids));
        proof {
            lemma_safe_joined(self.history(), v2.history(), v0.history(), v0.files(), files_of(puts(t, cs@), ids));
            if !self.failed() {
                if r is Ok { lemma_keys(); lemma_puts(t, cs@); }
                lemma_keeps(*self, v0, id);
            }
        }
        r?;
        Ok(Reply::Done)
    }

    /// Is this thing, which is at `p`, what the path leads to, or a folder on the way? All of that has to be there.
    fn is_on_the_way(&mut self, item: Item, path: &[u8], p: Ghost<Place>) -> (r: Result<bool, Problem>)
        requires
            old(self).ok(), !old(self).failed(), item_at(old(self).ids@, p@) == Some(item), p@.len() > 0,
            old(self).ids@.contains_key(names_of(path@)),
        ensures
            final(self).same(*old(self)), r matches Err(e) ==> e == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && x == is_in(p@, names_of(path@)),
        decreases path@.len(),
    {
        hide(names_of);
        let ghost (v0, here) = (*self, names_of(path@));
        let now = self.find(path)?;
        assert(here.subrange(0, here.len() as int) =~= here);
        if let Some(now) = now {
            if now.id == item.id {
                assert(v0.ids@.contains_key(here) && v0.ids@.contains_key(p@));
                return Ok(true);
            }
        }
        let Some((b, c)) = split(path) else { return Ok(false) };
        let ghost v1 = *self;
        let up = vstd::slice::slice_subrange(path, 0, b);
        proof {
            assert(up@ =~= path@.take(b as int));
            assert(here.drop_last() =~= names_of(up@));
            lemma_up_is_there(v0, here);
            lemma_in_folder(p@, here);
        }
        let r = self.is_on_the_way(item, up, p);
        proof { lemma_same_joined(*self, v1, v0); }
        r
    }

    /// Give something another place, with everything in it. That takes only one change, however much it is.
    pub fn move_to(&mut self, path: &[u8], to: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).did(*old(self), names_of(path@), Request::Move { to: to@ }, r), final(self).keeps(*old(self), old(self).next),
    {
        let ghost (v0, p, n, t) = (*self, names_of(path@), names_of(to@), self.look());
        proof { lemma_nothing_happened(v0); lemma_quiet_is_safe(v0, v0); lemma_keeps(v0, v0, v0.next); }
        let Some((b, c)) = split(path) else { return Ok(Reply::WrongKind) };
        let ghost up = names_of(path@.take(b as int));
        assert(p.drop_last() =~= up && p.last() == path@.subrange(b as int, c as int));
        let r = self.find_both(path, b, c);
        let ghost v1 = *self;
        proof { lemma_quiet_is_safe(v1, v0); if !self.failed() { lemma_keeps(v1, v0, v0.next); } }
        let Some((folder, item)) = r? else { return Ok(Reply::NotFound) };
        let Some(item) = item else { return Ok(Reply::NotFound) };
        let Some((d, e)) = split(to) else { return Ok(Reply::WrongKind) };
        let ghost above = names_of(to@.take(d as int));
        assert(n.drop_last() =~= above && n.last() == to@.subrange(d as int, e as int));
        let r = self.find_both(to, d, e);
        let ghost v2 = *self;
        proof { lemma_same_joined(v2, v1, v0); lemma_quiet_is_safe(v2, v0); if !self.failed() { lemma_keeps(v2, v0, v0.next); } }
        let Some((new_folder, there)) = r? else { return Ok(Reply::NotFound) };
        if there.is_some() { return Ok(Reply::WrongKind); }
        assert(v0.ids@.contains_key(p) && !v0.ids@.contains_key(n) && v0.ids@.contains_key(above));
        let r = self.is_on_the_way(item, vstd::slice::slice_subrange(to, 0, d), Ghost(p));
        let ghost v3 = *self;
        proof {
            assert(to@.subrange(0, d as int) =~= to@.take(d as int));
            lemma_same_joined(v3, v2, v0);
            lemma_quiet_is_safe(v3, v0);
            if !self.failed() { lemma_keeps(v3, v0, v0.next); }
            lemma_in_folder(p, n);
        }
        if r? { return Ok(Reply::WrongKind); }
        if e - d > LONGEST_NAME { return Ok(Reply::BadName); }
        let mut cs: Vec<Change> = Vec::new();
        let key = entry_key_of(folder.id, vstd::slice::slice_subrange(path, b, c));
        let new_key = entry_key_of(new_folder.id, vstd::slice::slice_subrange(to, d, e));
        proof {
            lemma_child(t, v0.ids@, v0.next, up, p.last());
            assert(up.push(p.last()) =~= p);
            lemma_entry_key_len(folder.id, p.last());
            lemma_entry_key_len(new_folder.id, n.last());
        }
        cs.push(Change { key, value: None });
        cs.push(Change { key: new_key, value: Some(item_bytes(item)) });
        let ghost ids = relocated(v0.ids@, p, n);
        proof {
            let u = puts(t, cs@);
            lemma_keys();
            lemma_puts(t, cs@);
            assert(above.push(n.last()) =~= n);
            // These are two different entries.
            if folder.id == new_folder.id && p.last() == n.last() { assert(up == above); assert(p == n); }
            lemma_moved(t, u, v0.ids@, v0.next, p, n);
        }
        let next = self.next;
        let r = self.change(&cs, next, Ghost(ids));
        proof {
            lemma_safe_joined(self.history(), v3.history(), v0.history(), v0.files(), files_of(puts(t, cs@), ids));
            if !self.failed() {
                if r is Ok {
                    lemma_keys();
                    lemma_puts(t, cs@);
                    lemma_moved_unused(t, v0.ids@, v0.next, p, n);
                }
                lemma_keeps(*self, v0, v0.next);
            }
        }
        r?;
        Ok(Reply::Done)
    }
}

// ---------------------------------------------------- Listing and removing

/// `r` is what comes right after the name `after` in a folder, in the order of the names. `None`
/// for `after` is before all of them.
pub open spec fn is_next_entry(e: IMap<Name, Outside>, after: Option<Name>, r: Option<(Name, Outside)>) -> bool {
    let is_later = |n: Name| match after { Some(a) => less(a, n), None => true };
    match r {
        Some((n, o)) => e.contains_key(n) && e[n] == o && is_later(n)
            && forall|m: Name| #[trigger] e.contains_key(m) && is_later(m) ==> !less(m, n),
        None => forall|m: Name| #[trigger] e.contains_key(m) ==> !is_later(m),
    }
}

pub struct Found {
    pub name: Vec<u8>,
    /// `None` for a folder, or the length of the file.
    pub size: Option<u64>,
}

pub open spec fn found(r: Option<Found>) -> Option<(Name, Outside)> {
    match r {
        Some(f) => Some((f.name@, match f.size { Some(n) => Some(n as nat), None => None })),
        None => None,
    }
}

impl<D: Device> Volume<D> {
    /// What comes after this name in a folder?
    fn next_in(&mut self, folder: Item, after: &Option<Vec<u8>>, p: Ghost<Place>) -> (r: Result<Option<Found>, Problem>)
        requires old(self).ok(), !old(self).failed(), item_at(old(self).ids@, p@) == Some(folder), folder.is_folder,
        ensures
            final(self).same(*old(self)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && is_next_entry(entries(old(self).files(), p@), wanted(after), found(x)),
    {
        let ghost (v0, t, ids, e) = (*self, self.look(), self.ids@, entries(self.files(), p@));
        let mut from: Vec<u8> = Vec::new();
        if let Some(a) = after {
            push_all(&mut from, a.as_slice());
            from.push(0);
            assert(from@ =~= a@.push(0));
        }
        let ghost is_later = |n: Name| match wanted(after) { Some(a) => less(a, n), None => true };
        proof {
            assert forall|n: Name| #[trigger] less(n, from@) <==> !is_later(n) by {
                if let Some(a) = after { lemma_next_name(a@, n); } else { assert(from@ =~= seq![]); }
            }
            assert forall|n: Name| #[trigger] e.contains_key(n) <==> t(entry_key(folder.id, n)) is Some by {
                lemma_child(t, ids, v0.next, p@, n);
            }
        }
        let key = entry_key_of(folder.id, from.as_slice());
        let prefix = prefix_of(1, folder.id);
        let r = self.first(&key)?;
        if let Some(x) = r {
            if begins_with(&x.key, &prefix) {
                proof { lemma_folder_prefix(folder.id, x.key@); }
                let name = copy_of(x.key.as_slice(), 9, x.key.len());
                let ghost n = name@;
                proof {
                    assert(n =~= x.key@.skip(9));
                    lemma_child(t, ids, v0.next, p@, n);
                    reveal(entry_key);
                    lemma_same_start(folder_prefix(folder.id), n, from@);
                    assert forall|m: Name| #[trigger] e.contains_key(m) && is_later(m) implies !less(m, n) by {
                        lemma_same_start(folder_prefix(folder.id), m, from@);
                        lemma_same_start(folder_prefix(folder.id), m, n);
                        assert(t(entry_key(folder.id, m)) is Some);
                    }
                }
                let Some(item) = read_item(&x.value) else {
                    assert(false);
                    return Ok(None);
                };
                return Ok(Some(Found { name, size: if item.is_folder { None } else { Some(item.size) } }));
            }
            proof { lemma_no_more_entries(t, folder.id, from@, Some(x.key@)); }
        } else {
            proof { lemma_no_more_entries(t, folder.id, from@, None); }
        }
        Ok(None)
    }

    /// What comes after this name in the folder at this place? `Err` in the inside is an answer too.
    pub fn next_at(&mut self, path: &[u8], after: &Option<Vec<u8>>) -> (r: Result<Result<Option<Found>, Reply>, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).same(*old(self)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r matches Ok(x) ==> !final(self).failed() && {
                let (_, answer) = serve(old(self).files(), names_of(path@), Request::List, true);
                match x {
                    Ok(x) => answer matches Answer::Entries(e) && is_next_entry(e, wanted(after), found(x)),
                    Err(reply) => reply.answer() == answer,
                }
            },
    {
        let r = self.find(path)?;
        let ghost v1 = *self;
        match r {
            None => Ok(Err(Reply::NotFound)),
            Some(item) => {
                if !item.is_folder { return Ok(Err(Reply::WrongKind)); }
                let r = self.next_in(item, after, Ghost(names_of(path@)));
                proof { lemma_same_joined(*self, v1, *old(self)); }
                Ok(Ok(r?))
            }
        }
    }

    /// Remove a file, or a folder with nothing in it.
    pub fn remove(&mut self, path: &[u8]) -> (r: Result<Reply, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).did(*old(self), names_of(path@), Request::Remove, r), final(self).keeps(*old(self), old(self).next),
    {
        let ghost (v0, p, t) = (*self, names_of(path@), self.look());
        proof { lemma_nothing_happened(v0); lemma_quiet_is_safe(v0, v0); lemma_keeps(v0, v0, v0.next); }
        let Some((b, c)) = split(path) else { return Ok(Reply::WrongKind) };
        let ghost up = names_of(path@.take(b as int));
        assert(p.drop_last() =~= up && p.last() == path@.subrange(b as int, c as int));
        let r = self.find_both(path, b, c);
        let ghost v1 = *self;
        proof { lemma_quiet_is_safe(v1, v0); if !self.failed() { lemma_keeps(v1, v0, v0.next); } }
        let Some((folder, item)) = r? else { return Ok(Reply::NotFound) };
        let Some(item) = item else { return Ok(Reply::NotFound) };
        if item.is_folder {
            let r = self.next_in(item, &None, Ghost(p));
            proof {
                lemma_same_joined(*self, v1, v0);
                lemma_quiet_is_safe(*self, v0);
                if !self.failed() { lemma_keeps(*self, v0, v0.next); }
            }
            let e = r?;
            if let Some(e) = e {
                proof {
                    assert(entries(v0.files(), p).contains_key(e.name@));
                    assert(v0.files().contains_key(p.push(e.name@)));
                }
                return Ok(Reply::WrongKind);
            }
            assert(is_empty(v0.files(), p)) by {
                assert forall|n: Name| !#[trigger] v0.files().contains_key(p.push(n)) by {
                    if v0.files().contains_key(p.push(n)) { assert(entries(v0.files(), p).contains_key(n)); }
                }
            }
        }
        let ghost v2 = *self;
        let mut cs: Vec<Change> = Vec::new();
        let key = entry_key_of(folder.id, vstd::slice::slice_subrange(path, b, c));
        proof {
            lemma_entry_key_len(folder.id, p.last());
            lemma_child(t, v0.ids@, v0.next, up, p.last());
            assert(up.push(p.last()) =~= p);
        }
        cs.push(Change { key, value: None });
        if !item.is_folder { cs.push(Change { key: note_key_of(item.id), value: Some(Vec::new()) }); }
        let ghost ids = v0.ids@.remove(p);
        proof {
            let u = puts(t, cs@);
            lemma_keys();
            lemma_puts(t, cs@);
            assert forall|x: u64| (#[trigger] u(note_key(x))) is Some implies x < v0.next && is_unused(ids, x) by {
                assert(v0.ids@.contains_key(p));
                if x != item.id || item.is_folder { assert(t(note_key(x)) is Some); }
            }
            if item.is_folder {
                assert forall|n: Name| !v0.ids@.contains_key(#[trigger] p.push(n)) by {
                    assert(!v0.files().contains_key(p.push(n)));
                }
            }
            lemma_nothing_lost(t, u, v0.ids@, v0.next, ids, p);
            lemma_unnamed(t, u, v0.ids@, v0.next, p);
        }
        let next = self.next;
        let r = self.change(&cs, next, Ghost(ids));
        proof {
            lemma_safe_joined(self.history(), v2.history(), v0.history(), v0.files(), files_of(puts(t, cs@), ids));
            if !self.failed() {
                if r is Ok { lemma_keys(); lemma_puts(t, cs@); }
                lemma_keeps(*self, v0, v0.next);
            }
        }
        r?;
        let ghost v3 = *self;
        if !item.is_folder {
            assert(is_unused(ids, item.id)) by { assert(v0.ids@.contains_key(p)); }
            let r = self.clean(item.id);
            proof {
                lemma_becomes_joined(*self, v3, v0, files_of(puts(t, cs@), ids));
                if !self.failed() {
                    assert forall|n: NewFile| #[trigger] v0.has_new(n) && n.id != v0.next implies self.has_new(n) by {
                        assert(v3.has_new(n));
                        assert(n.id != item.id) by { assert(v0.ids@.contains_key(p)); }
                    }
                }
            }
            r?;
        }
        Ok(Reply::Done)
    }

    // ---------------------------------------------------- Starting

    /// A number with a note that it belongs to nothing.
    fn any_note(&mut self) -> (r: Result<Option<u64>, Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).same(*old(self)),
            r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r is Ok ==> !final(self).failed(),
            r matches Ok(Some(id)) ==> is_unused(old(self).ids@, id),
    {
        let mut from: Vec<u8> = Vec::new();
        from.push(3);
        let Some(e) = self.first(&from)? else { return Ok(None) };
        if e.key.len() != 9 || e.key[0] != 3 { return Ok(None); }
        let id = read_word(&e.key, 1);
        proof {
            lemma_word_le(e.key@);
            reveal(note_key);
            assert(note_key(id) =~= e.key@);
            assert(old(self).look()(note_key(id)) is Some);
        }
        Ok(Some(id))
    }

    /// Remove what was unfinished when the system stopped.
    fn clean_all(&mut self) -> (r: Result<(), Problem>)
        requires old(self).ok(), !old(self).failed(),
        ensures
            final(self).quiet(*old(self)), r matches Err(p) ==> p == Problem::Disk && final(self).failed(),
            r is Ok ==> !final(self).failed(),
    {
        let ghost v0 = *self;
        proof { lemma_nothing_happened(v0); }
        let mut steps = u64::MAX;
        while steps > 0
            invariant v0 == *old(self), v0.ok(), !v0.failed(), self.quiet(v0), !self.failed(),
            decreases steps,
        {
            steps -= 1;
            let ghost v1 = *self;
            let r = self.any_note();
            proof { lemma_quiet_joined(*self, v1, v0); }
            let Some(id) = r? else { return Ok(()) };
            let ghost v2 = *self;
            let r = self.clean(id);
            proof { lemma_quiet_joined(*self, v2, v0); }
            if !r? { return Ok(()); }
        }
        Ok(())
    }

    /// Make an empty disk. Everything on it is lost.
    pub fn create(disk: D) -> (r: Result<Volume<D>, Problem>)
        requires disk.ok(),
        ensures r matches Ok(v) ==> v.ok() && !v.failed() && v.files() == Map::<Place, Node>::empty().insert(seq![], Node::Folder),
    {
        let table = Table::create(disk, 1)?;
        let ghost ids = Map::<Place, Item>::empty().insert(seq![], Item { is_folder: true, id: 0, size: 0 });
        let v = Volume { table, next: 1, ids: Ghost(ids), saved_ids: Ghost(ids) };
        proof {
            assert(forall|k: Key| (#[trigger] table_look(table)(k)) == table.at(k));
            assert(v.snap().look() =~= v.look());
            let live = table.store.live();
            assert(good(v.look(), ids, 1));
            assert(v.files() =~= Map::<Place, Node>::empty().insert(seq![], Node::Folder));
        }
        Ok(v)
    }

    /// Go on with the files on this disk. For the proof, `want` says what is there. That it has to
    /// be something proper, or nothing of ours at all, is a promise: nobody else has written to
    /// this disk. A power failure does no harm: `has_files` is just what we promise about that.
    pub fn open(disk: D, want: Ghost<Option<Snap>>) -> (r: Result<Volume<D>, Problem>)
        requires
            disk.ok(),
            match want@ {
                Some(n) => n.ok() && has(disk.history().last().now, n.saved),
                None => !is_clear(disk.history().last().now),
            },
        ensures
            r matches Err(p) ==> p == Problem::Disk || p == Problem::Format && want@ is None,
            r matches Ok(v) ==> v.ok() && !v.failed() && want@ is Some && v.files() == want@->0.files(),
    {
        let ghost pair = match want@ { Some(n) => Some((n.saved, n.blocks)), None => None };
        let table = Table::open(disk, Ghost(pair))?;
        let next = table.store.root.next;
        let ghost n = want@->0;
        let mut v = Volume { table, next, ids: Ghost(n.ids), saved_ids: Ghost(n.ids) };
        proof {
            assert(want@ is Some);
            assert(v.look() =~= n.look());
            assert(v.snap().look() =~= n.look());
        }
        let ghost v0 = v;
        proof { lemma_nothing_happened(v0); }
        v.clean_all()?;
        Ok(v)
    }
}

/// 8 bytes are a number.
proof fn lemma_word_le(k: Seq<u8>)
    requires k.len() == 9,
    ensures le(word(k, 1)) == k.skip(1),
{
    let (a, b, c, d, e, f, g, h) = (k[1], k[2], k[3], k[4], k[5], k[6], k[7], k[8]);
    let n = word(k, 1);
    assert(n == a as u64 | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24 | (e as u64) << 32 | (f as u64) << 40
        | (g as u64) << 48 | (h as u64) << 56);
    assert(n == a as u64 | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24 | (e as u64) << 32 | (f as u64) << 40
        | (g as u64) << 48 | (h as u64) << 56 ==> n as u8 == a && (n >> 8) as u8 == b && (n >> 16) as u8 == c && (n >> 24) as u8 == d
        && (n >> 32) as u8 == e && (n >> 40) as u8 == f && (n >> 48) as u8 == g && (n >> 56) as u8 == h) by (bit_vector);
    assert(le(n) =~= k.skip(1));
}

} // verus!
