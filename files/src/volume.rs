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
use crate::{entries, is_change, is_empty, is_folder, is_in, is_tree, last_name, names_before, names_of, outside, part_of, serve};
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

/// What all entries of a folder begin with, and all pieces of a file.
pub open spec fn folder_prefix(id: u64) -> Key { seq![1u8] + le(id) }
pub open spec fn file_prefix(id: u64) -> Key { seq![2u8] + le(id) }

#[verifier::opaque]
pub open spec fn entry_key(folder: u64, name: Name) -> Key { folder_prefix(folder) + name }

#[verifier::opaque]
pub open spec fn piece_key(id: u64, i: u64) -> Key { file_prefix(id) + le(i) }

#[verifier::opaque]
pub open spec fn note_key(id: u64) -> Key { seq![3u8] + le(id) }

pub open spec fn starts_with(k: Key, p: Key) -> bool { k.len() >= p.len() && k.take(p.len() as int) == p }

proof fn lemma_le(n: u64, m: u64)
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
        lemma_prefix(2, f, le(i)); lemma_prefix(2, g, le(j)); lemma_le(f, g); lemma_le(i, j);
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
        lemma_prefix(2, g, le(i));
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

pub const PIECE_SIZE: usize = 1024;

/// How many bytes piece `i` has.
pub open spec fn piece_len(size: int, i: int) -> int {
    if size - 1024 * i >= 1024 { 1024 } else { size - 1024 * i }
}

/// Are all pieces there?
pub open spec fn has_pieces(t: Look, id: u64, size: u64) -> bool {
    forall|i: u64| 1024 * i < size ==> (#[trigger] t(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int))
}

pub open spec fn contents(t: Look, id: u64, size: u64) -> Seq<u8> {
    Seq::new(size as nat, |j: int| t(piece_key(id, (j / 1024) as u64))->0[j % 1024])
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

/// Is everything in order? All numbers so far are less than `next`.
pub open spec fn good(t: Look, ids: Items, next: u64) -> bool {
    &&& ids.contains_key(seq![]) && ids[seq![]] == (Item { is_folder: true, id: 0, size: 0 })
    &&& forall|p: Place| #[trigger] ids.contains_key(p) ==> ids[p].id < next && (p.len() > 0 ==> entry_ok(t, ids, p))
            && (!ids[p].is_folder ==> has_pieces(t, ids[p].id, ids[p].size))
    &&& forall|p: Place, q: Place| #[trigger] ids.contains_key(p) && #[trigger] ids.contains_key(q) && ids[p].id == ids[q].id ==> p == q
    // Only what has no name is to be removed.
    &&& forall|id: u64| (#[trigger] t(note_key(id))) is Some ==> is_unused(ids, id)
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
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> is_unused(ids, id),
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
            assert forall|i: u64| 1024 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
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
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> is_unused(ids.insert(p, item), id),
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
                assert forall|i: u64| 1024 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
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
        forall|id: u64| (#[trigger] u(note_key(id))) is Some ==> is_unused(ids.remove(p), id),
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
            assert forall|i: u64| 1024 * i < size implies (#[trigger] u(piece_key(id, i)) matches Some(v) && v.len() == piece_len(size as int, i as int)) by {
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

/// More at the end of a file: piece `i` gets longer, or is new.
proof fn lemma_longer(t: Look, id: u64, size: u64, i: u64, more: Seq<u8>, v: Value)
    requires
        has_pieces(t, id, size), i == size / 1024, size % 1024 + more.len() <= 1024, more.len() > 0, size + more.len() <= u64::MAX,
        v == (if size % 1024 == 0 { seq![] } else { t(piece_key(id, i))->0 }) + more,
    ensures ({
        let u = put(t, piece_key(id, i), Some(v));
        let new = (size + more.len()) as u64;
        &&& has_pieces(u, id, new) && contents(u, id, new) == contents(t, id, size) + more
    }),
{
    lemma_keys();
    let u = put(t, piece_key(id, i), Some(v));
    let new = (size + more.len()) as u64;
    if size % 1024 != 0 { assert(t(piece_key(id, i)) is Some); }
    assert(v.len() == size % 1024 + more.len());
    assert forall|j: u64| 1024 * j < new implies (#[trigger] u(piece_key(id, j)) matches Some(w) && w.len() == piece_len(new as int, j as int)) by {
        if j != i {
            assert(j < i);
            assert(t(piece_key(id, j)) is Some);
        }
    }
    let (a, b) = (contents(u, id, new), contents(t, id, size) + more);
    assert forall|j: int| 0 <= j < new implies a[j] == b[j] by {
        let q = j / 1024;
        if q < i {
            assert(q as u64 != i);
            assert(j < size);
        } else {
            assert(q == i);
            if j < size { assert(t(piece_key(id, i)) is Some); } else { assert(v[j % 1024] == more[j - size]); }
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

fn push_number(v: &mut Vec<u8>, n: u64)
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

fn push_all(v: &mut Vec<u8>, s: &[u8])
    ensures final(v)@ == old(v)@ + s@,
{
    let mut i: usize = 0;
    while i < s.len()
        invariant i <= s@.len(), v@ == old(v)@ + s@.take(i as int),
        decreases s@.len() - i,
    {
        v.push(s[i]);
        i += 1;
        assert(v@ =~= old(v)@ + s@.take(i as int));
    }
    assert(s@.take(i as int) =~= s@);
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
    push_number(&mut v, i);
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
        &&& n.id < self.next && is_unused(self.ids@, n.id)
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
        if self.table.store.log.len() >= MANY { return self.change(&cs, next, self.ids); }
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
            r matches Err(p) ==> p != Problem::Format && (final(self).failed() <==> p == Problem::Disk),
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
            let (i, skip) = (at / 1024, (at % 1024) as usize);
            let ghost v1 = *self;
            let key = piece_key_of(file.id, i);
            let r = self.get(&key);
            proof { lemma_same_joined(*self, v1, v0); }
            let Some(piece) = r? else {
                proof {
                    assert(v0.ids@.contains_key(p@));
                    assert(1024 * i < file.size);
                    assert(v0.look()(piece_key(file.id, i)) is Some);
                    assert(false);
                }
                return Err(Problem::Full);
            };
            proof {
                assert(v0.ids@.contains_key(p@));
                assert(1024 * i < file.size);
                assert(v0.look()(piece_key(file.id, i)) == Some(piece@));
                assert(piece@.len() == piece_len(file.size as int, i as int));
            }
            let stop = if ((piece.len() - skip) as u64) < end - at { piece.len() } else { skip + (end - at) as usize };
            let mut j = skip;
            let ghost first = at;
            while j < stop
                invariant
                    skip <= j <= stop <= piece@.len(), piece@.len() <= 1024, at == first + (j - skip), first % 1024 == skip, first / 1024 == i,
                    start <= first, at <= end <= file.size, first + (stop - skip) <= end,
                    data == contents(v0.look(), file.id, file.size), v0.look()(piece_key(file.id, i)) == Some(piece@),
                    out@ == data.subrange(start as int, at as int), data.len() == file.size,
                decreases stop - j,
            {
                proof {
                    assert(at as int / 1024 == i && at as int % 1024 == j);
                    assert(data[at as int] == piece@[j as int]);
                }
                out.push(piece[j]);
                at += 1;
                j += 1;
                assert(out@ =~= data.subrange(start as int, at as int));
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

} // verus!
