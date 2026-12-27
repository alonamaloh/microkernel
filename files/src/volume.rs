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

} // verus!
