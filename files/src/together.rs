//! THE KERNEL AND THE FILE SERVER TOGETHER. The kernel promises where badges come from (`contract.rs`).
//! The file server gives the right answer to each badge (`front.rs`). From both follows what this
//! whole project is about: a program can only read and change what the user has named, whatever it
//! does, whatever all others do, and in whatever order.
//!
//! What still connects the two without a proof: `Post`, which makes the system calls in
//! user/src/bin/files.rs. `fits` says what it has to do. And `Hands`, which does the same for the
//! launcher: that gives a program its first badges.

#[allow(unused_imports)] // only proofs use them
use crate::contract::*;
use crate::disk::Device;
use crate::front::*;
#[allow(unused_imports)]
use crate::handles::*;
#[cfg(verus_keep_ghost)]
use crate::launch::{allows_file, full_path, FileRight};
#[cfg(verus_keep_ghost)]
use crate::volume::{always_safe, lemma_files_are_tree};
#[cfg(verus_keep_ghost)]
use crate::whole::{is_named, may_change};
#[cfg(verus_keep_ghost)]
use crate::{hint, is_folder, is_in, is_tree, names_of, part, same_at, serve_by, top, lemma_names_within, lemma_part_at, lemma_same_part,
    theorem_answers, theorem_changes};
#[cfg(verus_keep_ghost)]
use crate::whole::Right;
#[allow(unused_imports)]
use crate::{Place, Request, Tree as Files};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------ 1. What is assumed

/// The server gets its messages at these moments, and gives out nothing but the badges in its answers.
pub open spec fn fits<D: Device, P: Post>(all: Seq<Moment>, log: Seq<Round<D, P>>, at: Seq<int>) -> bool {
    &&& at.len() == log.len()
    &&& forall|r: int, q: int| 0 <= r < q < at.len() ==> #[trigger] at[r] < #[trigger] at[q]
    &&& forall|r: int| 0 <= r < at.len() ==> 0 <= #[trigger] at[r] < all.len() && all[at[r]].heard == Some(log[r].m.badge)
    &&& forall|i: int| 0 <= i < all.len() ==> ((#[trigger] all[i]).given matches Some(b) ==> exists|r: int| #[trigger] is_answer(log, at, r, i, b))
}

/// Is badge `b`, which the server gives out at moment `i`, its answer in round `r`?
pub open spec fn is_answer<D: Device, P: Post>(log: Seq<Round<D, P>>, at: Seq<int>, r: int, i: int, b: u64) -> bool {
    0 <= r < log.len() && at[r] < i && log[r].gift == Gift::Badge(b)
}

/// A program is a set of threads. Has it got this badge at moment `i`?
pub open spec fn has(all: Seq<Moment>, mine: spec_fn(int) -> bool, i: int, b: u64) -> bool {
    exists|t: int| mine(t) && #[trigger] (all[i].has)(t, b)
}

/// Since moment `from`, nobody else gives this program more rights to files. Others would do that by
/// passing on badges of theirs, or by asking the server for one and letting the program have the answer.
pub open spec fn nobody_adds<D: Device, P: Post>(
    all: Seq<Moment>, log: Seq<Round<D, P>>, at: Seq<int>, mine: spec_fn(int) -> bool, from: int) -> bool {
    &&& forall|i: int, x: int, t: int, b: u64| from <= i < all.len() && mine(t) && #[trigger] (all[i].passes)(x, t, b) && (all[i].has)(x, b)
            ==> has(all, mine, i, b)
    &&& forall|i: int, r: int, t: int, b: u64| from <= i && i + 1 < all.len() && mine(t) && #[trigger] is_answer(log, at, r, i, b)
            && #[trigger] (all[i + 1].has)(t, b) && !(all[i].has)(t, b) && all[i].given == Some(b)
            ==> at[r] >= from && has(all, mine, at[r], log[r].m.badge)
}

/// Does the command name what this handle stands for, and allow as much?
pub open spec fn is_covered(program: Seq<u8>, line: Seq<u8>, h: Handle) -> bool {
    exists|r: Right| #[trigger] is_named(program, line, r) && is_in(names_of(r.path), top(h)) && (h.changes() ==> r.may_change)
}

/// This badge has been given out, and if it is still good, then only for something that is named.
pub open spec fn is_fine(program: Seq<u8>, line: Seq<u8>, t: Table, badge: u64) -> bool {
    badge as int / (SIZE as int) < t@.next && forall|i: int| #[trigger] t.is_at(badge, i) ==> is_covered(program, line, t@.handles[i])
}

/// The program starts at moment `from`, and has only badges for what the user has named. (These come
/// from the shell. The kernel gives it no others: see `has`.)
pub open spec fn begins_with_named<D: Device, P: Post>(
    all: Seq<Moment>, log: Seq<Round<D, P>>, at: Seq<int>, mine: spec_fn(int) -> bool, from: int, program: Seq<u8>, line: Seq<u8>) -> bool {
    forall|b: u64, r: int| #[trigger] has(all, mine, from, b) && 0 <= r < log.len() && from <= at[r] && (r == 0 || at[r - 1] < from)
        ==> is_fine(program, line, #[trigger] log[r].old.server.table, b)
}

/// WHAT THE LAUNCHER GIVES IS NAMED. It asks the file server for a handle, with its own handle for the whole
/// disk. If its rules allow this right (`allows_file`, see `is_right` in `launch.rs`), then the new
/// badge is fine. So a program begins as `begins_with_named` says.
pub proof fn theorem_launcher_gives_named(program: Seq<u8>, line: Seq<u8>, f: FileRight, new: Table, old: Table, ours: u64, i: int, made: u64)
    requires
        allows_file(program, line, f), !f.exchange, inv(new@), inv(old@),
        old.is_at(ours, i), old@.handles[i].place() == Seq::<u8>::empty(),
        is_made_from(new, old, ours, f.path, f.may_change, false, made),
    ensures is_fine(program, line, new, made),
{
    let j = made as int % SIZE as int;
    lemma_number_of(new@, j);
    assert forall|k: int| #[trigger] new.is_at(made, k) implies is_covered(program, line, new@.handles[k]) by {
        lemma_one_handle(new@, j, k);
        assert forall|x: int| #[trigger] old.is_at(ours, x) implies x == i by { lemma_one_handle(old@, i, x); }
        let r = Right { path: full_path(f), may_change: f.may_change };
        assert(is_named(program, line, r));
        assert(new@.handles[j].place() == f.path);
        let t = top(new@.handles[j]);
        assert(t.subrange(0, t.len() as int) =~= t);
    }
}

/// A number belongs to one place in the table.
proof fn lemma_one_handle(v: State, i: int, j: int)
    requires inv(v), 0 <= i < SIZE, 0 <= j < SIZE, v.handles[i].live(), v.handles[j].live(), v.handles[i].number() == v.handles[j].number(),
    ensures i == j,
{
    let (g, h) = (v.handles[i], v.handles[j]);
    assert(g.number() == g.serial() * SIZE + i && h.number() == h.serial() * SIZE + j);
    assert(i == j) by (nonlinear_arith)
        requires g.serial() * SIZE + i == h.serial() * SIZE + j, 0 <= i < SIZE, 0 <= j < SIZE, SIZE == 2048;
}

// ------------------------------------------------------ 2. What follows

/// This round of the server changes only what the command allows this program to change. That is also
/// true if the power fails at any moment.
pub open spec fn changes_only_named<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>) -> bool {
    let (new, old) = (r.new.server, r.old.server);
    !old.failed() ==> exists|t: Files| {
        &&& #[trigger] always_safe(new.volume.history(), old.volume.history().len() as int, old.files(), t)
        // (If there is no room for a change, then everything stays.)
        &&& !new.failed() ==> new.files() == t || new.files() == old.files()
        &&& forall|p: Place| !may_change(program, line, p) ==> #[trigger] same_at(t, old.files(), p)
    }
}

/// These two disks have the same in all places that are named. (And for each of these, both have the
/// folder that it is in, or neither has.)
pub open spec fn look_the_same(program: Seq<u8>, line: Seq<u8>, t: Files, u: Files) -> bool {
    forall|r: Right| #[trigger] is_named(program, line, r) ==> part(t, names_of(r.path)) == part(u, names_of(r.path))
        && hint(t, names_of(r.path), true) == hint(u, names_of(r.path), true)
}

/// Whatever the badge in this message is used for: the right answer would be the same on any other
/// disk that differs only in things that are not named. So it says nothing about these. (`has_room`
/// says whether the disk is full: that is no secret.)
pub open spec fn tells_only_named<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>) -> bool {
    forall|i: int, u: Files, path: Seq<u8>, q: Request, has_room: bool|
        !r.old.server.failed() && r.old.server.table.is_at(r.m.badge, i) && is_tree(u) && look_the_same(program, line, r.old.server.files(), u) ==>
            (#[trigger] serve_by(r.old.server.files(), r.old.server.table@.handles[i], path, q, has_room)).1
                == (#[trigger] serve_by(u, r.old.server.table@.handles[i], path, q, has_room)).1
}

/// THE THEOREM. A program was started with a command. Then, for all time, every message that it could
/// have sent to the file server changes only what the command names with a `+` and the program's own
/// folder; and the answers say nothing about files that are not named.
pub proof fn theorem_program<D: Device, P: Post>(
    all: Seq<Moment>, log: Seq<Round<D, P>>, at: Seq<int>, mine: spec_fn(int) -> bool, from: int, program: Seq<u8>, line: Seq<u8>, r: int)
    requires
        is_kept(all), is_log(log), fits(all, log, at), 0 <= from,
        nobody_adds(all, log, at, mine, from), begins_with_named(all, log, at, mine, from, program, line),
        0 <= r < log.len(), from <= at[r], has(all, mine, at[r], log[r].m.badge),
    ensures
        changes_only_named(log[r], program, line),
        tells_only_named(log[r], program, line),
{
    lemma_all_fine(all, log, at, mine, from, program, line, at[r], log[r].m.badge, r);
    lemma_round_changes(log[r], program, line);
    lemma_round_tells(log[r], program, line);
}

/// All badges that the program ever has are fine.
proof fn lemma_all_fine<D: Device, P: Post>(
    all: Seq<Moment>, log: Seq<Round<D, P>>, at: Seq<int>, mine: spec_fn(int) -> bool, from: int, program: Seq<u8>, line: Seq<u8>, i: int, b: u64, r: int)
    requires
        is_kept(all), is_log(log), fits(all, log, at), 0 <= from,
        nobody_adds(all, log, at, mine, from), begins_with_named(all, log, at, mine, from, program, line),
        from <= i < all.len(), has(all, mine, i, b), 0 <= r < log.len(), i <= at[r],
    ensures is_fine(program, line, log[r].old.server.table, b),
    decreases i, r,
{
    if r > 0 && at[r - 1] >= i {
        lemma_all_fine(all, log, at, mine, from, program, line, i, b, r - 1);
        lemma_stays_fine(log[r - 1], program, line, b);
        assert(log[r].old == log[r - 1].new);
    } else if i > from {
        let t = choose|t: int| mine(t) && #[trigger] (all[i].has)(t, b);
        let m = all[i - 1];
        assert((all[i - 1 + 1].has)(t, b));
        assert(has_reason(m, t, b));
        if (m.has)(t, b) {
            assert(has(all, mine, i - 1, b));
            lemma_all_fine(all, log, at, mine, from, program, line, i - 1, b, r);
        } else if m.given == Some(b) {
            let q = choose|q: int| #[trigger] is_answer(log, at, q, i - 1, b);
            assert(is_answer(log, at, q, i - 1, b));
            assert(all[at[q]].heard == Some(log[q].m.badge));
            lemma_all_fine(all, log, at, mine, from, program, line, at[q], log[q].m.badge, q);
            lemma_gift_fine(log[q], program, line, b);
            assert(q < r) by { if r < q { assert(at[r] < at[q]); } }
            lemma_stays_fine_until(log, program, line, b, q, r);
        } else {
            let x = choose|x: int| #[trigger] (m.passes)(x, t, b) && (m.has)(x, b);
            assert(has(all, mine, i - 1, b));
            lemma_all_fine(all, log, at, mine, from, program, line, i - 1, b, r);
        }
    }
}

proof fn lemma_stays_fine_until<D: Device, P: Post>(log: Seq<Round<D, P>>, program: Seq<u8>, line: Seq<u8>, b: u64, q: int, r: int)
    requires is_log(log), 0 <= q <= r < log.len(), is_fine(program, line, log[q].old.server.table, b),
    ensures is_fine(program, line, log[r].old.server.table, b),
    decreases r - q,
{
    if q < r {
        lemma_stays_fine_until(log, program, line, b, q, r - 1);
        lemma_stays_fine(log[r - 1], program, line, b);
        assert(log[r].old == log[r - 1].new);
    }
}

/// WHOEVER HAS ONLY FINAL HANDLES CANNOT GET OTHERS. If the badge in a message is for a final handle,
/// then the answer never brings one that is good for anything else. The shell gives programs only
/// final handles, so they cannot use the server to give rights to each other: see `nobody_adds`.
pub proof fn theorem_final_stays_alone<D: Device, P: Post>(r: Round<D, P>, b: u64, i: int, j: int)
    requires
        r.ok(), r.gift == Gift::Badge(b), r.old.server.table.is_at(r.m.badge, i), !r.old.server.table@.handles[i].shares(),
        r.old.server.table.is_at(b, j),
    ensures b == r.m.badge,
{
    let c = choose|c: int| r.old.is_client(c, r.m.badge) && #[trigger] r.old.made_ok(c) && r.old.clients@[c].made == Some(b);
    assert(r.old.is_client(c, r.m.badge));
    lemma_made_from(r.old, c, b, r.m.badge, j, i);
    theorem_final(r.old.server.table@, j, i);
}

/// How the table of handles can change in one round.
proof fn lemma_table<D: Device, P: Post>(r: Round<D, P>) -> (made: Option<u64>)
    requires r.ok(),
    ensures ({
        let (new, old) = (r.new.server.table, r.old.server.table);
        &&& old@.next <= new@.next
        &&& forall|k: int| 0 <= k < SIZE && (#[trigger] new@.handles[k]).live() ==> new@.handles[k] == old@.handles[k]
                || made is Some && k == made->0 as int % SIZE as int && new.is_at(made->0, k) && new@.handles[k].serial() == old@.next
    }),
{
    let (new, old) = (r.new.server.table, r.old.server.table);
    let badge = r.m.badge;
    if new@ == old@ { return None; }
    let c = r.gift->Buffer_0;
    let s = choose|s: Seq<u8>| s.len() == BUFFER && r.now.buffer(c as int) is Some
        && #[trigger] r.new.carried_out(r.old, c as int, badge, s, r.now.buffer(c as int)->0, r.value);
    if crate::store::word(s, 0) == NARROW && r.value < FAILED { Some(r.value) } else { None }
}

/// A round can end a handle, but never change what its number stands for.
proof fn lemma_stays_fine<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>, b: u64)
    requires r.ok(), is_fine(program, line, r.old.server.table, b),
    ensures is_fine(program, line, r.new.server.table, b),
{
    let (new, old) = (r.new.server.table, r.old.server.table);
    let made = lemma_table(r);
    assert forall|i: int| #[trigger] new.is_at(b, i) implies is_covered(program, line, new@.handles[i]) by {
        if new@.handles[i] == old@.handles[i] { assert(old.is_at(b, i)); } else {
            lemma_number_of(new@, i);
        }
    }
}

proof fn lemma_number_of(v: State, i: int)
    requires inv(v), 0 <= i < SIZE, v.handles[i].live(),
    ensures v.handles[i].number() as int / (SIZE as int) == v.handles[i].serial(),
{
    let h = v.handles[i];
    assert(h.number() == h.serial() * SIZE + i);
    assert((h.serial() * SIZE + i) / (SIZE as int) == h.serial()) by (nonlinear_arith) requires 0 <= i < SIZE, SIZE == 2048, h.serial() >= 0;
}

/// What `made_ok` says, for two handles.
proof fn lemma_made_from<D: Device>(f: Front<D>, c: int, made: u64, badge: u64, i: int, a: int)
    requires
        inv(f.server.table@), f.made_ok(c), f.clients@[c].made == Some(made), f.clients@[c].badge == Some(badge),
        f.server.table.is_at(made, i), f.server.table.is_at(badge, a),
    ensures is_from(f.server.table@, i, a),
{
    let t = f.server.table;
    assert(made as int / (SIZE as int) < t@.next);
    assert(forall|j: int, k: int| #[trigger] t.is_at(made, j) && #[trigger] t.is_at(badge, k) ==> is_from(t@, j, k));
    assert(t.is_at(made, i) && t.is_at(badge, a));
}

/// What the server gives out is made from what the message came with.
proof fn lemma_gift_fine<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>, b: u64)
    requires r.ok(), r.gift == Gift::Badge(b), is_fine(program, line, r.old.server.table, r.m.badge),
    ensures is_fine(program, line, r.old.server.table, b),
{
    let t = r.old.server.table;
    let c = choose|c: int| r.old.is_client(c, r.m.badge) && #[trigger] r.old.made_ok(c) && r.old.clients@[c].made == Some(b);
    assert(r.old.is_client(c, r.m.badge));
    let a = choose|a: int| #[trigger] t.is_at(r.m.badge, a);
    assert(t.is_at(r.m.badge, a));
    assert forall|i: int| #[trigger] t.is_at(b, i) implies is_covered(program, line, t@.handles[i]) by {
        lemma_made_from(r.old, c, b, r.m.badge, i, a);
        let (h, g) = (t@.handles[i], t@.handles[a]);
        assert(within(h.place(), h.place()));
        theorem_never_wider(t@, i, a, h.place());
        lemma_names_within(g.place(), h.place());
        let named = choose|n: Right| #[trigger] is_named(program, line, n) && is_in(names_of(n.path), top(g)) && (g.changes() ==> n.may_change);
        lemma_in_in(names_of(named.path), top(g), top(h));
        assert(is_named(program, line, named));
    }
}

proof fn lemma_in_in(a: Place, b: Place, c: Place)
    requires is_in(a, b), is_in(b, c),
    ensures is_in(a, c),
{
    assert(c.subrange(0, a.len() as int) =~= c.subrange(0, b.len() as int).subrange(0, a.len() as int));
}

/// The same for one request.
proof fn lemma_answered<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>, i: int, path: Seq<u8>, q: Request, reply: Result<crate::volume::Reply, crate::store::Problem>)
    requires
        r.ok(), r.old.server.table.is_at(r.m.badge, i), is_covered(program, line, r.old.server.table@.handles[i]),
        r.new.server.answers(r.old.server, r.m.badge, path, q, reply),
    ensures changes_only_named(r, program, line),
{
    let (new, old) = (r.new.server, r.old.server);
    if !old.failed() {
        let h = old.table@.handles[i];
        let t = serve_by(old.files(), h, path, q, true).0;
        lemma_files_are_tree(old.volume.look(), old.volume.ids@, old.volume.next);
        assert(is_from(old.table@, i, i));
        theorem_changes(old.table@, i, i, old.files(), path, q, true);
        let named = choose|n: Right| #[trigger] is_named(program, line, n) && is_in(names_of(n.path), top(h)) && (h.changes() ==> n.may_change);
        assert forall|p: Place| !may_change(program, line, p) implies #[trigger] same_at(t, old.files(), p) by {
            if h.changes() {
                assert(is_named(program, line, named) && named.may_change);
                if is_in(top(h), p) { lemma_in_in(names_of(named.path), top(h), p); }
            }
        }
        assert(always_safe(new.volume.history(), old.volume.history().len() as int, old.files(), t));
    }
}

/// Nothing at all changes.
proof fn lemma_unchanged<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>)
    requires r.new.server.volume.quiet(r.old.server.volume) || r.new.server == r.old.server,
    ensures changes_only_named(r, program, line),
{
    let (new, old) = (r.new.server, r.old.server);
    assert(!old.failed() ==> always_safe(new.volume.history(), old.volume.history().len() as int, old.files(), old.files()));
    assert forall|p: Place| #[trigger] same_at(old.files(), old.files(), p) by {}
}

proof fn lemma_round_changes<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>)
    requires r.ok(), is_fine(program, line, r.old.server.table, r.m.badge),
    ensures changes_only_named(r, program, line),
{
    let (new, old, badge) = (r.new.server, r.old.server, r.m.badge);
    if new == old { lemma_unchanged(r, program, line); return; }
    let c = r.gift->Buffer_0;
    let s = choose|s: Seq<u8>| s.len() == BUFFER && r.now.buffer(c as int) is Some
        && #[trigger] r.new.carried_out(r.old, c as int, badge, s, r.now.buffer(c as int)->0, r.value);
    let s2 = r.now.buffer(c as int)->0;
    let i = choose|i: int| #[trigger] old.table.is_at(badge, i);
    assert(old.table.is_at(badge, i));
    let (what, a, b, path) = (crate::store::word(s, 0), crate::store::word(s, 8), crate::store::word(s, 16), path_in(s));
    let q = if what == LOOK { Some(Request::Look) }
        else if what == READ { Some(Request::Read { from: a as nat, count: if b < BUFFER { b as nat } else { BUFFER as nat } }) }
        else if what == REMOVE { Some(Request::Remove) }
        else if what == MAKE_FOLDER { Some(Request::MakeFolder) }
        else if what == MOVE && after_in(s) is Some { Some(Request::Move { to: after_in(s)->0 }) }
        else if what == COMMIT && old.news@[c as int] is Some { Some(Request::Write { data: old.news@[c as int]->0.data@ }) }
        else { None };
    if has_path(s) && q is Some {
        let reply = choose|x: Result<crate::volume::Reply, crate::store::Problem>| #[trigger] new.answers(old, badge, path, q->0, x) && says(r.value, s2, x);
        lemma_answered(r, program, line, i, path, q->0, reply);
    } else {
        lemma_unchanged(r, program, line);
    }
}

proof fn lemma_round_tells<D: Device, P: Post>(r: Round<D, P>, program: Seq<u8>, line: Seq<u8>)
    requires r.ok(), is_fine(program, line, r.old.server.table, r.m.badge),
    ensures tells_only_named(r, program, line),
{
    let old = r.old.server;
    let (v, t) = (old.table@, old.files());
    assert forall|i: int, u: Files, path: Seq<u8>, q: Request, has_room: bool|
        !old.failed() && old.table.is_at(r.m.badge, i) && is_tree(u) && look_the_same(program, line, t, u) implies
            (#[trigger] serve_by(t, v.handles[i], path, q, has_room)).1 == (#[trigger] serve_by(u, v.handles[i], path, q, has_room)).1
    by {
        lemma_files_are_tree(old.volume.look(), old.volume.ids@, old.volume.next);
        let h = v.handles[i];
        assert(is_covered(program, line, h));
        let n = choose|n: Right| #[trigger] is_named(program, line, n) && is_in(names_of(n.path), top(h)) && (h.changes() ==> n.may_change);
        lemma_below_same(t, u, names_of(n.path), top(h), has_room);
        assert(is_from(v, i, i));
        theorem_answers(v, i, i, t, u, path, q, has_room);
    }
}

/// If two disks have the same in a folder, then also in everything below.
proof fn lemma_below_same(t: Files, u: Files, a: Place, b: Place, has_room: bool)
    requires part(t, a) == part(u, a), hint(t, a, true) == hint(u, a, true), is_in(a, b),
    ensures part(t, b) == part(u, b), hint(t, b, has_room) == hint(u, b, has_room),
{
    assert forall|p: Place| is_in(b, p) implies #[trigger] same_at(t, u, p) by {
        lemma_in_in(a, b, p);
        lemma_part_at(t, u, a, p);
    }
    lemma_same_part(t, u, b);
    if b.len() == a.len() {
        assert(b.subrange(0, a.len() as int) =~= b);
    } else {
        let up = b.drop_last();
        assert(up.subrange(0, a.len() as int) =~= b.subrange(0, a.len() as int));
        lemma_part_at(t, u, a, up);
        assert(same_at(t, u, up));
    }
}

} // verus!
