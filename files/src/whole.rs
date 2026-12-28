//! What the user can rely on: a program only reads and changes what its command line names, and its
//! own folder. The first part decides which rights a program gets: the shell uses this code. The
//! second part has the theorems, about everything that a program can ever do with these rights.

use alloc::vec::Vec;
use crate::handles::*;
use crate::node::copy_of;
use crate::{Answer, Request};
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::{hint, is_folder, is_in, is_plain, is_tree, names_of, part, same_at, serve, serve_by, top, Hint, Place, theorem_answers,
    theorem_changes, theorem_never_wider, lemma_joined_names, lemma_names_within, lemma_serve_keeps_tree, lemma_same_part, lemma_part_at};
use crate::Tree as Files;
use vstd::prelude::*;

verus! {

// --------------------------------------------------------- 1. What is named

pub const SPACE: u8 = 0x20;
pub const PLUS: u8 = 0x2b;

/// How many words after the program's name can give it rights.
pub const MOST_NAMED: usize = 16;

/// What comes after the last space.
pub open spec fn last_word(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 || s.last() == SPACE { seq![] } else { last_word(s.drop_last()).push(s.last()) }
}

/// The words before that. Several spaces together are like one.
pub open spec fn words_before(s: Seq<u8>) -> Seq<Seq<u8>>
    decreases s.len(), 0nat,
{
    if s.len() == 0 { seq![] } else if s.last() == SPACE { words_of(s.drop_last()) } else { words_before(s.drop_last()) }
}

pub open spec fn words_of(s: Seq<u8>) -> Seq<Seq<u8>>
    decreases s.len(), 1nat,
{
    if last_word(s).len() == 0 { words_before(s) } else { words_before(s).push(last_word(s)) }
}

/// A right: to use what is at this path, and perhaps to change it.
pub ghost struct Right {
    pub path: Seq<u8>,
    pub may_change: bool,
}

/// What a word on the command line allows: `NAME`, or `+NAME` to change it as well.
pub open spec fn right_of(word: Seq<u8>) -> Right {
    if word.len() > 0 && word[0] == PLUS { Right { path: word.skip(1), may_change: true } } else { Right { path: word, may_change: false } }
}

/// "programs/"
pub open spec fn programs() -> Seq<u8> { seq![0x70u8, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x73, 0x2f] }

/// "data/"
pub open spec fn data() -> Seq<u8> { seq![0x64u8, 0x61, 0x74, 0x61, 0x2f] }

/// A program that is directly in the folder `programs` has a folder of its own, `data/NAME`.
/// Others have none, as their names may be the same.
pub open spec fn own_folder(program: Seq<u8>) -> Option<Right> {
    let name = program.skip(9);
    if program.len() > 9 && program.take(9) == programs() && !name.contains(SLASH) {
        Some(Right { path: data() + name, may_change: true })
    } else {
        None
    }
}

/// Does the command allow this? `program` is where the program is, `line` what comes after its name.
pub open spec fn is_named(program: Seq<u8>, line: Seq<u8>, r: Right) -> bool {
    ||| own_folder(program) == Some(r)
    ||| exists|i: int| 0 <= i < words_of(line).len() && i < MOST_NAMED && r == right_of(#[trigger] words_of(line)[i])
}

/// Something that the shell should give to a program.
pub struct Grant {
    pub path: Vec<u8>,
    pub may_change: bool,
    /// Which word on the command line this is for, or `None` for its own folder.
    pub word: Option<usize>,
}

impl Grant {
    pub open spec fn right(self) -> Right { Right { path: self.path@, may_change: self.may_change } }
}

/// Is there one for word `i`, with this right?
pub open spec fn gives(all: Seq<Grant>, i: int, r: Right) -> bool {
    exists|j: int| 0 <= j < all.len() && (#[trigger] all[j]).word == Some(i as usize) && all[j].right() == r
}

/// All rights that this command gives to the program, and no others.
pub fn grants(program: &[u8], line: &[u8]) -> (r: Vec<Grant>)
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_named(program@, line@, (#[trigger] r@[i]).right()),
        forall|i: int| 0 <= i < r@.len() ==> ((#[trigger] r@[i]).word matches Some(k) ==> k < MOST_NAMED),
        forall|i: int| 0 <= i < words_of(line@).len() && i < MOST_NAMED ==>
            gives(r@, i, right_of(#[trigger] words_of(line@)[i])),
{
    let mut all: Vec<Grant> = Vec::new();
    if let Some(path) = own_folder_of(program) { all.push(Grant { path, may_change: true, word: None }); }
    let words = split_words(line);
    let ghost own = all@;
    let mut i: usize = 0;
    while i < words.len() && i < MOST_NAMED
        invariant
            i <= words@.len(), i <= MOST_NAMED, words@.len() == words_of(line@).len(),
            forall|j: int| 0 <= j < words@.len() ==> (#[trigger] words@[j])@ == words_of(line@)[j],
            forall|j: int| 0 <= j < all@.len() ==> is_named(program@, line@, (#[trigger] all@[j]).right()),
            forall|j: int| 0 <= j < all@.len() ==> ((#[trigger] all@[j]).word matches Some(k) ==> k < MOST_NAMED),
            all@.len() == own.len() + i,
            forall|j: int| 0 <= j < i ==> (#[trigger] all@[own.len() + j]).word == Some(j as usize)
                && all@[own.len() + j].right() == right_of(words_of(line@)[j]),
        decreases words@.len() - i,
    {
        let word = &words[i];
        let may_change = word.len() > 0 && word[0] == PLUS;
        let path = copy_of(word.as_slice(), if may_change { 1 } else { 0 }, word.len());
        proof {
            assert(path@ =~= right_of(word@).path);
            assert(is_named(program@, line@, right_of(words_of(line@)[i as int])));
        }
        all.push(Grant { path, may_change, word: Some(i) });
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < words_of(line@).len() && k < MOST_NAMED implies
            gives(all@, k, right_of(#[trigger] words_of(line@)[k]))
        by {
            let j = own.len() + k;
            assert(k < i);
            assert(all@[own.len() + k].word == Some(k as usize));
            assert(all@[j].right() == right_of(words_of(line@)[k]));
        }
    }
    all
}

fn own_folder_of(program: &[u8]) -> (r: Option<Vec<u8>>)
    ensures match r {
        Some(p) => own_folder(program@) == Some(Right { path: p@, may_change: true }),
        None => own_folder(program@) is None,
    },
{
    let start: [u8; 9] = [0x70, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x73, 0x2f];
    assert(start@ =~= programs());
    if program.len() <= 9 { return None; }
    let mut i: usize = 0;
    while i < 9
        invariant i <= 9, program@.len() > 9, start@ == programs(), forall|j: int| 0 <= j < i ==> program@[j] == start@[j],
        decreases 9 - i,
    {
        if program[i] != start[i] {
            assert(program@.take(9)[i as int] != programs()[i as int]);
            return None;
        }
        i += 1;
    }
    assert(program@.take(9) =~= programs());
    let mut path: Vec<u8> = Vec::new();
    path.push(0x64);
    path.push(0x61);
    path.push(0x74);
    path.push(0x61);
    path.push(0x2f);
    assert(path@ =~= data() + program@.skip(9).take(0));
    while i < program.len()
        invariant
            9 <= i <= program@.len(), path@ == data() + program@.skip(9).take(i - 9),
            forall|j: int| 0 <= j < i - 9 ==> program@.skip(9)[j] != SLASH,
        decreases program@.len() - i,
    {
        if program[i] == SLASH {
            assert(program@.skip(9)[i - 9] == SLASH);
            return None;
        }
        path.push(program[i]);
        i += 1;
        assert(path@ =~= data() + program@.skip(9).take(i - 9));
    }
    assert(program@.skip(9).take(i - 9) =~= program@.skip(9));
    Some(path)
}

pub fn split_words(line: &[u8]) -> (r: Vec<Vec<u8>>)
    ensures r@.len() == words_of(line@).len(), forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j])@ == words_of(line@)[j],
{
    let ghost s = line@;
    let mut words: Vec<Vec<u8>> = Vec::new();
    let (mut start, mut i) = (0usize, 0usize);
    assert(s.take(0) =~= seq![]);
    assert(s.subrange(0, 0) =~= seq![]);
    while i < line.len()
        invariant
            start <= i <= s.len(), s == line@, last_word(s.take(i as int)) == s.subrange(start as int, i as int),
            words@.len() == words_before(s.take(i as int)).len(),
            forall|j: int| 0 <= j < words@.len() ==> (#[trigger] words@[j])@ == words_before(s.take(i as int))[j],
        decreases s.len() - i,
    {
        let ghost (a, b) = (s.take(i as int), s.take(i + 1));
        assert(b.drop_last() =~= a && b.last() == s[i as int]);
        assert(words_of(a) == if start == i { words_before(a) } else { words_before(a).push(s.subrange(start as int, i as int)) });
        assert(words_before(b) == if b.last() == SPACE { words_of(a) } else { words_before(a) });
        if line[i] == SPACE {
            if start < i { words.push(copy_of(line, start, i)); }
            start = i + 1;
            assert(s.subrange(i + 1, i + 1) =~= seq![]);
        } else {
            assert(s.subrange(start as int, i + 1) =~= s.subrange(start as int, i as int).push(s[i as int]));
        }
        i += 1;
    }
    assert(s.take(i as int) =~= s);
    if start < i { words.push(copy_of(line, start, i)); }
    words
}

// ------------------------------------------------- 2. What a program can do

/// Something that a program asks for: with which of its handles, for which path, and what. And
/// whether there is enough room on the disk then.
pub ghost struct Step {
    pub handle: int,
    pub path: Seq<u8>,
    pub request: Request,
    pub has_room: bool,
}

pub open spec fn do_step(v: State, t: Files, s: Step) -> (Files, Answer) { serve_by(t, v.handles[s.handle], s.path, s.request, s.has_room) }

/// The files after all of these, and all answers.
pub open spec fn do_all(v: State, t: Files, steps: Seq<Step>) -> (Files, Seq<Answer>)
    decreases steps.len(),
{
    if steps.len() == 0 { (t, seq![]) } else {
        let (u, answers) = do_all(v, t, steps.drop_last());
        let (w, answer) = do_step(v, u, steps.last());
        (w, answers.push(answer))
    }
}

/// These handles belong to a program that was started with this command.
pub open spec fn has_only(v: State, mine: Set<int>, program: Seq<u8>, line: Seq<u8>) -> bool {
    forall|i: int| #[trigger] mine.contains(i) ==> 0 <= i < SIZE && v.handles[i].live() && exists|r: Right|
        #[trigger] is_named(program, line, r) && v.handles[i].place() == r.path && (v.handles[i].changes() ==> r.may_change)
}

pub open spec fn uses_only(steps: Seq<Step>, mine: Set<int>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> mine.contains((#[trigger] steps[i]).handle)
}

/// Does the command name this place, or a folder that it is in?
pub open spec fn may_use(program: Seq<u8>, line: Seq<u8>, p: Place) -> bool {
    exists|r: Right| #[trigger] is_named(program, line, r) && is_in(names_of(r.path), p)
}

pub open spec fn may_change(program: Seq<u8>, line: Seq<u8>, p: Place) -> bool {
    exists|r: Right| #[trigger] is_named(program, line, r) && r.may_change && is_in(names_of(r.path), p)
}

/// A PROGRAM ONLY CHANGES WHAT THE USER HAS NAMED with a `+`, and what is in its own folder. That is
/// true whatever it asks for, and however often.
pub proof fn theorem_program_changes(v: State, mine: Set<int>, program: Seq<u8>, line: Seq<u8>, t: Files, steps: Seq<Step>)
    requires inv(v), is_tree(t), has_only(v, mine, program, line), uses_only(steps, mine),
    ensures
        is_tree(do_all(v, t, steps).0),
        forall|p: Place| !may_change(program, line, p) ==> #[trigger] same_at(do_all(v, t, steps).0, t, p),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let (before, s) = (steps.drop_last(), steps.last());
        assert forall|i: int| 0 <= i < before.len() implies mine.contains((#[trigger] before[i]).handle) by { assert(before[i] == steps[i]); }
        theorem_program_changes(v, mine, program, line, t, before);
        assert(mine.contains(steps[steps.len() - 1].handle));
        let u = do_all(v, t, before).0;
        theorem_changes(v, s.handle, s.handle, u, s.path, s.request, s.has_room);
        let h = v.handles[s.handle];
        let w = do_all(v, t, steps).0;
        assert forall|p: Place| !may_change(program, line, p) implies #[trigger] same_at(w, t, p) by {
            assert(same_at(u, t, p));
            if h.changes() {
                let r = choose|r: Right| #[trigger] is_named(program, line, r) && h.place() == r.path && (h.changes() ==> r.may_change);
                assert(!is_in(top(h), p));
                assert(same_at(w, u, p));
            }
        }
    }
}

/// The same files in everything that these handles are about.
pub open spec fn look_same(v: State, mine: Set<int>, t: Files, u: Files) -> bool {
    forall|i: int| #[trigger] mine.contains(i) ==> part(t, top(v.handles[i])) == part(u, top(v.handles[i]))
        && hint(t, top(v.handles[i]), true) == hint(u, top(v.handles[i]), true)
}

/// A PROGRAM ONLY LEARNS WHAT THE USER HAS NAMED. Take two disks that differ only in other things.
/// Whatever the program asks for, all answers are the same for both. (See `Hint` for the exceptions.)
pub proof fn theorem_program_learns(v: State, mine: Set<int>, t: Files, u: Files, steps: Seq<Step>)
    requires
        inv(v), is_tree(t), is_tree(u), uses_only(steps, mine), look_same(v, mine, t, u),
        forall|i: int| #[trigger] mine.contains(i) ==> 0 <= i < SIZE && v.handles[i].live(),
    ensures
        do_all(v, t, steps).1 == do_all(v, u, steps).1,
        is_tree(do_all(v, t, steps).0), is_tree(do_all(v, u, steps).0),
        look_same(v, mine, do_all(v, t, steps).0, do_all(v, u, steps).0),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let (before, s) = (steps.drop_last(), steps.last());
        assert forall|i: int| 0 <= i < before.len() implies mine.contains((#[trigger] before[i]).handle) by { assert(before[i] == steps[i]); }
        theorem_program_learns(v, mine, t, u, before);
        assert(mine.contains(steps[steps.len() - 1].handle));
        let (t1, u1) = (do_all(v, t, before).0, do_all(v, u, before).0);
        lemma_step_same(v, mine, t1, u1, s);
    }
}

proof fn lemma_step_same(v: State, mine: Set<int>, t: Files, u: Files, s: Step)
    requires
        inv(v), is_tree(t), is_tree(u), look_same(v, mine, t, u), mine.contains(s.handle),
        forall|i: int| #[trigger] mine.contains(i) ==> 0 <= i < SIZE && v.handles[i].live(),
    ensures
        do_step(v, t, s).1 == do_step(v, u, s).1, is_tree(do_step(v, t, s).0), is_tree(do_step(v, u, s).0),
        look_same(v, mine, do_step(v, t, s).0, do_step(v, u, s).0),
{
    let i = s.handle;
    let h = v.handles[i];
    let (t2, u2) = (do_step(v, t, s).0, do_step(v, u, s).0);
    let p = names_of(join(h.place(), s.path));
    assert(hint(t, top(h), s.has_room) == hint(u, top(h), s.has_room)) by { assert(hint(t, top(h), true) == hint(u, top(h), true)); }
    theorem_answers(v, i, i, t, u, s.path, s.request, s.has_room);
    theorem_changes(v, i, i, t, s.path, s.request, s.has_room);
    theorem_changes(v, i, i, u, s.path, s.request, s.has_room);
    // The only place where something can change is one that both have in the same way.
    lemma_joined_names(h.place(), s.path);
    assert(is_in(top(h), p)) by { assert(p.subrange(0, top(h).len() as int) =~= top(h)); }
    lemma_serve_keeps_tree(t, p, s.request, s.has_room);
    lemma_serve_keeps_tree(u, p, s.request, s.has_room);
    lemma_part_at(t2, u2, top(h), p);
    assert forall|q: Place| #![trigger same_at(t2, u2, q)] same_at(t, u, q) implies same_at(t2, u2, q) by {
        if q != p {
            assert(same_at(serve(t, p, s.request, s.has_room).0, t, q));
            assert(same_at(serve(u, p, s.request, s.has_room).0, u, q));
        }
    }
    assert forall|j: int| #[trigger] mine.contains(j) implies part(t2, top(v.handles[j])) == part(u2, top(v.handles[j]))
        && hint(t2, top(v.handles[j]), true) == hint(u2, top(v.handles[j]), true)
    by {
        let o = top(v.handles[j]);
        assert forall|q: Place| is_in(o, q) implies #[trigger] same_at(t2, u2, q) by { lemma_part_at(t, u, o, q); }
        lemma_same_part(t2, u2, o);
        assert(hint(t, o, true) == hint(u, o, true));
        if o.len() > 0 {
            let up = o.drop_last();
            assert(is_folder(t, up) == is_folder(u, up));
            if up == p { assert(same_at(t2, u2, p)); } else {
                assert(same_at(serve(t, p, s.request, s.has_room).0, t, up));
                assert(same_at(serve(u, p, s.request, s.has_room).0, u, up));
            }
        }
    }
}

} // verus!
