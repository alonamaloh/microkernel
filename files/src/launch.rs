//! Starting and ending programs. The launcher (user/src/bin/launcher.rs) does what this decides. What is
//! proved: at any moment, each thread has only rights that the command line of its program names, and
//! threads that no program uses have none. `is_right` says that, and `run` keeps it true for ever.
//!
//! Only `Hands` remains for the unverified program: it makes the system calls.
//!
//! Read it in this order:
//!   1. Hands     what we rely on
//!   2. Rights    which ones are right
//!   3. Code

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)] // only for the proofs
use crate::whole::{is_named, programs, words_of, Right};
use crate::node::copy_of;
use crate::whole::{grants, split_words, Grant, MOST_NAMED, PLUS, SPACE};
use vstd::prelude::*;

verus! {

// --------------------------------------------------------------- 1. Hands

/// The right to use something on one of the two disks. (All handles that programs get are final.)
pub ghost struct FileRight {
    /// On the second disk, for exchanging files with other computers?
    pub exchange: bool,
    pub path: Seq<u8>,
    pub may_change: bool,
}

/// What a thread has.
pub ghost struct Has {
    pub files: ISet<FileRight>,
    /// What these words allow in the network.
    pub words: ISet<Seq<u8>>,
    /// It is in the address space of this thread, and helps it.
    pub helps: Option<int>,
}

pub open spec fn nothing() -> Has { Has { files: ISet::empty(), words: ISet::empty(), helps: None } }

pub open spec fn with_file(h: Has, f: FileRight) -> Has { Has { files: h.files.insert(f), ..h } }

pub open spec fn with_word(h: Has, w: Seq<u8>) -> Has { Has { words: h.words.insert(w), ..h } }

/// What can happen. `value` is up to 56 bits.
#[derive(Clone, Copy)]
pub enum Event {
    /// Some threads may have ended.
    News,
    Shell { kind: u64, value: u64 },
    /// The program on this thread asks for something.
    Program { thread: usize, kind: u64, value: u64 },
}

/// All that the launcher can do to threads, and for them.
pub trait Hands: Sized {
    spec fn ok(&self) -> bool;

    /// What each thread can use that we have for programs. Nobody but us changes that: the kernel
    /// guarantees it, as these rights cannot be passed on. See `theorem_contract` in
    /// kernel/src/promises.rs, and `theorem_final` in handles/.
    spec fn has(&self) -> Seq<Has>;

    fn threads(&self) -> (n: usize)
        requires self.ok(),
        ensures n == self.has().len();

    /// Read the program with this name, and find memory for it. Returns 0, or what is wrong.
    fn prepare(&mut self, path: &Vec<u8>) -> (error: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Is there no program with this name? That is what this error means.
    fn is_not_found(&self, error: u64) -> bool
        requires self.ok();

    /// Give it slots, and what all programs have: the console, the clock, and so on.
    fn set_up(&mut self, t: usize)
        requires old(self).ok(), t < old(self).has().len(), old(self).has()[t as int] == nothing(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Does this word mean something in the network, and not a file?
    fn is_for_network(&self, word: &Vec<u8>) -> bool
        requires self.ok();

    /// Give it what the word with this number allows in the network. Returns a number for taking it back.
    fn give_network(&mut self, t: usize, word: &Vec<u8>, i: usize) -> (r: Option<u64>)
        requires old(self).ok(), t < old(self).has().len(), i < MOST_NAMED,
        ensures
            final(self).ok(),
            final(self).has() == if r is Some { old(self).has().update(t as int, with_word(old(self).has()[t as int], word@)) } else { old(self).has() };

    /// Make the program's own folder, if it is not there yet.
    fn make_folder(&mut self, path: &Vec<u8>)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Give it a final handle for this path, without the right to pass it on. `word` says for
    /// which word, or that it is for its own folder. Returns a number for `withdraw`.
    fn give_file(&mut self, t: usize, exchange: bool, path: &Vec<u8>, may_change: bool, word: Option<usize>) -> (r: Option<u64>)
        requires old(self).ok(), t < old(self).has().len(), word matches Some(i) ==> i < MOST_NAMED,
        ensures
            final(self).ok(),
            final(self).has() == if r is Some {
                old(self).has().update(t as int, with_file(old(self).has()[t as int], FileRight { exchange, path: path@, may_change }))
            } else { old(self).has() };

    /// Start what `prepare` has read.
    fn start(&mut self, t: usize)
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Start another thread in the address space of `of`. It gets no rights.
    fn start_helper(&mut self, h: usize, of: usize, entry: u64, argument: u64) -> (ok: bool)
        requires old(self).ok(), h < old(self).has().len(), of < old(self).has().len(), h != of, old(self).has()[h as int] == nothing(),
        ensures
            final(self).ok(),
            final(self).has() == if ok { old(self).has().update(h as int, Has { helps: Some(of as int), ..nothing() }) } else { old(self).has() };

    /// Has it ended? This is only true once.
    fn has_ended(&mut self, t: usize) -> bool
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    fn end_helper(&mut self, h: usize)
        requires old(self).ok(), h < old(self).has().len(), old(self).has()[h as int].helps is Some,
        ensures final(self).ok(), final(self).has() == old(self).has().update(h as int, nothing());

    /// Stop it, empty all its slots, and take back its memory. Nobody may still be in there.
    fn end(&mut self, t: usize)
        requires
            old(self).ok(), t < old(self).has().len(), old(self).has()[t as int].helps is None,
            forall|h: int| 0 <= h < old(self).has().len() ==> (#[trigger] old(self).has()[h]).helps != Some(t as int),
        ensures final(self).ok(), final(self).has() == old(self).has().update(t as int, nothing());

    fn withdraw_file(&mut self, exchange: bool, number: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    fn withdraw_network(&mut self, number: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Wait until something happens. If somebody asks for something, then `answer` is for them.
    fn receive(&mut self) -> (r: Option<Event>)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    fn answer(&mut self, value: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Answer with a part of this text, from here on.
    fn answer_text(&mut self, text: &Vec<u8>, from: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Answer the program on this thread by lending it so many pages, which it has until it ends. They are
    /// full of zeros, and nobody else has them.
    fn answer_with_memory(&mut self, t: usize, pages: u64)
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Answer the shell with the right to use this disk, which it cannot pass on.
    fn answer_with_disk(&mut self, which: u64)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Do not answer the program on this thread yet. Returns false if that is not possible.
    fn answer_later(&mut self, t: usize) -> (ok: bool)
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// Now answer it.
    fn answer_now(&mut self, t: usize, value: u64)
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// It has ended: it does not want that answer any more.
    fn forget_answer(&mut self, t: usize)
        requires old(self).ok(), t < old(self).has().len(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// A program has ended by itself, so the shell should ask which.
    fn tell_shell(&mut self)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).has() == old(self).has();

    /// How many pages a program has, or nobody.
    fn pages_of(&self, t: usize) -> u64
        requires self.ok(), t < self.has().len();

    fn free_pages(&self) -> u64
        requires self.ok();
}

// -------------------------------------------------------------- 2. Rights

/// How the names of files on the second disk begin: "fat:"
pub open spec fn exchange_prefix() -> Seq<u8> { seq![0x66u8, 0x61, 0x74, 0x3a] }

pub open spec fn is_on_exchange(path: Seq<u8>) -> bool { path.len() >= 4 && path.take(4) == exchange_prefix() }

/// The path as the user writes it.
pub open spec fn full_path(f: FileRight) -> Seq<u8> { if f.exchange { exchange_prefix() + f.path } else { f.path } }

/// Does the command name this? Without the prefix, it is on our own disk.
pub open spec fn allows_file(program: Seq<u8>, line: Seq<u8>, f: FileRight) -> bool {
    f.exchange == is_on_exchange(full_path(f)) && is_named(program, line, Right { path: full_path(f), may_change: f.may_change })
}

/// This program was started with this command. Is all that it has named there?
pub open spec fn has_only_named(has: Has, program: Seq<u8>, line: Seq<u8>) -> bool {
    &&& forall|f: FileRight| #[trigger] has.files.contains(f) ==> allows_file(program, line, f)
    &&& forall|w: Seq<u8>| #[trigger] has.words.contains(w) ==> words_of(line).contains(w)
}

/// Where the program's name ends: at the first space.
pub open spec fn end_of_name(line: Seq<u8>, n: int) -> bool {
    0 <= n <= line.len() && (n < line.len() ==> line[n] == SPACE) && forall|i: int| 0 <= i < n ==> line[i] != SPACE
}

/// Did somebody type `line` to run this program with these arguments? It can be in the folder `programs`.
pub open spec fn is_command(line: Seq<u8>, path: Seq<u8>, arguments: Seq<u8>) -> bool {
    exists|n: int| #[trigger] end_of_name(line, n) && (path == line.take(n) || path == programs() + line.take(n))
        && arguments == if n < line.len() { line.skip(n + 1) } else { Seq::empty() }
}

/// What a thread does.
pub enum Job {
    Nothing,
    Program(Running),
    /// It helps the program on this thread.
    Helper(usize),
    /// The program that was here has ended, but the shell does not know that yet.
    Ended,
}

pub struct Running {
    pub path: Vec<u8>,
    pub line: Vec<u8>,
    /// What the program sees of the line.
    pub shown: Vec<u8>,
    /// What it may use, for taking it back.
    pub files: Vec<(bool, u64)>,
    pub network: Vec<u64>,
    /// Where helpers begin.
    pub entry: u64,
    /// It waits until this helper has ended.
    pub waits_for: Option<usize>,
}

pub struct Launch {
    pub jobs: Vec<Job>,
    /// The line that the shell is telling us.
    pub line: Vec<u8>,
}

/// Is that what a thread with this job may have?
pub open spec fn fits(jobs: Seq<Job>, t: int, has: Has) -> bool {
    match jobs[t] {
        Job::Nothing | Job::Ended => has == nothing(),
        Job::Program(p) => has.helps is None && has_only_named(has, p.path@, p.line@),
        Job::Helper(of) => has == (Has { helps: Some(of as int), ..nothing() }) && of < jobs.len() && jobs[of as int] is Program,
    }
}

/// NOBODY HAS MORE THAN THE COMMAND LINE SAYS. This is true whenever we wait for something.
pub open spec fn is_right<H: Hands>(l: Launch, h: H) -> bool {
    &&& h.ok() && l.jobs@.len() == h.has().len()
    &&& forall|t: int| 0 <= t < h.has().len() ==> fits(l.jobs@, t, #[trigger] h.has()[t])
}

// ---------------------------------------------------------------- 3. Code

// The same numbers as in `session` and `launcher` in user/src.
pub const MEMORY: u64 = 3;
pub const ENTRY: u64 = 4;
pub const HELPER: u64 = 5;
pub const WAIT: u64 = 6;
pub const ARGUMENTS: u64 = 7;
pub const TEXT: u64 = 16;
pub const RUN: u64 = 17;
pub const NEXT: u64 = 18;
pub const STOP: u64 = 19;
pub const ENDED: u64 = 20;
pub const SIZE: u64 = 21;
pub const FREE: u64 = 22;
pub const DISK: u64 = 23;
pub const NO_ANSWER: u64 = 0xffff_ffff_ffff_ffff;
/// This and larger answers are errors.
pub const FIRST_ERROR: u64 = 0x8000_0000_0000_0000;
pub const TOO_MANY: u64 = 0x8000_0000_0000_0014;
/// Longer lines are cut.
pub const LONGEST_LINE: usize = 4096;

impl Launch {
    pub fn new<H: Hands>(hands: &H) -> (l: Launch)
        requires hands.ok(), forall|t: int| 0 <= t < hands.has().len() ==> #[trigger] hands.has()[t] == nothing(),
        ensures is_right(l, *hands),
    {
        let n = hands.threads();
        let mut jobs: Vec<Job> = Vec::new();
        while jobs.len() < n
            invariant jobs@.len() <= n, forall|t: int| 0 <= t < jobs@.len() ==> #[trigger] jobs@[t] is Nothing,
            decreases n - jobs@.len(),
        {
            jobs.push(Job::Nothing);
        }
        Launch { jobs, line: Vec::new() }
    }

    /// The thread for the next program.
    fn next(&self) -> (r: Option<usize>)
        ensures r matches Some(t) ==> t < self.jobs@.len() && self.jobs@[t as int] is Nothing,
    {
        let mut t = 0;
        while t < self.jobs.len()
            invariant t <= self.jobs@.len(),
            decreases self.jobs@.len() - t,
        {
            if let Job::Nothing = self.jobs[t] { return Some(t); }
            t += 1;
        }
        None
    }

    /// The first program that has ended without the shell knowing.
    fn ended(&self) -> (r: Option<usize>)
        ensures r matches Some(t) ==> t < self.jobs@.len() && self.jobs@[t as int] is Ended,
    {
        let mut t = 0;
        while t < self.jobs.len()
            invariant t <= self.jobs@.len(),
            decreases self.jobs@.len() - t,
        {
            if let Job::Ended = self.jobs[t] { return Some(t); }
            t += 1;
        }
        None
    }

    /// `PROGRAM ARGUMENTS`: returns the number of its thread, or what is wrong. The program runs as
    /// what the line says, so it has only what this line names.
    fn run_line<H: Hands>(&mut self, hands: &mut H, line: Vec<u8>) -> (r: u64)
        requires is_right(*old(self), *old(hands)), old(self).jobs@.len() < FIRST_ERROR,
        ensures
            is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(),
            r < FIRST_ERROR ==> r < final(self).jobs@.len() && (final(self).jobs@[r as int] matches Job::Program(p) && is_command(line@, p.path@, p.line@)),
    {
        let ghost typed = line@;
        let mut n = 0;
        let mut has_folder = false;
        while n < line.len() && line[n] != SPACE
            invariant n <= line@.len(), forall|i: int| 0 <= i < n ==> line@[i] != SPACE,
            decreases line@.len() - n,
        {
            if line[n] == 0x2f { has_folder = true; }
            n += 1;
        }
        let arguments = copy_of(line.as_slice(), if n < line.len() { n + 1 } else { n }, line.len());
        proof {
            assert(end_of_name(typed, n as int));
            assert(arguments@ =~= if n < typed.len() { typed.skip(n + 1) } else { Seq::empty() });
        }
        // Without a folder, it is in the usual one.
        if !has_folder && n < LONGEST_LINE {
            let start: [u8; 9] = [0x70, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x73, 0x2f];
            assert(start@ =~= programs());
            let mut path = copy_of(&start, 0, 9);
            assert(path@ =~= programs() + typed.take(0));
            let mut i = 0;
            while i < n
                invariant i <= n <= line@.len(), line@ == typed, path@ == programs() + typed.take(i as int),
                decreases n - i,
            {
                path.push(line[i]);
                i += 1;
                assert(path@ =~= programs() + typed.take(i as int));
            }
            let r = self.run_program(hands, path, &arguments);
            if r < FIRST_ERROR || !hands.is_not_found(r) { return r; }
        }
        let path = copy_of(line.as_slice(), 0, n);
        assert(path@ =~= typed.take(n as int));
        self.run_program(hands, path, &arguments)
    }

    fn run_program<H: Hands>(&mut self, hands: &mut H, path: Vec<u8>, line: &Vec<u8>) -> (r: u64)
        requires is_right(*old(self), *old(hands)), old(self).jobs@.len() < FIRST_ERROR,
        ensures
            is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(),
            r < FIRST_ERROR ==> r < final(self).jobs@.len()
                && (final(self).jobs@[r as int] matches Job::Program(p) && p.path@ == path@ && p.line@ == line@),
    {
        let Some(t) = self.next() else { return TOO_MANY };
        let error = hands.prepare(&path);
        if error != 0 { return if error < FIRST_ERROR { NO_ANSWER } else { error }; }
        assert(hands.has()[t as int] == nothing());
        hands.set_up(t);
        let network = give_network(hands, t, &path, line);
        let files = give_files(hands, t, &path, line);
        hands.start(t);
        let shown = without_plus(line);
        let ghost typed = line@;
        let line = copy_of(line.as_slice(), 0, line.len());
        assert(line@ =~= typed);
        self.jobs[t] = Job::Program(Running { path, line, shown, files, network, entry: 0, waits_for: None });
        proof {
            assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                assert(fits(old(self).jobs@, u, old(hands).has()[u]));
            }
        }
        t as u64
    }

    /// End all helpers of this program.
    fn end_helpers<H: Hands>(&mut self, hands: &mut H, t: usize)
        requires is_right(*old(self), *old(hands)), t < old(self).jobs@.len(), old(self).jobs@[t as int] is Program,
        ensures
            is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(),
            final(self).jobs@[t as int] == old(self).jobs@[t as int],
            forall|h: int| 0 <= h < final(self).jobs@.len() ==> #[trigger] final(self).jobs@[h] != Job::Helper(t),
    {
        let mut h = 0;
        while h < self.jobs.len()
            invariant
                h <= self.jobs@.len(), is_right(*self, *hands), self.jobs@.len() == old(self).jobs@.len(), t < self.jobs@.len(),
                self.jobs@[t as int] is Program, self.jobs@[t as int] == old(self).jobs@[t as int],
                forall|g: int| 0 <= g < h ==> #[trigger] self.jobs@[g] != Job::Helper(t),
            decreases self.jobs@.len() - h,
        {
            if let Job::Helper(of) = self.jobs[h] {
                if of == t { self.end_helper(hands, h); }
            }
            h += 1;
        }
    }

    fn end_helper<H: Hands>(&mut self, hands: &mut H, h: usize)
        requires is_right(*old(self), *old(hands)), h < old(self).jobs@.len(), old(self).jobs@[h as int] is Helper,
        ensures
            is_right(*final(self), *final(hands)), final(self).jobs@ == old(self).jobs@.update(h as int, Job::Nothing),
    {
        assert(fits(self.jobs@, h as int, hands.has()[h as int]));
        hands.end_helper(h);
        self.jobs[h] = Job::Nothing;
        proof {
            assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                assert(fits(old(self).jobs@, u, old(hands).has()[u]));
            }
        }
    }

    /// Take everything back from the program on thread `t`, and from its helpers.
    fn end<H: Hands>(&mut self, hands: &mut H, t: usize, by_itself: bool)
        requires is_right(*old(self), *old(hands)), t < old(self).jobs@.len(), old(self).jobs@[t as int] is Program,
        ensures is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(),
    {
        self.end_helpers(hands, t);
        let ghost (jobs, before) = (self.jobs@, *hands);
        proof {
            assert(fits(jobs, t as int, hands.has()[t as int]));
            assert forall|h: int| 0 <= h < hands.has().len() implies (#[trigger] hands.has()[h]).helps != Some(t as int) by {
                assert(fits(jobs, h, hands.has()[h]));
                let _ = jobs[h];
            }
        }
        hands.forget_answer(t);
        hands.end(t);
        // What it was allowed to do ends now, even if somebody kept a copy.
        if let Job::Program(p) = &self.jobs[t] {
            let mut i = 0;
            while i < p.files.len()
                invariant i <= p.files@.len(), hands.ok(), hands.has() == before.has().update(t as int, nothing()),
                decreases p.files@.len() - i,
            {
                let (exchange, number) = p.files[i];
                hands.withdraw_file(exchange, number);
                i += 1;
            }
            let mut i = 0;
            while i < p.network.len()
                invariant i <= p.network@.len(), hands.ok(), hands.has() == before.has().update(t as int, nothing()),
                decreases p.network@.len() - i,
            {
                hands.withdraw_network(p.network[i]);
                i += 1;
            }
        }
        self.jobs[t] = if by_itself { Job::Ended } else { Job::Nothing };
        proof {
            assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                assert(fits(jobs, u, before.has()[u]));
                let _ = jobs[u];
            }
        }
    }

    /// Some thread has ended, or several. The news does not say which.
    fn look_for_ends<H: Hands>(&mut self, hands: &mut H)
        requires is_right(*old(self), *old(hands)),
        ensures is_right(*final(self), *final(hands)),
    {
        let mut t = 0;
        while t < self.jobs.len()
            invariant is_right(*self, *hands),
            decreases self.jobs@.len() - t,
        {
            let (is_program, helps) = match &self.jobs[t] {
                Job::Program(_) => (true, None),
                Job::Helper(of) => (false, Some(*of)),
                _ => (false, None),
            };
            if (is_program || helps.is_some()) && hands.has_ended(t) {
                if is_program {
                    self.end(hands, t, true);
                    hands.tell_shell();
                } else if let Some(of) = helps {
                    assert(fits(self.jobs@, t as int, hands.has()[t as int]));
                    self.end_helper(hands, t);
                    self.stop_waiting(hands, of, t);
                }
            }
            t += 1;
        }
    }

    /// If this program waits for helper `h`, then it goes on.
    fn stop_waiting<H: Hands>(&mut self, hands: &mut H, of: usize, h: usize)
        requires is_right(*old(self), *old(hands)), of < old(self).jobs@.len(),
        ensures is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(),
    {
        let waits = match &self.jobs[of] { Job::Program(p) => p.waits_for == Some(h), _ => false };
        if waits {
            self.change(hands, of, None, None);
            hands.answer_now(of, 0);
        }
    }

    /// Change what we know about a program, but not what it may use.
    fn change<H: Hands>(&mut self, hands: &mut H, t: usize, entry: Option<u64>, waits_for: Option<usize>)
        requires is_right(*old(self), *old(hands)), t < old(self).jobs@.len(),
        ensures is_right(*final(self), *final(hands)), final(self).jobs@.len() == old(self).jobs@.len(), *final(hands) == *old(hands),
    {
        let mut job = Job::Nothing;
        core::mem::swap(&mut self.jobs[t], &mut job);
        let job = match job {
            Job::Program(mut p) => {
                if let Some(entry) = entry { p.entry = entry; }
                p.waits_for = waits_for;
                Job::Program(p)
            }
            other => other,
        };
        self.jobs[t] = job;
        proof {
            assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                assert(fits(old(self).jobs@, u, old(hands).has()[u]));
            }
        }
    }

    /// Start a helper for the program on thread `t`. Returns its number.
    fn help<H: Hands>(&mut self, hands: &mut H, t: usize, entry: u64, argument: u64) -> (r: u64)
        requires is_right(*old(self), *old(hands)), t < old(self).jobs@.len(), old(self).jobs@[t as int] is Program,
        ensures is_right(*final(self), *final(hands)),
    {
        // From the end, so that programs get small numbers. The first ones are only for programs: nobody can take
        // so many that one could start no others.
        let mut h = self.jobs.len();
        while h > self.jobs.len() / 8 + 1
            invariant h <= self.jobs@.len(), is_right(*self, *hands), t < self.jobs@.len(), self.jobs@[t as int] is Program,
            decreases h,
        {
            h -= 1;
            if let Job::Nothing = self.jobs[h] {
                let ghost (jobs, before) = (self.jobs@, *hands);
                assert(fits(jobs, h as int, hands.has()[h as int]));
                if !hands.start_helper(h, t, entry, argument) {
                    assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                        assert(fits(jobs, u, before.has()[u]));
                    }
                    return NO_ANSWER;
                }
                self.jobs[h] = Job::Helper(t);
                proof {
                    assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                        assert(fits(jobs, u, before.has()[u]));
                    }
                }
                return h as u64;
            }
        }
        NO_ANSWER
    }

    /// The program on thread `t` asks for something.
    fn serve_program<H: Hands>(&mut self, hands: &mut H, t: usize, kind: u64, value: u64)
        requires is_right(*old(self), *old(hands)),
        ensures is_right(*final(self), *final(hands)),
    {
        if t >= self.jobs.len() { return; }
        let (entry, waits_for) = match &self.jobs[t] {
            Job::Program(p) => (p.entry, p.waits_for),
            _ => return,
        };
        if waits_for.is_some() { return; }
        if kind == ARGUMENTS {
            if let Job::Program(p) = &self.jobs[t] { hands.answer_text(&p.shown, value); }
        } else if kind == ENTRY {
            self.change(hands, t, Some(value), None);
            hands.answer(0);
        } else if kind == MEMORY {
            hands.answer_with_memory(t, value);
        } else if kind == HELPER {
            let r = self.help(hands, t, entry, value);
            hands.answer(r);
        } else if kind == WAIT {
            let is_ours = value < self.jobs.len() as u64 && match &self.jobs[value as usize] { Job::Helper(of) => *of == t, _ => false };
            // If not, then it has ended already, or was never there.
            if is_ours && hands.answer_later(t) { self.change(hands, t, None, Some(value as usize)); } else { hands.answer(0); }
        } else {
            hands.answer(NO_ANSWER);
        }
    }

    fn serve_shell<H: Hands>(&mut self, hands: &mut H, kind: u64, value: u64)
        requires is_right(*old(self), *old(hands)),
        ensures is_right(*final(self), *final(hands)),
    {
        if kind == TEXT {
            // Up to 7 characters. The first is in the lowest 8 bits.
            let mut rest = value;
            let mut i = 0;
            while i < 7 && rest % 256 != 0 && self.line.len() < LONGEST_LINE
                invariant is_right(*self, *hands), self.jobs == old(self).jobs, *hands == *old(hands),
                decreases 7 - i,
            {
                self.line.push((rest % 256) as u8);
                rest = rest / 256;
                i += 1;
            }
            hands.answer(0);
        } else if kind == RUN {
            let mut line: Vec<u8> = Vec::new();
            core::mem::swap(&mut line, &mut self.line);
            assert(self.jobs@.len() == hands.has().len());
            let r = if self.jobs.len() < 0x1_0000 { self.run_line(hands, line) } else { TOO_MANY };
            hands.answer(r);
        } else if kind == NEXT {
            let r = match self.next() { Some(t) => t as u64, None => NO_ANSWER };
            hands.answer(r);
        } else if kind == STOP {
            if value < self.jobs.len() as u64 {
                let t = value as usize;
                match &self.jobs[t] {
                    Job::Program(_) => self.end(hands, t, false),
                    Job::Ended => self.free(hands, t),
                    _ => {}
                }
            }
            hands.answer(0);
        } else if kind == ENDED {
            let r = match self.ended() {
                Some(t) => {
                    self.free(hands, t);
                    t as u64
                }
                None => NO_ANSWER,
            };
            hands.answer(r);
        } else if kind == SIZE {
            let r = if value < self.jobs.len() as u64 { self.size(hands, value as usize) } else { NO_ANSWER };
            hands.answer(r);
        } else if kind == FREE {
            let r = hands.free_pages();
            hands.answer(r);
        } else if kind == DISK {
            hands.answer_with_disk(value);
        } else {
            hands.answer(NO_ANSWER);
        }
    }

    /// The shell knows now that this has ended.
    fn free<H: Hands>(&mut self, hands: &H, t: usize)
        requires is_right(*old(self), *hands), t < old(self).jobs@.len(), old(self).jobs@[t as int] is Ended,
        ensures is_right(*final(self), *hands),
    {
        self.jobs[t] = Job::Nothing;
        proof {
            assert forall|u: int| 0 <= u < hands.has().len() implies fits(self.jobs@, u, #[trigger] hands.has()[u]) by {
                assert(fits(old(self).jobs@, u, hands.has()[u]));
            }
        }
    }

    /// Its pages, and in the lowest 16 bits its threads.
    fn size<H: Hands>(&self, hands: &H, t: usize) -> u64
        requires is_right(*self, *hands), t < self.jobs@.len(),
    {
        if let Job::Program(_) = &self.jobs[t] {} else { return NO_ANSWER; }
        let mut n: u64 = 1;
        let mut h = 0;
        while h < self.jobs.len()
            invariant 1 <= n <= 0xffff,
            decreases self.jobs@.len() - h,
        {
            if let Job::Helper(of) = &self.jobs[h] {
                if *of == t && n < 0xffff { n += 1; }
            }
            h += 1;
        }
        let pages = hands.pages_of(t);
        if pages < 0x1_0000_0000 { pages * 0x1_0000 + n } else { NO_ANSWER }
    }
}

/// The launcher: do one thing after the other, for ever.
pub fn run<H: Hands>(hands: &mut H)
    requires old(hands).ok(), forall|t: int| 0 <= t < old(hands).has().len() ==> #[trigger] old(hands).has()[t] == nothing(),
{
    let mut launch = Launch::new(hands);
    // For the proof, this ends after 2^64 events. That takes longer than any machine lasts.
    let mut left = u64::MAX;
    while left > 0
        invariant is_right(launch, *hands),
        decreases left,
    {
        left -= 1;
        // Now nobody has more than the command line says.
        assert(is_right(launch, *hands));
        match hands.receive() {
            None => return,
            Some(Event::News) => launch.look_for_ends(hands),
            Some(Event::Shell { kind, value }) => launch.serve_shell(hands, kind, value),
            Some(Event::Program { thread, kind, value }) => launch.serve_program(hands, thread, kind, value),
        }
    }
}

/// Give the program its rights in the network.
fn give_network<H: Hands>(hands: &mut H, t: usize, path: &Vec<u8>, line: &Vec<u8>) -> (r: Vec<u64>)
    requires old(hands).ok(), t < old(hands).has().len(), old(hands).has()[t as int] == nothing(),
    ensures
        final(hands).ok(), final(hands).has() =~= old(hands).has().update(t as int, final(hands).has()[t as int]), final(hands).has()[t as int].helps is None,
        has_only_named(final(hands).has()[t as int], path@, line@),
{
    let mut all: Vec<u64> = Vec::new();
    let words = split_words(line.as_slice());
    let mut i = 0;
    while i < words.len() && i < MOST_NAMED
        invariant
            t < old(hands).has().len(), hands.ok(), hands.has() =~= old(hands).has().update(t as int, hands.has()[t as int]), hands.has()[t as int].helps is None,
            has_only_named(hands.has()[t as int], path@, line@), words@.len() == words_of(line@).len(),
            forall|j: int| 0 <= j < words@.len() ==> (#[trigger] words@[j])@ == words_of(line@)[j],
        decreases words@.len() - i,
    {
        assert(words_of(line@).contains(words@[i as int]@));
        if hands.is_for_network(&words[i]) {
            if let Some(number) = hands.give_network(t, &words[i], i) { all.push(number); }
        }
        i += 1;
    }
    all
}

/// Give the program its rights to files.
fn give_files<H: Hands>(hands: &mut H, t: usize, path: &Vec<u8>, line: &Vec<u8>) -> (r: Vec<(bool, u64)>)
    requires old(hands).ok(), t < old(hands).has().len(), old(hands).has()[t as int].helps is None, has_only_named(old(hands).has()[t as int], path@, line@),
    ensures
        final(hands).ok(), final(hands).has() =~= old(hands).has().update(t as int, final(hands).has()[t as int]), final(hands).has()[t as int].helps is None,
        has_only_named(final(hands).has()[t as int], path@, line@),
{
    let mut all: Vec<(bool, u64)> = Vec::new();
    let list: Vec<Grant> = grants(path.as_slice(), line.as_slice());
    let mut i = 0;
    while i < list.len()
        invariant
            t < old(hands).has().len(), hands.ok(), hands.has() =~= old(hands).has().update(t as int, hands.has()[t as int]), hands.has()[t as int].helps is None,
            has_only_named(hands.has()[t as int], path@, line@),
            forall|j: int| 0 <= j < list@.len() ==> is_named(path@, line@, (#[trigger] list@[j]).right()),
            forall|j: int| 0 <= j < list@.len() ==> ((#[trigger] list@[j]).word matches Some(k) ==> k < MOST_NAMED),
        decreases list@.len() - i,
    {
        let g = &list[i];
        i += 1;
        // Most words are no files. Those for the network are not meant to be.
        if g.path.len() == 0 || g.word.is_some() && hands.is_for_network(&g.path) { continue; }
        let (exchange, inner) = on_which_disk(&g.path);
        if g.word.is_none() { hands.make_folder(&inner); }
        let ghost f = FileRight { exchange, path: inner@, may_change: g.may_change };
        assert(allows_file(path@, line@, f)) by { assert(is_named(path@, line@, g.right())); }
        if let Some(number) = hands.give_file(t, exchange, &inner, g.may_change, g.word) { all.push((exchange, number)); }
    }
    all
}

/// Is this on the second disk, and what is its path there?
pub fn on_which_disk(path: &Vec<u8>) -> (r: (bool, Vec<u8>))
    ensures
        r.0 == is_on_exchange(path@), full_path(FileRight { exchange: r.0, path: r.1@, may_change: false }) == path@,
{
    if path.len() >= 4 && path[0] == 0x66 && path[1] == 0x61 && path[2] == 0x74 && path[3] == 0x3a {
        let inner = copy_of(path.as_slice(), 4, path.len());
        assert(path@.take(4) =~= exchange_prefix());
        assert(exchange_prefix() + inner@ =~= path@);
        (true, inner)
    } else {
        assert(path@.len() >= 4 && path@.take(4) == exchange_prefix() ==> path@[0] == path@.take(4)[0] && path@[1] == path@.take(4)[1]
            && path@[2] == path@.take(4)[2] && path@[3] == path@.take(4)[3]);
        let all = copy_of(path.as_slice(), 0, path.len());
        assert(all@ =~= path@);
        (false, all)
    }
}

/// What the program sees of its command line: the words, without the `+`.
fn without_plus(line: &Vec<u8>) -> (r: Vec<u8>) {
    let words = split_words(line.as_slice());
    let mut all: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < words.len()
        decreases words@.len() - i,
    {
        if i > 0 { all.push(SPACE); }
        let w = &words[i];
        let mut j = if w.len() > 1 && w[0] == PLUS { 1 } else { 0 };
        while j < w.len()
            decreases w@.len() - j,
        {
            all.push(w[j]);
            j += 1;
        }
        i += 1;
    }
    all
}

} // verus!
