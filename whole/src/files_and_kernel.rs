//! The kernel and the file server, in one theorem. Before, there were two: the kernel keeps a contract
//! (`theorem_contract`), and from the same text, the file server's side follows (`theorem_program`). Nothing
//! but a reader said that both mean the same. Now Verus does.

use files::contract as theirs;
use files::disk::Device;
use files::front::{is_log, Post, Round};
use files::together::*;
use kernel::contract as ours;
use kernel::promises::{is_careful_run, moments, serves, theorem_contract};
use kernel::system::{is_run, Step, System};
use vstd::prelude::*;

verus! {

/// The same moment, in the words of the other library.
pub open spec fn moment(m: ours::Moment) -> theirs::Moment { theirs::Moment { has: m.has, heard: m.heard, given: m.given, passes: m.passes } }

pub open spec fn all_moments(states: Seq<System>, steps: Seq<Step>, v: int, e: usize) -> Seq<theirs::Moment> {
    moments(states, steps, v, e).map_values(|m: ours::Moment| moment(m))
}

/// A PROGRAM CAN ONLY READ OR CHANGE WHAT THE USER HAS NAMED, in every run of the whole machine: any number of
/// steps by any threads, on any cores, with devices and all.
///
/// `v` is the thread of the file server, `e` its endpoint, `log` all that it does, and `at` when. The program has
/// the threads `mine`, and runs since `from`. It was started with this command.
pub proof fn theorem_whole<D: Device, P: Post>(
    states: Seq<System>, steps: Seq<Step>, v: int, e: usize, log: Seq<Round<D, P>>, at: Seq<int>,
    mine: spec_fn(int) -> bool, from: int, program: Seq<u8>, line: Seq<u8>, r: int)
    requires
        is_run(states, steps), serves(states[0].kernel, v, e), is_careful_run(states, steps, v, e),
        is_log(log), 0 <= from,
        ({
            let all = all_moments(states, steps, v, e);
            &&& fits(all, log, at) && nobody_adds(all, log, at, mine, from) && begins_with_named(all, log, at, mine, from, program, line)
            &&& 0 <= r < log.len() && from <= at[r] && has(all, mine, at[r], log[r].m.badge)
        }),
    ensures
        changes_only_named(log[r], program, line),
        tells_only_named(log[r], program, line),
{
    let (kept, all) = (moments(states, steps, v, e), all_moments(states, steps, v, e));
    theorem_contract(states, steps, v, e);
    lemma_same_contract(kept);
    theorem_program(all, log, at, mine, from, program, line, r);
}

/// Both libraries mean the same by "kept".
proof fn lemma_same_contract(all: Seq<ours::Moment>)
    requires ours::is_kept(all),
    ensures theirs::is_kept(all.map_values(|m: ours::Moment| moment(m))),
{
    let same = all.map_values(|m: ours::Moment| moment(m));
    assert forall|i: int| 0 <= i < same.len() implies
        ((#[trigger] same[i]).heard matches Some(b) ==> b == theirs::FROM_KERNEL || exists|from: int| #[trigger] (same[i].has)(from, b)) by {
        assert(same[i] == moment(all[i]));
        if let Some(b) = all[i].heard {
            if b != ours::FROM_KERNEL {
                let from = choose|from: int| #[trigger] (all[i].has)(from, b);
                assert((same[i].has)(from, b));
            }
        }
    }
    assert forall|i: int, t: int, b: u64| 0 <= i && i + 1 < same.len() && #[trigger] (same[i + 1].has)(t, b) implies theirs::has_reason(same[i], t, b) by {
        assert(same[i] == moment(all[i]) && same[i + 1] == moment(all[i + 1]));
        assert((all[i + 1].has)(t, b));
        assert(ours::has_reason(all[i], t, b));
        if !(all[i].has)(t, b) && all[i].given != Some(b) {
            let x = choose|x: int| #[trigger] (all[i].passes)(x, t, b) && (all[i].has)(x, b);
            assert((same[i].passes)(x, t, b) && (same[i].has)(x, b));
        }
    }
}

} // verus!
