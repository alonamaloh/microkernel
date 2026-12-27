//! Everybody gets a turn: proofs only. While a thread waits for a core, nobody can get in front of it, whatever
//! anybody does. And each time a core takes the next thread of its priority, it moves forward. So if
//! `i` threads are in front of it, then at most so many get a turn before it does.
//!
//! This does not help against a thread with a higher priority that never stops. Nobody can give another
//! thread a higher priority than its own, so programs cannot do that to each other. Our servers could.

#[allow(unused_imports)]
use crate::context::*;
#[allow(unused_imports)]
use crate::ipc::*;
#[allow(unused_imports)]
use crate::sizes::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

/// How many are in front of thread `t`, in the queue of its priority?
pub open spec fn is_behind(s: Abs, t: usize, p: int, i: int) -> bool { 0 <= p < LEVELS && 0 <= i < s.ready[p].len() && s.ready[p][i] == t }

/// Whoever waited and still waits is at the same place, or further in front.
pub open spec fn no_overtaking(s: Abs, after: Abs) -> bool {
    forall|p: int, t: usize, i: int| #[trigger] is_behind(s, t, p, i) && after.ready[p].contains(t) ==> exists|j: int| j <= i && #[trigger] is_behind(after, t, p, j)
}

/// Without `t`, all others are at their place, or further in front.
proof fn lemma_without(q: Seq<usize>, t: usize, i: int)
    requires 0 <= i < q.len(), q[i] != t,
    ensures exists|j: int| 0 <= j <= i && j < without(q, t).len() && #[trigger] without(q, t)[j] == q[i],
    decreases q.len(),
{
    reveal(Seq::filter);
    let rest = q.drop_last();
    let keep = |x: usize| x != t;
    assert(without(q, t) == if keep(q.last()) { without(rest, t).push(q.last()) } else { without(rest, t) });
    if i < rest.len() {
        lemma_without(rest, t, i);
        let j = choose|j: int| 0 <= j <= i && j < without(rest, t).len() && #[trigger] without(rest, t)[j] == rest[i];
        assert(without(q, t)[j] == q[i]);
    } else {
        lemma_shorter(rest, t);
        let j = without(rest, t).len() as int;
        assert(without(q, t)[j] == q[i]);
    }
}

proof fn lemma_shorter(q: Seq<usize>, t: usize)
    ensures without(q, t).len() <= q.len(),
    decreases q.len(),
{
    reveal(Seq::filter);
    if q.len() > 0 { lemma_shorter(q.drop_last(), t); }
}

proof fn lemma_not_in_without(q: Seq<usize>, t: usize, k: int)
    requires 0 <= k < without(q, t).len(),
    ensures without(q, t)[k] != t,
    decreases q.len(),
{
    reveal(Seq::filter);
    if q.len() > 0 {
        let rest = q.drop_last();
        let keep = |x: usize| x != t;
        assert(without(q, t) == if keep(q.last()) { without(rest, t).push(q.last()) } else { without(rest, t) });
        if k < without(rest, t).len() { lemma_not_in_without(rest, t, k); }
    }
}

/// Queues have only got longer, at their ends.
pub open spec fn only_added(s: Abs, after: Abs) -> bool {
    &&& after.ready.len() == LEVELS && s.ready.len() == LEVELS
    &&& forall|p: int| 0 <= p < LEVELS ==> #[trigger] begins_with(after.ready[p], s.ready[p])
}

pub open spec fn begins_with(now: Seq<usize>, before: Seq<usize>) -> bool { before.len() <= now.len() && forall|i: int| 0 <= i < before.len() ==> now[i] == before[i] }

/// Or one thread has left its queue.
pub open spec fn one_left(s: Abs, after: Abs, t: usize) -> bool {
    s.ready.len() == LEVELS && exists|p: int| 0 <= p < LEVELS && after.ready == #[trigger] s.ready.update(p, without(s.ready[p], t))
}

proof fn lemma_lose_adds(s: Abs, o: Object, order: Seq<(int, int)>)
    requires s.inv(),
    ensures only_added(s, lose_all_spec(s, o, order)),
    decreases order.len(),
{
    if order.len() > 0 {
        let rest = order.drop_last();
        lemma_lose_adds(s, o, rest);
        lemma_lose_all(s, o, rest);
        let x = lose_all_spec(s, o, rest);
        let (t, i) = order.last();
        if is_copy_at(x, t, i, o) {
            lemma_lose_one_adds(x, t, i);
            let after = lose_spec(x, t, i);
            lemma_added_twice(s, x, after);
            assert(lose_all_spec(s, o, order) == after);
        } else {
            assert(lose_all_spec(s, o, order) == x);
        }
    }
}

proof fn lemma_same_queues(a: Abs, b: Abs, c: Abs)
    requires only_added(a, b), c.ready == b.ready,
    ensures only_added(a, c),
{
    assert forall|p: int| 0 <= p < LEVELS implies #[trigger] begins_with(c.ready[p], a.ready[p]) by { assert(begins_with(b.ready[p], a.ready[p])); }
}

proof fn lemma_added_twice(a: Abs, b: Abs, c: Abs)
    requires only_added(a, b), only_added(b, c),
    ensures only_added(a, c),
{
    assert forall|p: int| 0 <= p < LEVELS implies #[trigger] begins_with(c.ready[p], a.ready[p]) by {
        assert(begins_with(b.ready[p], a.ready[p]) && begins_with(c.ready[p], b.ready[p]));
    }
}

proof fn lemma_lose_one_adds(x: Abs, t: int, i: int)
    requires x.inv(), 0 <= t < threads(), 0 <= i < slots(), x.caps[t][i] is Some,
    ensures only_added(x, lose_spec(x, t, i)),
{
    assert(x.priorities[t] < LEVELS);
    if is_wait_with(x, t, i) {
        assert(!(x.states[t] is Ready));
        assert(unqueue_spec(x, t as usize).ready == x.ready);
    }
}

/// What a system call does to the queues.
proof fn lemma_call_adds(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures only_added(s, syscall_spec(s, core, luck)) || (request(s.regs[s.current[core].unwrap() as int]) is Stop && exists|t: usize| #[trigger] one_left(s, syscall_spec(s, core, luck), t)),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Stop { thread } => { lemma_stop_leaves(s, core, luck); }
        Request::Revoke { slot, .. } => { lemma_revoke_adds(s, core, luck); }
        Request::Send { .. } | Request::Signal { .. } | Request::Call { .. } | Request::Receive { .. } | Request::Exit => { lemma_messages_add(s, core, luck); }
        Request::Start { .. } => { lemma_start_adds(s, core, luck); }
        _ => { lemma_others_add(s, core, luck); }
    }
}

proof fn lemma_stop_leaves(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, request(s.regs[s.current[core].unwrap() as int]) is Stop,
    ensures only_added(s, syscall_spec(s, core, luck)) || exists|t: usize| #[trigger] one_left(s, syscall_spec(s, core, luck), t),
{
    let a = s.current[core].unwrap() as int;
    if let Request::Stop { thread } = request(s.regs[a]) {
        lemma_thread_right(s, a, thread);
        if let Some(t) = thread_right(s.caps[a], thread) {
            assert(s.priorities[t as int] < LEVELS);
            if s.states[t as int] is Ready {
                let p = s.priorities[t as int] as int;
                assert(syscall_spec(s, core, luck).ready == s.ready.update(p, without(s.ready[p], t)));
                assert(one_left(s, syscall_spec(s, core, luck), t));
            }
        }
    }
}

proof fn lemma_revoke_adds(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures only_added(s, syscall_spec(s, core, luck)),
{
    hide(lose_all_spec); hide(some_copies); hide(is_lent);
    let a = s.current[core].unwrap() as int;
    if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            let x = lose_all_spec(s, c.object, some_copies(s, c.object, luck.order));
            lemma_lose_adds(s, c.object, some_copies(s, c.object, luck.order));
            let after = syscall_spec(s, core, luck);
            assert(only_added(s, x) && x.ready.len() == LEVELS);
            assert(after.ready == s.ready || after.ready == x.ready);
            if after.ready == x.ready { lemma_same_queues(s, x, after); }
        }
    }
}

proof fn lemma_messages_add(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, match request(s.regs[s.current[core].unwrap() as int]) {
        Request::Send { .. } | Request::Signal { .. } | Request::Call { .. } | Request::Receive { .. } | Request::Exit => true,
        _ => false,
    },
    ensures only_added(s, syscall_spec(s, core, luck)),
{
}

proof fn lemma_start_adds(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, request(s.regs[s.current[core].unwrap() as int]) is Start,
    ensures only_added(s, syscall_spec(s, core, luck)),
{
}

proof fn lemma_others_add(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, match request(s.regs[s.current[core].unwrap() as int]) {
        Request::Stop { .. } | Request::Revoke { .. } | Request::Send { .. } | Request::Signal { .. } | Request::Call { .. } | Request::Receive { .. } | Request::Exit
        | Request::Start { .. } => false,
        _ => true,
    },
    ensures only_added(s, syscall_spec(s, core, luck)),
{
}

/// NOBODY CAN GET IN FRONT. Whatever enters the kernel, for whatever reason: whoever still waits is at the same
/// place in the queue of its priority, or further in front.
pub proof fn theorem_no_overtaking(k: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event),
    ensures no_overtaking(k, handle_spec(k, core, regs, event, luck)),
{
    hide(syscall_spec); hide(schedule_spec);
    let mid = event_spec(k, core, regs, event, luck);
    let after = handle_spec(k, core, regs, event, luck);
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    let ran = if k.current[core] is Some { theorem_user_code_is_harmless(k, core, regs); user_ran(k, core, regs) } else { k };
    if is_call(k, core, event) { assert(mid == syscall_spec(ran, core, luck)); lemma_call_adds(ran, core, luck); } else { lemma_event_adds(k, core, regs, event, luck); }
    assert forall|p: int, t: usize, i: int| #[trigger] is_behind(k, t, p, i) && after.ready[p].contains(t) implies exists|j: int| j <= i && #[trigger] is_behind(after, t, p, j) by {
        assert(k.ready[p].contains(t));
        assert(k.states[t as int] is Ready);
        if let Some(a) = k.current[core] { assert(k.states[a as int] is Running && a != t); }
        if only_added(ran, mid) {
            assert(begins_with(mid.ready[p], ran.ready[p]));
            assert(mid.ready[p][i] == t);
            lemma_schedule_moves(mid, core, t, p, i);
        } else {
            let x = choose|x: usize| #[trigger] one_left(ran, mid, x);
            let q = choose|q: int| 0 <= q < LEVELS && mid.ready == #[trigger] ran.ready.update(q, without(ran.ready[q], x));
            if q != p { lemma_schedule_moves(mid, core, t, p, i); }
            else if x != t {
                lemma_without(k.ready[p], x, i);
                let j = choose|j: int| 0 <= j <= i && j < without(k.ready[p], x).len() && #[trigger] without(k.ready[p], x)[j] == k.ready[p][i];
                lemma_schedule_moves(mid, core, t, p, j);
                let m = choose|m: int| m <= j && #[trigger] is_behind(after, t, p, m);
                assert(is_behind(after, t, p, m));
            } else {
                // It has been stopped, so it does not wait any more.
                assert(is_call(k, core, event) && mid == syscall_spec(ran, core, luck));
                lemma_stopped(ran, core, luck, t, p);
                lemma_schedule_adds_none(mid, core, t, p);
            }
        }
    }
}

/// Everything but system calls.
proof fn lemma_event_adds(k: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), !is_call(k, core, event),
    ensures only_added(k, event_spec(k, core, regs, event, luck)),
{
}

proof fn lemma_stopped(s: Abs, core: int, luck: Luck, t: usize, p: int)
    requires s.inv(), 0 <= p < LEVELS, syscall_spec(s, core, luck).ready[p] == without(s.ready[p], t),
    ensures !syscall_spec(s, core, luck).ready[p].contains(t),
        request(s.regs[s.current[core].unwrap() as int]) is Stop ==> syscall_spec(s, core, luck).current == s.current,
{
    let q = syscall_spec(s, core, luck).ready[p];
    if q.contains(t) {
        let i = choose|i: int| 0 <= i < q.len() && q[i] == t;
        lemma_not_in_without(s.ready[p], t, i);
    }
}

/// The scheduler puts nobody into a queue but the thread that was running.
proof fn lemma_schedule_adds_none(s: Abs, core: int, t: usize, p: int)
    requires s.inv(), 0 <= core < cores(), 0 <= p < LEVELS, !s.ready[p].contains(t), s.current[core] != Some(t),
    ensures !schedule_spec(s, core).ready[p].contains(t),
{
    lemma_top(s.ready, LEVELS as int);
    let q = schedule_spec(s, core).ready[p];
    if q.contains(t) {
        let i = choose|i: int| 0 <= i < q.len() && q[i] == t;
        if let Some(a) = s.current[core] { assert(s.ready[s.priorities[a as int] as int].push(a).contains(t) ==> s.ready[s.priorities[a as int] as int].contains(t) || a == t); }
        assert(s.ready[p].contains(t)) by {
            let r = s.ready[p];
            if exists|k: int| 0 <= k < r.len() && r[k] == t { }
        }
    }
}

/// The scheduler takes one from the front of a queue, at most, and puts one at the end.
proof fn lemma_schedule_moves(s: Abs, core: int, t: usize, p: int, i: int)
    requires s.inv(), 0 <= core < cores(), 0 <= p < LEVELS, 0 <= i < s.ready[p].len(), s.ready[p][i] == t, schedule_spec(s, core).ready[p].contains(t),
    ensures exists|j: int| j <= i && #[trigger] is_behind(schedule_spec(s, core), t, p, j),
{
    lemma_top(s.ready, LEVELS as int);
    let after = schedule_spec(s, core);
    assert(s.ready[p].contains(t));
    if after.ready[p].len() > i && after.ready[p][i] == t { assert(is_behind(after, t, p, i)); }
    else if i > 0 && after.ready[p].len() > i - 1 && after.ready[p][i - 1] == t { assert(is_behind(after, t, p, i - 1)); }
    else {
        // It was the first, and runs now.
        assert(after.inv()) by { lemma_schedule_inv(s, core); }
        assert(after.states[t as int] is Ready);
    }
}

/// EACH TURN COUNTS. When a core takes the next thread with priority `p`, then everybody who still waits there
/// moves forward by one.
pub proof fn theorem_moves_forward(s: Abs, core: int, p: int, t: usize, i: int)
    requires s.inv(), 0 <= core < cores(), is_behind(s, t, p, i), i > 0,
    ensures is_behind(dispatch_spec(s, core, p), t, p, i - 1),
{
}

} // verus!
