//! Everybody gets a turn: proofs only. While a thread waits for a core, others can only get in front of it when they
//! get a message, and each time that costs them credit (`theorem_overtaking_costs`). They have at most `CREDIT` of
//! that, and get more only when they go to the end of the queue, behind everybody who waits
//! (`theorem_credit_is_behind`). And each time a core takes the next thread of its priority, all others move forward
//! (`theorem_moves_forward`). It follows, though not as a theorem here,
//! that if `i` threads are in front of it, then it is its turn after they have had at most
//! `CREDIT + 1` turns each. (All of these together get no more time than one full turn: that is up to `enter` in main.rs.)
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

/// Whoever waited and still waits is at the same place, or further in front, or `more` places back.
pub open spec fn no_overtaking(s: Abs, after: Abs, more: int) -> bool {
    forall|p: int, t: usize, i: int| #[trigger] is_behind(s, t, p, i) && after.ready[p].contains(t) ==> exists|j: int| j <= i + more && #[trigger] is_behind(after, t, p, j)
}

/// Thread `b` has got in front of all others with its priority, and paid for that.
pub open spec fn one_in_front(s: Abs, after: Abs, b: int) -> bool {
    &&& 0 <= b < threads() && s.credits.len() == threads() && s.credits[b] > 0 && after.credits == s.credits.update(b, (s.credits[b] - 1) as usize)
    &&& s.ready.len() == LEVELS && 0 <= s.priorities[b] < LEVELS && after.ready == enqueue_first(s, b as usize)
}

/// One of these two has happened to the queues.
pub open spec fn grows(s: Abs, after: Abs) -> bool { only_added(s, after) || exists|b: int| #[trigger] one_in_front(s, after, b) }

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
    ensures
        only_added(s, syscall_spec(s, core, luck)) || (exists|b: int| #[trigger] one_in_front(s, syscall_spec(s, core, luck), b))
            || (request(s.regs[s.current[core].unwrap() as int]) is Stop && exists|t: usize| #[trigger] one_left(s, syscall_spec(s, core, luck), t)),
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
    ensures only_added(s, syscall_spec(s, core, luck)) || exists|b: int| #[trigger] one_in_front(s, syscall_spec(s, core, luck), b),
{
    lemma_waiting_first(s);
    let after = syscall_spec(s, core, luck);
    if !only_added(s, after) {
        let b = choose|b: int| 0 <= b < threads() && after.credits[b] < s.credits[b];
        assert(after.credits =~= s.credits.update(b, (s.credits[b] - 1) as usize));
        assert(one_in_front(s, after, b));
    }
}

/// Whoever waits first at an endpoint is a thread, with a priority.
proof fn lemma_waiting_first(s: Abs)
    requires s.inv(),
    ensures forall|e: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 ==>
        s.endpoints[e].waiting[0] < threads() && s.priorities[s.endpoints[e].waiting[0] as int] < LEVELS,
{
    assert forall|e: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 implies
        s.endpoints[e].waiting[0] < threads() && s.priorities[s.endpoints[e].waiting[0] as int] < LEVELS by {
        assert(s.endpoints[e].waiting.contains(s.endpoints[e].waiting[0]));
    }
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

/// GETTING IN FRONT COSTS CREDIT. Whatever enters the kernel, for whatever reason: whoever still waits is at the same
/// place in the queue of its priority, or further in front, or one place back. The last can only be if somebody
/// has paid for it.
pub proof fn theorem_overtaking_costs(k: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event),
    ensures
        no_overtaking(k, handle_spec(k, core, regs, event, luck), 0)
            || no_overtaking(k, handle_spec(k, core, regs, event, luck), 1)
                && exists|b: int| 0 <= b < threads() && #[trigger] handle_spec(k, core, regs, event, luck).credits[b] < k.credits[b],
{
    hide(syscall_spec); hide(schedule_spec); hide(enqueue_first);
    let mid = event_spec(k, core, regs, event, luck);
    let after = handle_spec(k, core, regs, event, luck);
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    let ran = if k.current[core] is Some { theorem_user_code_is_harmless(k, core, regs); user_ran(k, core, regs) } else { k };
    if is_call(k, core, event) { assert(mid == syscall_spec(ran, core, luck)); lemma_call_adds(ran, core, luck); } else { lemma_event_adds(k, core, regs, event, luck); }
    let pays = !only_added(ran, mid) && exists|b: int| #[trigger] one_in_front(ran, mid, b);
    let more: int = if pays { 1 } else { 0 };
    assert forall|p: int, t: usize, i: int| #[trigger] is_behind(k, t, p, i) && after.ready[p].contains(t) implies exists|j: int| j <= i + more && #[trigger] is_behind(after, t, p, j) by {
        assert(k.ready[p].contains(t));
        assert(k.states[t as int] is Ready);
        if let Some(a) = k.current[core] { assert(k.states[a as int] is Running && a != t); }
        if only_added(ran, mid) {
            assert(begins_with(mid.ready[p], ran.ready[p]));
            assert(mid.ready[p][i] == t);
            lemma_schedule_moves(mid, core, t, p, i);
        } else if pays {
            reveal(enqueue_first);
            let b = choose|b: int| #[trigger] one_in_front(ran, mid, b);
            let at = if ran.priorities[b] == p { i + 1 } else { i };
            assert(mid.ready[p][at] == t);
            lemma_schedule_moves(mid, core, t, p, at);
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
    if pays {
        let b = choose|b: int| #[trigger] one_in_front(ran, mid, b);
        reveal(schedule_spec);
        // It waited for a message, so it did not run.
        lemma_payer_waits(k, core, regs, event, luck, b);
        assert(after.credits[b] < k.credits[b]);
    }
}

/// NEW CREDIT ONLY COMES AT THE END. Whoever has got more credit is behind everybody who waited before with the same
/// priority and still waits, and does not run before them.
pub proof fn theorem_credit_is_behind(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, b: int, t: usize, i: int, j: int)
    requires
        k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), 0 <= b < threads(), t != b,
        handle_spec(k, core, regs, event, luck).credits[b] > k.credits[b],
        k.ready[k.priorities[b] as int].contains(t), is_behind(handle_spec(k, core, regs, event, luck), t, k.priorities[b] as int, i),
    ensures
        !(handle_spec(k, core, regs, event, luck).states[b] is Running),
        is_behind(handle_spec(k, core, regs, event, luck), b as usize, k.priorities[b] as int, j) ==> i < j,
{
    hide(schedule_spec);
    let mid = event_spec(k, core, regs, event, luck);
    let after = handle_spec(k, core, regs, event, luck);
    let q = k.priorities[b] as int;
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    if mid.credits[b] > k.credits[b] {
        lemma_event_refills(k, core, regs, event, luck, b);
        assert(mid.ready[q].drop_last() =~= k.ready[q]);
        assert(k.ready[q].len() > 0);
    } else { lemma_same_priority(k, core, regs, event, luck, b); }
    lemma_schedule_refills(mid, core, b, t, i, j);
}

/// The scheduler only gives new credit to the thread that ran. That one keeps its priority.
proof fn lemma_same_priority(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, b: int)
    requires
        k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), 0 <= b < threads(),
        event_spec(k, core, regs, event, luck).credits[b] <= k.credits[b], handle_spec(k, core, regs, event, luck).credits[b] > k.credits[b],
    ensures event_spec(k, core, regs, event, luck).priorities[b] == k.priorities[b],
{
    hide(syscall_spec);
    let mid = event_spec(k, core, regs, event, luck);
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    assert(mid.current[core] == Some(b as usize));
    if is_call(k, core, event) {
        theorem_user_code_is_harmless(k, core, regs);
        let ran = user_ran(k, core, regs);
        if request(ran.regs[ran.current[core].unwrap() as int]) is Start { lemma_start_same(ran, core, luck, b); } else { lemma_call_same_priority(ran, core, luck); }
    }
}

proof fn lemma_call_same_priority(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, !(request(s.regs[s.current[core].unwrap() as int]) is Start),
    ensures syscall_spec(s, core, luck).priorities == s.priorities,
{
    let a = s.current[core].unwrap() as int;
    if is_quiet(request(s.regs[a])) { lemma_priorities_stay(s, core, luck); }
    else if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order)); }
    }
}

proof fn lemma_start_same(s: Abs, core: int, luck: Luck, b: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), request(s.regs[s.current[core].unwrap() as int]) is Start,
        syscall_spec(s, core, luck).current[core] == Some(b as usize),
    ensures syscall_spec(s, core, luck).priorities[b] == s.priorities[b],
{
    assert(s.states[s.current[core].unwrap() as int] is Running);
}

/// `b` has got more credit, and is the last in its queue. Nobody else has gone there.
pub open spec fn is_refilled(s: Abs, after: Abs, core: int, b: int) -> bool {
    &&& after.priorities[b] == s.priorities[b] && after.ready[s.priorities[b] as int] == s.ready[s.priorities[b] as int].push(b as usize)
    &&& after.current[core] != Some(b as usize)
}

/// In the event itself, nobody else goes into this queue.
proof fn lemma_event_refills(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, b: int)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), 0 <= b < threads(), event_spec(k, core, regs, event, luck).credits[b] > k.credits[b],
    ensures is_refilled(k, event_spec(k, core, regs, event, luck), core, b),
{
    hide(syscall_spec);
    if is_call(k, core, event) {
        theorem_user_code_is_harmless(k, core, regs);
        lemma_call_refills(user_ran(k, core, regs), core, luck, b);
    } else {
        lemma_interrupt_refills(k, core, regs, event, luck, b);
    }
}

proof fn lemma_interrupt_refills(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, b: int)
    requires
        k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), 0 <= b < threads(), !is_call(k, core, event),
        event_spec(k, core, regs, event, luck).credits[b] > k.credits[b],
    ensures is_refilled(k, event_spec(k, core, regs, event, luck), core, b),
{
    lemma_waiting_first(k);
    lemma_waiting_not_running(k);
    if let Some(a) = k.current[core] { assert(caps_ok(k.caps[a as int])); }
}

proof fn lemma_waiting_not_running(s: Abs)
    requires s.inv(),
    ensures forall|e: int, c: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 && 0 <= c < cores() ==> #[trigger] s.current[c] != Some(s.endpoints[e].waiting[0]),
{
    assert forall|e: int, c: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 && 0 <= c < cores() implies
        #[trigger] s.current[c] != Some(s.endpoints[e].waiting[0]) by {
        assert(s.endpoints[e].waiting.contains(s.endpoints[e].waiting[0]));
        if let Some(a) = s.current[c] { assert(s.states[a as int] is Running); }
    }
}

proof fn lemma_call_refills(s: Abs, core: int, luck: Luck, b: int)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), syscall_spec(s, core, luck).credits[b] > s.credits[b],
    ensures is_refilled(s, syscall_spec(s, core, luck), core, b),
{
    hide(syscall_spec);
    match request(s.regs[s.current[core].unwrap() as int]) {
        Request::Send { .. } | Request::Signal { .. } | Request::Exit => { lemma_sending_refills(s, core, luck, b); }
        Request::Call { .. } | Request::Receive { .. } => { lemma_receiving_refills(s, core, luck, b); }
        Request::Revoke { .. } => { lemma_revoke_refills(s, core, luck, b); }
        _ => { lemma_others_refill(s, core, luck, b); }
    }
}

proof fn lemma_sending_refills(s: Abs, core: int, luck: Luck, b: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), syscall_spec(s, core, luck).credits[b] > s.credits[b],
        match request(s.regs[s.current[core].unwrap() as int]) { Request::Send { .. } | Request::Signal { .. } | Request::Exit => true, _ => false },
    ensures is_refilled(s, syscall_spec(s, core, luck), core, b),
{
    lemma_waiting_first(s);
    lemma_waiting_not_running(s);
    assert(caps_ok(s.caps[s.current[core].unwrap() as int]));
}

proof fn lemma_receiving_refills(s: Abs, core: int, luck: Luck, b: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), syscall_spec(s, core, luck).credits[b] > s.credits[b],
        match request(s.regs[s.current[core].unwrap() as int]) { Request::Call { .. } | Request::Receive { .. } => true, _ => false },
    ensures is_refilled(s, syscall_spec(s, core, luck), core, b),
{
    lemma_waiting_first(s);
    lemma_waiting_not_running(s);
    assert(caps_ok(s.caps[s.current[core].unwrap() as int]));
}

/// Taking something back gives nobody credit.
proof fn lemma_revoke_refills(s: Abs, core: int, luck: Luck, b: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures syscall_spec(s, core, luck).credits[b] == s.credits[b],
{
    hide(lose_all_spec); hide(some_copies); hide(is_lent);
    let a = s.current[core].unwrap() as int;
    if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order)); }
    }
}

/// Of the others, only giving up one's turn does.
proof fn lemma_others_refill(s: Abs, core: int, luck: Luck, b: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= b < threads(), syscall_spec(s, core, luck).credits[b] > s.credits[b],
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Send { .. } | Request::Signal { .. } | Request::Exit | Request::Call { .. } | Request::Receive { .. } | Request::Revoke { .. } => false,
            _ => true,
        },
    ensures is_refilled(s, syscall_spec(s, core, luck), core, b),
{
}

/// What the scheduler does then.
proof fn lemma_schedule_refills(s: Abs, core: int, b: int, t: usize, i: int, j: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= b < threads(), t != b, is_behind(schedule_spec(s, core), t, s.priorities[b] as int, i),
        schedule_spec(s, core).credits[b] > s.credits[b]
            || s.current[core] != Some(b as usize) && s.ready[s.priorities[b] as int].len() > 1 && s.ready[s.priorities[b] as int].last() == b && s.ready[s.priorities[b] as int].drop_last().contains(t),
    ensures
        !(schedule_spec(s, core).states[b] is Running),
        is_behind(schedule_spec(s, core), b as usize, s.priorities[b] as int, j) ==> i < j,
{
    lemma_top(s.ready, LEVELS as int);
    lemma_schedule_inv(s, core);
    let after = schedule_spec(s, core);
    let q = s.priorities[b] as int;
    let (r, now) = (s.ready[q], after.ready[q]);
    assert(0 <= q < LEVELS);
    assert(now.no_duplicates());
    if after.credits[b] > s.credits[b] {
        // It ran, and somebody more important runs now.
        assert(s.current[core] == Some(b as usize));
        assert(now == r.push(b as usize));
        assert(now[r.len() as int] == b);
        assert(now.contains(b as usize));
    } else {
        assert(r.drop_last().contains(t));
        let m = r.drop_last().index_of(t);
        assert(r[m] == t);
        let l = r.len() - 1;
        if now.len() > l && now[l] == b { assert(now[m] == t); assert(now.contains(b as usize)); }
        else { assert(now[l - 1] == b && now[m - 1] == t); assert(now.contains(b as usize)); }
    }
}

/// Whoever has paid is not the one that runs, and so the scheduler does not give it new credit now.
proof fn lemma_payer_waits(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, b: int)
    requires
        k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event),
        one_in_front(if k.current[core] is Some { user_ran(k, core, regs) } else { k }, event_spec(k, core, regs, event, luck), b),
    ensures event_spec(k, core, regs, event, luck).current[core] != Some(b as usize),
{
    hide(syscall_spec);
    let mid = event_spec(k, core, regs, event, luck);
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    let q = mid.ready[mid.priorities[b] as int];
    let ran = if k.current[core] is Some { user_ran(k, core, regs) } else { k };
    assert(mid.ready[ran.priorities[b] as int][0] == b);
    assert(mid.ready[ran.priorities[b] as int].contains(b as usize));
}

/// Everything but system calls.
proof fn lemma_event_adds(k: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), !is_call(k, core, event),
    ensures ({
        let ran = if k.current[core] is Some { user_ran(k, core, regs) } else { k };
        grows(ran, event_spec(k, core, regs, event, luck))
    }),
{
    let ran = if k.current[core] is Some { user_ran(k, core, regs) } else { k };
    let mid = event_spec(k, core, regs, event, luck);
    if let Some(a) = k.current[core] { assert(caps_ok(k.caps[a as int])); }
    match event {
        Event::Interrupt { endpoint } => {
            lemma_signal_adds(k, ran, endpoint as int, DEVICE_BIT);
            assert(mid == signal_spec(ran, endpoint as int, DEVICE_BIT));
        }
        _ => match k.current[core] {
            None => { assert(mid == ran); assert(only_added(ran, ran)); }
            Some(a) => {
                assert(ran.priorities[a as int] < LEVELS);
                if ran.stopping[a as int] {
                    lemma_end_adds(k, ran, core, State::Inactive);
                    assert(mid == end_spec(ran, core, State::Inactive));
                } else if event is Fault {
                    lemma_end_adds(k, ran, core, State::Faulted);
                    assert(mid == end_spec(ran, core, State::Faulted));
                } else if event is TimeUp {
                    assert(mid == preempt_spec(ran, core));
                    assert(only_added(ran, mid));
                } else {
                    assert(event is Nothing);
                    assert(mid == ran);
                    assert(only_added(ran, ran));
                }
            }
        }
    }
}

proof fn lemma_end_adds(k: Abs, s: Abs, core: int, state: State)
    requires
        k.inv(), 0 <= core < cores(), k.current[core] is Some, s.current == k.current, s.caps == k.caps,
        s.endpoints == k.endpoints, s.priorities == k.priorities, s.ready == k.ready, s.credits == k.credits,
    ensures grows(s, end_spec(s, core, state)),
{
    let a = s.current[core].unwrap() as int;
    let ended = Abs { states: s.states.update(a, state), current: s.current.update(core, None), stopping: s.stopping.update(a, false), ..s };
    assert(caps_ok(k.caps[a]));
    if let Some((e, badge)) = send_right(s.caps[a], LAST_WORDS as u64) {
        lemma_signal_adds(k, ended, e as int, bit_of(badge));
        if !only_added(ended, end_spec(s, core, state)) {
            let b = choose|b: int| #[trigger] one_in_front(ended, end_spec(s, core, state), b);
            assert(one_in_front(s, end_spec(s, core, state), b));
        } else { assert(only_added(s, end_spec(s, core, state))); }
    }
}

/// `s` is like `k`, which has the invariant, in all that matters here.
proof fn lemma_signal_adds(k: Abs, s: Abs, e: int, bits: u64)
    requires k.inv(), 0 <= e < endpoints(), s.endpoints == k.endpoints, s.priorities == k.priorities, s.ready == k.ready, s.credits == k.credits,
    ensures grows(s, signal_spec(s, e, bits)),
{
    lemma_waiting_first(k);
    let ep = s.endpoints[e];
    let after = signal_spec(s, e, bits);
    if ep.waiting.len() > 0 && ep.receivers {
        let b = ep.waiting[0] as int;
        if s.credits[b] > 0 { assert(one_in_front(s, after, b)); }
        else { assert(only_added(s, after)); }
    } else { assert(only_added(s, after)); }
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
