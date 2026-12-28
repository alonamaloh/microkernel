//! What a program can learn from the kernel: proofs only. The answer to a system call depends on nothing
//! but a short list of things: see `knows_same`. All of them are the program's own, or belong to
//! something that it has a capability for. So nothing about others leaks through answers.
//!
//! This says nothing about time: how long a call takes, and when a program gets to run.

#[allow(unused_imports)]
use crate::captable::*;
#[allow(unused_imports)]
use crate::context::*;
#[allow(unused_imports)]
use crate::ipc::*;
#[allow(unused_imports)]
use crate::sizes::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

// ------------------------------------------------- 1. What can be learned

/// About somebody who waits to send: what the message says, its badge, and what comes with it.
pub open spec fn offered(s: Abs, b: int) -> (u64, u64, Option<Cap>) {
    let gift = match s.states[b]->BlockedSending_pass {
        Some(p) => match cap_at(s.caps[b], p.slot) {
            Some(c) => if is_closing(s, c.object) && !(p.whole && c.own) { None } else {
                match share(c, p) { Some((_, new)) => Some(new), None => None }
            },
            None => None,
        },
        None => None,
    };
    (message(s.regs[b]), s.states[b]->BlockedSending_badge, gift)
}

/// What somebody finds who receives at endpoint `e`: signals, or the first message.
pub open spec fn inbox(s: Abs, e: usize) -> (u64, Option<(u64, u64, Option<Cap>)>) {
    let ep = s.endpoints[e as int];
    (ep.pending, if ep.waiting.len() > 0 && !ep.receivers { Some(offered(s, ep.waiting[0] as int)) } else { None })
}

/// Does somebody wait there for a message? And would they take a capability with it? (Whoever sends one
/// can see from their own whether it was taken.) And is it for requests, or for an answer? Memory only comes with answers.
pub open spec fn is_awaited(s: Abs, e: usize) -> (bool, bool, bool) {
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        let b = ep.waiting[0] as int;
        (true, s.states[b]->BlockedReceiving_into matches Some(i) && (s.caps[b][i as int] matches Some(c) ==> c.object is Endpoint), is_serving(s, b))
    } else { (false, false, false) }
}

/// About all that somebody with these slots has: is it being taken back? And about what they own: who has
/// copies?
pub open spec fn same_things(s: Abs, u: Abs, caps: Seq<Option<Cap>>) -> bool {
    forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some ==> {
        let c = caps[i].unwrap();
        &&& is_closing(s, c.object) == is_closing(u, c.object)
        &&& c.own ==> forall|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() ==>
                #[trigger] is_copy(s.caps, t, j, c.object) == is_copy(u.caps, t, j, c.object)
    }
}

/// About a thread that one controls: everything but its registers, and why it waits.
pub open spec fn same_thread(s: Abs, u: Abs, t: int) -> bool {
    &&& is_off(s.states[t]) == is_off(u.states[t]) && s.states[t] is Running == u.states[t] is Running
    &&& s.caps[t] == u.caps[t] && s.segments[t] == u.segments[t] && s.spaces[t] == u.spaces[t] && s.homes[t] == u.homes[t]
    &&& s.maps[s.spaces[t] as int] == u.maps[s.spaces[t] as int] && s.homes[s.spaces[t] as int] == u.homes[s.spaces[t] as int]
    &&& has_no_guests(s.spaces, t) == has_no_guests(u.spaces, t)
    &&& same_things(s, u, s.caps[t])
}

/// THE LIST. If these things are the same in two states, then thread `a` cannot tell them apart by
/// asking the kernel. Everything else is a secret.
pub open spec fn knows_same(s: Abs, u: Abs, a: int) -> bool {
    // Itself, its address space, and where the kernel is.
    &&& s.regs[a] == u.regs[a] && s.caps[a] == u.caps[a] && s.segments[a] == u.segments[a] && s.priorities[a] == u.priorities[a]
    &&& s.spaces[a] == u.spaces[a] && s.maps[s.spaces[a] as int] == u.maps[s.spaces[a] as int]
    &&& s.homes[s.spaces[a] as int] == u.homes[s.spaces[a] as int] && s.fixed == u.fixed
    // What it has capabilities for: whether they are being taken back, and copies of what it owns.
    &&& same_things(s, u, s.caps[a])
    // Threads that it controls.
    &&& forall|t: usize| t < threads() && #[trigger] may_control(s.caps[a], t) ==> same_thread(s, u, t as int)
    // Where it can send: whether somebody waits for a message, takes capabilities, and serves requests.
    &&& forall|e: usize, badge: u64| #[trigger] may_send(s.caps[a], e, badge) ==> is_awaited(s, e) == is_awaited(u, e)
    // Where it can receive: what it would get.
    &&& forall|e: usize| #[trigger] may_receive(s.caps[a], e) ==> inbox(s, e) == inbox(u, e)
    // Of slots that it can give to others: which ones are in use.
    &&& forall|i: int, seg: Segment| 0 <= i < slots() && (#[trigger] s.caps[a][i]) is Some && is_part_of_slots(seg, s.caps[a][i].unwrap().object)
            ==> #[trigger] CapTable::is_free(s.segments, seg) == CapTable::is_free(u.segments, seg)
}

pub open spec fn is_part_of_slots(seg: Segment, o: Object) -> bool {
    o matches Object::Range { of: Kind::Slots, first, count } && first <= seg.first && seg.first + seg.count <= first + count
}

// ------------------------------------------------------ 2. The theorem

/// Does the thread get the same answer, and the same capabilities?
pub open spec fn learns_same(s: Abs, u: Abs, a: int) -> bool { s.regs[a] == u.regs[a] && s.caps[a] == u.caps[a] }

/// If there are copies to take back, then `luck` begins with one of them.
pub open spec fn is_real(s: Abs, a: int, luck: Luck) -> bool {
    request(s.regs[a]) matches Request::Revoke { slot, .. } ==> cap_at(s.caps[a], slot) matches Some(c) ==>
        is_lent(s.caps, c.object) ==> luck.order.len() > 0 && is_copy_at(s, luck.order[0].0, luck.order[0].1, c.object)
}

pub open spec fn both_run(s: Abs, u: Abs, core: int, a: usize) -> bool {
    &&& s.inv() && u.inv() && 0 <= core < cores() && s.current[core] == Some(a) && u.current[core] == Some(a) && a < threads()
    &&& knows_same(s, u, a as int)
}

/// ANSWERS TELL NOTHING ELSE. Take two states of the whole system that differ only in things that are not
/// on the list for the thread that makes a system call. Then it gets the same answer in both.
/// (`luck`: whether there is still room for page tables, and which copies are taken back first.)
pub proof fn theorem_answers(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires both_run(s, u, core, a), is_real(s, a as int, luck),
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    hide(syscall_spec);
    match request(s.regs[a as int]) {
        Request::Send { .. } | Request::Signal { .. } => { lemma_send_tells(s, u, core, a, luck); }
        Request::Call { .. } => { lemma_call_tells(s, u, core, a, luck); }
        Request::Receive { .. } => { lemma_receive_tells(s, u, core, a, luck); }
        Request::Exit => { lemma_exit_tells(s, u, core, a, luck); }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => { lemma_pages_tell(s, u, core, a, luck); }
        Request::Give { .. } => { lemma_give_tells(s, u, core, a, luck); }
        Request::Take { .. } => { lemma_take_tells(s, u, core, a, luck); }
        Request::Split { .. } | Request::Merge { .. } => { lemma_cut_tells(s, u, core, a, luck); }
        Request::Open { .. } | Request::Close { .. } => { lemma_open_tells(s, u, core, a, luck); }
        Request::Start { .. } | Request::Stop { .. } => { lemma_start_tells(s, u, core, a, luck); }
        Request::Furnish { .. } | Request::Strip { .. } => { lemma_furnish_tells(s, u, core, a, luck); }
        Request::Equip { .. } | Request::Unequip { .. } | Request::Join { .. } => { lemma_equip_tells(s, u, core, a, luck); }
        Request::Revoke { .. } => { lemma_revoke_tells(s, u, core, a, luck); }
        _ => { lemma_others_tell(s, u, core, a, luck); }
    }
}

/// Whoever waits first at an endpoint is a thread, and not the one that runs.
proof fn lemma_first(s: Abs, a: int)
    requires s.inv(), 0 <= a < threads(), s.states[a] is Running,
    ensures forall|e: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 ==>
        0 <= s.endpoints[e].waiting[0] < threads() && s.endpoints[e].waiting[0] != a && waits_on(s.states[s.endpoints[e].waiting[0] as int], e),
{
    assert forall|e: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 implies
        0 <= s.endpoints[e].waiting[0] < threads() && s.endpoints[e].waiting[0] != a && waits_on(s.states[s.endpoints[e].waiting[0] as int], e) by {
        assert(s.endpoints[e].waiting.contains(s.endpoints[e].waiting[0]));
    }
}

/// A thread that it names is the same one in both states, and looks the same.
proof fn lemma_same_whom(s: Abs, u: Abs, a: usize, target: Option<u64>)
    requires s.inv(), u.inv(), a < threads(), knows_same(s, u, a as int),
    ensures
        whom(s, a as int, target) == whom(u, a as int, target),
        target matches Some(who) ==> thread_right(s.caps[a as int], who) matches Some(t) ==> t < threads() && same_thread(s, u, t as int),
        whom(s, a as int, target) matches Some(t) ==> t < threads() && (t == a || same_thread(s, u, t as int)),
{
    let caps = s.caps[a as int];
    assert(caps_ok(caps));
    if let Some(who) = target {
        if let Some(t) = thread_right(caps, who) {
            let slot = pick(who).0;
            assert(caps[slot as int] is Some);
            assert(may_control(caps, t));
        }
    }
}

proof fn lemma_send_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Send { .. } | Request::Signal { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Send { slot, .. } => { lemma_rights(caps, slot); }
        Request::Signal { slot } => { lemma_rights(caps, slot); }
        _ => {}
    }
    lemma_first(s, me);
    lemma_first(u, me);
}

proof fn lemma_call_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Call { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    if let Request::Call { slot, reply_slot, .. } = request(s.regs[me]) {
        lemma_rights(caps, slot);
        lemma_rights(caps, reply_slot);
    }
    lemma_first(s, me);
    lemma_first(u, me);
}

proof fn lemma_receive_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Receive { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    if let Request::Receive { slot, .. } = request(s.regs[me]) { lemma_rights(caps, slot); }
    lemma_first(s, me);
    lemma_first(u, me);
}

proof fn lemma_exit_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Exit => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    lemma_rights(caps, LAST_WORDS as u64);
    lemma_first(s, me);
    lemma_first(u, me);
}

proof fn lemma_pages_tell(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Map { target, .. } => { lemma_same_whom(s, u, a, target); }
        Request::Unmap { target, .. } => { lemma_same_whom(s, u, a, target); }
        Request::Drop { target, .. } => { lemma_same_whom(s, u, a, target); }
        _ => {}
    }
}

proof fn lemma_give_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Give { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Give { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_take_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Take { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Take { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_cut_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Split { .. } | Request::Merge { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    assert forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && caps[i].unwrap().own implies
        is_lent(s.caps, caps[i].unwrap().object) == is_lent(u.caps, caps[i].unwrap().object) by { lemma_same_lent(s, u, caps[i].unwrap().object); }
}

proof fn lemma_open_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    assert forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && caps[i].unwrap().own implies
        is_lent(s.caps, caps[i].unwrap().object) == is_lent(u.caps, caps[i].unwrap().object) by { lemma_same_lent(s, u, caps[i].unwrap().object); }
}

proof fn lemma_start_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Start { .. } | Request::Stop { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Start { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        Request::Stop { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_furnish_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Furnish { .. } | Request::Strip { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Furnish { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        _ => {}
    }
    assert forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && caps[i].unwrap().own implies
        is_lent(s.caps, caps[i].unwrap().object) == is_lent(u.caps, caps[i].unwrap().object) by { lemma_same_lent(s, u, caps[i].unwrap().object); }
}

proof fn lemma_equip_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Equip { .. } | Request::Unequip { .. } | Request::Join { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    match request(s.regs[me]) {
        Request::Equip { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        Request::Unequip { thread } => { lemma_same_whom(s, u, a, Some(thread)); }
        Request::Join { thread, .. } => { lemma_same_whom(s, u, a, Some(thread)); }
        _ => {}
    }
}

/// Taking back the same copies in both states: the thread that does it sees no difference.
proof fn lemma_lose_same(s: Abs, u: Abs, a: int, o: Object, order: Seq<(int, int)>)
    requires
        0 <= a < threads(), s.states[a] is Running, u.states[a] is Running, s.regs[a] == u.regs[a], s.caps[a] == u.caps[a],
        s.caps.len() == threads() && u.caps.len() == threads() && s.regs.len() == threads() && u.regs.len() == threads(),
        s.states.len() == threads() && u.states.len() == threads(),
        forall|t: int| 0 <= t < threads() ==> (#[trigger] s.caps[t]).len() == slots(), forall|t: int| 0 <= t < threads() ==> (#[trigger] u.caps[t]).len() == slots(),
        forall|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() ==> #[trigger] is_copy(s.caps, t, j, o) == is_copy(u.caps, t, j, o),
    ensures ({
        let (x, y) = (lose_all_spec(s, o, order), lose_all_spec(u, o, order));
        &&& x.states[a] is Running && y.states[a] is Running && x.regs[a] == y.regs[a] && x.caps[a] == y.caps[a]
        &&& x.caps.len() == threads() && y.caps.len() == threads() && x.regs.len() == threads() && y.regs.len() == threads()
        &&& x.states.len() == threads() && y.states.len() == threads()
        &&& forall|t: int| 0 <= t < threads() ==> (#[trigger] x.caps[t]).len() == slots()
        &&& forall|t: int| 0 <= t < threads() ==> (#[trigger] y.caps[t]).len() == slots()
        &&& forall|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() ==> #[trigger] is_copy(x.caps, t, j, o) == is_copy(y.caps, t, j, o)
    }),
    decreases order.len(),
{
    if order.len() > 0 {
        lemma_lose_same(s, u, a, o, order.drop_last());
        let (x, y) = (lose_all_spec(s, o, order.drop_last()), lose_all_spec(u, o, order.drop_last()));
        let (t, i) = order.last();
        assert(0 <= t < threads() && 0 <= i < slots() ==> is_copy(x.caps, t, i, o) == is_copy(y.caps, t, i, o));
        if is_copy_at(x, t, i, o) {
            lemma_lose_one(x, t, i, a, o);
            lemma_lose_one(y, t, i, a, o);
            assert(is_copy_at(y, t, i, o));
            let (x2, y2) = (lose_spec(x, t, i), lose_spec(y, t, i));
            assert forall|k: int, j: int| 0 <= k < threads() && 0 <= j < slots() implies #[trigger] is_copy(x2.caps, k, j, o) == is_copy(y2.caps, k, j, o) by {
                assert(is_copy(x.caps, k, j, o) == is_copy(y.caps, k, j, o));
            }
        }
    }
}

proof fn lemma_lose_current(s: Abs, o: Object, order: Seq<(int, int)>)
    ensures lose_all_spec(s, o, order).current == s.current,
    decreases order.len(),
{
    if order.len() > 0 { lemma_lose_current(s, o, order.drop_last()); }
}

proof fn lemma_lose_one(x: Abs, t: int, i: int, a: int, o: Object)
    requires
        0 <= t < threads(), 0 <= i < slots(), 0 <= a < threads(), x.states[a] is Running,
        x.caps.len() == threads(), x.regs.len() == threads(), x.states.len() == threads(),
    ensures ({
        let after = lose_spec(x, t, i);
        &&& after.caps == x.caps.update(t, x.caps[t].update(i, None))
        &&& after.states[a] is Running && after.regs[a] == x.regs[a]
        &&& after.regs.len() == threads() && after.states.len() == threads()
    }),
{
}

proof fn lemma_revoke_tells(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a), is_real(s, a as int, luck),
        match request(s.regs[a as int]) {
            Request::Revoke { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    hide(lose_all_spec);
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
    if let Request::Revoke { slot, force } = request(s.regs[me]) {
        if let Some(c) = cap_at(caps, slot) {
            assert(caps[slot as int] == Some(c));
            if c.own {
                let o = c.object;
                lemma_same_lent(s, u, o);
                if is_lent(s.caps, o) {
                    let (t, j) = luck.order[0];
                    assert(is_copy(s.caps, t, j, o) == is_copy(u.caps, t, j, o));
                    assert(is_copy_at(u, luck.order[0].0, luck.order[0].1, o));
                }
                assert(some_copies(s, o, luck.order) == luck.order && some_copies(u, o, luck.order) == luck.order);
                lemma_lose_same(s, u, me, o, luck.order);
                lemma_same_lent(lose_all_spec(s, o, luck.order), lose_all_spec(u, o, luck.order), o);
                let (x, y) = (lose_all_spec(s, o, luck.order), lose_all_spec(u, o, luck.order));
                assert(x.current == s.current && y.current == u.current) by {
                    lemma_lose_current(s, o, luck.order);
                    lemma_lose_current(u, o, luck.order);
                }
                let i = slot as int;
                assert(restore_spec(x, me, i, c).caps[me] == x.caps[me].update(i, Some(restored(c))));
                assert(restore_spec(y, me, i, c).caps[me] == y.caps[me].update(i, Some(restored(c))));
                assert(syscall_spec(s, core, luck) == revoke_spec(s, core, slot, force, luck));
                assert(syscall_spec(u, core, luck) == revoke_spec(u, core, slot, force, luck));
            }
        }
    }
}

proof fn lemma_others_tell(s: Abs, u: Abs, core: int, a: usize, luck: Luck)
    requires
        both_run(s, u, core, a),
        match request(s.regs[a as int]) {
            Request::Yield | Request::Unknown | Request::Acknowledge { .. } => true,
            _ => false,
        },
    ensures learns_same(syscall_spec(s, core, luck), syscall_spec(u, core, luck), a as int),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(caps_ok(caps));
    assert(s.states[me] is Running && u.states[me] is Running);
}

pub proof fn lemma_same_lent(s: Abs, u: Abs, o: Object)
    requires forall|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() ==> #[trigger] is_copy(s.caps, t, j, o) == is_copy(u.caps, t, j, o),
    ensures is_lent(s.caps, o) == is_lent(u.caps, o),
{
    if is_lent(s.caps, o) {
        let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(s.caps, t, j, o);
        assert(is_copy(u.caps, t, j, o));
    }
    if is_lent(u.caps, o) {
        let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(u.caps, t, j, o);
        assert(is_copy(s.caps, t, j, o));
    }
}

} // verus!
