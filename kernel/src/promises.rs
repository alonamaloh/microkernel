//! What a server can rely on: three promises, in every run of the machine, whatever anybody else
//! does. The file server uses them: see `Post` in files/src/front.rs.
//!
//!   1. A message really comes from somebody with the badge that is on it.
//!   2. Nobody has a badge that the server has not given out, or that was not there at boot.
//!   3. While the server has a buffer to itself, nobody else can read it or change it.
//!
//! This is for a *careful* server: one that keeps its endpoint to itself, and hands out nothing but
//! the right to send there, each time with a badge that it chooses.

#[allow(unused_imports)] // only proofs use it
use crate::context::*;
#[allow(unused_imports)] // only proofs use it
use crate::contract::*;
use crate::ipc::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
#[allow(unused_imports)]
use crate::space::Rights;
#[allow(unused_imports)]
use crate::system::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

// ------------------------------------------------- Where rights come from

/// Does `x` pass on something in this system call, in the way of `p`, and to `t`? Either it makes the
/// call, or it has sent something before, and `t` now receives it.
pub open spec fn gives(s: Abs, core: int, x: int, p: Pass, t: int) -> bool {
    let a = s.current[core].unwrap() as int;
    ||| x == a && t != a && match request(s.regs[a]) {
            Request::Send { pass, .. } | Request::Call { pass, .. } | Request::Give { pass, .. } => pass == Some(p),
            _ => false,
        }
    ||| t == a && x != a && request(s.regs[a]) is Receive && (s.states[x] matches State::BlockedSending { pass, .. } && pass == Some(p))
}

/// The capability `c` is what somebody gets who is given `d` in the way of `p`.
pub open spec fn comes_from(c: Cap, d: Cap, p: Pass) -> bool {
    &&& d.grant && c.object == d.object && !c.own
    &&& c.badge == (match p.badge { Some(b) => b, None => d.badge }) && (p.badge is Some ==> d.own)
    &&& (c.send ==> d.send && p.send) && (c.receive ==> d.receive && p.receive) && (c.grant ==> p.grant)
}

/// Is this no more than what was there?
pub open spec fn no_better(now: Cap, before: Option<Cap>) -> bool {
    before matches Some(d) && now.object == d.object && now.badge == d.badge && (now.own ==> d.own)
        && (now.send ==> d.send) && (now.receive ==> d.receive) && (now.grant ==> d.grant)
}

/// Where the right in slot `i` of `t` comes from after a system call.
pub open spec fn is_explained(s: Abs, core: int, t: int, i: int, c: Cap) -> bool {
    ||| no_better(c, s.caps[t][i])
    ||| exists|x: int, p: Pass| 0 <= x < threads() && #[trigger] gives(s, core, x, p, t)
            && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p))
    // The caller has turned a spare endpoint into one that can be used.
    ||| t == s.current[core].unwrap() && (s.caps[t][i] matches Some(d) && d.own && d.object is Range && c.object is Endpoint
            && has_endpoint(d.object, c.object->Endpoint_0))
}

proof fn lemma_transferred(s: Abs, x: int, p: Option<Pass>, t: int, into: Option<usize>, u: int, i: int)
    requires
        s.inv(), 0 <= x < threads(), 0 <= t < threads(), x != t, 0 <= u < threads(), 0 <= i < slots(), slot_ok(s.segments[t], into),
    ensures ({
        let after = transfer_spec(s, x, t, moved(s, x, p, t, into));
        after.caps[u][i] matches Some(c) ==> c.object is Endpoint ==> no_better(c, s.caps[u][i])
            || u == t && (p matches Some(p) && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p)))
    }),
{
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[t]) && caps_ok(s.caps[u]));
}

proof fn lemma_explained_send(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        request(s.regs[s.current[core].unwrap() as int]) is Send || request(s.regs[s.current[core].unwrap() as int]) is Call,
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    let (slot, pass) = match request(s.regs[a]) {
        Request::Send { slot, pass, .. } => (slot, pass),
        Request::Call { slot, pass, .. } => (slot, pass),
        _ => (0, None),
    };
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_rights(s.caps[a], slot);
    if let Some((e, badge)) = send_right(s.caps[a], slot) {
        let ep = s.endpoints[e as int];
        if ep.waiting.len() > 0 && ep.receivers {
            let b = ep.waiting[0] as int;
            assert(ep.waiting.contains(ep.waiting[0]));
            let into = s.states[b]->BlockedReceiving_into;
            lemma_transferred(s, a, pass, b, into, t, i);
            if pass is Some && t == b { assert(gives(s, core, a, pass.unwrap(), t)); }
        }
    }
}

proof fn lemma_explained_receive(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        request(s.regs[s.current[core].unwrap() as int]) is Receive,
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    if let Request::Receive { slot, into } = request(s.regs[a]) {
        lemma_rights(s.caps[a], slot);
        if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(s.segments[a], into)) {
            let ep = s.endpoints[e as int];
            if ep.pending == 0 && ep.waiting.len() > 0 && !ep.receivers {
                let b = ep.waiting[0] as int;
                assert(ep.waiting.contains(ep.waiting[0]));
                let pass = s.states[b]->BlockedSending_pass;
                lemma_transferred(s, b, pass, a, into, t, i);
                if pass is Some && t == a { assert(gives(s, core, b, pass.unwrap(), t)); }
            }
        }
    }
}

proof fn lemma_explained_give(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        request(s.regs[s.current[core].unwrap() as int]) is Give,
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    if let Request::Give { thread, pass, into } = request(s.regs[a]) {
        lemma_whom(s, a, Some(thread));
        if let (Some(w), Some(into)) = (whom(s, a, Some(thread)), into_of(s, whom(s, a, Some(thread)), into)) {
            assert(w != a);
            lemma_transferred(s, a, pass, w as int, into, t, i);
            if pass is Some && t == w { assert(gives(s, core, a, pass.unwrap(), t)); }
        }
    }
}

proof fn lemma_explained_take(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        request(s.regs[s.current[core].unwrap() as int]) is Take,
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    if let Request::Take { thread, slot, into } = request(s.regs[a]) {
        lemma_whom(s, a, Some(thread));
        if let (Some(w), Some(into)) = (whom(s, a, Some(thread)), into_spec(s.segments[a], into)) {
            assert(w != a);
            // An endpoint cannot move, so this brings none.
            lemma_transferred(s, w as int, whole(slot), a, into, t, i);
            if let Some(d) = cap_at(s.caps[w as int], slot) {
                assert(caps_ok(s.caps[w as int]));
                assert(d.object is Endpoint ==> share(d, whole(slot).unwrap()) is None);
            }
        }
    }
}

proof fn lemma_explained_pages(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

proof fn lemma_explained_cut(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
}

proof fn lemma_explained_threads(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Start { .. } | Request::Stop { .. } | Request::Furnish { .. } | Request::Strip { .. } | Request::Equip { .. } | Request::Unequip { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Start { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Furnish { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Equip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Unequip { thread } => { lemma_whom(s, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_explained_quiet(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Give { .. } => { lemma_explained_give(s, core, t, i, luck); }
        Request::Take { .. } => { lemma_explained_take(s, core, t, i, luck); }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => { lemma_explained_pages(s, core, t, i, luck); }
        Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => {
            lemma_explained_cut(s, core, t, i, luck);
        }
        _ => { lemma_explained_threads(s, core, t, i, luck); }
    }
}

/// WHERE RIGHTS COME FROM. Every endpoint capability after a system call was there before, or somebody
/// has just passed it on.
proof fn lemma_explained(s: Abs, core: int, t: int, i: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
    ensures syscall_spec(s, core, luck).caps[t][i] matches Some(c) ==> c.object is Endpoint ==> is_explained(s, core, t, i, c),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Send { slot, .. } => { lemma_explained_send(s, core, t, i, luck); }
        Request::Call { slot, .. } => { lemma_explained_send(s, core, t, i, luck); }
        Request::Receive { .. } => { lemma_explained_receive(s, core, t, i, luck); }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                let after = lemma_revoke(s, core, slot, c, luck);
                assert(no_gain(s.caps[t][i], after.caps[t][i]));
            }
        }
        r if is_quiet(r) => { lemma_explained_quiet(s, core, t, i, luck); }
        _ => {}
    }
}

// ------------------------------------------------------- A careful server

pub open spec fn names(caps: Seq<Option<Cap>>, slot: u64, e: usize) -> bool {
    cap_at(caps, slot) matches Some(c) && c.object == Object::Endpoint(e)
}

/// Would this pass on something about endpoint `e`?
pub open spec fn passes(caps: Seq<Option<Cap>>, p: Option<Pass>, e: usize) -> bool { p matches Some(p) && names(caps, p.slot, e) }

pub open spec fn owns_at(caps: Seq<Option<Cap>>, i: int, e: usize) -> bool {
    0 <= i < slots() && (caps[i] matches Some(c) && c.object == Object::Endpoint(e) && c.own && c.receive)
}

/// Is this the slot for what comes with a message, and has it the server's own endpoint?
pub open spec fn overwrites(caps: Seq<Option<Cap>>, into: Option<usize>, e: usize) -> bool { into matches Some(i) && owns_at(caps, i as int, e) }

/// Thread `v` is the only one who can receive at its endpoint `e`, and nobody has power over it.
pub open spec fn serves(k: Abs, v: int, e: usize) -> bool {
    &&& 0 <= v < threads() && e < endpoints() && !k.devices.contains(e)
    &&& exists|i: int| #[trigger] owns_at(k.caps[v], i, e)
    &&& forall|t: int, i: int| 0 <= t < threads() && t != v && 0 <= i < slots() ==>
            ((#[trigger] k.caps[t][i]) matches Some(c) ==> c.object == Object::Endpoint(e) ==> !c.receive && !c.own)
    &&& forall|t: int| 0 <= t < threads() ==> !may_control(#[trigger] k.caps[t], v as usize)
    // It has an address space of its own.
    &&& k.spaces[v] == v && forall|t: int| 0 <= t < threads() && t != v ==> #[trigger] k.spaces[t] != v
    &&& match k.states[v] {
            State::BlockedSending { pass, into, .. } => !passes(k.caps[v], pass, e) && !overwrites(k.caps[v], into, e),
            State::BlockedReceiving { into, .. } => !overwrites(k.caps[v], into, e),
            _ => true,
        }
}

/// CAREFUL. What the server must not do. (Whatever else it does is up to it.)
pub open spec fn is_careful(k: Abs, v: int, e: usize) -> bool {
    let caps = k.caps[v];
    match request(k.regs[v]) {
        // It passes on only the right to send, with a badge, and does not wait for anybody who wants that.
        Request::Send { pass, wait, .. } => passes(caps, pass, e) ==> !wait && pass.unwrap().badge is Some && !pass.unwrap().receive,
        Request::Call { pass, into, .. } => !passes(caps, pass, e) && (into matches Some(i) ==> !owns_at(caps, i as int, e)),
        Request::Give { pass, .. } => !passes(caps, pass, e),
        // It keeps its endpoint.
        Request::Receive { into, .. } | Request::Take { into, .. } => into matches Some(i) ==> !owns_at(caps, i as int, e),
        Request::Close { slot } => !names(caps, slot, e),
        // It lets nobody into its address space.
        Request::Join { .. } => false,
        _ => true,
    }
}

/// Could anybody be given power over a thread that nobody controls?
proof fn lemma_no_control(s: Abs, core: int, v: usize, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, v < threads(), forall|t: int| 0 <= t < threads() ==> !may_control(#[trigger] s.caps[t], v),
    ensures forall|t: int| 0 <= t < threads() ==> !may_control(#[trigger] syscall_spec(s, core, luck).caps[t], v),
{
    hide(syscall_spec);
    let after = syscall_spec(s, core, luck);
    assert forall|t: int| 0 <= t < threads() implies !may_control(#[trigger] after.caps[t], v) by {
        if may_control(after.caps[t], v) {
            let i = choose|i: int| 0 <= i < slots() && (#[trigger] after.caps[t][i]) is Some
                && has_thread(after.caps[t][i].unwrap().object, v) && after.caps[t][i].unwrap().own;
            let u = range_unit(after.caps[t][i].unwrap(), v);
            theorem_authority_needs_permission(s, core, t, i, u, luck);
            if has_unit(s.caps[t], u) {
                let j = choose|j: int| 0 <= j < slots() && (#[trigger] s.caps[t][j]) is Some && unit_of(u, s.caps[t][j].unwrap());
                assert(may_control(s.caps[t], v));
            } else if may_be_given(s, t, u) {
                let x = choose|x: int| 0 <= x < threads() && #[trigger] can_pass(s, x, t) && may_give(s.caps[x], u);
                let (g, d) = choose|g: int, d: Cap| 0 <= g < slots() && (#[trigger] s.caps[x][g]) is Some
                    && s.caps[x][g].unwrap().grant && #[trigger] unit_of(d, s.caps[x][g].unwrap()) && weaker(u, d);
                assert(may_control(s.caps[x], v));
            }
        }
    }
}

/// Nobody comes into its address space.
proof fn lemma_stays_alone(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), s.current[core] == Some(v as usize) ==> is_careful(s, v, e),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.spaces[v] == v && forall|t: int| 0 <= t < threads() && t != v ==> #[trigger] after.spaces[t] != v
    }),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(!may_control(s.caps[a], v as usize));
    lemma_who_moves(s, core, luck, v);
    if request(s.regs[a]) is Join {
        assert forall|t: int| 0 <= t < threads() && t != v implies #[trigger] after.spaces[t] != v by {
            lemma_who_moves(s, core, luck, t);
            if after.spaces[t] != s.spaces[t] && after.spaces[t] == v {
                let u = choose|u: int| 0 <= u < threads() && (u == a || may_control(s.caps[a], u as usize)) && after.spaces[t] == #[trigger] s.spaces[u];
                assert(u == v);
            }
        }
    } else {
        lemma_spaces_stay(s, core, luck);
    }
}

/// Nobody else gets the right to receive there.
proof fn lemma_others_cannot_receive(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), s.current[core] == Some(v as usize) ==> is_careful(s, v, e),
    ensures
        forall|t: int, i: int| 0 <= t < threads() && t != v && 0 <= i < slots() ==>
            ((#[trigger] syscall_spec(s, core, luck).caps[t][i]) matches Some(c) ==> c.object == Object::Endpoint(e) ==> !c.receive && !c.own),
{
    hide(syscall_spec);
    let after = syscall_spec(s, core, luck);
    assert forall|t: int, i: int| 0 <= t < threads() && t != v && 0 <= i < slots() && (#[trigger] after.caps[t][i]) is Some
        && after.caps[t][i].unwrap().object == Object::Endpoint(e) implies !after.caps[t][i].unwrap().receive && !after.caps[t][i].unwrap().own
    by {
        let c = after.caps[t][i].unwrap();
        lemma_explained(s, core, t, i, luck);
        let _ = s.caps[t][i];
        if !no_better(c, s.caps[t][i]) {
            if exists|x: int, p: Pass| 0 <= x < threads() && #[trigger] gives(s, core, x, p, t)
                && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p))
            {
                let (x, p) = choose|x: int, p: Pass| 0 <= x < threads() && #[trigger] gives(s, core, x, p, t)
                    && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p));
                assert(caps_ok(s.caps[x]));
                let _ = s.caps[x][p.slot as int];
                assert(names(s.caps[x], p.slot, e));
            } else {
                lemma_no_spare(s, v, e, t, i);
            }
        }
    }
}

/// Nobody has a spare endpoint that is in use.
proof fn lemma_no_spare(s: Abs, v: int, e: usize, t: int, i: int)
    requires s.inv(), serves(s, v, e), 0 <= t < threads(), 0 <= i < slots(),
    ensures s.caps[t][i] matches Some(d) ==> !has_endpoint(d.object, e),
{
    reveal(all_compatible);
    let j = choose|j: int| #[trigger] owns_at(s.caps[v], j, e);
    assert(owns_at(s.caps[v], j, e));
    if s.caps[t][i] is Some && has_endpoint(s.caps[t][i].unwrap().object, e) {
        assert(!(t == v && i == j));
        assert(coexist(s.caps[t][i], s.spaces[t], s.caps[v][j], s.spaces[v]));
    }
}

/// The server keeps the slot with its endpoint, if it makes the call itself.
proof fn lemma_keeps_own(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        !(request(s.regs[v]) is Revoke), !is_quiet(request(s.regs[v])),
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Send { slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        Request::Call { slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        Request::Receive { slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        _ => {}
    }
}

/// Whoever waits first at an endpoint is a thread, and not the one that runs.
proof fn lemma_first_waiting(s: Abs, slot: u64, a: int)
    requires s.inv(), 0 <= a < threads(), s.states[a] is Running,
    ensures
        send_right(s.caps[a], slot) matches Some((e, _)) ==> s.endpoints[e as int].waiting.len() > 0 ==>
            0 <= s.endpoints[e as int].waiting[0] < threads() && s.endpoints[e as int].waiting[0] != a,
        receive_right(s.caps[a], slot) matches Some(e) ==> s.endpoints[e as int].waiting.len() > 0 ==>
            0 <= s.endpoints[e as int].waiting[0] < threads() && s.endpoints[e as int].waiting[0] != a,
{
    assert(caps_ok(s.caps[a]));
    lemma_rights(s.caps[a], slot);
    if let Some((e, _)) = send_right(s.caps[a], slot) {
        let w = s.endpoints[e as int].waiting;
        if w.len() > 0 { assert(w.contains(w[0])); }
    }
    if let Some(e) = receive_right(s.caps[a], slot) {
        let w = s.endpoints[e as int].waiting;
        if w.len() > 0 { assert(w.contains(w[0])); }
    }
}

proof fn lemma_keeps_own_pages(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        match request(s.regs[v]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Map { target, .. } => { lemma_whom(s, v, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, v, target); }
        Request::Drop { target, .. } => { lemma_whom(s, v, target); }
        _ => {}
    }
}

proof fn lemma_keeps_own_given(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        match request(s.regs[v]) {
            Request::Give { .. } => true,
            _ => false,
        },
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Give { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_keeps_own_taken(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        match request(s.regs[v]) {
            Request::Take { .. } => true,
            _ => false,
        },
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Take { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_keeps_own_cut(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        match request(s.regs[v]) {
            Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        _ => {}
    }
}

proof fn lemma_keeps_own_threads(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        match request(s.regs[v]) {
            Request::Start { .. } | Request::Stop { .. } | Request::Furnish { .. } | Request::Strip { .. } | Request::Equip { .. } | Request::Unequip { .. } => true,
            _ => false,
        },
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Start { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        Request::Furnish { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        Request::Equip { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        Request::Unequip { thread, .. } => { lemma_whom(s, v, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_keeps_own_quiet(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e), owns_at(s.caps[v], i, e),
        is_quiet(request(s.regs[v])),
    ensures owns_at(syscall_spec(s, core, luck).caps[v], i, e),
{
    hide(syscall_spec);
    match request(s.regs[v]) {
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => { lemma_keeps_own_pages(s, core, v, e, i, luck); }
        Request::Give { .. } => { lemma_keeps_own_given(s, core, v, e, i, luck); }
        Request::Take { .. } => { lemma_keeps_own_taken(s, core, v, e, i, luck); }
        Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => {
            lemma_keeps_own_cut(s, core, v, e, i, luck);
        }
        _ => { lemma_keeps_own_threads(s, core, v, e, i, luck); }
    }
}

/// Somebody else makes a system call. What changes for the server?
proof fn lemma_others_call(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, s.current[core] != Some(v as usize), serves(s, v, e), owns_at(s.caps[v], i, e),
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& owns_at(after.caps[v], i, e)
        &&& match after.states[v] {
                State::BlockedSending { pass, into, .. } => !passes(after.caps[v], pass, e) && !overwrites(after.caps[v], into, e),
                State::BlockedReceiving { into, .. } => !overwrites(after.caps[v], into, e),
                _ => true,
            }
    }),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    assert(!may_control(s.caps[a], v as usize));
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[v]));
    theorem_isolation(s, core, v, luck);
}

/// If a thread lost what it was waiting for, then it goes on.
proof fn lemma_lost_states(s: Abs, o: Object, order: Seq<(int, int)>, t: int)
    requires 0 <= t < s.states.len(),
    ensures lose_all_spec(s, o, order).states.len() == s.states.len(),
        lose_all_spec(s, o, order).states[t] == s.states[t] || lose_all_spec(s, o, order).states[t] is Ready,
    decreases order.len(),
{
    if order.len() > 0 { lemma_lost_states(s, o, order.drop_last(), t); }
}

/// Somebody takes something back: the server too, or others from it.
proof fn lemma_revoke_and_server(s: Abs, core: int, v: int, e: usize, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), owns_at(s.caps[v], i, e),
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& owns_at(after.caps[v], i, e)
        &&& after.states[v] == s.states[v] || after.states[v] is Ready || after.states[v] is Running
        &&& forall|j: int| 0 <= j < slots() ==> no_gain(s.caps[v][j], #[trigger] after.caps[v][j])
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[v]));
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(s.caps[a][slot as int] == Some(c));
            let after = lemma_revoke(s, core, slot, c, luck);
            assert(no_gain(s.caps[v][i], after.caps[v][i]));
            let order = some_copies(s, c.object, luck.order);
            lemma_lost_states(s, c.object, order, v);
            if v == a && i == slot { } else { assert(after.caps[v][i] == s.caps[v][i] || after.caps[v][i] is None && is_copy(s.caps, v, i, c.object)); }
            if v == a { assert(s.states[v] is Running); }
        }
    }
}

/// The state in which the server is after a call of its own.
proof fn lemma_own_state(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), serves(s, v, e), is_careful(s, v, e),
        !(request(s.regs[v]) is Revoke), !is_quiet(request(s.regs[v])),
    ensures ({
        let after = syscall_spec(s, core, luck);
        match after.states[v] {
            State::BlockedSending { pass, into, .. } => !passes(after.caps[v], pass, e) && !overwrites(after.caps[v], into, e),
            State::BlockedReceiving { into, .. } => !overwrites(after.caps[v], into, e),
            _ => true,
        }
    }),
{
    assert(caps_ok(s.caps[v]));
    match request(s.regs[v]) {
        Request::Send { slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        Request::Call { slot, reply_slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        Request::Receive { slot, .. } => { lemma_rights(s.caps[v], slot); lemma_first_waiting(s, slot, v); }
        _ => {}
    }
}

/// A careful server stays the only one, whatever system call anybody makes.
proof fn lemma_serves_after_call(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), s.current[core] == Some(v as usize) ==> is_careful(s, v, e),
    ensures serves(syscall_spec(s, core, luck), v, e),
{
    hide(syscall_spec);
    hide(is_careful);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    let i = choose|i: int| #[trigger] owns_at(s.caps[v], i, e);
    lemma_no_control(s, core, v as usize, luck);
    lemma_stays_alone(s, core, v, e, luck);
    lemma_others_cannot_receive(s, core, v, e, luck);
    lemma_devices_stay(s, core, luck);
    if request(s.regs[a]) is Revoke {
        lemma_revoke_and_server(s, core, v, e, i, luck);
        lemma_state_after_revoke(s, after, v, e);
    } else if a != v {
        lemma_others_call(s, core, v, e, i, luck);
    } else if is_quiet(request(s.regs[a])) {
        lemma_keeps_own_quiet(s, core, v, e, i, luck);
        lemma_quiet_state(s, core, luck);
    } else {
        lemma_keeps_own(s, core, v, e, i, luck);
        lemma_own_state(s, core, v, e, luck);
    }
    assert(owns_at(after.caps[v], i, e));
}

proof fn lemma_state_after_revoke(s: Abs, after: Abs, v: int, e: usize)
    requires
        s.inv(), serves(s, v, e), after.states[v] == s.states[v] || after.states[v] is Ready || after.states[v] is Running,
        forall|j: int| 0 <= j < slots() ==> no_gain(s.caps[v][j], #[trigger] after.caps[v][j]),
    ensures
        match after.states[v] {
            State::BlockedSending { pass, into, .. } => !passes(after.caps[v], pass, e) && !overwrites(after.caps[v], into, e),
            State::BlockedReceiving { into, .. } => !overwrites(after.caps[v], into, e),
            _ => true,
        },
{
    if let State::BlockedSending { pass, into, .. } = after.states[v] {
        if let Some(p) = pass { if p.slot < slots() { assert(no_gain(s.caps[v][p.slot as int], after.caps[v][p.slot as int])); } }
        if let Some(j) = into { if j < slots() { assert(no_gain(s.caps[v][j as int], after.caps[v][j as int])); } }
    }
    if let State::BlockedReceiving { into, .. } = after.states[v] {
        if let Some(j) = into { if j < slots() { assert(no_gain(s.caps[v][j as int], after.caps[v][j as int])); } }
    }
}

proof fn lemma_quiet_state_pages(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedSending),
        !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedReceiving),
{
    let a = s.current[core].unwrap() as int;
    assert(s.states[a] is Running);
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

proof fn lemma_quiet_state_moved(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Give { .. } | Request::Take { .. } => true,
            _ => false,
        },
    ensures !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedSending),
        !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedReceiving),
{
    let a = s.current[core].unwrap() as int;
    assert(s.states[a] is Running);
    match request(s.regs[a]) {
        Request::Give { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Take { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_quiet_state_cut(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedSending),
        !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedReceiving),
{
    let a = s.current[core].unwrap() as int;
    assert(s.states[a] is Running);
    match request(s.regs[a]) {
        _ => {}
    }
}

proof fn lemma_quiet_state_threads(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Start { .. } | Request::Stop { .. } | Request::Furnish { .. } | Request::Strip { .. } | Request::Equip { .. } | Request::Unequip { .. } => true,
            _ => false,
        },
    ensures !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedSending),
        !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedReceiving),
{
    let a = s.current[core].unwrap() as int;
    assert(s.states[a] is Running);
    match request(s.regs[a]) {
        Request::Start { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Furnish { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Equip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Unequip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_quiet_state(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedSending),
        !(syscall_spec(s, core, luck).states[s.current[core].unwrap() as int] is BlockedReceiving),
{
    hide(syscall_spec);
    match request(s.regs[s.current[core].unwrap() as int]) {
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => { lemma_quiet_state_pages(s, core, luck); }
        Request::Give { .. } | Request::Take { .. } => { lemma_quiet_state_moved(s, core, luck); }
        Request::Split { .. } | Request::Merge { .. } | Request::Open { .. } | Request::Close { .. } => {
            lemma_quiet_state_cut(s, core, luck);
        }
        _ => { lemma_quiet_state_threads(s, core, luck); }
    }
}

proof fn lemma_devices_stay(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures syscall_spec(s, core, luck).devices == s.devices,
{
    let a = s.current[core].unwrap() as int;
    if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_lost_devices(s, c.object, some_copies(s, c.object, luck.order)); }
    }
}

proof fn lemma_lost_devices(s: Abs, o: Object, order: Seq<(int, int)>)
    ensures lose_all_spec(s, o, order).devices == s.devices,
    decreases order.len(),
{
    if order.len() > 0 { lemma_lost_devices(s, o, order.drop_last()); }
}

// ----------------------------------------------- Badges: in one kernel entry

/// In this system call, `x` passes on to `t` the right to send to `e` with badge `b`. It needs that
/// right itself, and the right to pass it on.
pub open spec fn hands(s: Abs, core: int, x: int, t: int, e: usize, b: u64) -> bool {
    exists|p: Pass| #[trigger] gives(s, core, x, p, t) && (cap_at(s.caps[x], p.slot) matches Some(d)
        && d.object == Object::Endpoint(e) && d.send && d.grant && d.badge == b)
}

/// The server gives out this badge, with the system call that it makes now.
pub open spec fn gives_out(s: Abs, core: int, v: int, e: usize, b: u64) -> bool {
    s.current[core] == Some(v as usize) && (request(s.regs[v]) matches Request::Send { pass, .. }
        && passes(s.caps[v], pass, e) && pass.unwrap().badge == Some(b))
}

/// Where can the badges of others come from?
proof fn lemma_badges(s: Abs, core: int, v: int, e: usize, t: int, b: u64, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), s.current[core] == Some(v as usize) ==> is_careful(s, v, e),
        0 <= t < threads(), t != v, may_send(syscall_spec(s, core, luck).caps[t], e, b),
    ensures
        may_send(s.caps[t], e, b) || gives_out(s, core, v, e, b)
            || exists|x: int| 0 <= x < threads() && x != v && #[trigger] hands(s, core, x, t, e, b),
{
    hide(syscall_spec);
    let after = syscall_spec(s, core, luck);
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] after.caps[t][i]) is Some && after.caps[t][i].unwrap().object == Object::Endpoint(e)
        && after.caps[t][i].unwrap().send && after.caps[t][i].unwrap().badge == b;
    let c = after.caps[t][i].unwrap();
    lemma_explained(s, core, t, i, luck);
    if no_better(c, s.caps[t][i]) { return; }
    if exists|x: int, p: Pass| 0 <= x < threads() && #[trigger] gives(s, core, x, p, t)
        && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p))
    {
        let (x, p) = choose|x: int, p: Pass| 0 <= x < threads() && #[trigger] gives(s, core, x, p, t)
            && (cap_at(s.caps[x], p.slot) matches Some(d) && comes_from(c, d, p));
        let _ = s.caps[x][p.slot as int];
        assert(names(s.caps[x], p.slot, e));
        if x != v { assert(hands(s, core, x, t, e, b)); }
    } else {
        lemma_no_spare(s, v, e, t, i);
    }
}

/// Has the server just got a message from its endpoint? Either it was waiting for one, or it asks now.
pub open spec fn has_got(before: Abs, after: Abs, core: int, v: int, e: usize) -> bool {
    &&& !(after.states[v] is BlockedReceiving)
    &&& (before.states[v] matches State::BlockedReceiving { endpoint, .. } && endpoint == e)
        || before.current[core] == Some(v as usize) && (request(before.regs[v]) matches Request::Receive { slot, .. }
            && receive_right(before.caps[v], slot) == Some(e)) && after.regs[v].x[0] == OK
}

/// The badge of the message that it has got.
pub open spec fn badge_of(after: Abs, v: int) -> u64 { after.regs[v].x[2] }

/// Is this a signal, or has somebody sent it who has this badge?
pub open spec fn is_genuine(s: Abs, v: int, e: usize, badge: u64) -> bool {
    badge == NEWS_BADGE || exists|from: int| 0 <= from < threads() && from != v && #[trigger] may_send(s.caps[from], e, badge)
}

/// PROMISE 1, for a system call.
proof fn lemma_genuine(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, serves(s, v, e), has_got(s, syscall_spec(s, core, luck), core, v, e),
    ensures is_genuine(s, v, e, badge_of(syscall_spec(s, core, luck), v)),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    if a == v {
        assert(s.states[v] is Running);
        lemma_genuine_receive(s, core, v, e, luck);
    } else if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(s.caps[a][slot as int] == Some(c));
            lemma_revoke_state(s, core, slot, c, v, luck);
        } else {
            lemma_nothing_to_revoke(s, core, v, luck);
        }
    } else {
        assert(!may_control(s.caps[a], v as usize));
        theorem_isolation(s, core, v, luck);
    }
}

proof fn lemma_nothing_to_revoke(s: Abs, core: int, v: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, s.current[core] != Some(v as usize), 0 <= v < threads(),
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Revoke { slot, .. } && cap_at(s.caps[s.current[core].unwrap() as int], slot) is None,
    ensures syscall_spec(s, core, luck).states[v] == s.states[v],
{
}

proof fn lemma_genuine_receive(s: Abs, core: int, v: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] == Some(v as usize), 0 <= v < threads(), s.states[v] is Running,
        has_got(s, syscall_spec(s, core, luck), core, v, e),
    ensures is_genuine(s, v, e, badge_of(syscall_spec(s, core, luck), v)),
{
    assert(user_mode(s.regs[v]));
    if let Request::Receive { slot, into } = request(s.regs[v]) {
        lemma_rights(s.caps[v], slot);
        lemma_first_waiting(s, slot, v);
        let ep = s.endpoints[e as int];
        if into_spec(s.segments[v], into) is Some && ep.pending == 0 && ep.waiting.len() > 0 && !ep.receivers {
            let b = ep.waiting[0] as int;
            assert(ep.waiting.contains(ep.waiting[0]));
            assert(may_send(s.caps[b], e, s.states[b]->BlockedSending_badge));
        }
    }
}

/// Deciding who runs next changes no rights and no messages.
proof fn lemma_schedule(s: Abs, core: int, v: int)
    requires s.inv(), 0 <= core < cores(), 0 <= v < threads(),
    ensures ({
        let after = schedule_spec(s, core);
        &&& after.caps == s.caps && after.regs == s.regs && after.spaces == s.spaces && after.devices == s.devices
        &&& after.states[v] == s.states[v] || !(s.states[v] is BlockedReceiving) && !(s.states[v] is BlockedSending)
                && !(after.states[v] is BlockedReceiving) && !(after.states[v] is BlockedSending)
    }),
{
    lemma_top(s.ready, LEVELS as int);
    if let Some(p) = top(s.ready, LEVELS as int) {
        assert(s.ready[p].contains(s.ready[p][0]));
        if let Some(a) = s.current[core] { assert(s.states[a as int] is Running); }
    }
}

/// What everything but system calls does to the server: it can bring signals.
proof fn lemma_only_signals(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, v: int)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), !is_call(k, core, event), 0 <= v < threads(),
    ensures ({
        let after = event_spec(k, core, regs, event, luck);
        &&& after.caps =~= k.caps && after.spaces == k.spaces && after.devices == k.devices
        &&& after.states[v] == k.states[v] || !(after.states[v] is BlockedReceiving) && !(after.states[v] is BlockedSending)
        &&& k.states[v] is BlockedReceiving && !(after.states[v] is BlockedReceiving) ==> badge_of(after, v) == NEWS_BADGE
    }),
{
    let s = if k.current[core] is Some { theorem_user_code_is_harmless(k, core, regs); user_ran(k, core, regs) } else { k };
    if let Some(a) = k.current[core] { assert(k.states[a as int] is Running); }
    assert forall|e: int| 0 <= e < endpoints() && (#[trigger] s.endpoints[e]).waiting.len() > 0 implies
        s.endpoints[e].waiting[0] < threads() && waits_on(s.states[s.endpoints[e].waiting[0] as int], e) by {
        assert(s.endpoints[e].waiting.contains(s.endpoints[e].waiting[0]));
    }
    assert(user_mode(s.regs[v]));
    if let Some(a) = k.current[core] { lemma_rights(s.caps[a as int], LAST_WORDS as u64); }
}

/// The state in which the kernel looks at what the current thread wants: with its real registers.
pub open spec fn seen(k: Abs, core: int, regs: Regs) -> Abs { if k.current[core] is Some { user_ran(k, core, regs) } else { k } }

/// Is the server careful in this kernel entry, if it is the one that has caused it?
pub open spec fn enters_carefully(k: Abs, core: int, regs: Regs, event: Event, v: int, e: usize) -> bool {
    is_call(k, core, event) && k.current[core] == Some(v as usize) ==> is_careful(seen(k, core, regs), v, e)
}

/// ONE KERNEL ENTRY, whatever its reason. A careful server stays the only one; what it hears is
/// genuine; and others get badges only from each other or from the server.
pub proof fn theorem_entry(k: Abs, core: int, regs: Regs, event: Event, luck: Luck, v: int, e: usize)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event), serves(k, v, e), enters_carefully(k, core, regs, event, v, e),
    ensures ({
        let (s, after) = (seen(k, core, regs), handle_spec(k, core, regs, event, luck));
        &&& serves(after, v, e)
        &&& k.states[v] is BlockedReceiving || is_call(k, core, event) ==> has_got(s, after, core, v, e) ==> is_genuine(k, v, e, badge_of(after, v))
        &&& forall|t: int, b: u64| 0 <= t < threads() && t != v && #[trigger] may_send(after.caps[t], e, b) ==> may_send(k.caps[t], e, b)
                || is_call(k, core, event) && (gives_out(s, core, v, e, b)
                    || exists|x: int| 0 <= x < threads() && x != v && #[trigger] hands(s, core, x, t, e, b))
    }),
{
    hide(syscall_spec);
    hide(is_careful);
    let s = seen(k, core, regs);
    let mid = event_spec(k, core, regs, event, luck);
    let after = handle_spec(k, core, regs, event, luck);
    theorem_entries_keep_invariant(k, core, regs, event, luck);
    lemma_schedule(mid, core, v);
    if k.current[core] is Some { theorem_user_code_is_harmless(k, core, regs); }
    if is_call(k, core, event) {
        assert(mid == syscall_spec(s, core, luck));
        assert(serves(s, v, e));
        lemma_serves_after_call(s, core, v, e, luck);
        if has_got(s, after, core, v, e) { lemma_genuine(s, core, v, e, luck); }
        assert forall|t: int, b: u64| 0 <= t < threads() && t != v && #[trigger] may_send(after.caps[t], e, b) implies
            may_send(k.caps[t], e, b) || gives_out(s, core, v, e, b)
                || exists|x: int| 0 <= x < threads() && x != v && #[trigger] hands(s, core, x, t, e, b)
        by { lemma_badges(s, core, v, e, t, b, luck); }
    } else {
        lemma_only_signals(k, core, regs, event, luck, v);
    }
    let i = choose|i: int| #[trigger] owns_at(mid.caps[v], i, e);
    if exists|i: int| #[trigger] owns_at(mid.caps[v], i, e) { assert(owns_at(after.caps[v], i, e)); }
}

// ------------------------------------------------ Badges: in every run

/// Is the server careful in this step?
pub open spec fn steps_carefully(s: System, step: Step, v: int, e: usize) -> bool {
    step matches Step::Kernel { core, event, .. } ==> enters_carefully(s.kernel, core, s.cpu[core], event, v, e)
}

/// What a step of the machine means for whoever has to do with endpoint `e`.
pub open spec fn moment(s: System, s2: System, step: Step, v: int, e: usize) -> Moment {
    let has = |t: int, b: u64| 0 <= t < threads() && t != v && may_send(s.kernel.caps[t], e, b);
    match step {
        Step::Kernel { core, event, luck } => {
            let k = seen(s.kernel, core, s.cpu[core]);
            let call = is_call(s.kernel, core, event);
            Moment {
                has,
                heard: if (k.states[v] is BlockedReceiving || call) && has_got(k, s2.kernel, core, v, e) { Some(badge_of(s2.kernel, v)) } else { None },
                given: if call && exists|b: u64| gives_out(k, core, v, e, b) { Some(choose|b: u64| gives_out(k, core, v, e, b)) } else { None },
                passes: |x: int, t: int, b: u64| call && 0 <= x < threads() && x != v && hands(k, core, x, t, e, b),
            }
        }
        _ => Moment { has, heard: None, given: None, passes: |x: int, t: int, b: u64| false },
    }
}

pub open spec fn moments(states: Seq<System>, steps: Seq<Step>, v: int, e: usize) -> Seq<Moment> {
    Seq::new(steps.len(), |i: int| moment(states[i], states[i + 1], steps[i], v, e))
}

pub open spec fn is_careful_run(states: Seq<System>, steps: Seq<Step>, v: int, e: usize) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> steps_carefully(states[i], #[trigger] steps[i], v, e)
}

/// A careful server stays the only one, in every state of the machine.
pub proof fn theorem_serves(states: Seq<System>, steps: Seq<Step>, v: int, e: usize, n: int)
    requires is_run(states, steps), serves(states[0].kernel, v, e), is_careful_run(states, steps, v, e), 0 <= n < states.len(),
    ensures inv(states[n]), serves(states[n].kernel, v, e),
    decreases n,
{
    if n > 0 {
        theorem_serves(states, steps, v, e, n - 1);
        let (s, s2, step) = (states[n - 1], states[n - 1 + 1], steps[n - 1]);
        assert(next(s, s2, step) && steps_carefully(s, step, v, e));
        lemma_step_inv(s, s2, step);
        if let Step::Kernel { core, event, luck } = step { theorem_entry(s.kernel, core, s.cpu[core], event, luck, v, e); }
    }
}

/// PROMISES 1 AND 2. EVERY RUN OF THE MACHINE KEEPS THE CONTRACT, whatever all other programs do.
pub proof fn theorem_contract(states: Seq<System>, steps: Seq<Step>, v: int, e: usize)
    requires is_run(states, steps), serves(states[0].kernel, v, e), is_careful_run(states, steps, v, e),
    ensures is_kept(moments(states, steps, v, e)),
{
    let all = moments(states, steps, v, e);
    assert forall|i: int| 0 <= i < all.len() implies
        ((#[trigger] all[i]).heard matches Some(b) ==> b == FROM_KERNEL || exists|from: int| #[trigger] (all[i].has)(from, b)) by {
        theorem_serves(states, steps, v, e, i);
        lemma_step_keeps_contract(states[i], states[i + 1], steps[i], v, e);
    }
    assert forall|i: int, t: int, b: u64| 0 <= i && i + 1 < all.len() && #[trigger] (all[i + 1].has)(t, b) implies has_reason(all[i], t, b) by {
        theorem_serves(states, steps, v, e, i);
        lemma_step_keeps_contract(states[i], states[i + 1], steps[i], v, e);
        assert(may_send(states[i + 1].kernel.caps[t], e, b));
    }
}

proof fn lemma_step_keeps_contract(s: System, s2: System, step: Step, v: int, e: usize)
    requires inv(s), next(s, s2, step), serves(s.kernel, v, e), steps_carefully(s, step, v, e),
    ensures ({
        let m = moment(s, s2, step, v, e);
        &&& m.heard matches Some(b) ==> b == FROM_KERNEL || exists|from: int| #[trigger] (m.has)(from, b)
        &&& forall|t: int, b: u64| 0 <= t < threads() && t != v && #[trigger] may_send(s2.kernel.caps[t], e, b) ==> has_reason(m, t, b)
    }),
{
    let m = moment(s, s2, step, v, e);
    if let Step::Kernel { core, event, luck } = step {
        theorem_entry(s.kernel, core, s.cpu[core], event, luck, v, e);
        let k = seen(s.kernel, core, s.cpu[core]);
        if let Some(b) = m.heard {
            if b != FROM_KERNEL {
                let from = choose|from: int| 0 <= from < threads() && from != v && #[trigger] may_send(s.kernel.caps[from], e, b);
                assert((m.has)(from, b));
            }
        }
        assert forall|t: int, b: u64| 0 <= t < threads() && t != v && #[trigger] may_send(s2.kernel.caps[t], e, b) implies has_reason(m, t, b) by {
            if may_send(s.kernel.caps[t], e, b) {
                assert((m.has)(t, b));
            } else if gives_out(k, core, v, e, b) {
                assert(m.given == Some(b));
            } else {
                let x = choose|x: int| 0 <= x < threads() && x != v && #[trigger] hands(k, core, x, t, e, b);
                lemma_hands(k, core, x, t, e, b);
                assert((m.passes)(x, t, b) && (m.has)(x, b));
            }
        }
    }
}

proof fn lemma_hands(s: Abs, core: int, x: int, t: int, e: usize, b: u64)
    requires hands(s, core, x, t, e, b),
    ensures may_send(s.caps[x], e, b),
{
    let p = choose|p: Pass| #[trigger] gives(s, core, x, p, t) && (cap_at(s.caps[x], p.slot) matches Some(d)
        && d.object == Object::Endpoint(e) && d.send && d.grant && d.badge == b);
    assert(s.caps[x][p.slot as int] is Some);
}

/// NOBODY CAN CLOG A SERVER. Whatever comes with a request is the right to use an endpoint, such as for answering. And
/// that can always be replaced by what comes with the next request. (Once, a client could send memory. That would have
/// stayed in the server's slot, and then the server could not have answered anybody any more.)
pub proof fn theorem_never_clogged(s: Abs, x: int, pass: Option<Pass>, v: int, into: usize)
    requires
        is_serving(s, v), 0 <= v < s.caps.len(), 0 <= into < s.caps[v].len(), x != v, 0 <= x < s.caps.len(),
        s.caps[v][into as int] matches Some(c) ==> c.object is Endpoint,
    ensures
        transfer_spec(s, x, v, moved(s, x, pass, v, Some(into))).caps[v][into as int] matches Some(c) ==> c.object is Endpoint,
        // What fits into an empty slot fits there now, too.
        moved(s, x, pass, v, Some(into)) is Some <==> (pass matches Some(p) && (cap_at(s.caps[x], p.slot) matches Some(c)
            && !(is_closing(s, c.object) && !(p.whole && c.own)) && (share(c, p) matches Some((_, new)) && new.object is Endpoint))),
{
}

// --------------------------------------------------------- Buffers

/// Thread `v` has this memory to itself: slot `i` is for all of it, and nothing is lent.
pub open spec fn has_alone(k: Abs, v: int, i: int, c: Cap) -> bool {
    &&& 0 <= v < threads() && 0 <= i < slots() && k.caps[v][i] == Some(c)
    &&& c.own && c.send && c.receive && !(c.mapped matches Some(At::Tables { .. }))
    &&& c.object matches Object::Memory { frame, live, .. } && !live && ram() <= frame
}

/// Thread `v` owns this memory: slot `i` is for all of it. Perhaps it has lent it.
pub open spec fn has_own(k: Abs, v: int, i: int, c: Cap) -> bool {
    &&& 0 <= v < threads() && 0 <= i < slots() && k.caps[v][i] == Some(c)
    &&& c.own && !(c.mapped matches Some(At::Tables { .. })) && (c.object matches Object::Memory { live, .. } && !live)
}

/// Is it waiting for somebody to take a message, and what is in slot `i` with it?
pub open spec fn is_sending(k: Abs, v: int, i: int) -> bool {
    k.states[v] matches State::BlockedSending { pass, .. } && (pass matches Some(p) && p.slot == i)
}

/// Nobody in another address space can read or write it.
proof fn lemma_only_mine(s: System, v: int, i: int, c: Cap, t: int, pa: int)
    requires inv(s), has_alone(s.kernel, v, i, c), 0 <= t < threads(), s.kernel.spaces[t] != s.kernel.spaces[v], covers(c.object, page_of(pa)),
    ensures !can_read(s, t, pa), !can_write(s, t, pa),
{
    let k = s.kernel;
    if can_read(s, t, pa) || can_write(s, t, pa) {
        let (va, rights) = choose|va: int, rights: Rights| #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access;
        let n = lemma_mapped(s, t, va, pa, rights);
        let r = k.spaces[t] as int;
        assert(caps_ok(k.caps[v]));
        assert(k.caps[v][i] is Some);
        assert(some_cap_for(k, page_of(pa)));
        assert(n == window_page(n - WINDOW));
        let (u, j) = find_backing(k, r, n - WINDOW);
        let d = k.caps[u][j].unwrap();
        assert(caps_ok(k.caps[u]));
        lemma_frame_at(d, n - WINDOW);
        lemma_common_page(c.object, d.object, page_of(pa));
        assert(coexist(k.caps[v][i], k.spaces[v], k.caps[u][j], k.spaces[u])) by { reveal(all_compatible); }
    }
}

/// Page tables are never made in it.
proof fn lemma_no_tables_there(k: Abs, v: int, i: int, c: Cap, pa: int)
    requires k.inv(), has_alone(k, v, i, c), covers(c.object, page_of(pa)), in_tables(k, pa),
    ensures exists|x: int| 0 <= x < threads() && (#[trigger] k.homes[x]) is Some && in_kernel_home(k.homes[x].unwrap(), k.fixed) && in_home(k.homes[x].unwrap(), pa),
{
    let x = choose|x: int| 0 <= x < threads() && (#[trigger] k.homes[x]) is Some && in_home(k.homes[x].unwrap(), pa);
    if !in_kernel_home(k.homes[x].unwrap(), k.fixed) {
        let (u, j) = find_home(k, x);
        let d = k.caps[u][j].unwrap();
        assert(caps_ok(k.caps[u]) && caps_ok(k.caps[v]));
        lemma_page_in_home(d, pa);
        lemma_common_page(c.object, d.object, page_of(pa));
        assert(!(u == v && i == j));
        assert(coexist(k.caps[v][i], k.spaces[v], k.caps[u][j], k.spaces[u])) by { reveal(all_compatible); }
    }
}

/// Others cannot take it away.
proof fn lemma_stays_mine(s: Abs, core: int, v: int, i: int, c: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, s.current[core] != Some(v as usize), has_own(s, v, i, c), !is_sending(s, v, i),
        !may_control(s.caps[s.current[core].unwrap() as int], v as usize),
    ensures syscall_spec(s, core, luck).caps[v][i] == Some(c),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[v]));
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(d) = cap_at(s.caps[a], slot) {
            let after = lemma_revoke(s, core, slot, d, luck);
            assert(no_gain(s.caps[v][i], after.caps[v][i]));
            assert(!is_copy(s.caps, v, i, d.object));
        } else {
            lemma_nothing_lost(s, core, v, luck);
        }
    } else {
        theorem_isolation(s, core, v, luck);
    }
}

proof fn lemma_nothing_lost(s: Abs, core: int, v: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, s.current[core] != Some(v as usize), 0 <= v < threads(),
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Revoke { slot, .. } && cap_at(s.caps[s.current[core].unwrap() as int], slot) is None,
    ensures syscall_spec(s, core, luck).caps[v] == s.caps[v],
{
}

/// Whatever others do, the server keeps what it owns, also if they have it at the moment.
pub proof fn theorem_owner_keeps(s: System, s2: System, step: Step, v: int, e: usize, i: int, c: Cap)
    requires
        inv(s), next(s, s2, step), serves(s.kernel, v, e), has_own(s.kernel, v, i, c), !is_sending(s.kernel, v, i), actor(s, step) != Some(v as usize),
    ensures has_own(s2.kernel, v, i, c),
{
    let k = s.kernel;
    if let Step::Kernel { core, event, luck } = step {
        if is_call(k, core, event) {
            let ran = user_ran(k, core, s.cpu[core]);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            assert(!may_control(k.caps[k.current[core].unwrap() as int], v as usize));
            lemma_stays_mine(ran, core, v, i, c, luck);
        } else {
            lemma_only_calls_give(k, core, s.cpu[core], event, luck);
        }
    }
}

/// PROMISE 3. WHILE THE SERVER HAS A BUFFER TO ITSELF, nobody else can read it, and nothing that
/// others do changes it: neither programs, nor devices that work for them. Nor can they take it away.
/// (`pa` is any address in it, unless somebody has given the server memory of the kernel.)
pub proof fn theorem_alone(s: System, s2: System, step: Step, v: int, e: usize, i: int, c: Cap, pa: int)
    requires
        inv(s), next(s, s2, step), serves(s.kernel, v, e), has_alone(s.kernel, v, i, c), !is_sending(s.kernel, v, i),
        covers(c.object, page_of(pa)), !in_kernel(s, pa), 0 <= pa < 0x1_0000_0000_0000, actor(s, step) != Some(v as usize),
    ensures
        forall|t: int| 0 <= t < threads() && t != v ==> !#[trigger] can_read(s, t, pa) && !can_write(s, t, pa),
        (s2.mem)(pa) == (s.mem)(pa), !in_kernel(s2, pa),
        has_alone(s2.kernel, v, i, c),
{
    let k = s.kernel;
    assert forall|t: int| 0 <= t < threads() && t != v implies !#[trigger] can_read(s, t, pa) && !can_write(s, t, pa) by {
        assert(k.spaces[t] != v);
        lemma_only_mine(s, v, i, c, t, pa);
    }
    if in_tables(k, pa) { lemma_no_tables_there(k, v, i, c, pa); }
    assert(!(s.devices)(pa)) by {
        assert(k.caps[v][i] is Some);
        if (s.devices)(pa) { assert(is_owned(k, page_of(pa))); }
    }
    lemma_step_inv(s, s2, step);
    lemma_fixed_stays(s, s2, step);
    theorem_owner_keeps(s, s2, step, v, e, i, c);
    match step {
        Step::User { core } => {
            let a = k.current[core].unwrap() as int;
            assert(!can_read(s, a, pa));
        }
        Step::Dma { by } => { assert(!can_read(s, by as int, pa)); }
        Step::Device => {}
        Step::Kernel { .. } => { if in_tables(s2.kernel, pa) { lemma_no_tables_there(s2.kernel, v, i, c, pa); } }
    }
}

/// The kernel does not write there either, whatever it does, and whoever asked for it: not even the server itself.
pub proof fn theorem_kernel_stays_out(s: System, s2: System, step: Step, v: int, i: int, c: Cap, now: Cap, pa: int)
    requires
        inv(s), next(s, s2, step), step is Kernel, has_alone(s.kernel, v, i, c), has_alone(s2.kernel, v, i, now), now.object == c.object,
        covers(c.object, page_of(pa)), !in_kernel(s, pa), 0 <= pa < 0x1_0000_0000_0000,
    ensures (s2.mem)(pa) == (s.mem)(pa), !in_kernel(s2, pa),
{
    lemma_step_inv(s, s2, step);
    lemma_fixed_stays(s, s2, step);
    if in_tables(s.kernel, pa) { lemma_no_tables_there(s.kernel, v, i, c, pa); }
    if in_tables(s2.kernel, pa) { lemma_no_tables_there(s2.kernel, v, i, now, pa); }
}

/// The same for memory that it sees. That is never the kernel's.
pub proof fn theorem_buffer(s: System, s2: System, step: Step, v: int, e: usize, i: int, c: Cap, pa: int)
    requires
        inv(s), next(s, s2, step), serves(s.kernel, v, e), has_alone(s.kernel, v, i, c), !is_sending(s.kernel, v, i),
        covers(c.object, page_of(pa)), can_read(s, v, pa), actor(s, step) != Some(v as usize),
    ensures
        forall|t: int| 0 <= t < threads() && t != v ==> !#[trigger] can_read(s, t, pa) && !can_write(s, t, pa),
        (s2.mem)(pa) == (s.mem)(pa),
        has_alone(s2.kernel, v, i, c),
{
    lemma_user_cannot_access(s, v, pa);
    theorem_alone(s, s2, step, v, e, i, c, pa);
}

proof fn lemma_fixed_stays(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures s2.kernel.fixed == s.kernel.fixed,
{
    if let Step::Kernel { core, event, luck } = step {
        if is_call(s.kernel, core, event) {
            theorem_user_code_is_harmless(s.kernel, core, s.cpu[core]);
            lemma_calls_keep_fixed(user_ran(s.kernel, core, s.cpu[core]), core, luck);
        }
    }
}

// --------------------------------------------------------- At boot

/// What `serves` says about one capability of thread `t`.
pub open spec fn leaves_alone(c: Option<Cap>, t: int, v: int, e: usize) -> bool {
    c matches Some(c) ==> !(has_thread(c.object, v as usize) && c.own) && (t != v && c.object == Object::Endpoint(e) ==> !c.receive && !c.own)
}

impl Kernel {
    /// Is thread `v` the only one who can receive at endpoint `e`, and does nobody have power over
    /// it? The kernel asks this at boot, before anything runs, and does not start otherwise. So all
    /// this does not depend on whether the list of programs is right.
    pub fn is_only_server(&self, v: usize, e: usize) -> (ok: bool)
        requires self.inv(),
        ensures ok ==> serves(self@, v as int, e),
    {
        let n = self.threads.len();
        if v >= n || e >= self.endpoints.len() || self.threads[v].space != v { return false; }
        match self.threads[v].state {
            State::BlockedSending { .. } | State::BlockedReceiving { .. } => return false,
            _ => {}
        }
        let mut d: usize = 0;
        while d < self.devices.len()
            invariant d <= self.devices@.len(), forall|i: int| 0 <= i < d ==> self.devices@[i] != e,
            decreases self.devices@.len() - d,
        {
            if self.devices[d] == e { return false; }
            d += 1;
        }
        let mut found = false;
        let mut t: usize = 0;
        while t < n
            invariant
                self.inv(), t <= n, n == threads(), v < n,
                forall|u: int, i: int| 0 <= u < t && 0 <= i < slots() ==> leaves_alone(#[trigger] self@.caps[u][i], u, v as int, e),
                forall|u: int| 0 <= u < t && u != v ==> #[trigger] self@.spaces[u] != v,
                found ==> exists|i: int| #[trigger] owns_at(self@.caps[v as int], i, e),
            decreases n - t,
        {
            if t != v && self.threads[t].space == v { return false; }
            let m = self.table.count(t);
            assert(caps_ok(self@.caps[t as int]));
            let mut i: usize = 0;
            while i < m
                invariant
                    self.inv(), t < n, n == threads(), v < n, i <= m, m == self@.segments[t as int].count, m <= slots(),
                    forall|j: int| 0 <= j < i ==> leaves_alone(#[trigger] self@.caps[t as int][j], t as int, v as int, e),
                    found ==> exists|j: int| #[trigger] owns_at(self@.caps[v as int], j, e),
                decreases m - i,
            {
                if let Some(c) = self.table.get(t, i) {
                    match c.object {
                        Object::Endpoint(f) => if f == e {
                            if t != v {
                                if c.receive || c.own { return false; }
                            } else if c.own && c.receive {
                                assert(owns_at(self@.caps[v as int], i as int, e));
                                found = true;
                            }
                        },
                        Object::Range { of: Kind::Threads, first, count } => {
                            if first <= v && v - first < count && c.own { return false; }
                        }
                        _ => {}
                    }
                }
                i += 1;
            }
            t += 1;
        }
        proof {
            assert forall|u: int| 0 <= u < threads() implies !may_control(#[trigger] self@.caps[u], v) by {
                if may_control(self@.caps[u], v) {
                    let i = choose|i: int| 0 <= i < slots() && (#[trigger] self@.caps[u][i]) is Some
                        && has_thread(self@.caps[u][i].unwrap().object, v) && self@.caps[u][i].unwrap().own;
                    assert(leaves_alone(self@.caps[u][i], u, v as int, e));
                }
            }
        }
        found
    }
}

/// All that thread `v` can pass on is the right to use endpoint `e`, and it controls nobody. The kernel asks
/// this about the shell, with the endpoint where it gets answers.
pub open spec fn gives_only(k: Abs, v: int, e: usize) -> bool {
    &&& 0 <= v < threads()
    &&& forall|i: int| 0 <= i < slots() ==> ((#[trigger] k.caps[v][i]) matches Some(c) ==> c.grant || c.own || c.object is Range ==> c.object == Object::Endpoint(e))
}

/// So it cannot give away anything else now: no memory, no files, no connections.
pub proof fn theorem_gives_only(k: Abs, v: int, e: usize, u: Cap)
    requires k.inv(), gives_only(k, v, e), may_give(k.caps[v], u),
    ensures u.object == Object::Endpoint(e),
{
    assert(caps_ok(k.caps[v]));
    let (i, d) = choose|i: int, d: Cap| 0 <= i < slots() && (#[trigger] k.caps[v][i]) is Some
        && k.caps[v][i].unwrap().grant && #[trigger] unit_of(d, k.caps[v][i].unwrap()) && weaker(u, d);
    assert(k.caps[v][i] is Some);
}

impl Kernel {
    pub fn can_give_only(&self, v: usize, e: usize) -> (ok: bool)
        requires self.inv(),
        ensures ok ==> gives_only(self@, v as int, e),
    {
        if v >= self.threads.len() { return false; }
        let m = self.table.count(v);
        assert(caps_ok(self@.caps[v as int]));
        let mut i: usize = 0;
        while i < m
            invariant
                self.inv(), v < threads(), i <= m, m == self@.segments[v as int].count, m <= slots(),
                forall|j: int| 0 <= j < i ==> ((#[trigger] self@.caps[v as int][j]) matches Some(c) ==> c.grant || c.own || c.object is Range ==> c.object == Object::Endpoint(e)),
            decreases m - i,
        {
            if let Some(c) = self.table.get(v, i) {
                match c.object {
                    Object::Endpoint(f) => if f != e && (c.grant || c.own) { return false; },
                    Object::Memory { .. } => if c.grant || c.own { return false; },
                    Object::Range { .. } => return false,
                }
            }
            i += 1;
        }
        true
    }
}

} // verus!
