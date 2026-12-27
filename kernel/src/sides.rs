//! Secrets over many steps: proofs only. Divide all threads into two sides that share nothing: no memory, no
//! endpoint, no control over each other. Then they never come to share anything, and whatever one side does
//! makes no difference for the other: not now, and not after any number of steps. `secrets.rs` is about a
//! single answer; this is about all that follows.
//!
//! In a real system, most programs share something, if only the console. Then this says where to look:
//! a secret can only get from one side to the other through what they share.
//!
//! It says nothing about time: when somebody runs, and whether a thread is running just now. And it takes for
//! granted that our programs compute the same if they see the same: that others cannot change their memory is
//! `theorem_integrity` in system.rs.

#[allow(unused_imports)]
use crate::captable::*;
#[allow(unused_imports)]
use crate::context::*;
#[allow(unused_imports)]
use crate::ipc::*;
#[allow(unused_imports)]
use crate::sizes::*;
#[allow(unused_imports)]
use crate::spaces::*;
#[allow(unused_imports)]
use crate::promises::*;
#[allow(unused_imports)]
use crate::system::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

// ------------------------------------------------------------- 1. Sides

/// The smallest things that a capability can be for.
pub ghost enum Atom {
    Endpoint(int),
    /// By its address.
    Page(u64),
    Thread(int),
    Slot(int),
}

pub open spec fn is_about(o: Object, x: Atom) -> bool {
    match (o, x) {
        (Object::Endpoint(e), Atom::Endpoint(f)) => e == f,
        (Object::Memory { .. }, Atom::Page(frame)) => covers(o, frame),
        (Object::Range { of: Kind::Endpoints, first, count }, Atom::Endpoint(f)) => first <= f < first + count,
        (Object::Range { of: Kind::Threads, first, count }, Atom::Thread(t)) => first <= t < first + count,
        (Object::Range { of: Kind::Slots, first, count }, Atom::Slot(n)) => first <= n < first + count,
        _ => false,
    }
}

pub open spec fn has_atom(caps: Seq<Option<Cap>>, x: Atom) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && is_about(caps[i].unwrap().object, x)
}

/// Which threads are on this side? All others are on the other one.
pub type Side = spec_fn(int) -> bool;

pub open spec fn across(side: Side, t: int, u: int) -> bool { 0 <= t < threads() && 0 <= u < threads() && side(t) != side(u) }

/// THE TWO SIDES SHARE NOTHING.
pub open spec fn apart_sides(s: Abs, side: Side) -> bool {
    // No capabilities for the same thing...
    &&& forall|t: int, u: int, x: Atom| #[trigger] across(side, t, u) && #[trigger] has_atom(s.caps[t], x) ==> !has_atom(s.caps[u], x)
    // ...nor control over each other...
    &&& forall|t: int, u: int| #[trigger] across(side, t, u) ==> !has_atom(s.caps[t], Atom::Thread(u))
    // ...nor slots that belong to the other side...
    &&& forall|t: int, u: int, n: int| #[trigger] across(side, t, u) && s.segments[u].first <= n < s.segments[u].first + s.segments[u].count
            ==> !#[trigger] has_atom(s.caps[t], Atom::Slot(n))
    // ...nor an address space.
    &&& forall|t: int| 0 <= t < threads() ==> side(#[trigger] s.spaces[t] as int) == side(t)
}

// ----------------------------------------------- 2. They stay like that

/// The part of `c` that is about this.
spec fn unit_for(c: Cap, x: Atom) -> Cap {
    match (c.object, x) {
        (Object::Memory { .. }, Atom::Page(frame)) => unit_at(c, frame),
        (Object::Range { .. }, Atom::Endpoint(e)) => range_unit(c, e as usize),
        (Object::Range { .. }, Atom::Thread(t)) => range_unit(c, t as usize),
        (Object::Range { .. }, Atom::Slot(n)) => range_unit(c, n as usize),
        _ => full(c),
    }
}

proof fn lemma_unit_for(c: Cap, x: Atom)
    requires is_about(c.object, x), cap_ok(c),
    ensures unit_of(unit_for(c, x), c), is_about(unit_for(c, x).object, x),
{
}

/// If somebody has a part, then also what the part is about.
proof fn lemma_unit_atom(caps: Seq<Option<Cap>>, u: Cap, x: Atom)
    requires has_unit(caps, u), is_about(u.object, x), caps_ok(caps),
    ensures has_atom(caps, x),
{
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && unit_of(u, caps[i].unwrap());
    let c = caps[i].unwrap();
    if let Atom::Page(frame) = x {
        let f = u.object->Memory_frame;
        assert(covers(c.object, f) && u.object->Memory_pages == 1);
        assert(frame == f);
    }
    assert(is_about(c.object, x));
}

/// Whoever can pass something on is on the same side.
proof fn lemma_same_side(s: Abs, side: Side, x: int, t: int)
    requires s.inv(), apart_sides(s, side), 0 <= x < threads(), 0 <= t < threads(), can_pass(s, x, t),
    ensures side(x) == side(t),
{
    if side(x) != side(t) {
        assert(across(side, x, t) && across(side, t, x));
        if may_control(s.caps[x], t as usize) { lemma_controls(s.caps[x], t as usize); }
        else if may_control(s.caps[t], x as usize) { lemma_controls(s.caps[t], x as usize); }
        else {
            let (e, b) = choose|e: usize, b: u64| #[trigger] may_send(s.caps[x], e, b) && may_receive(s.caps[t], e);
            lemma_sends(s.caps[x], e, b);
            lemma_receives(s.caps[t], e);
        }
    }
}

proof fn lemma_controls(caps: Seq<Option<Cap>>, t: usize)
    requires may_control(caps, t),
    ensures has_atom(caps, Atom::Thread(t as int)),
{
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && has_thread(caps[i].unwrap().object, t) && caps[i].unwrap().own;
    assert(is_about(caps[i].unwrap().object, Atom::Thread(t as int)));
}

proof fn lemma_sends(caps: Seq<Option<Cap>>, e: usize, b: u64)
    requires may_send(caps, e, b),
    ensures has_atom(caps, Atom::Endpoint(e as int)),
{
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && caps[i].unwrap().object == Object::Endpoint(e)
        && caps[i].unwrap().send && caps[i].unwrap().badge == b;
    assert(is_about(caps[i].unwrap().object, Atom::Endpoint(e as int)));
}

proof fn lemma_receives(caps: Seq<Option<Cap>>, e: usize)
    requires may_receive(caps, e),
    ensures has_atom(caps, Atom::Endpoint(e as int)),
{
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().receive;
    assert(is_about(caps[i].unwrap().object, Atom::Endpoint(e as int)));
}

/// What a thread has after a system call, somebody on its side had before.
proof fn lemma_atoms_stay(s: Abs, core: int, side: Side, t: int, x: Atom, luck: Luck) -> (from: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), 0 <= t < threads(),
        has_atom(syscall_spec(s, core, luck).caps[t], x), syscall_spec(s, core, luck).inv(),
    ensures 0 <= from < threads(), side(from) == side(t), has_atom(s.caps[from], x),
{
    hide(syscall_spec);
    let after = syscall_spec(s, core, luck);
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] after.caps[t][i]) is Some && is_about(after.caps[t][i].unwrap().object, x);
    let c = after.caps[t][i].unwrap();
    assert(caps_ok(after.caps[t]) && caps_ok(s.caps[t]));
    let u = unit_for(c, x);
    lemma_unit_for(c, x);
    theorem_authority_needs_permission(s, core, t, i, u, luck);
    if has_unit(s.caps[t], u) {
        lemma_unit_atom(s.caps[t], u, x);
        t
    } else if may_be_given(s, t, u) {
        let y = choose|y: int| 0 <= y < threads() && #[trigger] can_pass(s, y, t) && may_give(s.caps[y], u);
        let (g, d) = choose|g: int, d: Cap| 0 <= g < slots() && (#[trigger] s.caps[y][g]) is Some
            && s.caps[y][g].unwrap().grant && #[trigger] unit_of(d, s.caps[y][g].unwrap()) && weaker(u, d);
        assert(caps_ok(s.caps[y]));
        assert(has_unit(s.caps[y], d));
        lemma_unit_atom(s.caps[y], d, x);
        lemma_same_side(s, side, y, t);
        y
    } else {
        let d = choose|d: Cap| #[trigger] has_unit(s.caps[t], d) && converts(d, u);
        assert(is_about(d.object, x));
        lemma_unit_atom(s.caps[t], d, x);
        t
    }
}

/// THEY NEVER COME TO SHARE ANYTHING, whatever system call anybody makes.
pub proof fn theorem_stay_apart(s: Abs, core: int, side: Side, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), syscall_spec(s, core, luck).inv(),
    ensures apart_sides(syscall_spec(s, core, luck), side),
{
    hide(syscall_spec);
    let after = syscall_spec(s, core, luck);
    assert forall|t: int, u: int, x: Atom| #[trigger] across(side, t, u) && #[trigger] has_atom(after.caps[t], x) implies !has_atom(after.caps[u], x) by {
        if has_atom(after.caps[u], x) {
            let y = lemma_atoms_stay(s, core, side, t, x, luck);
            let z = lemma_atoms_stay(s, core, side, u, x, luck);
            assert(across(side, y, z));
        }
    }
    assert forall|t: int, u: int| #[trigger] across(side, t, u) implies !has_atom(after.caps[t], Atom::Thread(u)) by {
        if has_atom(after.caps[t], Atom::Thread(u)) {
            let y = lemma_atoms_stay(s, core, side, t, Atom::Thread(u), luck);
            assert(across(side, y, u));
        }
    }
    assert forall|t: int, u: int, n: int| #[trigger] across(side, t, u) && after.segments[u].first <= n < after.segments[u].first + after.segments[u].count
        implies !#[trigger] has_atom(after.caps[t], Atom::Slot(n)) by {
        if has_atom(after.caps[t], Atom::Slot(n)) {
            let y = lemma_atoms_stay(s, core, side, t, Atom::Slot(n), luck);
            assert(across(side, y, u));
            let z = lemma_segments_stay(s, core, side, u, n, luck);
            if z is Some { assert(across(side, y, z->0)); }
        }
    }
    assert forall|t: int| 0 <= t < threads() implies side(#[trigger] after.spaces[t] as int) == side(t) by { lemma_spaces_stay_there(s, core, side, t, luck); }
}

/// A slot that a thread has now, it had before, or somebody on its side could give it: who?
proof fn lemma_segments_stay(s: Abs, core: int, side: Side, u: int, n: int, luck: Luck) -> (from: Option<int>)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), 0 <= u < threads(),
        ({ let g = syscall_spec(s, core, luck).segments[u]; g.first <= n < g.first + g.count }),
    ensures
        from is None ==> s.segments[u].first <= n < s.segments[u].first + s.segments[u].count,
        from matches Some(x) ==> 0 <= x < threads() && side(x) == side(u) && has_atom(s.caps[x], Atom::Slot(n)),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if s.segments[u].first <= n < s.segments[u].first + s.segments[u].count { return None; }
    lemma_segment_changes(s, core, u, luck);
    if let Request::Equip { thread, slot } = request(s.regs[a]) {
        lemma_whom(s, a, Some(thread));
        lemma_controls(s.caps[a], u as usize);
        if side(a) != side(u) { assert(across(side, a, u)); }
        let c = cap_at(s.caps[a], slot).unwrap();
        assert(s.caps[a][slot as int] == Some(c));
        assert(is_about(c.object, Atom::Slot(n)));
    }
    Some(a)
}

proof fn lemma_segment_changes(s: Abs, core: int, u: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= u < threads(),
    ensures ({
        let a = s.current[core].unwrap() as int;
        let (g, h) = (s.segments[u], syscall_spec(s, core, luck).segments[u]);
        g == h || match request(s.regs[a]) {
            Request::Unequip { thread } => whom(s, a, Some(thread)) == Some(u as usize) && h.first == g.first && h.count <= g.count,
            Request::Equip { thread, slot } => whom(s, a, Some(thread)) == Some(u as usize) && (cap_at(s.caps[a], slot) matches Some(c)
                && (c.object matches Object::Range { of: Kind::Slots, first, count } && h.first == first && h.count <= count)),
            _ => false,
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_lost_segments(s, c.object, some_copies(s, c.object, luck.order)); }
    }
}

proof fn lemma_lost_segments(s: Abs, o: Object, order: Seq<(int, int)>)
    ensures
        lose_all_spec(s, o, order).segments == s.segments, lose_all_spec(s, o, order).spaces == s.spaces, lose_all_spec(s, o, order).homes == s.homes,
        lose_all_spec(s, o, order).priorities == s.priorities, lose_all_spec(s, o, order).fixed == s.fixed, lose_all_spec(s, o, order).closing == s.closing,
    decreases order.len(),
{
    if order.len() > 0 { lemma_lost_segments(s, o, order.drop_last()); }
}

proof fn lemma_spaces_stay_there(s: Abs, core: int, side: Side, t: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), 0 <= t < threads(),
    ensures side(syscall_spec(s, core, luck).spaces[t] as int) == side(t),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    lemma_who_moves(s, core, luck, t);
    assert(side(s.spaces[t] as int) == side(t));
    if after.spaces[t] != s.spaces[t] {
        assert(may_move(s, a, t, after.spaces[t]));
        lemma_mover(s, side, a, t, after.spaces[t]);
    }
}

proof fn lemma_mover(s: Abs, side: Side, a: int, t: int, x: usize)
    requires s.inv(), apart_sides(s, side), 0 <= a < threads(), 0 <= t < threads(), may_move(s, a, t, x),
    ensures side(x as int) == side(t),
{
    lemma_controls(s.caps[a], t as usize);
    if side(a) != side(t) { assert(across(side, a, t)); }
    assert forall|u: usize| u < threads() && #[trigger] may_control(s.caps[a], u) implies side(u as int) == side(a) by {
        lemma_controls(s.caps[a], u);
        if side(u as int) != side(a) { assert(across(side, a, u as int)); }
    }
}

// ------------------------------------------- 3. What looks the same

/// Whether it is running just now, and where, is a matter of time.
pub open spec fn same_state(x: State, y: State) -> bool {
    x == y || (x is Ready || x is Running) && (y is Ready || y is Running)
}

/// Nobody can tell which direction an empty queue has.
pub open spec fn same_endpoint(x: AbsEndpoint, y: AbsEndpoint) -> bool {
    x.waiting == y.waiting && x.pending == y.pending && (x.waiting.len() > 0 ==> x.receivers == y.receivers)
}

/// Is the mark for this the same? (See `is_closing`.)
pub open spec fn same_mark(s: Abs, u: Abs, x: Atom) -> bool {
    let n = match x { Atom::Endpoint(e) => e, Atom::Page(frame) => endpoints() + frame as int / 4096, _ => -1 };
    0 <= n < s.closing.len() ==> s.closing[n] == u.closing[n]
}

/// EVERYTHING ABOUT ONE SIDE IS THE SAME in these two states of the system.
pub open spec fn same_side(s: Abs, u: Abs, side: Side) -> bool {
    &&& s.fixed == u.fixed && s.closing.len() == u.closing.len()
    // All about its threads and their address spaces...
    &&& forall|t: int| 0 <= t < threads() && #[trigger] side(t) ==> {
            &&& s.regs[t] == u.regs[t] && s.caps[t] == u.caps[t] && s.segments[t] == u.segments[t] && s.spaces[t] == u.spaces[t]
            &&& s.priorities[t] == u.priorities[t] && s.stopping[t] == u.stopping[t] && same_state(s.states[t], u.states[t])
            &&& s.maps[t] == u.maps[t] && s.homes[t] == u.homes[t]
        }
    // ...and about the things that it has capabilities for.
    &&& forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(s.caps[t], x) ==> {
            &&& same_mark(s, u, x)
            &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], u.endpoints[e])
        }
}

// ------------------------------------- 4. What the other side does

/// WHAT ONE SIDE DOES MAKES NO DIFFERENCE FOR THE OTHER: a system call by thread `a` of the other side.
pub proof fn theorem_others_make_no_difference(s: Abs, core: int, side: Side, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int),
    ensures same_side(s, syscall_spec(s, core, luck), side),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    lemma_fixed_and_marks(s, core, luck);
    assert forall|t: int| 0 <= t < threads() && #[trigger] side(t) implies {
        &&& s.regs[t] == after.regs[t] && s.caps[t] == after.caps[t] && s.segments[t] == after.segments[t] && s.spaces[t] == after.spaces[t]
        &&& s.priorities[t] == after.priorities[t] && s.stopping[t] == after.stopping[t] && same_state(s.states[t], after.states[t])
        &&& s.maps[t] == after.maps[t] && s.homes[t] == after.homes[t]
    } by { lemma_untouched(s, core, side, t, luck); }
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(s.caps[t], x) implies {
        &&& same_mark(s, after, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], after.endpoints[e])
    } by {
        assert(across(side, t, a));
        lemma_same_mark(s, core, t, x, luck);
        if let Atom::Endpoint(e) = x { lemma_same_queue(s, core, side, t, e as usize, luck); }
    }
}

/// The other side controls no thread of this one, and nothing that such a thread uses.
proof fn lemma_no_power(s: Abs, side: Side, a: int, t: int)
    requires s.inv(), apart_sides(s, side), across(side, a, t),
    ensures
        !may_control(s.caps[a], t as usize), s.spaces[a] != s.spaces[t],
        forall|u: usize| u < threads() && #[trigger] may_control(s.caps[a], u) ==> side(u as int) == side(a) && s.spaces[u as int] != s.spaces[t] && s.spaces[u as int] != t,
        forall|e: usize, b: u64| #[trigger] may_send(s.caps[a], e, b) ==> !has_atom(s.caps[t], Atom::Endpoint(e as int)),
        forall|e: usize| #[trigger] may_receive(s.caps[a], e) ==> !has_atom(s.caps[t], Atom::Endpoint(e as int)),
{
    if may_control(s.caps[a], t as usize) { lemma_controls(s.caps[a], t as usize); }
    assert(side(s.spaces[a] as int) == side(a) && side(s.spaces[t] as int) == side(t));
    assert forall|u: usize| u < threads() && #[trigger] may_control(s.caps[a], u) implies side(u as int) == side(a) && s.spaces[u as int] != s.spaces[t] && s.spaces[u as int] != t by {
        lemma_controls(s.caps[a], u);
        if side(u as int) != side(a) { assert(across(side, a, u as int)); }
        assert(side(s.spaces[u as int] as int) == side(u as int));
    }
    assert forall|e: usize, b: u64| #[trigger] may_send(s.caps[a], e, b) implies !has_atom(s.caps[t], Atom::Endpoint(e as int)) by { lemma_sends(s.caps[a], e, b); }
    assert forall|e: usize| #[trigger] may_receive(s.caps[a], e) implies !has_atom(s.caps[t], Atom::Endpoint(e as int)) by { lemma_receives(s.caps[a], e); }
}

/// Whoever waits at an endpoint has a capability for it.
proof fn lemma_waits_with_atom(s: Abs, t: int, e: int)
    requires s.inv(), 0 <= t < threads(), waits_on(s.states[t], e),
    ensures has_atom(s.caps[t], Atom::Endpoint(e)), 0 <= e < endpoints(),
{
    match s.states[t] {
        State::BlockedSending { endpoint, badge, .. } => { lemma_sends(s.caps[t], endpoint, badge); }
        State::BlockedReceiving { endpoint, .. } => { lemma_receives(s.caps[t], endpoint); }
        _ => {}
    }
}

/// A capability for a page, a range or an endpoint is about something. If two are for the same, then
/// both are about that.
proof fn lemma_shared_atom(c: Cap, d: Cap) -> (x: Atom)
    requires cap_ok(c), cap_ok(d), same_object(c.object, d.object),
    ensures is_about(c.object, x), is_about(d.object, x),
{
    match (c.object, d.object) {
        (Object::Memory { frame: f, pages: p, .. }, Object::Memory { frame: g, pages: q, .. }) => {
            let x = if f <= g { g } else { f };
            assert((f as int - g as int) % 4096 == 0 && (g as int - f as int) % 4096 == 0);
            assert(covers(c.object, x) && covers(d.object, x));
            Atom::Page(x)
        }
        (Object::Range { of, first: f, .. }, Object::Range { first: g, .. }) => {
            let n = if f <= g { g as int } else { f as int };
            match of { Kind::Endpoints => Atom::Endpoint(n), Kind::Threads => Atom::Thread(n), Kind::Slots => Atom::Slot(n) }
        }
        (Object::Endpoint(e), _) => Atom::Endpoint(e as int),
        _ => Atom::Slot(0),
    }
}

proof fn lemma_untouched(s: Abs, core: int, side: Side, t: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int), side(t), 0 <= t < threads(),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& s.regs[t] == after.regs[t] && s.caps[t] == after.caps[t] && s.segments[t] == after.segments[t] && s.spaces[t] == after.spaces[t]
        &&& s.priorities[t] == after.priorities[t] && s.stopping[t] == after.stopping[t] && same_state(s.states[t], after.states[t])
        &&& s.maps[t] == after.maps[t] && s.homes[t] == after.homes[t]
    }),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(across(side, a, t) && across(side, t, a));
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_no_power(s, side, a, t);
    lemma_who_moves(s, core, luck, t);
    theorem_authority_needs_permission(s, core, t, 0, s.caps[a][0].unwrap(), luck);
    lemma_segment_changes(s, core, t, luck);
    lemma_whom_in(s, core);
    if after.homes[t] != s.homes[t] { lemma_moved_in_call(s, core, luck, t); }
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        let own = cap_at(s.caps[a], slot);
        if let Some(c) = own {
            if c.own {
                assert(s.caps[a][slot as int] == Some(c));
                assert forall|v: int, i: int| 0 <= v < threads() && 0 <= i < slots() && side(v) && (#[trigger] s.caps[v][i]) is Some
                    implies !same_object(s.caps[v][i].unwrap().object, c.object) by {
                    let d = s.caps[v][i].unwrap();
                    assert(caps_ok(s.caps[v]) && across(side, v, a));
                    if same_object(d.object, c.object) {
                        let x = lemma_shared_atom(d, c);
                        assert(has_atom(s.caps[v], x) && has_atom(s.caps[a], x));
                    }
                }
                assert(!uses(s, t, c.object)) by {
                    if uses(s, t, c.object) {
                        let (v, i) = choose|v: int, i: int| 0 <= v < threads() && 0 <= i < slots() && (#[trigger] s.caps[v][i]) is Some
                            && same_object(s.caps[v][i].unwrap().object, c.object) && (v == t || s.spaces[v] == s.spaces[t] && c.object is Memory);
                        assert(side(s.spaces[v] as int) == side(v) && side(s.spaces[t] as int) == side(t));
                    }
                }
            }
        }
        if let Some(c) = own {
            if c.own {
                assert forall|i: int| 0 <= i < slots() implies !#[trigger] is_copy(s.caps, t, i, c.object) by { let _ = s.caps[t][i]; }
            }
        }
        theorem_revoke_is_fair(s, core, slot, force, t, luck);
        lemma_maps_after_revoke(s, core, side, t, luck);
    } else {
        theorem_isolation(s, core, t, luck);
        if let State::BlockedReceiving { endpoint, .. } = s.states[t] { lemma_waits_with_atom(s, t, endpoint as int); }
        if let State::BlockedSending { endpoint, .. } = s.states[t] { lemma_waits_with_atom(s, t, endpoint as int); }
        assert(side(s.spaces[a] as int) == side(a));
        lemma_other_spaces(s, core, t, luck);
    }
    lemma_stopping(s, core, t, luck);
}

/// The thread that a call is about is one that the caller controls.
proof fn lemma_whom_in(s: Abs, core: int)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures
        moved_spec(s, core) matches Some(w) ==> may_control(s.caps[s.current[core].unwrap() as int], w),
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Equip { thread, .. } ==>
            whom(s, s.current[core].unwrap() as int, Some(thread)) matches Some(w) ==> may_control(s.caps[s.current[core].unwrap() as int], w),
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Unequip { thread } ==>
            whom(s, s.current[core].unwrap() as int, Some(thread)) matches Some(w) ==> may_control(s.caps[s.current[core].unwrap() as int], w),
{
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Furnish { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Equip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Unequip { thread } => { lemma_whom(s, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_stopping(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), t != s.current[core].unwrap(),
        !may_control(s.caps[s.current[core].unwrap() as int], t as usize),
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Revoke { slot, .. } ==>
            cap_at(s.caps[s.current[core].unwrap() as int], slot) matches Some(c) ==> c.own ==>
                forall|i: int| 0 <= i < slots() ==> !#[trigger] is_copy(s.caps, t, i, c.object),
    ensures syscall_spec(s, core, luck).stopping[t] == s.stopping[t],
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Start { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Stop { thread } => { lemma_rights(s.caps[a], thread); }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { if c.own { lemma_lost_stopping(s, c.object, some_copies(s, c.object, luck.order), t); } }
        }
        _ => {}
    }
}

/// Taking back something that `t` has no copy of leaves it alone.
proof fn lemma_lost_stopping(s: Abs, o: Object, order: Seq<(int, int)>, t: int)
    requires s.inv(), 0 <= t < threads(), forall|i: int| 0 <= i < slots() ==> !#[trigger] is_copy(s.caps, t, i, o),
    ensures lose_all_spec(s, o, order).stopping[t] == s.stopping[t], lose_all_spec(s, o, order).caps[t] == s.caps[t],
    decreases order.len(),
{
    if order.len() > 0 {
        let rest = order.drop_last();
        lemma_lost_stopping(s, o, rest, t);
        lemma_lose_all(s, o, rest);
        let before = lose_all_spec(s, o, rest);
        let (k, i) = order.last();
        if is_copy_at(before, k, i, o) && k == t { assert(is_copy(s.caps, t, i, o)); }
    }
}

proof fn lemma_maps_after_revoke(s: Abs, core: int, side: Side, t: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int), side(t), 0 <= t < threads(),
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures syscall_spec(s, core, luck).maps[t] == s.maps[t],
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(s.caps[a][slot as int] == Some(c));
            let after = lemma_revoke(s, core, slot, c, luck);
            assert forall|v: int, i: int| 0 <= v < threads() && 0 <= i < slots() && s.spaces[v] == t && #[trigger] is_copy(s.caps, v, i, c.object)
                implies s.caps[v][i].unwrap().mapped is None by {
                assert(side(s.spaces[v] as int) == side(v));
                assert(across(side, v, a) && caps_ok(s.caps[v]));
                let d = s.caps[v][i].unwrap();
                let x = lemma_shared_atom(d, c);
                assert(has_atom(s.caps[v], x) && has_atom(s.caps[a], x));
            }
            if is_refused(s, core, c) { assert(after.maps == s.maps); }
        } else { lemma_no_revoke(s, core, luck); }
    }
}

proof fn lemma_no_revoke(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Revoke { slot, .. } && cap_at(s.caps[s.current[core].unwrap() as int], slot) is None,
    ensures syscall_spec(s, core, luck).maps == s.maps,
{
}

/// Which marks a call can change.
proof fn lemma_fixed_and_marks(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures ({
        let (a, after) = (s.current[core].unwrap() as int, syscall_spec(s, core, luck));
        &&& after.fixed == s.fixed && after.closing.len() == s.closing.len()
        &&& forall|n: int| 0 <= n < s.closing.len() && #[trigger] after.closing[n] != s.closing[n] ==> match request(s.regs[a]) {
                Request::Revoke { slot, .. } => cap_at(s.caps[a], slot) matches Some(c) && !(c.object is Range) && n == mark_of(c.object),
                Request::Open { slot, .. } => cap_at(s.caps[a], slot) matches Some(c) && is_spare(c.object) && n == c.object->Range_first,
                _ => false,
            }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_lost_segments(s, c.object, some_copies(s, c.object, luck.order)); }
    }
}

proof fn lemma_same_mark(s: Abs, core: int, t: int, x: Atom, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), has_atom(s.caps[t], x),
        !has_atom(s.caps[s.current[core].unwrap() as int], x),
    ensures same_mark(s, syscall_spec(s, core, luck), x),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_fixed_and_marks(s, core, luck);
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some && is_about(s.caps[t][i].unwrap().object, x);
    let d = s.caps[t][i].unwrap();
    if let Atom::Page(f) = x { assert(f as int % 4096 == 0); }
    match request(s.regs[a]) {
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                assert(s.caps[a][slot as int] == Some(c));
                if let Object::Memory { frame, .. } = c.object { assert(is_about(c.object, Atom::Page(frame))); }
                if let Object::Endpoint(e) = c.object { assert(is_about(c.object, Atom::Endpoint(e as int))); }
            }
        }
        Request::Open { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                assert(s.caps[a][slot as int] == Some(c));
                if is_spare(c.object) { assert(is_about(c.object, Atom::Endpoint(c.object->Range_first as int))); }
            }
        }
        _ => {}
    }
}

/// An endpoint that only this side can use stays as it is.
proof fn lemma_same_queue(s: Abs, core: int, side: Side, t: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int), side(t), 0 <= t < threads(),
        has_atom(s.caps[t], Atom::Endpoint(e as int)),
    ensures syscall_spec(s, core, luck).endpoints[e as int] == s.endpoints[e as int],
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    assert(across(side, t, a) && across(side, a, t));
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_no_power(s, side, a, t);
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some && is_about(s.caps[t][i].unwrap().object, Atom::Endpoint(e as int));
    assert(e < endpoints());
    assert forall|j: int| 0 <= j < slots() && (#[trigger] s.caps[a][j]) is Some implies !is_about(s.caps[a][j].unwrap().object, Atom::Endpoint(e as int)) by {
        if is_about(s.caps[a][j].unwrap().object, Atom::Endpoint(e as int)) { assert(has_atom(s.caps[a], Atom::Endpoint(e as int))); }
    }
    assert forall|u: usize| u < threads() && #[trigger] may_control(s.caps[a], u) implies !waits_on(s.states[u as int], e as int) by {
        if waits_on(s.states[u as int], e as int) {
            lemma_waits_with_atom(s, u as int, e as int);
            assert(across(side, t, u as int));
        }
    }
    if let Request::Receive { slot, .. } = request(s.regs[a]) {
        lemma_receive_queue(s, core, side, t, e, luck);
    } else {
        theorem_endpoints_need_capabilities(s, core, e, luck);
    }
}

/// Whoever has sent the message that the other side receives is on the other side as well. So is the endpoint
/// where it waits then for an answer.
proof fn lemma_receive_queue(s: Abs, core: int, side: Side, t: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int), side(t), 0 <= t < threads(),
        has_atom(s.caps[t], Atom::Endpoint(e as int)), e < endpoints(), request(s.regs[s.current[core].unwrap() as int]) is Receive,
        !may_receive(s.caps[s.current[core].unwrap() as int], e),
    ensures syscall_spec(s, core, luck).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    if let Request::Receive { slot, into } = request(s.regs[a]) {
        lemma_rights(s.caps[a], slot);
        if let Some(f) = receive_right(s.caps[a], slot) {
            let ep = s.endpoints[f as int];
            if ep.waiting.len() > 0 && !ep.receivers {
                let b = ep.waiting[0] as int;
                assert(ep.waiting.contains(ep.waiting[0]));
                assert(waits_on(s.states[b], f as int));
                lemma_waits_with_atom(s, b, f as int);
                lemma_receives(s.caps[a], f);
                if side(b) { assert(across(side, b, a)); }
                assert(across(side, t, b));
                lemma_receive_effect(s, core, e, f, into, luck);
            }
        }
    }
}

proof fn lemma_receive_effect(s: Abs, core: int, e: usize, f: usize, into: Option<u64>, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, e < endpoints(), f < endpoints(), e != f,
        request(s.regs[s.current[core].unwrap() as int]) matches Request::Receive { slot, into: i } && i == into
            && receive_right(s.caps[s.current[core].unwrap() as int], slot) == Some(f),
        s.endpoints[f as int].waiting.len() > 0, !s.endpoints[f as int].receivers,
        // Whoever has sent it cannot receive at `e`.
        !has_atom(s.caps[s.endpoints[f as int].waiting[0] as int], Atom::Endpoint(e as int)),
        s.endpoints[f as int].waiting[0] < threads(), s.endpoints[f as int].waiting[0] != s.current[core].unwrap(),
    ensures syscall_spec(s, core, luck).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    let b = s.endpoints[f as int].waiting[0] as int;
    if let Some(into) = into_spec(s.segments[a], into) {
        if s.endpoints[f as int].pending == 0 {
            let m = moved(s, b, s.states[b]->BlockedSending_pass, a, into);
            let taken = transfer_spec(message_spec(result_spec(s, core, OK), a as usize, message(s.regs[b]), s.states[b]->BlockedSending_badge, m is Some), b, a, m);
            assert(taken.states == s.states && taken.endpoints == s.endpoints);
            assert(caps_ok(s.caps[b]));
            if let Some(r) = s.states[b]->BlockedSending_reply {
                if receive_right(taken.caps[b], s.states[b]->BlockedSending_reply_slot) == Some(r) && r == e {
                    let k = s.states[b]->BlockedSending_reply_slot as int;
                    assert(taken.caps[b][k] is Some && taken.caps[b][k].unwrap().object == Object::Endpoint(e));
                    assert(s.caps[b][k] is Some && s.caps[b][k].unwrap().object == Object::Endpoint(e));
                    assert(is_about(s.caps[b][k].unwrap().object, Atom::Endpoint(e as int)));
                }
            }
        }
    }
}

// --------------------------------- 5. The same call in both states

/// Does somebody on this side have a capability for this?
pub open spec fn is_held(s: Abs, side: Side, x: Atom) -> bool { exists|t: int| 0 <= t < threads() && #[trigger] side(t) && has_atom(s.caps[t], x) }

/// Thread `a` of this side makes the same system call in two states that look the same for its side, on core
/// `c` or `d`. (`luck` is the same: whether there is room for page tables, and which copies are taken back
/// first. If it asks whether a thread has stopped, then that is a question about time.)
pub open spec fn both_call(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck) -> bool {
    &&& s.inv() && u.inv() && apart_sides(s, side) && apart_sides(u, side) && same_side(s, u, side)
    &&& 0 <= c < cores() && 0 <= d < cores() && s.current[c] == Some(a) && u.current[d] == Some(a) && a < threads() && side(a as int)
    &&& request(s.regs[a as int]) matches Request::Revoke { slot, .. } ==> cap_at(s.caps[a as int], slot) matches Some(c) ==>
            is_lent(s.caps, c.object) ==> luck.order.len() > 0 && is_copy_at(s, luck.order[0].0, luck.order[0].1, c.object)
    &&& request(s.regs[a as int]) matches Request::Stop { thread } ==> thread_right(s.caps[a as int], thread) matches Some(t) ==>
            (s.states[t as int] is Running) == (u.states[t as int] is Running)
}

/// All about the threads of this side, and about what it had before the call.
pub open spec fn both_same(before: Abs, s: Abs, u: Abs, side: Side) -> bool {
    &&& s.fixed == u.fixed && s.closing.len() == u.closing.len()
    &&& forall|t: int| 0 <= t < threads() && #[trigger] side(t) ==> {
            &&& s.regs[t] == u.regs[t] && s.caps[t] == u.caps[t] && s.segments[t] == u.segments[t] && s.spaces[t] == u.spaces[t]
            &&& s.priorities[t] == u.priorities[t] && s.stopping[t] == u.stopping[t] && same_state(s.states[t], u.states[t])
            &&& s.maps[t] == u.maps[t] && s.homes[t] == u.homes[t]
        }
    &&& forall|x: Atom| #[trigger] is_held(before, side, x) ==> {
            &&& same_mark(s, u, x)
            &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], u.endpoints[e])
        }
}

/// WHAT OUR SIDE DOES GIVES THE SAME RESULT, whatever the other side has done before.
pub proof fn theorem_same_call(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), syscall_spec(s, c, luck).inv(),
    ensures same_side(syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(syscall_spec);
    let after = syscall_spec(s, c, luck);
    match request(s.regs[a as int]) {
        Request::Send { .. } | Request::Signal { .. } => { lemma_both_send(s, u, c, d, a, side, luck); }
        Request::Call { .. } => { lemma_both_call(s, u, c, d, a, side, luck); }
        Request::Receive { .. } => { lemma_both_receive(s, u, c, d, a, side, luck); }
        Request::Exit => { lemma_both_exit(s, u, c, d, a, side, luck); }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => { lemma_both_pages(s, u, c, d, a, side, luck); }
        Request::Give { .. } => { lemma_both_give(s, u, c, d, a, side, luck); }
        Request::Take { .. } => { lemma_both_take(s, u, c, d, a, side, luck); }
        Request::Split { .. } | Request::Merge { .. } => { lemma_both_cut(s, u, c, d, a, side, luck); }
        Request::Open { .. } | Request::Close { .. } => { lemma_both_open(s, u, c, d, a, side, luck); }
        Request::Start { .. } => { lemma_both_start(s, u, c, d, a, side, luck); }
        Request::Stop { .. } => { lemma_both_stop(s, u, c, d, a, side, luck); }
        Request::Furnish { .. } | Request::Strip { .. } => {
            if request(s.regs[a as int]) is Furnish { lemma_both_furnish_furnish(s, u, c, d, a, side, luck); } else { lemma_both_furnish_strip(s, u, c, d, a, side, luck); }
        }
        Request::Equip { .. } => { lemma_both_equip(s, u, c, d, a, side, luck); }
        Request::Unequip { .. } | Request::Join { .. } => {
            if request(s.regs[a as int]) is Unequip { lemma_both_unequip_unequip(s, u, c, d, a, side, luck); } else { lemma_both_unequip_join(s, u, c, d, a, side, luck); }
        }
        Request::Revoke { .. } => { lemma_both_revoke(s, u, c, d, a, side, luck); }
        _ => { lemma_both_others(s, u, c, d, a, side, luck); }
    }
    let other = syscall_spec(u, d, luck);
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(after.caps[t], x) implies {
        &&& same_mark(after, other, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(after.endpoints[e], other.endpoints[e])
    } by {
        let from = lemma_atoms_stay(s, c, side, t, x, luck);
        assert(is_held(s, side, x));
    }
}

proof fn lemma_all_held(s: Abs, side: Side)
    ensures forall|t: int, i: int, x: Atom| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        && #[trigger] is_about(s.caps[t][i].unwrap().object, x) ==> is_held(s, side, x),
{
    assert forall|t: int, i: int, x: Atom| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        && #[trigger] is_about(s.caps[t][i].unwrap().object, x) implies is_held(s, side, x) by { assert(has_atom(s.caps[t], x)); }
}

/// Whoever waits at an endpoint of our side is on our side.
proof fn lemma_partners(s: Abs, side: Side)
    requires s.inv(), apart_sides(s, side),
    ensures
        forall|e: int, t: int| 0 <= e < endpoints() && 0 <= t < threads() && #[trigger] waits_on(s.states[t], e) && #[trigger] is_held(s, side, Atom::Endpoint(e)) ==> side(t),
        forall|e: int| 0 <= e < endpoints() && is_held(s, side, Atom::Endpoint(e)) && (#[trigger] s.endpoints[e]).waiting.len() > 0 ==> {
            let b = s.endpoints[e].waiting[0] as int;
            &&& 0 <= b < threads() && side(b) && waits_on(s.states[b], e) && caps_ok(s.caps[b])
            &&& s.endpoints[e].receivers == s.states[b] is BlockedReceiving
        },
{
    assert forall|e: int, t: int| 0 <= e < endpoints() && 0 <= t < threads() && #[trigger] waits_on(s.states[t], e) && #[trigger] is_held(s, side, Atom::Endpoint(e)) implies side(t) by {
        lemma_waits_with_atom(s, t, e);
        let v = choose|v: int| 0 <= v < threads() && #[trigger] side(v) && has_atom(s.caps[v], Atom::Endpoint(e));
        if !side(t) { assert(across(side, v, t)); }
    }
    assert forall|e: int| 0 <= e < endpoints() && is_held(s, side, Atom::Endpoint(e)) && (#[trigger] s.endpoints[e]).waiting.len() > 0 implies {
        let b = s.endpoints[e].waiting[0] as int;
        &&& 0 <= b < threads() && side(b) && waits_on(s.states[b], e) && caps_ok(s.caps[b])
        &&& s.endpoints[e].receivers == s.states[b] is BlockedReceiving
    } by { assert(s.endpoints[e].waiting.contains(s.endpoints[e].waiting[0])); }
}

/// A thread that a call names is on our side.
proof fn lemma_named(s: Abs, u: Abs, side: Side, a: usize, target: Option<u64>)
    requires s.inv(), u.inv(), apart_sides(s, side), same_side(s, u, side), a < threads(), side(a as int),
    ensures
        whom(s, a as int, target) == whom(u, a as int, target),
        whom(s, a as int, target) matches Some(t) ==> t < threads() && side(t as int) && caps_ok(s.caps[t as int]) && side(s.spaces[t as int] as int),
        target matches Some(who) ==> thread_right(s.caps[a as int], who) matches Some(t) ==> t < threads() && side(t as int) && side(s.spaces[t as int] as int) && caps_ok(s.caps[t as int]),
        side(s.spaces[a as int] as int),
{
    let caps = s.caps[a as int];
    assert(caps_ok(caps));
    if let Some(who) = target {
        lemma_thread_right(s, a as int, who);
        if let Some(t) = thread_right(caps, who) {
            lemma_rights(caps, who);
            lemma_controls(caps, t);
            if !side(t as int) { assert(across(side, a as int, t as int)); }
        }
    }
}

/// The two states are alike for our side. (`before`: who had what before the call.)
pub open spec fn alike(before: Abs, s: Abs, u: Abs, side: Side) -> bool { both_same(before, s, u, side) && has_shape(s) && has_shape(u) }

pub open spec fn has_shape(s: Abs) -> bool {
    &&& s.states.len() == threads() && s.regs.len() == threads() && s.caps.len() == threads() && s.stopping.len() == threads() && s.spaces.len() == threads()
    &&& s.endpoints.len() == endpoints() && s.segments.len() == threads() && s.priorities.len() == threads() && s.homes.len() == threads()
    &&& forall|t: int| 0 <= t < threads() ==> (#[trigger] s.caps[t]).len() == slots()
    &&& forall|x: int| 0 <= x < threads() ==> #[trigger] s.maps.contains_key(x)
}

proof fn lemma_start_alike(s: Abs, u: Abs, side: Side)
    requires s.inv(), u.inv(), same_side(s, u, side),
    ensures alike(s, s, u, side),
{
    assert forall|x: Atom| #[trigger] is_held(s, side, x) implies {
        &&& same_mark(s, u, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], u.endpoints[e])
    } by {
        let t = choose|t: int| 0 <= t < threads() && #[trigger] side(t) && has_atom(s.caps[t], x);
        assert(has_atom(s.caps[t], x));
    }
}

proof fn lemma_result_alike(b: Abs, s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, v: u64)
    requires alike(b, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(),
    ensures
        alike(b, result_spec(s, c, v), result_spec(u, d, v), side),
        result_spec(s, c, v) == (Abs { regs: result_spec(s, c, v).regs, ..s }), result_spec(u, d, v) == (Abs { regs: result_spec(u, d, v).regs, ..u }),
        forall|t: int| t != a ==> #[trigger] result_spec(s, c, v).regs[t] == s.regs[t],
{
}

proof fn lemma_message_alike(b: Abs, s: Abs, u: Abs, side: Side, t: usize, msg: u64, badge: u64, gift: bool)
    requires alike(b, s, u, side), side(t as int), t < threads(),
    ensures alike(b, message_spec(s, t, msg, badge, gift), message_spec(u, t, msg, badge, gift), side),
        message_spec(s, t, msg, badge, gift) == (Abs { regs: message_spec(s, t, msg, badge, gift).regs, ..s }),
        message_spec(u, t, msg, badge, gift) == (Abs { regs: message_spec(u, t, msg, badge, gift).regs, ..u }),
{
}

proof fn lemma_wake_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int)
    requires
        alike(b, s, u, side), is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0,
        0 <= s.endpoints[e].waiting[0] < threads(), side(s.endpoints[e].waiting[0] as int),
    ensures
        alike(b, wake_spec(s, e), wake_spec(u, e), side), wake_spec(s, e).caps == s.caps, wake_spec(u, e).caps == u.caps,
        wake_spec(s, e).current == s.current, wake_spec(u, e).current == u.current, wake_spec(s, e).regs == s.regs, wake_spec(u, e).regs == u.regs,
{
}

proof fn lemma_block_alike(b: Abs, s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, e: int, state: State)
    requires
        alike(b, s, u, side), is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(),
    ensures alike(b, block_spec(s, c, e, state), block_spec(u, d, e, state), side),
{
}

proof fn lemma_pending_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int, bits: u64)
    requires alike(b, s, u, side), is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(),
    ensures alike(b, pending_spec(s, e, bits), pending_spec(u, e, bits), side),
{
}

proof fn lemma_fail_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, v: u64)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(),
    ensures alike(b, fail_spec(s, t, v), fail_spec(u, t, v), side),
{
}

/// Something goes from one thread of our side to another. The same thing, if both have what they had.
proof fn lemma_transfer_alike(b: Abs, s: Abs, u: Abs, side: Side, x: int, y: int, m: Option<Move>)
    requires alike(b, s, u, side), side(x), side(y), 0 <= x < threads(), 0 <= y < threads(),
    ensures
        alike(b, transfer_spec(s, x, y, m), transfer_spec(u, x, y, m), side),
        transfer_spec(s, x, y, m) == (Abs { caps: transfer_spec(s, x, y, m).caps, ..s }), transfer_spec(u, x, y, m) == (Abs { caps: transfer_spec(u, x, y, m).caps, ..u }),
{
}

proof fn lemma_moved_alike(b: Abs, s: Abs, u: Abs, side: Side, x: int, pass: Option<Pass>, y: int, into: Option<usize>)
    requires alike(b, s, u, side), side(x), side(y), 0 <= x < threads(), 0 <= y < threads(), s.caps == b.caps, caps_ok(b.caps[x]),
    ensures moved(s, x, pass, y, into) == moved(u, x, pass, y, into),
{
    if let Some(p) = pass {
        if let Some(c) = cap_at(s.caps[x], p.slot) {
            assert(b.caps[x][p.slot as int] == Some(c));
            lemma_marks_alike(b, s, u, side, x, p.slot as int);
        }
    }
}

/// Is it being taken back? The same in both, for all that our side had.
proof fn lemma_marks_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(), 0 <= i < slots(), b.caps[t][i] is Some, caps_ok(b.caps[t]),
    ensures is_closing(s, b.caps[t][i].unwrap().object) == is_closing(u, b.caps[t][i].unwrap().object),
{
    let o = b.caps[t][i].unwrap().object;
    match o {
        Object::Endpoint(e) => { assert(is_about(o, Atom::Endpoint(e as int)) && has_atom(b.caps[t], Atom::Endpoint(e as int)) && is_held(b, side, Atom::Endpoint(e as int))); }
        Object::Memory { frame, .. } => { assert(is_about(o, Atom::Page(frame)) && has_atom(b.caps[t], Atom::Page(frame)) && is_held(b, side, Atom::Page(frame))); }
        _ => {}
    }
}

/// The first thread waiting to receive gets a message, from a thread of our side or from nobody.
proof fn lemma_arrive_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int, msg: u64, badge: u64, a: int, pass: Option<Pass>)
    requires
        alike(b, s, u, side), s.caps == b.caps, forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] b.caps[t]),
        is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0,
        0 <= s.endpoints[e].waiting[0] < threads(), side(s.endpoints[e].waiting[0] as int),
        s.states[s.endpoints[e].waiting[0] as int] is BlockedReceiving, pass is Some ==> 0 <= a < threads() && side(a),
    ensures
        alike(b, arrive_spec(s, e, msg, badge, a, pass), arrive_spec(u, e, msg, badge, a, pass), side),
        arrive_spec(s, e, msg, badge, a, pass).current == s.current, arrive_spec(u, e, msg, badge, a, pass).current == u.current,
{
    hide(wake_spec); hide(message_spec); hide(moved); hide(transfer_spec); hide(both_same);
    let t = s.endpoints[e].waiting[0];
    lemma_waiting_alike(b, s, u, side, e);
    let into = s.states[t as int]->BlockedReceiving_into;
    if pass is Some { lemma_moved_alike(b, s, u, side, a, pass, t as int, into); } else { reveal(moved); }
    let m = moved(s, a, pass, t as int, into);
    lemma_message_alike(b, s, u, side, t, msg, badge, m is Some);
    let (x, y) = (message_spec(s, t, msg, badge, m is Some), message_spec(u, t, msg, badge, m is Some));
    lemma_wake_alike(b, x, y, side, e);
    if m is Some { lemma_transfer_alike(b, wake_spec(x, e), wake_spec(y, e), side, a, t as int, m); } else { reveal(transfer_spec); }
}

proof fn lemma_waiting_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int)
    requires alike(b, s, u, side), is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(),
    ensures same_endpoint(s.endpoints[e], u.endpoints[e]),
        s.endpoints[e].waiting.len() > 0 && 0 <= s.endpoints[e].waiting[0] < threads() && side(s.endpoints[e].waiting[0] as int) ==>
            same_state(s.states[s.endpoints[e].waiting[0] as int], u.states[s.endpoints[e].waiting[0] as int]),
{
}

proof fn lemma_signal_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int, bits: u64)
    requires
        alike(b, s, u, side), s.caps == b.caps, forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] b.caps[t]),
        is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(),
        s.endpoints[e].waiting.len() > 0 && s.endpoints[e].receivers ==> 0 <= s.endpoints[e].waiting[0] < threads() && side(s.endpoints[e].waiting[0] as int)
            && s.states[s.endpoints[e].waiting[0] as int] is BlockedReceiving,
    ensures alike(b, signal_spec(s, e, bits), signal_spec(u, e, bits), side),
{
    hide(arrive_spec); hide(pending_spec); hide(both_same);
    lemma_waiting_alike(b, s, u, side, e);
    if s.endpoints[e].waiting.len() > 0 && s.endpoints[e].receivers { lemma_arrive_alike(b, s, u, side, e, bits, NEWS_BADGE, 0, None); }
    else { lemma_pending_alike(b, s, u, side, e, s.endpoints[e].pending | bits); }
}

proof fn lemma_send_alike(b: Abs, s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool)
    requires
        alike(b, s, u, side), s.caps == b.caps, forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] b.caps[t]),
        s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(),
        is_held(b, side, Atom::Endpoint(e as int)), e < endpoints(),
        s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers ==> 0 <= s.endpoints[e as int].waiting[0] < threads()
            && side(s.endpoints[e as int].waiting[0] as int) && s.states[s.endpoints[e as int].waiting[0] as int] is BlockedReceiving,
    ensures alike(b, send_spec(s, c, e, badge, msg, pass, wait), send_spec(u, d, e, badge, msg, pass, wait), side),
        s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers ==>
            send_spec(s, c, e, badge, msg, pass, wait).current == s.current && send_spec(u, d, e, badge, msg, pass, wait).current == u.current,
{
    hide(arrive_spec); hide(block_spec); hide(result_spec); hide(both_same);
    lemma_waiting_alike(b, s, u, side, e as int);
    if s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers {
        lemma_result_alike(b, s, u, side, c, d, a, OK);
        lemma_arrive_alike(b, result_spec(s, c, OK), result_spec(u, d, OK), side, e as int, msg, badge, a as int, pass);
    } else if wait {
        lemma_result_alike(b, s, u, side, c, d, a, OK);
        lemma_block_alike(b, result_spec(s, c, OK), result_spec(u, d, OK), side, c, d, a, e as int, State::BlockedSending { endpoint: e, badge, pass, reply: None, into: None, reply_slot: 0 });
    } else {
        lemma_result_alike(b, s, u, side, c, d, a, WOULD_BLOCK);
    }
}

/// The first sender's message has been taken.
proof fn lemma_release_alike(b: Abs, s: Abs, u: Abs, side: Side, e: int)
    requires
        alike(b, s, u, side), is_held(b, side, Atom::Endpoint(e)), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0,
        0 <= s.endpoints[e].waiting[0] < threads(), side(s.endpoints[e].waiting[0] as int), s.states[s.endpoints[e].waiting[0] as int] is BlockedSending,
        // If it can receive its answer now, then it had that right before.
        s.states[s.endpoints[e].waiting[0] as int]->BlockedSending_reply matches Some(r) ==> r < endpoints()
            && (receive_right(s.caps[s.endpoints[e].waiting[0] as int], s.states[s.endpoints[e].waiting[0] as int]->BlockedSending_reply_slot) == Some(r) ==> is_held(b, side, Atom::Endpoint(r as int))),
    ensures alike(b, release_spec(s, e), release_spec(u, e), side),
{
    let t = s.endpoints[e].waiting[0] as int;
    assert(s.states[t] == u.states[t] && s.caps[t] == u.caps[t]);
    lemma_wake_alike(b, s, u, side, e);
    lemma_fail_alike(b, wake_spec(s, e), wake_spec(u, e), side, t, REVOKED);
    lemma_fail_alike(b, wake_spec(s, e), wake_spec(u, e), side, t, REPLY_BUSY);
}

proof fn lemma_both_send(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Send { .. } | Request::Signal { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(send_spec);
    hide(signal_spec);
    hide(result_spec);
    hide(check_pass);
    hide(both_same);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_partners(s, side);
    match request(s.regs[me]) {
        Request::Send { slot, msg, wait, pass } => {
            lemma_rights(caps, slot);
            if let Some((e, badge)) = send_right(caps, slot) {
                assert(is_about(caps[slot as int].unwrap().object, Atom::Endpoint(e as int)));
                if check_pass(caps, pass) == OK { lemma_send_alike(s, s, u, side, c, d, a, e, badge, msg, pass, wait); }
                else { lemma_result_alike(s, s, u, side, c, d, a, check_pass(caps, pass)); }
            } else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
        }
        Request::Signal { slot } => {
            lemma_rights(caps, slot);
            if let Some((e, badge)) = send_right(caps, slot) {
                assert(is_about(caps[slot as int].unwrap().object, Atom::Endpoint(e as int)));
                lemma_result_alike(s, s, u, side, c, d, a, OK);
                lemma_signal_alike(s, result_spec(s, c, OK), result_spec(u, d, OK), side, e as int, bit_of(badge));
            } else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
        }
        _ => {}
    }
}

proof fn lemma_both_call(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Call { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(call_spec);
    hide(result_spec);
    hide(check_pass);
    hide(both_same);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_partners(s, side);
    if let Request::Call { slot, msg, reply_slot, pass, into } = request(s.regs[me]) {
        lemma_rights(caps, slot);
        lemma_rights(caps, reply_slot);
        if let (Some((e, badge)), Some(r), Some(into)) = (send_right(caps, slot), receive_right(caps, reply_slot), into_spec(s.segments[me], into)) {
            assert(is_about(caps[slot as int].unwrap().object, Atom::Endpoint(e as int)));
            assert(is_about(caps[reply_slot as int].unwrap().object, Atom::Endpoint(r as int)));
            if check_pass(caps, pass) == OK { lemma_call_alike(s, u, side, c, d, a, e, badge, msg, pass, r, reply_slot, into); }
            else { lemma_result_alike(s, s, u, side, c, d, a, check_pass(caps, pass)); }
        } else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
    }
}

proof fn lemma_call_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>, r: usize, reply_slot: u64, into: Option<usize>)
    requires
        s.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(),
        is_held(s, side, Atom::Endpoint(e as int)), e < endpoints(), is_held(s, side, Atom::Endpoint(r as int)), r < endpoints(),
        s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers ==> 0 <= s.endpoints[e as int].waiting[0] < threads()
            && side(s.endpoints[e as int].waiting[0] as int) && s.states[s.endpoints[e as int].waiting[0] as int] is BlockedReceiving,
    ensures alike(s, call_spec(s, c, e, badge, msg, pass, r, reply_slot, into), call_spec(u, d, e, badge, msg, pass, r, reply_slot, into), side),
{
    hide(send_spec); hide(block_spec); hide(result_spec); hide(both_same);
    lemma_waiting_alike(s, s, u, side, e as int);
    if s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers {
        lemma_send_alike(s, s, u, side, c, d, a, e, badge, msg, pass, true);
        let (x, y) = (send_spec(s, c, e, badge, msg, pass, true), send_spec(u, d, e, badge, msg, pass, true));
        lemma_waiting_alike(s, x, y, side, r as int);
        lemma_result_alike(s, x, y, side, c, d, a, REPLY_BUSY);
        lemma_block_alike(s, x, y, side, c, d, a, r as int, State::BlockedReceiving { endpoint: r, into });
    } else {
        lemma_result_alike(s, s, u, side, c, d, a, OK);
        lemma_block_alike(s, result_spec(s, c, OK), result_spec(u, d, OK), side, c, d, a, e as int, State::BlockedSending { endpoint: e, badge, pass, reply: Some(r), into, reply_slot });
    }
}

proof fn lemma_both_receive(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Receive { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(receive_spec);
    hide(result_spec);
    hide(both_same);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_partners(s, side);
    if let Request::Receive { slot, into } = request(s.regs[me]) {
        lemma_rights(caps, slot);
        if let (Some(e), Some(into)) = (receive_right(caps, slot), into_spec(s.segments[me], into)) {
            assert(is_about(caps[slot as int].unwrap().object, Atom::Endpoint(e as int)));
            lemma_receive_alike(s, u, side, c, d, a, e, into);
        } else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
    }
}

proof fn lemma_receive_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, e: usize, into: Option<usize>)
    requires
        s.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(), s.states[a as int] is Running,
        is_held(s, side, Atom::Endpoint(e as int)), e < endpoints(),
        s.endpoints[e as int].waiting.len() > 0 ==> 0 <= s.endpoints[e as int].waiting[0] < threads() && side(s.endpoints[e as int].waiting[0] as int)
            && waits_on(s.states[s.endpoints[e as int].waiting[0] as int], e as int) && s.endpoints[e as int].receivers == s.states[s.endpoints[e as int].waiting[0] as int] is BlockedReceiving,
    ensures alike(s, receive_spec(s, c, e, into), receive_spec(u, d, e, into), side),
{
    hide(release_spec); hide(block_spec); hide(result_spec); hide(message_spec); hide(transfer_spec); hide(moved); hide(pending_spec); hide(both_same);
    lemma_waiting_alike(s, s, u, side, e as int);
    lemma_result_alike(s, s, u, side, c, d, a, OK);
    let (x, y) = (result_spec(s, c, OK), result_spec(u, d, OK));
    let ep = s.endpoints[e as int];
    if ep.pending != 0 {
        lemma_message_alike(s, x, y, side, a, ep.pending, NEWS_BADGE, false);
        lemma_pending_alike(s, message_spec(x, a, ep.pending, NEWS_BADGE, false), message_spec(y, a, ep.pending, NEWS_BADGE, false), side, e as int, 0);
    } else if ep.waiting.len() > 0 && !ep.receivers {
        let b = ep.waiting[0] as int;
        lemma_same_sender(s, u, side, b);
        let pass = s.states[b]->BlockedSending_pass;
        lemma_moved_alike(s, s, u, side, b, pass, a as int, into);
        let m = moved(s, b, pass, a as int, into);
        let (msg, badge) = (message(s.regs[b]), s.states[b]->BlockedSending_badge);
        lemma_message_alike(s, x, y, side, a, msg, badge, m is Some);
        let (x2, y2) = (message_spec(x, a, msg, badge, m is Some), message_spec(y, a, msg, badge, m is Some));
        lemma_transfer_alike(s, x2, y2, side, b, a as int, m);
        let (x3, y3) = (transfer_spec(x2, b, a as int, m), transfer_spec(y2, b, a as int, m));
        lemma_reply_held(s, side, b, pass, a as int, into, x2);
        lemma_release_alike(s, x3, y3, side, e as int);
    } else {
        lemma_block_alike(s, x, y, side, c, d, a, e as int, State::BlockedReceiving { endpoint: e, into });
    }
}

proof fn lemma_same_sender(s: Abs, u: Abs, side: Side, b: int)
    requires alike(s, s, u, side), 0 <= b < threads(), side(b), s.states[b] is BlockedSending,
    ensures s.states[b] == u.states[b] && s.regs[b] == u.regs[b] && s.caps[b] == u.caps[b],
{
}

/// If the sender may still receive its answer after passing something on, then it had that right before.
proof fn lemma_reply_held(s: Abs, side: Side, b: int, pass: Option<Pass>, a: int, into: Option<usize>, x: Abs)
    requires s.inv(), 0 <= b < threads(), side(b), 0 <= a < threads(), a != b, s.states[b] is BlockedSending, x.caps == s.caps,
    ensures s.states[b]->BlockedSending_reply matches Some(r) ==> r < endpoints()
        && (receive_right(transfer_spec(x, b, a, moved(s, b, pass, a, into)).caps[b], s.states[b]->BlockedSending_reply_slot) == Some(r) ==> is_held(s, side, Atom::Endpoint(r as int))),
{
    assert(caps_ok(s.caps[b]));
    if let Some(r) = s.states[b]->BlockedSending_reply {
        let k = s.states[b]->BlockedSending_reply_slot;
        let after = transfer_spec(x, b, a, moved(s, b, pass, a, into)).caps[b];
        if receive_right(after, k) == Some(r) {
            assert(s.caps[b][k as int] is Some && s.caps[b][k as int].unwrap().object == Object::Endpoint(r));
            assert(is_about(s.caps[b][k as int].unwrap().object, Atom::Endpoint(r as int)));
            assert(has_atom(s.caps[b], Atom::Endpoint(r as int)));
        }
    }
}

proof fn lemma_both_exit(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Exit => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(signal_spec);
    hide(both_same);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_partners(s, side);
    lemma_rights(caps, LAST_WORDS as u64);
    let end = |s: Abs, c: int| Abs { states: s.states.update(me, State::Inactive), current: s.current.update(c, None), stopping: s.stopping.update(me, false), ..s };
    let (x, y) = (end(s, c), end(u, d));
    lemma_ended_alike(s, u, side, c, d, me, State::Inactive);
    if let Some((e, badge)) = send_right(caps, LAST_WORDS as u64) {
        assert(is_about(caps[LAST_WORDS as int].unwrap().object, Atom::Endpoint(e as int)));
        if s.endpoints[e as int].waiting.len() > 0 { assert(s.endpoints[e as int].waiting[0] != a) by { assert(s.states[me] is Running); } }
        lemma_signal_alike(s, x, y, side, e as int, bit_of(badge));
    }
}

proof fn lemma_ended_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: int, state: State)
    requires alike(s, s, u, side), 0 <= a < threads(), side(a),
    ensures alike(s,
        Abs { states: s.states.update(a, state), current: s.current.update(c, None), stopping: s.stopping.update(a, false), ..s },
        Abs { states: u.states.update(a, state), current: u.current.update(d, None), stopping: u.stopping.update(a, false), ..u }, side),
{
}

/// A slot changes, and what is mapped with it. `t` is a thread of our side.
proof fn lemma_replace_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, new: Option<Cap>)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(), 0 <= i < slots(), side(s.spaces[t] as int), s.spaces[t] < threads(),
    ensures alike(b, replace_spec(s, t, i, new), replace_spec(u, t, i, new), side),
{
}

proof fn lemma_place_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, c: Cap, page: int, code: bool)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(), 0 <= i < slots(), side(s.spaces[t] as int), s.spaces[t] < threads(),
    ensures alike(b, place_spec(s, t, i, c, page, code), place_spec(u, t, i, c, page, code), side), place_spec(s, t, i, c, page, code).current == s.current, place_spec(u, t, i, c, page, code).current == u.current,
{
}

proof fn lemma_set_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, new: Option<Cap>)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(), 0 <= i < slots(),
    ensures alike(b, set_spec(s, t, i, new), set_spec(u, t, i, new), side), set_spec(s, t, i, new).current == s.current, set_spec(u, t, i, new).current == u.current,
{
}

proof fn lemma_both_pages(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(map_spec);
    hide(unmap_spec);
    hide(drop_spec);
    hide(result_spec);
    hide(both_same);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    match request(s.regs[me]) {
        Request::Map { target, slot, address, write, live, exec } => {
            lemma_named(s, u, side, a, target);
            if let Some(t) = whom(s, me, target) { lemma_map_alike(s, u, side, c, d, a, t as int, slot, address, write, live, exec, luck); }
            else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
        }
        Request::Unmap { target, slot } => {
            lemma_named(s, u, side, a, target);
            if let Some(t) = whom(s, me, target) { lemma_unmap_alike(s, u, side, c, d, a, t as int, slot); }
            else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
        }
        Request::Drop { target, slot } => {
            lemma_named(s, u, side, a, target);
            if let Some(t) = whom(s, me, target) { lemma_unmap_alike(s, u, side, c, d, a, t as int, slot); }
            else { lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY); }
        }
        _ => {}
    }
}

proof fn lemma_map_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, t: int, slot: u64, address: u64, write: bool, live: bool, exec: bool, luck: Luck)
    requires
        s.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(), side(t), 0 <= t < threads(), side(s.spaces[t] as int),
    ensures alike(s, map_spec(s, c, t, slot, address, write, live, exec, luck), map_spec(u, d, t, slot, address, write, live, exec, luck), side),
{
    hide(place_spec); hide(result_spec); hide(is_free); hide(is_good_place);
    let space = s.spaces[t] as int;
    assert(s.caps[t] == u.caps[t] && s.spaces[t] == u.spaces[t] && s.maps[space] == u.maps[space] && s.homes[space] == u.homes[space]);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    lemma_result_alike(s, s, u, side, c, d, a, CANNOT_MAP);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    if let Some(k) = cap_at(s.caps[t], slot) {
        let page = address as int / 4096 - WINDOW;
        lemma_place_alike(s, s, u, side, t, slot as int, k, page, exec);
        lemma_result_alike(s, place_spec(s, t, slot as int, k, page, exec), place_spec(u, t, slot as int, k, page, exec), side, c, d, a, OK);
    }
}

proof fn lemma_unmap_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, t: int, slot: u64)
    requires
        s.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(), side(t), 0 <= t < threads(), side(s.spaces[t] as int),
    ensures
        alike(s, unmap_spec(s, c, t, slot), unmap_spec(u, d, t, slot), side),
        alike(s, drop_spec(s, c, t, slot), drop_spec(u, d, t, slot), side),
{
    hide(replace_spec); hide(result_spec);
    assert(s.caps[t] == u.caps[t] && s.spaces[t] == u.spaces[t]);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    lemma_result_alike(s, s, u, side, c, d, a, CANNOT_MAP);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, OK);
    if let Some(k) = cap_at(s.caps[t], slot) {
        lemma_replace_alike(s, result_spec(s, c, OK), result_spec(u, d, OK), side, t, slot as int, Some(Cap { mapped: None, ..k }));
        lemma_replace_alike(s, result_spec(s, c, OK), result_spec(u, d, OK), side, t, slot as int, None);
    }
}

proof fn lemma_hand_over_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, x: int, pass: Option<Pass>, y: int, into: Option<usize>)
    requires
        s.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(), side(x), 0 <= x < threads(), side(y), 0 <= y < threads(),
    ensures alike(s, hand_over_spec(s, c, x, pass, y, into), hand_over_spec(u, d, x, pass, y, into), side),
{
    hide(transfer_spec); hide(result_spec); hide(moved); hide(check_pass);
    assert(caps_ok(s.caps[x]) && s.caps[x] == u.caps[x]);
    lemma_moved_alike(s, s, u, side, x, pass, y, into);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    lemma_result_alike(s, s, u, side, c, d, a, check_pass(s.caps[x], pass));
    lemma_result_alike(s, s, u, side, c, d, a, OK);
    lemma_transfer_alike(s, result_spec(s, c, OK), result_spec(u, d, OK), side, x, y, moved(s, x, pass, y, into));
}

proof fn lemma_both_give(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Give { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(hand_over_spec);
    hide(result_spec);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    if let Request::Give { thread, pass, into } = request(s.regs[me]) {
        lemma_named(s, u, side, a, Some(thread));
        lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
        if let Some(t) = whom(s, me, Some(thread)) {
            assert(s.segments[t as int] == u.segments[t as int]);
            if let Some(into) = into_spec(s.segments[t as int], into) { lemma_hand_over_alike(s, u, side, c, d, a, me, pass, t as int, into); }
        }
    }
}

proof fn lemma_both_take(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Take { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(hand_over_spec);
    hide(result_spec);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    if let Request::Take { thread, slot, into } = request(s.regs[me]) {
        lemma_named(s, u, side, a, Some(thread));
        lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
        if let Some(t) = whom(s, me, Some(thread)) {
            if let Some(into) = into_spec(s.segments[me], into) { lemma_hand_over_alike(s, u, side, c, d, a, t as int, whole(slot), me, into); }
        }
    }
}

proof fn lemma_both_cut(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Split { .. } | Request::Merge { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(set_spec);
    hide(result_spec);
    hide(is_undivided);
    hide(parts);
    hide(joined);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_lent(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    match request(s.regs[me]) {
        Request::Split { slot, at, into } => {
            if let (Some(k), Some(Some(i))) = (cap_at(caps, slot), into_spec(s.segments[me], into)) {
                lemma_undivided_alike(s, u, side, me, slot as int);
                let (first, rest) = parts(k, at);
                lemma_set_alike(s, s, u, side, me, slot as int, Some(first));
                let (x, y) = (set_spec(s, me, slot as int, Some(first)), set_spec(u, me, slot as int, Some(first)));
                lemma_set_alike(s, x, y, side, me, i as int, Some(rest));
                lemma_result_alike(s, set_spec(x, me, i as int, Some(rest)), set_spec(y, me, i as int, Some(rest)), side, c, d, a, OK);
            }
        }
        Request::Merge { slot, other } => {
            if let (Some(k), Some(l)) = (cap_at(caps, slot), cap_at(caps, other)) {
                lemma_undivided_alike(s, u, side, me, slot as int);
                lemma_undivided_alike(s, u, side, me, other as int);
                lemma_set_alike(s, s, u, side, me, other as int, None);
                let (x, y) = (set_spec(s, me, other as int, None), set_spec(u, me, other as int, None));
                lemma_set_alike(s, x, y, side, me, slot as int, joined(k, l));
                lemma_result_alike(s, set_spec(x, me, slot as int, joined(k, l)), set_spec(y, me, slot as int, joined(k, l)), side, c, d, a, OK);
            }
        }
        _ => {}
    }
}

proof fn lemma_undivided_alike(s: Abs, u: Abs, side: Side, t: int, i: int)
    requires s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side), 0 <= t < threads(), side(t), 0 <= i < slots(), s.caps[t][i] is Some,
    ensures is_undivided(s, s.caps[t][i].unwrap()) == is_undivided(u, s.caps[t][i].unwrap()),
{
    lemma_lent(s, u, side);
    lemma_start_alike(s, u, side);
    assert(caps_ok(s.caps[t]));
    lemma_marks_alike(s, s, u, side, t, i);
}

proof fn lemma_both_open(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_lent(s, u, side);
    lemma_spare(s, side);
    lemma_spare(u, side);
}

proof fn lemma_both_start(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Start { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    match request(s.regs[me]) {
        Request::Start { thread, .. } => { lemma_named(s, u, side, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_both_stop(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Stop { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(stop_spec);
    hide(result_spec);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_partners(s, side);
    lemma_partners(u, side);
    if let Request::Stop { thread } = request(s.regs[me]) {
        lemma_named(s, u, side, a, Some(thread));
        lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
        if let Some(t) = thread_right(caps, thread) { lemma_stop_alike(s, u, side, c, d, a, t); }
    }
}

proof fn lemma_stop_alike(s: Abs, u: Abs, side: Side, c: int, d: int, a: usize, t: usize)
    requires
        s.inv(), u.inv(), alike(s, s, u, side), s.current[c] == Some(a), u.current[d] == Some(a), side(a as int), a < threads(), side(t as int), t < threads(),
        (s.states[t as int] is Running) == (u.states[t as int] is Running),
    ensures alike(s, stop_spec(s, c, t), stop_spec(u, d, t), side),
{
    hide(result_spec); hide(without);
    let k = t as int;
    assert(same_state(s.states[k], u.states[k]) && s.stopping[k] == u.stopping[k]);
    if s.states[k] is Running {
        let (x, y) = (Abs { stopping: s.stopping.update(k, true), ..s }, Abs { stopping: u.stopping.update(k, true), ..u });
        assert(alike(s, x, y, side));
        lemma_result_alike(s, x, y, side, c, d, a, WOULD_BLOCK);
    } else {
        lemma_unqueue_alike(s, u, side, t);
        lemma_result_alike(s, unqueue_spec(s, t), unqueue_spec(u, t), side, c, d, a, OK);
    }
}

proof fn lemma_unqueue_alike(s: Abs, u: Abs, side: Side, t: usize)
    requires s.inv(), alike(s, s, u, side), side(t as int), t < threads(), !(s.states[t as int] is Running),
    ensures alike(s, unqueue_spec(s, t), unqueue_spec(u, t), side), unqueue_spec(s, t).current == s.current, unqueue_spec(u, t).current == u.current,
{
    hide(without);
    let k = t as int;
    if let State::BlockedSending { endpoint, .. } = s.states[k] {
        lemma_waits_with_atom(s, k, endpoint as int);
        assert(is_held(s, side, Atom::Endpoint(endpoint as int)));
        lemma_without_alike(s, u, endpoint as int, t);
    }
    if let State::BlockedReceiving { endpoint, .. } = s.states[k] {
        lemma_waits_with_atom(s, k, endpoint as int);
        assert(is_held(s, side, Atom::Endpoint(endpoint as int)));
        lemma_without_alike(s, u, endpoint as int, t);
    }
}

proof fn lemma_thread_alike(s: Abs, u: Abs, side: Side, t: int)
    requires same_side(s, u, side), side(t), 0 <= t < threads(),
    ensures s.homes[t] == u.homes[t], s.segments[t] == u.segments[t], s.caps[t] == u.caps[t], s.spaces[t] == u.spaces[t],
{
}

/// Without one of them, there is nobody more than before.
proof fn lemma_without_alike(s: Abs, u: Abs, e: int, t: usize)
    ensures without(s.endpoints[e].waiting, t).len() > 0 ==> s.endpoints[e].waiting.len() > 0,
{
    if s.endpoints[e].waiting.len() == 0 { reveal(Seq::filter); assert(s.endpoints[e].waiting =~= Seq::empty()); }
}

proof fn lemma_both_furnish_furnish(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), request(s.regs[a as int]) is Furnish,
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(furnished_spec);
    hide(stripped_spec);
    hide(result_spec); hide(both_same);
    hide(is_undivided);
    hide(has_no_guests);
    hide(has_nothing_mapped);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    match request(s.regs[me]) {
        Request::Furnish { thread, slot } => {
            lemma_named(s, u, side, a, Some(thread));
            if let (Some(t), Some(k)) = (whom(s, me, Some(thread)), cap_at(caps, slot)) {
                lemma_undivided_alike(s, u, side, me, slot as int);
                lemma_thread_alike(s, u, side, t as int);
                lemma_home_alike(s, u, side, me, slot as int, k, t);
                lemma_result_alike(s, furnished_spec(s, me, slot as int, k, t), furnished_spec(u, me, slot as int, k, t), side, c, d, a, OK);
            }
        }
        _ => {}
    }
}

proof fn lemma_both_furnish_strip(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), request(s.regs[a as int]) is Strip,
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(furnished_spec);
    hide(stripped_spec);
    hide(result_spec); hide(both_same);
    hide(is_undivided);
    hide(has_no_guests);
    hide(has_nothing_mapped);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    match request(s.regs[me]) {
        Request::Strip { thread, slot } => {
            lemma_named(s, u, side, a, Some(thread));
            if let (Some(t), Some(k)) = (whom(s, me, Some(thread)), cap_at(caps, slot)) {
                lemma_guests(s, u, side);
                assert(has_no_guests(s.spaces, t as int) == has_no_guests(u.spaces, t as int));
                lemma_thread_alike(s, u, side, t as int);
                lemma_home_alike(s, u, side, me, slot as int, k, t);
                lemma_result_alike(s, stripped_spec(s, me, slot as int, k, t), stripped_spec(u, me, slot as int, k, t), side, c, d, a, OK);
            }
        }
        _ => {}
    }
}

proof fn lemma_home_alike(s: Abs, u: Abs, side: Side, a: int, i: int, k: Cap, t: usize)
    requires alike(s, s, u, side), side(a), 0 <= a < threads(), 0 <= i < slots(), side(t as int), t < threads(),
    ensures
        alike(s, furnished_spec(s, a, i, k, t), furnished_spec(u, a, i, k, t), side), furnished_spec(s, a, i, k, t).current == s.current, furnished_spec(u, a, i, k, t).current == u.current,
        alike(s, stripped_spec(s, a, i, k, t), stripped_spec(u, a, i, k, t), side), stripped_spec(s, a, i, k, t).current == s.current, stripped_spec(u, a, i, k, t).current == u.current,
{
}

proof fn lemma_both_equip(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Equip { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    match request(s.regs[me]) {
        Request::Equip { thread, .. } => { lemma_named(s, u, side, a, Some(thread)); }
        _ => {}
    }
    lemma_free_slots(s, u, side, a);
}

proof fn lemma_both_unequip_unequip(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), request(s.regs[a as int]) is Unequip,
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(with_segment);
    hide(moved_to);
    hide(result_spec); hide(both_same);
    hide(has_nothing_mapped);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    match request(s.regs[me]) {
        Request::Unequip { thread } => {
            lemma_named(s, u, side, a, Some(thread));
            if let Some(t) = whom(s, me, Some(thread)) {
                lemma_thread_alike(s, u, side, t as int);
                lemma_thread_alike(s, u, side, me);
                let have = s.segments[t as int];
                let left = (have.count - at_most(have.count as int, SLOTS_AT_ONCE)) as usize;
                let now = Segment { count: left, ..have };
                lemma_segment_alike(s, u, side, t as int, now);
                lemma_result_alike(s, with_segment(s, t as int, now), with_segment(u, t as int, now), side, c, d, a, if left == 0 { OK } else { UNFINISHED });
            }
        }
        _ => {}
    }
}

proof fn lemma_both_unequip_join(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), request(s.regs[a as int]) is Join,
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(with_segment);
    hide(moved_to);
    hide(result_spec); hide(both_same);
    hide(has_nothing_mapped);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    match request(s.regs[me]) {
        Request::Join { thread, target } => {
            lemma_named(s, u, side, a, Some(thread));
            lemma_named(s, u, side, a, target);
            if let Some(t) = whom(s, me, Some(thread)) {
                lemma_thread_alike(s, u, side, t as int);
                lemma_thread_alike(s, u, side, me);
                if let Some(x) = space_to_join(s, me, t, target) {
                    if let Some(who) = target { if let Some(v) = thread_right(caps, who) { lemma_thread_alike(s, u, side, v as int); } }
                    assert(space_to_join(u, me, t, target) == Some(x));
                    lemma_joined_alike(s, u, side, t as int, x);
                    lemma_result_alike(s, moved_to(s, t as int, x), moved_to(u, t as int, x), side, c, d, a, OK);
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_segment_alike(s: Abs, u: Abs, side: Side, t: int, g: Segment)
    requires alike(s, s, u, side), side(t), 0 <= t < threads(),
    ensures alike(s, with_segment(s, t, g), with_segment(u, t, g), side), with_segment(s, t, g).current == s.current, with_segment(u, t, g).current == u.current,
{
}

proof fn lemma_joined_alike(s: Abs, u: Abs, side: Side, t: int, x: usize)
    requires alike(s, s, u, side), side(t), 0 <= t < threads(),
    ensures alike(s, moved_to(s, t, x), moved_to(u, t, x), side), moved_to(s, t, x).current == s.current, moved_to(u, t, x).current == u.current,
{
}

proof fn lemma_both_revoke(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Revoke { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    hide(lose_all_spec);
    hide(restore_spec);
    hide(marked);
    hide(result_spec);
    hide(some_copies);
    hide(is_lent);
    hide(is_held);
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
    lemma_start_alike(s, u, side);
    lemma_result_alike(s, s, u, side, c, d, a, NO_CAPABILITY);
    lemma_result_alike(s, s, u, side, c, d, a, IN_USE);
    lemma_lent(s, u, side);
    if let Request::Revoke { slot, force } = request(s.regs[me]) {
        if let Some(k) = cap_at(caps, slot) {
            assert(caps[slot as int] == Some(k));
            let o = k.object;
            if k.own && !(k.mapped is Some && !k.send || !force && is_lent(s.caps, o)) {
                if is_lent(s.caps, o) {
                    let (t, j) = luck.order[0];
                    assert(is_copy(s.caps, t, j, o) == is_copy(u.caps, t, j, o));
                }
                assert(some_copies(s, o, luck.order) == luck.order && some_copies(u, o, luck.order) == luck.order) by { reveal(some_copies); }
                lemma_lose_all_alike(s, u, side, me, slot as int, o, luck.order);
                let (x, y) = (lose_all_spec(s, o, luck.order), lose_all_spec(u, o, luck.order));
                crate::secrets::lemma_same_lent(x, y, o);
                lemma_marked_alike(s, x, y, side, me, slot as int, o, true);
                lemma_result_alike(s, marked(x, o, true), marked(y, o, true), side, c, d, a, UNFINISHED);
                lemma_restore_alike(s, x, y, side, me, slot as int, k);
                let (v, w) = (restore_spec(x, me, slot as int, k), restore_spec(y, me, slot as int, k));
                lemma_marked_alike(s, v, w, side, me, slot as int, o, false);
                lemma_result_alike(s, marked(v, o, false), marked(w, o, false), side, c, d, a, OK);
            }
        }
    }
}

proof fn lemma_restore_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, k: Cap)
    requires alike(b, s, u, side), side(t), 0 <= t < threads(), 0 <= i < slots(),
    ensures alike(b, restore_spec(s, t, i, k), restore_spec(u, t, i, k), side), restore_spec(s, t, i, k).current == s.current, restore_spec(u, t, i, k).current == u.current,
{
}

proof fn lemma_marked_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, o: Object, closing: bool)
    requires alike(b, s, u, side),
    ensures alike(b, marked(s, o, closing), marked(u, o, closing), side), marked(s, o, closing).current == s.current, marked(u, o, closing).current == u.current,
{
}

/// Taking back copies of something that our side has: only our side has any.
proof fn lemma_lose_all_alike(s: Abs, u: Abs, side: Side, a: int, k: int, o: Object, order: Seq<(int, int)>)
    requires
        s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side), 0 <= a < threads(), side(a), 0 <= k < slots(),
        s.caps[a][k] is Some, s.caps[a][k].unwrap().object == o,
    ensures ({
        let (x, y) = (lose_all_spec(s, o, order), lose_all_spec(u, o, order));
        &&& alike(s, x, y, side) && x.current == s.current && y.current == u.current && x.spaces == s.spaces && y.spaces == u.spaces
        &&& forall|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() ==> #[trigger] is_copy(x.caps, t, j, o) == is_copy(y.caps, t, j, o)
    }),
    decreases order.len(),
{
    hide(lose_spec); hide(both_same); hide(Abs::inv); hide(is_held); hide(is_lent);
    lemma_lent(s, u, side);
    lemma_start_alike(s, u, side);
    if order.len() > 0 {
        let rest = order.drop_last();
        lemma_lose_all_alike(s, u, side, a, k, o, rest);
        lemma_lose_all(s, o, rest);
        lemma_lose_all(u, o, rest);
        let (x, y) = (lose_all_spec(s, o, rest), lose_all_spec(u, o, rest));
        let (t, i) = order.last();
        if 0 <= t < threads() && 0 <= i < slots() {
            assert(is_copy(x.caps, t, i, o) == is_copy(y.caps, t, i, o));
            if is_copy(x.caps, t, i, o) {
                assert(x.caps[t][i] == s.caps[t][i]);
                if !side(t) { lemma_no_copy(s, side, a, k, t, i); }
                assert(side(s.spaces[t] as int) == side(t));
                lemma_lose_alike(s, x, y, side, t, i, o);
                assert forall|v: int, j: int| 0 <= v < threads() && 0 <= j < slots() implies
                    #[trigger] is_copy(lose_spec(x, t, i).caps, v, j, o) == is_copy(lose_spec(y, t, i).caps, v, j, o) by {
                    assert(is_copy(x.caps, v, j, o) == is_copy(y.caps, v, j, o));
                }
            }
        }
    }
}

proof fn lemma_lose_alike(b: Abs, s: Abs, u: Abs, side: Side, t: int, i: int, o: Object)
    requires
        alike(b, s, u, side), s.inv(), u.inv(), side(t), 0 <= t < threads(), 0 <= i < slots(), side(s.spaces[t] as int), s.caps[t][i] is Some, s.caps[t][i] == b.caps[t][i],
    ensures
        alike(b, lose_spec(s, t, i), lose_spec(u, t, i), side), lose_spec(s, t, i).current == s.current, lose_spec(u, t, i).current == u.current,
        lose_spec(s, t, i).spaces == s.spaces, lose_spec(u, t, i).spaces == u.spaces,
        lose_spec(s, t, i).caps == s.caps.update(t, s.caps[t].update(i, None)), lose_spec(u, t, i).caps == u.caps.update(t, u.caps[t].update(i, None)),
{
    hide(interrupt_spec);
    assert(s.caps[t] == u.caps[t] && s.spaces[t] < threads());
    assert(is_wait_with(s, t, i) == is_wait_with(u, t, i));
    if is_wait_with(s, t, i) {
        lemma_interrupt_alike(b, s, u, side, t as usize, i);
        lemma_replace_alike(b, interrupt_spec(s, t as usize), interrupt_spec(u, t as usize), side, t, i, None);
    } else {
        lemma_replace_alike(b, s, u, side, t, i, None);
    }
}

proof fn lemma_interrupt_alike(b: Abs, s: Abs, u: Abs, side: Side, t: usize, i: int)
    requires
        alike(b, s, u, side), side(t as int), t < threads(), 0 <= i < slots(), s.caps[t as int][i] is Some, s.caps[t as int][i] == b.caps[t as int][i], is_wait_with(s, t as int, i), caps_ok(s.caps[t as int]),
    ensures
        alike(b, interrupt_spec(s, t), interrupt_spec(u, t), side), interrupt_spec(s, t).current == s.current, interrupt_spec(u, t).current == u.current,
        interrupt_spec(s, t).caps == s.caps, interrupt_spec(u, t).caps == u.caps, interrupt_spec(s, t).spaces == s.spaces, interrupt_spec(u, t).spaces == u.spaces,
{
    hide(without);
    let e = s.caps[t as int][i].unwrap().object->Endpoint_0;
    assert(is_about(b.caps[t as int][i].unwrap().object, Atom::Endpoint(e as int)));
    assert(has_atom(b.caps[t as int], Atom::Endpoint(e as int)));
    assert(is_held(b, side, Atom::Endpoint(e as int)));
    lemma_without_alike(s, u, e as int, t);
}

proof fn lemma_both_others(s: Abs, u: Abs, c: int, d: int, a: usize, side: Side, luck: Luck)
    requires both_call(s, u, c, d, a, side, luck), match request(s.regs[a as int]) {
            Request::Yield | Request::Unknown | Request::Acknowledge { .. } => true,
            _ => false,
        },
    ensures both_same(s, syscall_spec(s, c, luck), syscall_spec(u, d, luck), side),
{
    let me = a as int;
    let caps = s.caps[me];
    assert(side(me) && caps_ok(caps));
    assert(user_mode(s.regs[me]));
    lemma_all_held(s, side);
}

/// Copies of what our side has are on our side, so both states have the same ones.
proof fn lemma_lent(s: Abs, u: Abs, side: Side)
    requires s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side),
    ensures
        forall|t: int, i: int, v: int, j: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && 0 <= v < threads() && 0 <= j < slots() && (#[trigger] s.caps[t][i]) is Some
            ==> #[trigger] is_copy(s.caps, v, j, s.caps[t][i].unwrap().object) == is_copy(u.caps, v, j, s.caps[t][i].unwrap().object),
        forall|t: int, i: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
            ==> is_lent(s.caps, s.caps[t][i].unwrap().object) == is_lent(u.caps, s.caps[t][i].unwrap().object),
{
    assert forall|t: int, i: int, v: int, j: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && 0 <= v < threads() && 0 <= j < slots() && (#[trigger] s.caps[t][i]) is Some
        implies #[trigger] is_copy(s.caps, v, j, s.caps[t][i].unwrap().object) == is_copy(u.caps, v, j, s.caps[t][i].unwrap().object) by {
        if !side(v) {
            lemma_no_copy(s, side, t, i, v, j);
            assert(u.caps[t][i] == s.caps[t][i]);
            lemma_no_copy(u, side, t, i, v, j);
        }
    }
    assert forall|t: int, i: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        implies is_lent(s.caps, s.caps[t][i].unwrap().object) == is_lent(u.caps, s.caps[t][i].unwrap().object) by {
        crate::secrets::lemma_same_lent(s, u, s.caps[t][i].unwrap().object);
    }
}

proof fn lemma_no_copy(s: Abs, side: Side, t: int, i: int, v: int, j: int)
    requires s.inv(), apart_sides(s, side), 0 <= t < threads(), side(t), 0 <= i < slots(), 0 <= v < threads(), !side(v), 0 <= j < slots(), s.caps[t][i] is Some,
    ensures !is_copy(s.caps, v, j, s.caps[t][i].unwrap().object),
{
    if is_copy(s.caps, v, j, s.caps[t][i].unwrap().object) {
        assert(caps_ok(s.caps[t]) && caps_ok(s.caps[v]) && across(side, t, v));
        let x = lemma_shared_atom(s.caps[v][j].unwrap(), s.caps[t][i].unwrap());
        assert(has_atom(s.caps[t], x) && has_atom(s.caps[v], x));
    }
}

/// Nobody waits at a spare endpoint.
proof fn lemma_spare(s: Abs, side: Side)
    requires s.inv(),
    ensures forall|t: int, i: int, e: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some && s.caps[t][i].unwrap().object is Range
        && is_about(s.caps[t][i].unwrap().object, Atom::Endpoint(e)) ==> (#[trigger] s.endpoints[e]).waiting.len() == 0,
{
    assert forall|t: int, i: int, e: int| 0 <= t < threads() && side(t) && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some && s.caps[t][i].unwrap().object is Range
        && is_about(s.caps[t][i].unwrap().object, Atom::Endpoint(e)) implies (#[trigger] s.endpoints[e]).waiting.len() == 0 by {
        assert(caps_ok(s.caps[t]));
        if s.endpoints[e].waiting.len() > 0 {
            let b = s.endpoints[e].waiting[0];
            assert(s.endpoints[e].waiting.contains(b));
            assert(waits_on(s.states[b as int], e));
            let j = if s.states[b as int] is BlockedReceiving {
                choose|j: int| 0 <= j < slots() && (#[trigger] s.caps[b as int][j]) is Some && s.caps[b as int][j].unwrap().object == Object::Endpoint(e as usize) && s.caps[b as int][j].unwrap().receive
            } else {
                choose|j: int| 0 <= j < slots() && (#[trigger] s.caps[b as int][j]) is Some && s.caps[b as int][j].unwrap().object == Object::Endpoint(e as usize)
                    && s.caps[b as int][j].unwrap().send && s.caps[b as int][j].unwrap().badge == s.states[b as int]->BlockedSending_badge
            };
            assert(coexist(s.caps[t][i], s.spaces[t], s.caps[b as int][j], s.spaces[b as int])) by { reveal(all_compatible); }
        }
    }
}

/// Guests in an address space of our side are on our side.
proof fn lemma_guests(s: Abs, u: Abs, side: Side)
    requires s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side),
    ensures forall|t: int| 0 <= t < threads() && side(t) ==> #[trigger] has_no_guests(s.spaces, t) == has_no_guests(u.spaces, t),
{
    assert forall|t: int| 0 <= t < threads() && side(t) implies #[trigger] has_no_guests(s.spaces, t) == has_no_guests(u.spaces, t) by {
        assert forall|v: int| 0 <= v < threads() implies (#[trigger] s.spaces[v] == t) == (u.spaces[v] == t) by {
            assert(side(s.spaces[v] as int) == side(v) && side(u.spaces[v] as int) == side(v));
        }
        if has_no_guests(s.spaces, t) { assert forall|v: int| 0 <= v < threads() && v != t implies #[trigger] u.spaces[v] != t by { assert(s.spaces[v] != t); } }
        if has_no_guests(u.spaces, t) { assert forall|v: int| 0 <= v < threads() && v != t implies #[trigger] s.spaces[v] != t by { assert(u.spaces[v] != t); } }
    }
}

proof fn lemma_free_there(s: Abs, u: Abs, side: Side, me: int, i: int, g: Segment)
    requires
        apart_sides(u, side), 0 <= me < threads(), side(me), 0 <= i < slots(), u.caps[me][i] is Some, crate::secrets::is_part_of_slots(g, u.caps[me][i].unwrap().object),
        CapTable::is_free(s.segments, g), forall|t: int| 0 <= t < threads() && #[trigger] side(t) ==> s.segments[t] == u.segments[t],
    ensures CapTable::is_free(u.segments, g),
{
    let o = u.caps[me][i].unwrap().object;
    assert forall|v: int, x: int| 0 <= v < threads() && crate::captable::within(g, x) implies !#[trigger] crate::captable::within(u.segments[v], x) by {
        if side(v) {
            assert(!crate::captable::within(s.segments[v], x));
        } else {
            assert(across(side, me, v));
            assert(is_about(o, Atom::Slot(x)));
            assert(has_atom(u.caps[me], Atom::Slot(x)));
        }
    }
}

/// The slots that our side can give away are not in use by the other side.
proof fn lemma_free_slots(s: Abs, u: Abs, side: Side, a: usize)
    requires s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side), a < threads(), side(a as int),
    ensures forall|i: int, g: Segment| 0 <= i < slots() && (#[trigger] s.caps[a as int][i]) is Some && crate::secrets::is_part_of_slots(g, s.caps[a as int][i].unwrap().object)
        ==> #[trigger] CapTable::is_free(s.segments, g) == CapTable::is_free(u.segments, g),
{
    let me = a as int;
    assert forall|i: int, g: Segment| 0 <= i < slots() && (#[trigger] s.caps[me][i]) is Some && crate::secrets::is_part_of_slots(g, s.caps[me][i].unwrap().object)
        implies #[trigger] CapTable::is_free(s.segments, g) == CapTable::is_free(u.segments, g) by {
        assert(u.caps[me][i] == s.caps[me][i]);
        if CapTable::is_free(s.segments, g) { lemma_free_there(s, u, side, me, i, g); }
        if CapTable::is_free(u.segments, g) { lemma_free_there(u, s, side, me, i, g); }
    }
}

// --------------------------------------------- 6. Any number of steps

/// What can happen. Every entry into the kernel consists of these: see `lemma_entry`.
pub ghost enum Act {
    /// The thread on this core computes. These are its registers now.
    Compute { core: int, regs: Regs },
    /// It makes a system call.
    Call { core: int, luck: Luck },
    /// It ends: because of a mistake, or because somebody has told it to stop.
    End { core: int, state: State },
    /// A device signals this endpoint.
    Signal { e: usize },
    /// Its time slice is over.
    Preempt { core: int },
    /// The kernel decides who runs next on this core.
    Schedule { core: int },
}

pub open spec fn is_possible(s: Abs, x: Act) -> bool {
    match x {
        Act::Compute { core, regs } => 0 <= core < cores() && s.current[core] is Some && user_mode(regs),
        Act::Call { core, .. } => 0 <= core < cores() && s.current[core] is Some,
        Act::End { core, state } => 0 <= core < cores() && s.current[core] is Some && (state is Inactive || state is Faulted),
        Act::Signal { e } => e < endpoints(),
        Act::Preempt { core } => 0 <= core < cores() && s.current[core] is Some,
        Act::Schedule { core } => 0 <= core < cores(),
    }
}

pub open spec fn act(s: Abs, x: Act) -> Abs {
    match x {
        Act::Compute { core, regs } => user_ran(s, core, regs),
        Act::Call { core, luck } => syscall_spec(s, core, luck),
        Act::End { core, state } => end_spec(s, core, state),
        Act::Signal { e } => signal_spec(s, e as int, DEVICE_BIT),
        Act::Preempt { core } => preempt_spec(s, core),
        Act::Schedule { core } => schedule_spec(s, core),
    }
}

/// Is it our side that does this, or that it is for? (When somebody runs is not up to them.)
pub open spec fn is_ours(s: Abs, side: Side, x: Act) -> bool {
    match x {
        Act::Compute { core, .. } => side(s.current[core].unwrap() as int),
        Act::Call { core, .. } => side(s.current[core].unwrap() as int),
        Act::End { core, .. } => side(s.current[core].unwrap() as int),
        Act::Signal { e } => is_held(s, side, Atom::Endpoint(e as int)),
        _ => false,
    }
}

/// Our side does the same thing in both runs, perhaps on another core.
pub open spec fn is_same_act(s: Abs, u: Abs, side: Side, x: Act, y: Act) -> bool {
    match (x, y) {
        (Act::Compute { core: c, regs }, Act::Compute { core: d, regs: r }) => s.current[c] == u.current[d] && regs == r,
        (Act::Call { core: c, luck }, Act::Call { core: d, luck: l }) => luck == l && s.current[c] == u.current[d] && both_call(s, u, c, d, s.current[c].unwrap(), side, luck),
        (Act::End { core: c, state }, Act::End { core: d, state: z }) => s.current[c] == u.current[d] && state == z,
        (Act::Signal { e }, Act::Signal { e: f }) => e == f,
        _ => false,
    }
}

/// Two runs of the same kernel, next to each other. In each step, something happens in one of them that has
/// nothing to do with our side, or our side does the same in both.
pub ghost enum Step2 {
    First(Act),
    Second(Act),
    Both(Act, Act),
}

pub open spec fn is_step(s: Abs, u: Abs, side: Side, x: Step2, s2: Abs, u2: Abs) -> bool {
    match x {
        Step2::First(x) => is_possible(s, x) && !is_ours(s, side, x) && s2 == act(s, x) && u2 == u,
        Step2::Second(x) => is_possible(u, x) && !is_ours(u, side, x) && u2 == act(u, x) && s2 == s,
        Step2::Both(x, y) => is_possible(s, x) && is_possible(u, y) && is_ours(s, side, x) && is_ours(u, side, y) && is_same_act(s, u, side, x, y)
            && s2 == act(s, x) && u2 == act(u, y),
    }
}

pub open spec fn are_runs(first: Seq<Abs>, second: Seq<Abs>, side: Side, steps: Seq<Step2>) -> bool {
    &&& first.len() == steps.len() + 1 && second.len() == steps.len() + 1
    &&& forall|i: int| 0 <= i < steps.len() ==> is_step(first[i], second[i], side, #[trigger] steps[i], first[i + 1], second[i + 1])
}

/// SECRETS STAY SECRET. Two runs begin with states that look the same for our side; what the other side has
/// or knows can be different. Then our side can never tell which of them it is in: after any number of steps,
/// everything about it is still the same, whatever the other side does in each. (Times can differ.)
pub proof fn theorem_secrets(first: Seq<Abs>, second: Seq<Abs>, side: Side, steps: Seq<Step2>, n: int)
    requires
        are_runs(first, second, side, steps), 0 <= n < first.len(),
        first[0].inv(), second[0].inv(), apart_sides(first[0], side), apart_sides(second[0], side), same_side(first[0], second[0], side),
    ensures first[n].inv(), second[n].inv(), apart_sides(first[n], side), apart_sides(second[n], side), same_side(first[n], second[n], side),
    decreases n,
{
    hide(act); hide(is_possible); hide(is_ours); hide(is_same_act); hide(same_side); hide(apart_sides); hide(Abs::inv);
    if n > 0 {
        theorem_secrets(first, second, side, steps, n - 1);
        let (s, u) = (first[n - 1], second[n - 1]);
        assert(is_step(s, u, side, steps[n - 1], first[n - 1 + 1], second[n - 1 + 1]));
        match steps[n - 1] {
            Step2::First(x) => {
                lemma_act_apart(s, side, x);
                lemma_others_act(s, side, x);
                lemma_same_swap(s, act(s, x), side);
                lemma_same_chain(act(s, x), s, u, side);
            }
            Step2::Second(x) => {
                lemma_act_apart(u, side, x);
                lemma_others_act(u, side, x);
                lemma_same_chain(s, u, act(u, x), side);
            }
            Step2::Both(x, y) => {
                lemma_act_apart(s, side, x);
                lemma_act_apart(u, side, y);
                lemma_same_act(s, u, side, x, y);
            }
        }
    }
}

proof fn lemma_same_swap(s: Abs, u: Abs, side: Side)
    requires same_side(s, u, side),
    ensures same_side(u, s, side),
{
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(u.caps[t], x) implies {
        &&& same_mark(u, s, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(u.endpoints[e], s.endpoints[e])
    } by { assert(has_atom(s.caps[t], x)); }
}

proof fn lemma_same_chain(s: Abs, u: Abs, v: Abs, side: Side)
    requires same_side(s, u, side), same_side(u, v, side),
    ensures same_side(s, v, side),
{
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(s.caps[t], x) implies {
        &&& same_mark(s, v, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], v.endpoints[e])
    } by { assert(has_atom(u.caps[t], x)); }
}

proof fn lemma_act_apart(s: Abs, side: Side, x: Act)
    requires s.inv(), is_possible(s, x), apart_sides(s, side),
    ensures act(s, x).inv(), apart_sides(act(s, x), side),
{
    hide(syscall_spec); hide(Abs::inv);
    match x {
        Act::Compute { core, regs } => { theorem_user_code_is_harmless(s, core, regs); }
        Act::Call { core, luck } => {
            lemma_syscall_inv(s, core, luck);
            theorem_stay_apart(s, core, side, luck);
        }
        Act::End { core, state } => { lemma_end_inv(s, core, state); lemma_end_caps(s, core, state); }
        Act::Signal { e } => { lemma_signal_inv(s, e as int, DEVICE_BIT); lemma_signal_caps(s, e as int, DEVICE_BIT); }
        Act::Preempt { core } => { lemma_preempt_inv(s, core); }
        Act::Schedule { core } => { lemma_schedule_inv(s, core); }
    }
    if !(x is Call) { lemma_apart_kept(s, act(s, x), side); }
}

proof fn lemma_apart_kept(s: Abs, u: Abs, side: Side)
    requires apart_sides(s, side), s.caps =~= u.caps, s.segments == u.segments, s.spaces == u.spaces,
    ensures apart_sides(u, side),
{
}

proof fn lemma_signal_caps(s: Abs, e: int, bits: u64)
    ensures signal_spec(s, e, bits).caps == s.caps, signal_spec(s, e, bits).segments == s.segments, signal_spec(s, e, bits).spaces == s.spaces,
{
}

proof fn lemma_end_caps(s: Abs, core: int, state: State)
    ensures end_spec(s, core, state).caps == s.caps, end_spec(s, core, state).segments == s.segments, end_spec(s, core, state).spaces == s.spaces,
{
}

/// A signal for the other side.
proof fn lemma_signal_elsewhere(s: Abs, side: Side, e: int, bits: u64)
    requires
        has_shape(s), 0 <= e < endpoints(), !is_held(s, side, Atom::Endpoint(e)),
        s.endpoints[e].waiting.len() > 0 && s.endpoints[e].receivers ==> 0 <= s.endpoints[e].waiting[0] < threads() && !side(s.endpoints[e].waiting[0] as int),
    ensures same_side(s, signal_spec(s, e, bits), side),
{
    let after = signal_spec(s, e, bits);
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(s.caps[t], x) implies {
        &&& same_mark(s, after, x)
        &&& x matches Atom::Endpoint(f) ==> same_endpoint(s.endpoints[f], after.endpoints[f])
    } by { assert(is_held(s, side, x)); }
}

proof fn lemma_shape(s: Abs)
    requires s.inv(),
    ensures has_shape(s),
{
}

/// Whoever waits at an endpoint that our side has nothing to do with is on the other side.
proof fn lemma_waits_elsewhere(s: Abs, side: Side, e: int)
    requires s.inv(), 0 <= e < endpoints(), !is_held(s, side, Atom::Endpoint(e)), s.endpoints[e].waiting.len() > 0,
    ensures 0 <= s.endpoints[e].waiting[0] < threads(), !side(s.endpoints[e].waiting[0] as int), waits_on(s.states[s.endpoints[e].waiting[0] as int], e),
{
    let b = s.endpoints[e].waiting[0];
    assert(s.endpoints[e].waiting.contains(b));
    lemma_waits_with_atom(s, b as int, e);
}

proof fn lemma_others_act(s: Abs, side: Side, x: Act)
    requires s.inv(), is_possible(s, x), apart_sides(s, side), !is_ours(s, side, x),
    ensures same_side(s, act(s, x), side),
{
    hide(syscall_spec); hide(signal_spec);
    lemma_shape(s);
    match x {
        Act::Compute { core, regs } => {}
        Act::Call { core, luck } => { theorem_others_make_no_difference(s, core, side, luck); }
        Act::Signal { e } => {
            if s.endpoints[e as int].waiting.len() > 0 { lemma_waits_elsewhere(s, side, e as int); }
            lemma_signal_elsewhere(s, side, e as int, DEVICE_BIT);
        }
        Act::End { core, state } => { lemma_others_end(s, side, core, state); }
        Act::Preempt { core } => { assert(s.states[s.current[core].unwrap() as int] is Running); }
        Act::Schedule { core } => { lemma_schedule_time(s, core, side); }
    }
}

proof fn lemma_schedule_time(s: Abs, core: int, side: Side)
    requires s.inv(), 0 <= core < cores(),
    ensures same_side(s, schedule_spec(s, core), side),
{
    lemma_top(s.ready, LEVELS as int);
    if let Some(p) = top(s.ready, LEVELS as int) { assert(s.ready[p].contains(s.ready[p][0])); }
    if let Some(a) = s.current[core] { assert(s.states[a as int] is Running); }
}

proof fn lemma_others_end(s: Abs, side: Side, core: int, state: State)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, apart_sides(s, side), !side(s.current[core].unwrap() as int),
    ensures same_side(s, end_spec(s, core, state), side),
{
    hide(signal_spec);
    let a = s.current[core].unwrap() as int;
    let ended = Abs { states: s.states.update(a, state), current: s.current.update(core, None), stopping: s.stopping.update(a, false), ..s };
    lemma_shape(s);
    assert(caps_ok(s.caps[a]) && s.states[a] is Running);
    assert(same_side(s, ended, side));
    lemma_rights(s.caps[a], LAST_WORDS as u64);
    if let Some((e, badge)) = send_right(s.caps[a], LAST_WORDS as u64) {
        assert(is_about(s.caps[a][LAST_WORDS as int].unwrap().object, Atom::Endpoint(e as int)));
        assert(has_atom(s.caps[a], Atom::Endpoint(e as int)));
        assert(!is_held(s, side, Atom::Endpoint(e as int))) by {
            if is_held(s, side, Atom::Endpoint(e as int)) {
                let t = choose|t: int| 0 <= t < threads() && #[trigger] side(t) && has_atom(s.caps[t], Atom::Endpoint(e as int));
                assert(across(side, t, a));
            }
        }
        if s.endpoints[e as int].waiting.len() > 0 { lemma_waits_elsewhere(s, side, e as int); }
        assert(!is_held(ended, side, Atom::Endpoint(e as int)));
        lemma_signal_elsewhere(ended, side, e as int, bit_of(badge));
        lemma_same_chain(s, ended, signal_spec(ended, e as int, bit_of(badge)), side);
    }
}

proof fn lemma_same_act(s: Abs, u: Abs, side: Side, x: Act, y: Act)
    requires
        s.inv(), u.inv(), apart_sides(s, side), apart_sides(u, side), same_side(s, u, side), is_possible(s, x), is_possible(u, y),
        is_ours(s, side, x), is_ours(u, side, y), is_same_act(s, u, side, x, y),
    ensures same_side(act(s, x), act(u, y), side),
{
    hide(syscall_spec); hide(signal_spec); hide(end_spec);
    lemma_start_alike(s, u, side);
    match (x, y) {
        (Act::Compute { core: c, regs }, Act::Compute { core: d, .. }) => {}
        (Act::Call { core: c, luck }, Act::Call { core: d, .. }) => {
            lemma_syscall_inv(s, c, luck);
            theorem_same_call(s, u, c, d, s.current[c].unwrap(), side, luck);
        }
        (Act::Signal { e }, _) => {
            lemma_partners(s, side);
            lemma_signal_alike(s, s, u, side, e as int, DEVICE_BIT);
            lemma_signal_caps(s, e as int, DEVICE_BIT);
            lemma_alike_same(s, signal_spec(s, e as int, DEVICE_BIT), signal_spec(u, e as int, DEVICE_BIT), side);
        }
        (Act::End { core: c, state }, Act::End { core: d, .. }) => {
            lemma_same_end(s, u, side, c, d, s.current[c].unwrap() as int, state);
            lemma_end_caps(s, c, state);
            lemma_alike_same(s, end_spec(s, c, state), end_spec(u, d, state), side);
        }
        _ => {}
    }
}

/// If nobody has got anything new, then this is the same.
proof fn lemma_alike_same(b: Abs, s: Abs, u: Abs, side: Side)
    requires alike(b, s, u, side), s.caps == b.caps,
    ensures same_side(s, u, side),
{
    assert forall|t: int, x: Atom| 0 <= t < threads() && side(t) && #[trigger] has_atom(s.caps[t], x) implies {
        &&& same_mark(s, u, x)
        &&& x matches Atom::Endpoint(e) ==> same_endpoint(s.endpoints[e], u.endpoints[e])
    } by { assert(is_held(b, side, x)); }
}

proof fn lemma_same_end(s: Abs, u: Abs, side: Side, c: int, d: int, a: int, state: State)
    requires
        s.inv(), alike(s, s, u, side), apart_sides(s, side), 0 <= c < cores(), 0 <= d < cores(), 0 <= a < threads(), side(a),
        s.current[c] == Some(a as usize), u.current[d] == Some(a as usize), state is Inactive || state is Faulted,
    ensures alike(s, end_spec(s, c, state), end_spec(u, d, state), side),
{
    hide(signal_spec); hide(is_held);
    lemma_partners(s, side);
    lemma_all_held(s, side);
    let caps = s.caps[a];
    assert(caps_ok(caps) && s.states[a] is Running);
    lemma_rights(caps, LAST_WORDS as u64);
    lemma_ended_alike(s, u, side, c, d, a, state);
    let (x, y) = (Abs { states: s.states.update(a, state), current: s.current.update(c, None), stopping: s.stopping.update(a, false), ..s },
        Abs { states: u.states.update(a, state), current: u.current.update(d, None), stopping: u.stopping.update(a, false), ..u });
    if let Some((e, badge)) = send_right(caps, LAST_WORDS as u64) {
        assert(is_about(caps[LAST_WORDS as int].unwrap().object, Atom::Endpoint(e as int)));
        lemma_signal_alike(s, x, y, side, e as int, bit_of(badge));
    }
}

/// Every entry into the kernel consists of such acts, one after the other.
pub proof fn lemma_entry(k: Abs, core: int, regs: Regs, event: Event, luck: Luck) -> (acts: Seq<Act>)
    requires k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event),
    ensures handle_spec(k, core, regs, event, luck) == all_acts(k, acts), are_possible(k, acts),
{
    hide(syscall_spec); hide(end_spec); hide(signal_spec); hide(schedule_spec); hide(preempt_spec);
    let runs = k.current[core] is Some;
    let first = if runs { seq![Act::Compute { core, regs }] } else { Seq::empty() };
    let s = if runs { user_ran(k, core, regs) } else { k };
    let mid = match event {
        Event::Interrupt { endpoint } => seq![Act::Signal { e: endpoint }],
        _ if !runs => Seq::empty(),
        _ if s.stopping[s.current[core].unwrap() as int] => seq![Act::End { core, state: State::Inactive }],
        Event::SystemCall => seq![Act::Call { core, luck }],
        Event::Fault => seq![Act::End { core, state: State::Faulted }],
        Event::TimeUp => seq![Act::Preempt { core }],
        Event::Nothing => Seq::empty(),
    };
    let last = Act::Schedule { core };
    reveal_with_fuel(all_acts, 4);
    reveal_with_fuel(are_possible, 4);
    let acts = (first + mid).push(last);
    assert(acts.drop_last() =~= first + mid);
    assert(all_acts(k, first) == s && are_possible(k, first)) by { if runs { assert(first.drop_last() =~= Seq::empty()); } }
    if mid.len() > 0 { assert((first + mid).drop_last() =~= first); } else { assert(first + mid =~= first); }
    acts
}

pub open spec fn all_acts(s: Abs, acts: Seq<Act>) -> Abs
    decreases acts.len(),
{
    if acts.len() == 0 { s } else { act(all_acts(s, acts.drop_last()), acts.last()) }
}

pub open spec fn are_possible(s: Abs, acts: Seq<Act>) -> bool
    decreases acts.len(),
{
    acts.len() == 0 || are_possible(s, acts.drop_last()) && is_possible(all_acts(s, acts.drop_last()), acts.last())
}

} // verus!
