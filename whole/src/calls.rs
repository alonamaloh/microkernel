//! Does the kernel do what `files/src/calls.rs` says? The file server is verified with that text, so this matters.
//!
//! Done, for each call that the server makes: taking memory back, mapping and unmapping it, answering with or without
//! a buffer, and receiving; for the slots, and who has the memory. NOT DONE: what others do in between, what is in the
//! memory (`theorem_buffer` in `promises.rs` says that others cannot change it), that the answer's number arrives
//! as it was sent, and all of this over many steps. And nobody checks that the few instructions around `svc` in `user/src/lib.rs` put the
//! right numbers into the registers.

use files::calls::{Held, PAGE};
use kernel::context::*;
use kernel::ipc::*;
use kernel::sizes::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

/// Where does the program see it, as a page number after the beginning of its window?
pub open spec fn seen_at(c: Cap) -> Option<int> {
    match c.mapped { Some(At::Window { page, .. }) => Some(page as int), _ => None }
}

/// WHAT THE WORDS MEAN: slot `i` of thread `v` has memory, as a program would describe it with `h`.
pub open spec fn is_memory(k: Abs, v: int, i: int, h: Held) -> bool {
    &&& h matches Held::Memory { alone, bytes, at } && 0 <= i < slots() && (k.caps[v][i] matches Some(c) && {
        &&& c.own && !(c.mapped matches Some(At::Tables { .. })) && at == seen_at(c)
        &&& c.object matches Object::Memory { pages, live, .. } && !live && bytes.len() == pages * PAGE
        // Nobody has a copy, and we have all rights again.
        &&& alone ==> c.send && c.receive && !is_lent(k.caps, c.object)
    })
}

/// All that this program has in other slots is as before.
pub open spec fn others_same(k: Abs, after: Abs, v: int, slot: u64) -> bool {
    forall|i: int, h: Held| i != slot && #[trigger] is_memory(k, v, i, h) ==> is_memory(after, v, i, h)
}

/// Thread `v` makes a system call.
pub open spec fn calls(k: Abs, core: int, v: int) -> bool {
    k.inv() && 0 <= core < cores() && 0 <= v < threads() && k.current[core] == Some(v as usize)
}

/// `Calls::map`, if the kernel says that it has worked. (Otherwise, the file server stops.)
pub proof fn theorem_map(k: Abs, core: int, v: int, slot: u64, place: int, bytes: Seq<u8>, luck: Luck)
    requires
        calls(k, core, v), is_memory(k, v, slot as int, Held::Memory { alone: true, bytes, at: None }), 0 <= place < WINDOW_PAGES,
        request(k.regs[v]) == (Request::Map { target: None, slot, address: ((WINDOW + place) * 4096) as u64, write: true, live: false, exec: false }),
        result_of(syscall_spec(k, core, luck), core) == OK,
    ensures
        is_memory(syscall_spec(k, core, luck), v, slot as int, Held::Memory { alone: true, bytes, at: Some(place) }),
        others_same(k, syscall_spec(k, core, luck), v, slot),
{
    let after = syscall_spec(k, core, luck);
    let c = k.caps[v][slot as int].unwrap();
    assert(caps_ok(k.caps[v]));
    assert(after.caps[v] =~= k.caps[v].update(slot as int, Some(placed(c, place, false))));
    lemma_same_objects(k, after, v, slot);
}

/// `Calls::unmap`. This always works.
pub proof fn theorem_unmap(k: Abs, core: int, v: int, slot: u64, bytes: Seq<u8>, place: int, luck: Luck)
    requires
        calls(k, core, v), is_memory(k, v, slot as int, Held::Memory { alone: true, bytes, at: Some(place) }),
        request(k.regs[v]) == (Request::Unmap { target: None, slot }),
    ensures
        result_of(syscall_spec(k, core, luck), core) == OK,
        is_memory(syscall_spec(k, core, luck), v, slot as int, Held::Memory { alone: true, bytes, at: None }),
        others_same(k, syscall_spec(k, core, luck), v, slot),
{
    let after = syscall_spec(k, core, luck);
    let c = k.caps[v][slot as int].unwrap();
    assert(caps_ok(k.caps[v]));
    assert(after.caps[v] =~= k.caps[v].update(slot as int, Some(Cap { mapped: None, ..c })));
    lemma_same_objects(k, after, v, slot);
}

/// Only what slot `slot` is used for has changed. So everything is lent, or not, as before.
proof fn lemma_same_objects(k: Abs, after: Abs, v: int, slot: u64)
    requires
        0 <= v < threads(), slot < slots(), k.caps.len() == after.caps.len(), k.caps[v][slot as int] is Some, after.caps[v][slot as int] is Some,
        after.caps[v][slot as int].unwrap() == (Cap { mapped: after.caps[v][slot as int].unwrap().mapped, ..k.caps[v][slot as int].unwrap() }),
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && !(t == v && i == slot) ==> #[trigger] after.caps[t][i] == k.caps[t][i],
    ensures
        forall|o: Object| #[trigger] is_lent(after.caps, o) == is_lent(k.caps, o),
        others_same(k, after, v, slot),
{
    assert forall|o: Object| #[trigger] is_lent(after.caps, o) == is_lent(k.caps, o) by {
        assert forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() implies is_copy(after.caps, t, i, o) == is_copy(k.caps, t, i, o) by {
            if !(t == v && i == slot) { assert(after.caps[t][i] == k.caps[t][i]); }
        }
        if is_lent(after.caps, o) { let (t, i) = choose|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && #[trigger] is_copy(after.caps, t, i, o); assert(is_copy(k.caps, t, i, o)); }
        if is_lent(k.caps, o) { let (t, i) = choose|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && #[trigger] is_copy(k.caps, t, i, o); assert(is_copy(after.caps, t, i, o)); }
    }
}

/// `Calls::take_back`, when the kernel says that it has finished. (Until then, we make the same call again. That
/// changes nothing for our other slots either.)
pub proof fn theorem_take_back(k: Abs, core: int, v: int, slot: u64, h: Held, luck: Luck)
    requires
        calls(k, core, v), is_memory(k, v, slot as int, h), h->at is None,
        request(k.regs[v]) == (Request::Revoke { slot, force: true }),
    ensures
        ({
            let after = syscall_spec(k, core, luck);
            &&& result_of(after, core) == OK || result_of(after, core) == UNFINISHED
            &&& result_of(after, core) == OK ==> is_memory(after, v, slot as int, Held::Memory { alone: true, bytes: h->bytes, at: None })
            &&& result_of(after, core) == UNFINISHED ==> is_memory(after, v, slot as int, Held::Memory { alone: false, bytes: h->bytes, at: None })
            &&& others_same(k, after, v, slot)
        }),
{
    hide(syscall_spec);
    let c = k.caps[v][slot as int].unwrap();
    let after = lemma_revoke(k, core, slot, c, luck);
    assert forall|i: int, h: Held| i != slot && #[trigger] is_memory(k, v, i, h) implies is_memory(after, v, i, h) by {
        let d = k.caps[v][i].unwrap();
        assert(!is_copy(k.caps, v, i, c.object));
        assert(after.caps[v][i] == Some(d));
        if is_lent(after.caps, d.object) {
            let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(after.caps, t, j, d.object);
            assert(no_gain(k.caps[t][j], after.caps[t][j]));
            assert(is_copy(k.caps, t, j, d.object));
        }
    }
}

// ------------------------------------------------------------- Messages

/// What goes with an answer, if it is a buffer: all of it, to read and write, but not to pass on.
pub open spec fn lends(p: Pass, slot: u64) -> bool { p.slot == slot && p.send && p.receive && !p.grant && !p.whole && p.badge is None }

/// Nobody but this thread, and whoever waits first at this endpoint, has other capabilities than before.
pub open spec fn only_to_waiting(k: Abs, after: Abs, v: int, r: usize) -> bool {
    forall|t: int| 0 <= t < threads() && t != v && #[trigger] after.caps[t] != k.caps[t] ==>
        k.endpoints[r as int].receivers && k.endpoints[r as int].waiting.len() > 0 && k.endpoints[r as int].waiting[0] == t
}

/// `Calls::answer`, the first half: thread `v` sends an answer with the capability in slot `to`, for endpoint `r`, and
/// lends a buffer with it. It never waits for that. Whatever happens to the answer, only whoever waits at
/// that endpoint can get it, and all else that the server has stays as it is.
pub proof fn theorem_answer_with_buffer(k: Abs, core: int, v: int, to: u64, r: usize, value: u64, slot: u64, bytes: Seq<u8>, luck: Luck)
    requires
        calls(k, core, v), send_right(k.caps[v], to) matches Some((e, _)) && e == r,
        request(k.regs[v]) matches Request::Send { slot: s, msg, wait, pass } && s == to && msg == value && !wait && (pass matches Some(p) && lends(p, slot)),
        is_memory(k, v, slot as int, Held::Memory { alone: true, bytes, at: None }),
    ensures
        syscall_spec(k, core, luck).current[core] == Some(v as usize),
        only_to_waiting(k, syscall_spec(k, core, luck), v, r),
        is_memory(syscall_spec(k, core, luck), v, slot as int, Held::Memory { alone: false, bytes, at: None }),
        others_same(k, syscall_spec(k, core, luck), v, slot),
{
    let after = syscall_spec(k, core, luck);
    let c = k.caps[v][slot as int].unwrap();
    assert(caps_ok(k.caps[v]));
    lemma_first_is_another(k, core, v, r);
    let ep = k.endpoints[r as int];
    assert forall|i: int, h: Held| i != slot && #[trigger] is_memory(k, v, i, h) implies is_memory(after, v, i, h) by {
        let d = k.caps[v][i].unwrap();
        assert(after.caps[v][i] == Some(d));
        if !is_lent(k.caps, d.object) && is_lent(after.caps, d.object) {
            let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(after.caps, t, j, d.object);
            if after.caps[t][j] == k.caps[t][j] { assert(is_copy(k.caps, t, j, d.object)); } else { lemma_two_owned(k, v, i, slot as int); }
        }
    }
}

/// The same without a buffer: a number, or the right to use our own endpoint with a new badge.
pub proof fn theorem_answer(k: Abs, core: int, v: int, to: u64, r: usize, luck: Luck)
    requires
        calls(k, core, v), send_right(k.caps[v], to) matches Some((e, _)) && e == r,
        request(k.regs[v]) matches Request::Send { slot: s, wait, pass, .. } && s == to && !wait
            && (pass matches Some(p) ==> (cap_at(k.caps[v], p.slot) matches Some(c) ==> c.object is Endpoint)),
    ensures
        syscall_spec(k, core, luck).current[core] == Some(v as usize),
        only_to_waiting(k, syscall_spec(k, core, luck), v, r),
        syscall_spec(k, core, luck).caps[v] == k.caps[v],
        forall|i: int, h: Held| #[trigger] is_memory(k, v, i, h) ==> is_memory(syscall_spec(k, core, luck), v, i, h),
{
    let after = syscall_spec(k, core, luck);
    assert(caps_ok(k.caps[v]));
    lemma_first_is_another(k, core, v, r);
    assert(after.caps[v] =~= k.caps[v]);
    assert forall|i: int, h: Held| #[trigger] is_memory(k, v, i, h) implies is_memory(after, v, i, h) by {
        let d = k.caps[v][i].unwrap();
        if !is_lent(k.caps, d.object) && is_lent(after.caps, d.object) {
            let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(after.caps, t, j, d.object);
            assert(after.caps[t][j] == k.caps[t][j] || after.caps[t][j].unwrap().object is Endpoint);
            assert(is_copy(k.caps, t, j, d.object));
        }
    }
}

/// `Calls::receive`, and the second half of `answer`: the server has got a message at once, or it waits. Only the slot
/// for the right to answer can have changed, and there is nothing in it but the right to use an endpoint.
pub proof fn theorem_receive(k: Abs, core: int, v: int, at: u64, into: u64, luck: Luck)
    requires
        calls(k, core, v), request(k.regs[v]) == (Request::Receive { slot: at, into: Some(into) }),
        into < slots(), k.caps[v][into as int] matches Some(c) ==> c.object is Endpoint,
    ensures
        ({
            let after = syscall_spec(k, core, luck);
            &&& after.caps[v][into as int] matches Some(c) ==> c.object is Endpoint
            &&& forall|i: int| 0 <= i < slots() && i != into ==> #[trigger] after.caps[v][i] == k.caps[v][i]
        }),
{
    let after = syscall_spec(k, core, luck);
    assert(caps_ok(k.caps[v]));
    if let Some(e) = receive_right(k.caps[v], at) {
        assert(k.caps[v][at as int] is Some);
        lemma_first_is_another(k, core, v, e);
    }
}

/// Whoever waits first at an endpoint is some other thread.
proof fn lemma_first_is_another(k: Abs, core: int, v: int, r: usize)
    requires calls(k, core, v), r < endpoints(),
    ensures k.endpoints[r as int].waiting.len() > 0 ==> k.endpoints[r as int].waiting[0] != v && k.endpoints[r as int].waiting[0] < threads(),
{
    assert(k.states[v] is Running);
    if k.endpoints[r as int].waiting.len() > 0 {
        assert(k.endpoints[r as int].waiting.contains(k.endpoints[r as int].waiting[0]));
        assert(waits_on(k.states[k.endpoints[r as int].waiting[0] as int], r as int));
    }
}

/// Two pieces of memory that somebody owns have nothing in common.
proof fn lemma_two_owned(k: Abs, v: int, i: int, j: int)
    requires
        k.inv(), 0 <= v < threads(), 0 <= i < slots(), 0 <= j < slots(), i != j,
        k.caps[v][i] matches Some(c) && c.own && c.object is Memory, k.caps[v][j] matches Some(c) && c.own && c.object is Memory,
    ensures !same_object(k.caps[v][i].unwrap().object, k.caps[v][j].unwrap().object), !same_object(k.caps[v][j].unwrap().object, k.caps[v][i].unwrap().object),
{
    reveal(all_compatible);
    assert(coexist(k.caps[v][i], k.spaces[v], k.caps[v][j], k.spaces[v]));
}

} // verus!
