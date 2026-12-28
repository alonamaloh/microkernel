//! Does the kernel do what `files/src/calls.rs` says? The file server is verified with that text, so this matters.
//!
//! Done: taking memory back, mapping and unmapping it; for the slots, and who has the memory. NOT DONE: messages and
//! answers, what is in the memory (`theorem_buffer` in `promises.rs` says that others cannot change it), and all of
//! this over many steps. And nobody checks that the few instructions around `svc` in `user/src/lib.rs` put the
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

} // verus!
