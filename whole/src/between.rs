//! What others do between two calls of the file server. `files/src/calls.rs` says that nothing changes then: what the
//! server owns stays in its slots, and what is in memory that it has alone stays the same. Here is why, for any
//! number of steps by any other threads, on any cores, and by devices.

use crate::calls::is_memory;
use files::calls::Held;
use kernel::ipc::*;
use kernel::promises::*;
use kernel::sizes::*;
use kernel::system::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

/// Memory has 8 bytes at each address that is a multiple of 8, the lowest one first.
pub open spec fn byte_at(mem: spec_fn(int) -> u64, pa: int) -> u8 { (mem(pa / 8 * 8) >> ((pa % 8 * 8) as u64)) as u8 }

pub open spec fn frame_of(c: Cap) -> int { match c.object { Object::Memory { frame, .. } => frame as int, _ => 0 } }

/// Is none of this the kernel's own memory? The kernel checks that before anybody can see it.
pub open spec fn is_outside(s: System, c: Cap, length: int) -> bool { forall|pa: int| frame_of(c) <= pa < frame_of(c) + length ==> !#[trigger] in_kernel(s, pa) }

/// ALL OF WHAT THE SERVER BELIEVES about slot `i`: also what is in the memory, if it has that alone.
pub open spec fn is_there(s: System, v: int, i: int, h: Held) -> bool {
    &&& is_memory(s.kernel, v, i, h)
    &&& h matches Held::Memory { alone, bytes, .. } && (alone ==> {
            let c = s.kernel.caps[v][i].unwrap();
            // (Real memory, not the registers of a device.)
            &&& ram() <= frame_of(c) && is_outside(s, c, bytes.len() as int)
            &&& forall|j: int| 0 <= j < bytes.len() ==> #[trigger] bytes[j] == byte_at(s.mem, frame_of(c) + j)
        })
}

proof fn lemma_one_step(s: System, s2: System, step: Step, v: int, e: usize, i: int, h: Held)
    requires
        inv(s), inv(s2), next(s, s2, step), serves(s.kernel, v, e), is_there(s, v, i, h), !is_sending(s.kernel, v, i), actor(s, step) != Some(v as usize),
    ensures is_there(s2, v, i, h),
{
    let c = s.kernel.caps[v][i].unwrap();
    let (alone, bytes) = (h->alone, h->bytes);
    assert(caps_ok(s.kernel.caps[v]));
    assert(has_own(s.kernel, v, i, c));
    theorem_owner_keeps(s, s2, step, v, e, i, c);
    if alone {
        let frame = frame_of(c);
        assert(has_alone(s.kernel, v, i, c));
        assert forall|pa: int| frame <= pa < frame + bytes.len() implies !#[trigger] in_kernel(s2, pa) by {
            lemma_same_page(frame, c.object->pages as int, pa - frame);
            assert(!in_kernel(s, pa));
            theorem_alone(s, s2, step, v, e, i, c, pa);
        }
        assert forall|j: int| 0 <= j < bytes.len() implies #[trigger] bytes[j] == byte_at(s2.mem, frame + j) by {
            let pa = (frame + j) / 8 * 8;
            lemma_same_page(frame, c.object->pages as int, j);
            assert(!in_kernel(s, pa));
            theorem_alone(s, s2, step, v, e, i, c, pa);
        }
        // Nobody has got a copy.
        assert(bytes.len() > 0);
        lemma_not_lent(s, s2, step, v, e, i, c);
    }
}

/// A word lies in one page, and pages begin at multiples of 4096.
proof fn lemma_same_page(frame: int, pages: int, j: int)
    requires 0 <= frame, frame % 4096 == 0, 0 <= j < pages * 4096, frame + pages * 4096 <= 0x1_0000_0000_0000,
    ensures ({
        let (pa, word) = (frame + j, (frame + j) / 8 * 8);
        &&& frame <= word <= pa && word < frame + pages * 4096
        &&& frame <= page_of(pa) < frame + pages * 4096 && (page_of(pa) - frame) % 4096 == 0 && page_of(word) == page_of(pa)
    }),
{
}

/// While the server has it alone, nobody can get a copy.
proof fn lemma_not_lent(s: System, s2: System, step: Step, v: int, e: usize, i: int, c: Cap)
    requires inv(s), inv(s2), next(s, s2, step), serves(s.kernel, v, e), has_alone(s.kernel, v, i, c), has_alone(s2.kernel, v, i, c),
    ensures !is_lent(s2.kernel.caps, c.object),
{
    let k = s2.kernel;
    if is_lent(k.caps, c.object) {
        let (t, j) = choose|t: int, j: int| 0 <= t < threads() && 0 <= j < slots() && #[trigger] is_copy(k.caps, t, j, c.object);
        reveal(all_compatible);
        assert(coexist(k.caps[v][i], k.spaces[v], k.caps[t][j], k.spaces[t]));
    }
}

/// NOTHING CHANGES BETWEEN TWO CALLS. In any run of the machine, as long as the server itself does nothing, everything
/// stays in its slots, and every byte in memory that it has alone stays as it is. (`from` and `to` are the numbers of
/// two moments.)
pub proof fn theorem_between(states: Seq<System>, steps: Seq<Step>, v: int, e: usize, from: int, to: int, i: int, h: Held)
    requires
        is_run(states, steps), serves(states[0].kernel, v, e), is_careful_run(states, steps, v, e), 0 <= from <= to < states.len(),
        is_there(states[from], v, i, h),
        forall|n: int| from <= n < to ==> actor(states[n], #[trigger] steps[n]) != Some(v as usize),
        // It does not wait for somebody to take this from it. (The file server never does: its answers do not wait.)
        forall|n: int| from <= n < to ==> !is_sending((#[trigger] states[n]).kernel, v, i),
    ensures is_there(states[to], v, i, h),
    decreases to - from,
{
    if from < to {
        theorem_between(states, steps, v, e, from, to - 1, i, h);
        theorem_serves(states, steps, v, e, to - 1);
        theorem_serves(states, steps, v, e, to);
        assert(next(states[to - 1], states[to - 1 + 1], steps[to - 1]));
        lemma_one_step(states[to - 1], states[to], steps[to - 1], v, e, i, h);
    }
}

/// AND THE SAME DURING ITS OWN CALLS. `calls.rs` says for each call what is in which slot afterwards. Wherever the
/// server had memory alone, and still has, every byte is as before: the kernel writes nothing there. (`h` and `now` can
/// differ in where the server sees it.)
pub proof fn theorem_during(s: System, s2: System, step: Step, v: int, i: int, h: Held, now: Held)
    requires
        inv(s), next(s, s2, step), step is Kernel, 0 <= v < threads(), is_there(s, v, i, h), h->alone,
        is_memory(s2.kernel, v, i, now), now->alone, now->bytes == h->bytes, s2.kernel.caps[v][i].unwrap().object == s.kernel.caps[v][i].unwrap().object,
    ensures is_there(s2, v, i, now),
{
    let (c, d) = (s.kernel.caps[v][i].unwrap(), s2.kernel.caps[v][i].unwrap());
    let (bytes, frame) = (h->bytes, frame_of(c));
    assert(caps_ok(s.kernel.caps[v]));
    assert(has_alone(s.kernel, v, i, c) && has_alone(s2.kernel, v, i, d));
    assert forall|pa: int| frame <= pa < frame + bytes.len() implies !#[trigger] in_kernel(s2, pa) by {
        lemma_same_page(frame, c.object->pages as int, pa - frame);
        assert(!in_kernel(s, pa));
        theorem_kernel_stays_out(s, s2, step, v, i, c, d, pa);
    }
    assert forall|j: int| 0 <= j < bytes.len() implies #[trigger] bytes[j] == byte_at(s2.mem, frame + j) by {
        let pa = (frame + j) / 8 * 8;
        lemma_same_page(frame, c.object->pages as int, j);
        assert(!in_kernel(s, pa));
        theorem_kernel_stays_out(s, s2, step, v, i, c, d, pa);
    }
}

} // verus!
