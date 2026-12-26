//! The whole machine, and what is true of everything it can ever do. There is
//! no code here: this is the statement of what the kernel achieves.
//!
//! Read it in this order:
//!   1. Machine    cores, memory, page tables, and the steps they can take
//!   2. Influence  who can affect whom, and who can ever hold what
//!   3. Theorems   the invariant holds forever, and integrity
//!   4. Proofs

use crate::context::*;
use crate::ipc::*;
use crate::paging::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------- 1. Machine

pub ghost struct System {
    pub kernel: Abs,
    /// The registers in each core, while it runs a user thread.
    pub cpu: Seq<Regs>,
    /// Physical memory: the 8 bytes at each address that is a multiple of 8.
    pub mem: spec_fn(int) -> u64,
    /// The page tables the kernel built at boot. They never change.
    pub tables: PageTables,
    /// Addresses of device registers, which can change by themselves.
    pub devices: spec_fn(int) -> bool,
}

pub ghost enum Step {
    /// User code runs for a while on a core. It can do anything at all to its
    /// registers, and to the memory that the MMU lets it write.
    User { core: int },
    /// A core enters the kernel, which does what its specification says.
    Kernel { core: int, event: Event },
    /// A device changes its own registers. (No device writes to memory: that
    /// would need an IOMMU to control, and we have neither.)
    Device,
}

/// The real MMU, reading the real memory, translates `va` for thread `t` to
/// physical address `pa` with these rights.
pub open spec fn reaches(s: System, t: int, va: int, pa: int, rights: Rights) -> bool {
    walk(s.mem, s.tables.pa(s.kernel.spaces[t] as int), va) == (Walk::Page { pa, rights })
}

pub open spec fn can_read(s: System, t: int, pa: int) -> bool {
    exists|va: int, rights: Rights| #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access
}

pub open spec fn can_write(s: System, t: int, pa: int) -> bool {
    exists|va: int, rights: Rights| #[trigger] reaches(s, t, va, pa, rights)
        && rights.el0_access && rights.writable
}

pub open spec fn in_tables(s: System, pa: int) -> bool {
    s.tables.base <= pa < s.tables.base + TABLES * 4096
}

pub open spec fn in_kernel(s: System, pa: int) -> bool {
    s.tables.kernel_lo <= pa < s.tables.kernel_hi
}

/// Can the machine go from `s` to `s2` with this step?
pub open spec fn next(s: System, s2: System, step: Step) -> bool {
    &&& s2.tables == s.tables && s2.devices == s.devices
    &&& match step {
        Step::User { core } => {
            let t = s.kernel.current[core].unwrap() as int;
            &&& 0 <= core < CORES && s.kernel.current[core] is Some
            &&& s2.kernel == s.kernel
            &&& s2.cpu.len() == CORES && user_mode(s2.cpu[core])
            &&& forall|c: int| 0 <= c < CORES && c != core ==> #[trigger] s2.cpu[c] == s.cpu[c]
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==> can_write(s, t, pa)
        }
        Step::Kernel { core, event } => {
            &&& 0 <= core < CORES
            &&& event matches Event::Interrupt { endpoint } ==> endpoint < ENDPOINTS
            &&& s2.kernel == handle_spec(s.kernel, core, s.cpu[core], event)
            &&& s2.cpu == match s2.kernel.current[core] {
                    Some(t) => s.cpu.update(core, s2.kernel.regs[t as int]),
                    None => s.cpu,
                }
            // The kernel writes only its own memory, and not the page tables.
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==>
                    in_kernel(s, pa) && !in_tables(s, pa)
        }
        Step::Device => {
            &&& s2.kernel == s.kernel && s2.cpu == s.cpu
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==> (s.devices)(pa)
        }
    }
}

/// What must be true at boot, and then always is.
pub open spec fn inv(s: System) -> bool {
    &&& s.kernel.inv()
    &&& s.tables.inv()
    &&& s.tables.in_memory(s.mem)
    &&& s.cpu.len() == CORES
    &&& forall|c: int| 0 <= c < CORES && s.kernel.current[c] is Some ==>
            user_mode(#[trigger] s.cpu[c])
    &&& forall|t: int| 0 <= t < THREADS ==>
            s.tables.is_root(#[trigger] s.kernel.spaces[t] as int)
    &&& forall|pa: int| #[trigger] (s.devices)(pa) ==> !in_kernel(s, pa)
}

/// A run of the machine: any interleaving of any steps, for any length.
pub open spec fn is_run(states: Seq<System>, steps: Seq<Step>) -> bool {
    &&& states.len() == steps.len() + 1
    &&& inv(states[0])
    &&& forall|i: int| 0 <= i < steps.len() ==>
            next(states[i], states[i + 1], #[trigger] steps[i])
}

// ----------------------------------------------------------- 2. Influence

/// Can thread `a` send to an endpoint where `v` can receive, or take messages
/// from an endpoint where `v` can send?
pub open spec fn can_communicate(s: System, a: int, v: int) -> bool {
    ||| exists|e: usize, b: u64| #[trigger] may_send(s.kernel.caps[a], e, b)
            && may_receive(s.kernel.caps[v], e)
    ||| exists|e: usize, b: u64| #[trigger] may_send(s.kernel.caps[v], e, b)
            && may_receive(s.kernel.caps[a], e)
}

/// Can thread `a` write memory that `v` can read?
pub open spec fn can_change_memory(s: System, a: int, v: int) -> bool {
    exists|pa: int| #[trigger] can_write(s, a, pa) && can_read(s, v, pa)
}

/// A policy is a list of all the capabilities that each thread may EVER hold.
pub type Policy = spec_fn(int, Cap) -> bool;

/// Does the policy allow everything that threads hold in this state?
pub open spec fn allows(policy: Policy, s: Abs) -> bool {
    forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
        && (#[trigger] s.caps[t][i]) is Some ==> policy(t, s.caps[t][i].unwrap())
}

/// Does the policy take into account what threads can pass on? If it lets `x`
/// hold `d` with the right to grant it, and send to `t`, then it must also let
/// `t` hold any copy of `d`.
pub open spec fn is_closed(policy: Policy) -> bool {
    forall|x: int, t: int, to: Cap, from: Cap, d: Cap, c: Cap|
        #[trigger] policy(x, to) && #[trigger] policy(t, from) && #[trigger] policy(x, d)
            && to.send && from.receive && to.endpoint == from.endpoint
            && d.grant && #[trigger] weaker(c, d) ==> policy(t, c)
}

/// By this policy, can `a` ever communicate with `v`, in either direction?
pub open spec fn may_ever_communicate(policy: Policy, a: int, v: int) -> bool {
    exists|c: Cap, d: Cap| #[trigger] policy(a, c) && #[trigger] policy(v, d)
        && c.endpoint == d.endpoint && (c.send && d.receive || c.receive && d.send)
}

/// The thread on whose behalf a step happens, if any.
pub open spec fn actor(s: System, step: Step) -> Option<usize> {
    match step {
        Step::User { core } => s.kernel.current[core],
        Step::Kernel { core, .. } => s.kernel.current[core],
        Step::Device => None,
    }
}

/// Is this step a device interrupt that `v` may receive?
pub open spec fn interrupts(s: System, step: Step, v: int) -> bool {
    step matches Step::Kernel { event: Event::Interrupt { endpoint }, .. }
        && may_receive(s.kernel.caps[v], endpoint)
}

/// Thread `v`'s registers, wherever they are.
pub open spec fn registers(s: System, v: int) -> Regs {
    match s.kernel.states[v] {
        State::Running(core) => s.cpu[core as int],
        _ => s.kernel.regs[v],
    }
}

/// Nothing about thread `v` changed, except perhaps whether it has a core.
pub open spec fn undisturbed(s: System, s2: System, v: int) -> bool {
    &&& registers(s2, v) == registers(s, v)
    &&& s2.kernel.states[v] == s.kernel.states[v]
            || can_run(s.kernel.states[v]) && can_run(s2.kernel.states[v])
    &&& s2.kernel.caps[v] == s.kernel.caps[v]
    &&& forall|pa: int| #[trigger] can_read(s, v, pa) && !(s.devices)(pa) ==>
            (s2.mem)(pa) == (s.mem)(pa)
}

// ------------------------------------------------------------ 3. Theorems

/// THE INVARIANT HOLDS FOREVER, in every run, whatever user programs do.
pub proof fn theorem_invariant(states: Seq<System>, steps: Seq<Step>, i: int)
    requires is_run(states, steps), 0 <= i < states.len(),
    ensures inv(states[i]),
    decreases i,
{
    if i > 0 {
        theorem_invariant(states, steps, i - 1);
        let step = steps[i - 1];
        lemma_step_inv(states[i - 1], states[i], step);
    }
}

/// THE POLICY HOLDS FOREVER. Write down who may ever hold what. If that covers
/// what threads have at boot, and what they are allowed to pass on, then nobody
/// ever holds anything else.
pub proof fn theorem_policy(states: Seq<System>, steps: Seq<Step>, i: int, policy: Policy)
    requires
        is_run(states, steps), 0 <= i < states.len(),
        allows(policy, states[0].kernel), is_closed(policy),
    ensures allows(policy, states[i].kernel),
    decreases i,
{
    if i > 0 {
        theorem_policy(states, steps, i - 1, policy);
        theorem_invariant(states, steps, i - 1);
        lemma_step_policy(states[i - 1], states[i], steps[i - 1], policy);
    }
}

/// If nobody may pass on anything at boot, then what threads have at boot is
/// already such a policy: nobody ever gains anything.
pub proof fn theorem_nothing_to_grant(s: Abs)
    requires
        forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
            && (#[trigger] s.caps[t][i]) is Some ==> !s.caps[t][i].unwrap().grant,
    ensures allows(held_in(s), s), is_closed(held_in(s)),
{
}

/// The policy that allows exactly what threads have in this state.
pub open spec fn held_in(s: Abs) -> Policy {
    |t: int, c: Cap| 0 <= t < THREADS
        && exists|i: int| 0 <= i < SLOTS && #[trigger] s.caps[t][i] == Some(c)
}

/// INTEGRITY. Suppose that, by a policy as above, thread `a` can never
/// communicate with thread `v`, and that `a` cannot write memory that `v` reads.
/// Then in every run, no step on `a`'s behalf disturbs `v`: not its registers,
/// not its memory, not its capabilities, not what it is waiting for. Neither
/// does any step on nobody's behalf, such as an idle core looking for work, or
/// an interrupt from a device that `v` does not serve.
///
/// This is about what `a` does directly. It can still ask a server that both
/// of them use, and what the server then does is up to the server. `a` can also
/// take CPU time from `v`, as far as their priorities allow.
pub proof fn theorem_integrity(
    states: Seq<System>, steps: Seq<Step>, policy: Policy, v: int, i: int)
    requires
        is_run(states, steps), 0 <= v < THREADS, 0 <= i < steps.len(),
        allows(policy, states[0].kernel), is_closed(policy),
        match actor(states[i], steps[i]) {
            Some(a) => a != v && !may_ever_communicate(policy, a as int, v)
                && !can_change_memory(states[0], a as int, v),
            None => true,
        },
        !interrupts(states[i], steps[i], v),
    ensures undisturbed(states[i], states[i + 1], v),
{
    theorem_invariant(states, steps, i);
    let step = steps[i];
    if let Some(a) = actor(states[i], step) {
        assert(a < THREADS);
        theorem_memory_is_fixed(states, steps, i, a as int, v);
        theorem_policy(states, steps, i, policy);
        lemma_policy_communicate(states[i], policy, a as int, v);
    }
    lemma_step_integrity(states[i], states[i + 1], step, v);
}

/// NOBODY GAINS MEMORY. Address spaces are the way they were at boot.
pub proof fn theorem_memory_is_fixed(
    states: Seq<System>, steps: Seq<Step>, i: int, a: int, v: int)
    requires
        is_run(states, steps), 0 <= i < states.len(), 0 <= a < THREADS, 0 <= v < THREADS,
    ensures can_change_memory(states[i], a, v) == can_change_memory(states[0], a, v),
    decreases i,
{
    if i > 0 {
        theorem_memory_is_fixed(states, steps, i - 1, a, v);
        theorem_invariant(states, steps, i - 1);
        theorem_invariant(states, steps, i);
        let (s, s2, step) = (states[i - 1], states[i], steps[i - 1]);
        lemma_step_spaces(s, s2, step);
        lemma_same_reach(s, s2, a);
        lemma_same_reach(s, s2, v);
        assert forall|pa: int| #[trigger] can_write(s2, a, pa) == can_write(s, a, pa) by {}
        assert forall|pa: int| #[trigger] can_read(s2, v, pa) == can_read(s, v, pa) by {}
        assert(can_change_memory(s2, a, v) == can_change_memory(s, a, v)) by {
            if can_change_memory(s, a, v) {
                let pa = choose|pa: int| #[trigger] can_write(s, a, pa) && can_read(s, v, pa);
                assert(can_write(s2, a, pa) && can_read(s2, v, pa));
            }
        }
    }
}

// -------------------------------------------------------------- 4. Proofs

/// User code cannot write the kernel's memory.
proof fn lemma_user_cannot_write_kernel(s: System, t: int, pa: int)
    requires inv(s), 0 <= t < THREADS, can_write(s, t, pa) || can_read(s, t, pa),
    ensures !in_kernel(s, pa),
{
    assert(s.tables.is_root(s.kernel.spaces[t] as int));
    let (va, rights) = choose|va: int, rights: Rights|
        #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access;
    s.tables.theorem_protection(s.mem, s.kernel.spaces[t] as int, va);
}

/// If the tables' memory did not change, they are still there.
proof fn lemma_tables_stay(s: System, s2: System)
    requires
        inv(s), s2.tables == s.tables,
        forall|pa: int| in_tables(s, pa) ==> #[trigger] (s2.mem)(pa) == (s.mem)(pa),
    ensures s2.tables.in_memory(s2.mem),
{
    assert forall|t: int, j: int| 0 <= t < TABLES && 0 <= j < 512 implies
        (s2.mem)(s2.tables.pa(t) + 8 * j) == #[trigger] s2.tables.entry(t, j) by {
        assert(in_tables(s, s.tables.pa(t) + 8 * j));
        assert((s.mem)(s.tables.pa(t) + 8 * j) == s.tables.entry(t, j));
    }
}

proof fn lemma_step_spaces(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures s2.kernel.spaces == s.kernel.spaces,
{
}

/// One step of the policy theorem.
proof fn lemma_step_policy(s: System, s2: System, step: Step, policy: Policy)
    requires inv(s), next(s, s2, step), allows(policy, s.kernel), is_closed(policy),
    ensures allows(policy, s2.kernel),
{
    let (k, k2) = (s.kernel, s2.kernel);
    assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
        && (#[trigger] k2.caps[t][i]) is Some implies policy(t, k2.caps[t][i].unwrap()) by {
        if k2.caps[t][i] == k.caps[t][i] {
            assert(k.caps[t][i] is Some);
        } else if let Step::Kernel { core, event } = step {
            assert(event is SystemCall && k.current[core] is Some) by {
                if !(event is SystemCall && k.current[core] is Some) {
                    lemma_only_calls_give(k, core, s.cpu[core], event);
                }
            }
            let ran = user_ran(k, core, s.cpu[core]);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            theorem_authority_needs_permission(ran, core, t, i);
            assert(k2.caps == syscall_spec(ran, core).caps);
            let c = k2.caps[t][i].unwrap();
            assert(may_be_given(ran, t, c));
            let (x, e, b) = choose|x: int, e: usize, b: u64| 0 <= x < THREADS
                && #[trigger] may_send(k.caps[x], e, b) && may_receive(k.caps[t], e)
                && may_give(k.caps[x], Some(c));
            let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] k.caps[x][j]) is Some
                && k.caps[x][j].unwrap().endpoint == e && k.caps[x][j].unwrap().send;
            let l = choose|l: int| 0 <= l < SLOTS && (#[trigger] k.caps[t][l]) is Some
                && k.caps[t][l].unwrap().endpoint == e && k.caps[t][l].unwrap().receive;
            let g = choose|g: int| 0 <= g < SLOTS && (#[trigger] k.caps[x][g]) is Some
                && k.caps[x][g].unwrap().grant && weaker(c, k.caps[x][g].unwrap());
            let (to, from, d) =
                (k.caps[x][j].unwrap(), k.caps[t][l].unwrap(), k.caps[x][g].unwrap());
            assert(policy(x, to) && policy(t, from) && policy(x, d) && weaker(c, d));
        }
    }
}

/// No event but a system call changes anyone's capabilities.
proof fn lemma_only_calls_give(k: Abs, core: int, regs: Regs, event: Event)
    requires
        k.inv(), 0 <= core < CORES, event_ok(k, core, regs, event),
        !(event is SystemCall && k.current[core] is Some),
    ensures handle_spec(k, core, regs, event).caps =~= k.caps,
{
}

/// If the policy rules out communication, then it is impossible right now.
proof fn lemma_policy_communicate(s: System, policy: Policy, a: int, v: int)
    requires
        0 <= a < THREADS, 0 <= v < THREADS, allows(policy, s.kernel),
        !may_ever_communicate(policy, a, v),
    ensures !can_communicate(s, a, v),
{
    let (ca, cv) = (s.kernel.caps[a], s.kernel.caps[v]);
    assert forall|e: usize, b: u64| !(#[trigger] may_send(ca, e, b) && may_receive(cv, e)) by {
        if may_send(ca, e, b) && may_receive(cv, e) {
            let i = choose|i: int| 0 <= i < SLOTS && (#[trigger] ca[i]) is Some
                && ca[i].unwrap().endpoint == e && ca[i].unwrap().send;
            let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] cv[j]) is Some
                && cv[j].unwrap().endpoint == e && cv[j].unwrap().receive;
            assert(policy(a, s.kernel.caps[a][i].unwrap()));
            assert(policy(v, s.kernel.caps[v][j].unwrap()));
        }
    }
    assert forall|e: usize, b: u64| !(#[trigger] may_send(cv, e, b) && may_receive(ca, e)) by {
        if may_send(cv, e, b) && may_receive(ca, e) {
            let i = choose|i: int| 0 <= i < SLOTS && (#[trigger] cv[i]) is Some
                && cv[i].unwrap().endpoint == e && cv[i].unwrap().send;
            let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] ca[j]) is Some
                && ca[j].unwrap().endpoint == e && ca[j].unwrap().receive;
            assert(policy(v, s.kernel.caps[v][i].unwrap()));
            assert(policy(a, s.kernel.caps[a][j].unwrap()));
        }
    }
}

proof fn lemma_step_inv(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures inv(s2),
{
    lemma_step_spaces(s, s2, step);
    match step {
        Step::User { core } => {
            let t = s.kernel.current[core].unwrap() as int;
            assert forall|pa: int| in_tables(s, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_user_cannot_write_kernel(s, t, pa); }
            }
            lemma_tables_stay(s, s2);
            assert forall|c: int| 0 <= c < CORES && s2.kernel.current[c] is Some implies
                user_mode(#[trigger] s2.cpu[c]) by {
                if c != core { assert(s2.cpu[c] == s.cpu[c]); }
            }
        }
        Step::Kernel { core, event } => {
            lemma_tables_stay(s, s2);
            lemma_kernel_step(s, core, event);
            assert forall|c: int| 0 <= c < CORES && s2.kernel.current[c] is Some implies
                user_mode(#[trigger] s2.cpu[c]) by {
                if c == core {
                    assert(user_mode(s2.kernel.regs[s2.kernel.current[c].unwrap() as int]));
                } else {
                    assert(user_mode(s.cpu[c]));
                }
            }
        }
        Step::Device => { lemma_tables_stay(s, s2); }
    }
}

/// A kernel entry keeps the invariant, and leaves other cores' threads alone.
proof fn lemma_kernel_step(s: System, core: int, event: Event)
    requires
        inv(s), 0 <= core < CORES,
        event matches Event::Interrupt { endpoint } ==> endpoint < ENDPOINTS,
    ensures ({
        let k2 = handle_spec(s.kernel, core, s.cpu[core], event);
        &&& k2.inv()
        &&& forall|c: int| 0 <= c < CORES && c != core ==>
                #[trigger] k2.current[c] == s.kernel.current[c]
    }),
{
    theorem_entries_keep_invariant(s.kernel, core, s.cpu[core], event);
}

/// While the page tables stay in memory, the MMU's answers never change.
proof fn lemma_same_reach(s: System, s2: System, t: int)
    requires
        inv(s), inv(s2), 0 <= t < THREADS, s2.tables == s.tables,
        s2.kernel.spaces == s.kernel.spaces,
    ensures
        forall|va: int, pa: int, rights: Rights|
            #[trigger] reaches(s2, t, va, pa, rights) == reaches(s, t, va, pa, rights),
        forall|pa: int| #[trigger] can_write(s2, t, pa) == can_write(s, t, pa),
        forall|pa: int| #[trigger] can_read(s2, t, pa) == can_read(s, t, pa),
{
    let r = s.kernel.spaces[t] as int;
    assert(s.tables.is_root(r));
    assert forall|va: int, pa: int, rights: Rights|
        #[trigger] reaches(s2, t, va, pa, rights) == reaches(s, t, va, pa, rights) by {
        s.tables.theorem_walk(s.mem, r, va);
        s.tables.theorem_walk(s2.mem, r, va);
    }
    assert forall|pa: int| #[trigger] can_write(s2, t, pa) == can_write(s, t, pa) by {
        if can_write(s, t, pa) {
            let (va, rights) = choose|va: int, rights: Rights|
                #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access && rights.writable;
            assert(reaches(s2, t, va, pa, rights));
        }
        if can_write(s2, t, pa) {
            let (va, rights) = choose|va: int, rights: Rights|
                #[trigger] reaches(s2, t, va, pa, rights) && rights.el0_access && rights.writable;
            assert(reaches(s, t, va, pa, rights));
        }
    }
    assert forall|pa: int| #[trigger] can_read(s2, t, pa) == can_read(s, t, pa) by {
        if can_read(s, t, pa) {
            let (va, rights) = choose|va: int, rights: Rights|
                #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access;
            assert(reaches(s2, t, va, pa, rights));
        }
        if can_read(s2, t, pa) {
            let (va, rights) = choose|va: int, rights: Rights|
                #[trigger] reaches(s2, t, va, pa, rights) && rights.el0_access;
            assert(reaches(s, t, va, pa, rights));
        }
    }
}

/// One step of the integrity theorem.
proof fn lemma_step_integrity(s: System, s2: System, step: Step, v: int)
    requires
        inv(s), next(s, s2, step), 0 <= v < THREADS,
        actor(s, step) != Some(v as usize),
        actor(s, step) is Some ==> !can_communicate(s, actor(s, step).unwrap() as int, v)
            && !can_change_memory(s, actor(s, step).unwrap() as int, v),
        !interrupts(s, step, v),
    ensures undisturbed(s, s2, v),
{
    lemma_step_spaces(s, s2, step);
    assert forall|pa: int| #[trigger] can_read(s, v, pa) && !(s.devices)(pa) implies
        (s2.mem)(pa) == (s.mem)(pa) by {
        lemma_user_cannot_write_kernel(s, v, pa);
        if (s2.mem)(pa) != (s.mem)(pa) {
            if let Step::User { core } = step {
                let a = s.kernel.current[core].unwrap() as int;
                assert(can_write(s, a, pa) && can_read(s, v, pa));
                assert(can_change_memory(s, a, v));
            }
        }
    }
    if let Step::Kernel { core, event } = step {
        lemma_kernel_step(s, core, event);
        lemma_kernel_integrity(s, core, event, v);
        if let State::Running(c) = s.kernel.states[v] {
            assert(s.kernel.current[c as int] == Some(v as usize));
        }
        if let State::Running(c) = s2.kernel.states[v] {
            assert(s2.kernel.current[c as int] == Some(v as usize));
        }
    }
}

/// The kernel's part: neither handling the event nor scheduling disturbs `v`.
proof fn lemma_kernel_integrity(s: System, core: int, event: Event, v: int)
    requires
        inv(s), 0 <= core < CORES, 0 <= v < THREADS,
        s.kernel.current[core] != Some(v as usize),
        s.kernel.current[core] is Some ==>
            !can_communicate(s, s.kernel.current[core].unwrap() as int, v),
        event matches Event::Interrupt { endpoint } ==>
            endpoint < ENDPOINTS && !may_receive(s.kernel.caps[v], endpoint),
    ensures ({
        let k2 = handle_spec(s.kernel, core, s.cpu[core], event);
        &&& k2.regs[v] == s.kernel.regs[v]
        &&& k2.caps[v] == s.kernel.caps[v]
        &&& k2.states[v] == s.kernel.states[v]
                || s.kernel.states[v] is Ready && k2.states[v] == State::Running(core as usize)
    }),
{
    let k = s.kernel;
    let handled = event_spec(k, core, s.cpu[core], event);
    theorem_entries_keep_invariant(k, core, s.cpu[core], event);
    if let Event::Interrupt { endpoint } = event {
        // Whoever gets the message was waiting there, so may receive there.
        let waiting = k.endpoints[endpoint as int].waiting;
        if waiting.len() > 0 { assert(waiting.contains(waiting[0])); }
    } else if let Some(a) = k.current[core] {
        let ran = user_ran(k, core, s.cpu[core]);
        theorem_user_code_is_harmless(k, core, s.cpu[core]);
        theorem_isolation(ran, core, v);
        // Whoever waits on an endpoint has a capability for it, so if `a` had
        // been able to wake `v`, they could communicate.
        match k.states[v] {
            State::BlockedReceiving { endpoint, .. } => {
                assert(may_receive(k.caps[v], endpoint));
                assert forall|mail: Mail|
                    !#[trigger] may_mail(k.caps[a as int], endpoint, mail) by {
                    assert(!may_send(k.caps[a as int], endpoint, mail.badge));
                }
            }
            State::BlockedSending { endpoint, badge, .. } => {
                assert(may_send(k.caps[v], endpoint, badge));
                assert(!may_receive(k.caps[a as int], endpoint));
            }
            _ => {}
        }
    }
    assert(handled.states[v] == k.states[v] && handled.regs[v] == k.regs[v]);
    assert(handled.caps[v] == k.caps[v]);
    lemma_schedule_integrity(handled, core, v);
}

// ------------------------------------------------------- 5. Sanity checks

/// A theorem says nothing if its assumptions can never hold. This builds a
/// kernel and page tables with our real code, and checks that they do hold.
/// Thread 0 may send to thread 1, and pass on that right; the others are on
/// their own. Never run.
pub fn example(tables: &mut PageTables, base: u64) -> (ok: bool)
    requires base % 4096 == 0, base + TABLES * 4096 <= 0x1_0000_0000_0000,
{
    tables.init(base, base, base + TABLES as u64 * 4096);
    let Some(space) = tables.new_space() else { return false; };
    let send = Some(Cap { endpoint: 0, send: true, receive: false, grant: true, badge: 1 });
    let receive = Some(Cap { endpoint: 0, send: false, receive: true, grant: false, badge: 0 });
    let mut k = Kernel::new([false; ENDPOINTS]);
    let boot = Context::starting_at(0);
    k.start(0, boot, space, [send, None, None, None], 1);
    k.start(1, boot, space, [receive, None, None, None], 1);
    let mut t = 2;
    while t < THREADS
        invariant
            k.inv(), 2 <= t <= THREADS, user_mode(boot@),
            forall|i: int| 0 <= i < t ==> #[trigger] k@.spaces[i] == space,
            forall|i: int| t <= i < THREADS ==> #[trigger] k@.states[i] == State::Inactive,
            k@.caps[0][0] == send, k@.caps[1][0] == receive,
            forall|u: int, i: int| 0 <= u < 2 && 1 <= i < SLOTS ==>
                #[trigger] k@.caps[u][i] is None,
            forall|u: int, i: int| 2 <= u < t && 0 <= i < SLOTS ==>
                #[trigger] k@.caps[u][i] is None,
        decreases THREADS - t,
    {
        k.start(t, boot, space, [None; SLOTS], 1);
        t += 1;
    }
    proof {
        lemma_example(k@, *tables, space);
    }
    true
}

proof fn lemma_example(k: Abs, tables: PageTables, space: usize)
    requires
        k.inv(), tables.inv(), tables.is_root(space as int),
        forall|t: int| 0 <= t < THREADS ==> #[trigger] k.spaces[t] == space,
        tables.maps@[space as int] == Map::<int, Mapping>::empty(),
        k.caps[0][0] == Some(
            Cap { endpoint: 0, send: true, receive: false, grant: true, badge: 1 }),
        k.caps[1][0] == Some(
            Cap { endpoint: 0, send: false, receive: true, grant: false, badge: 0 }),
        forall|u: int, i: int| 0 <= u < 2 && 1 <= i < SLOTS ==> #[trigger] k.caps[u][i] is None,
        forall|u: int, i: int| 2 <= u < THREADS && 0 <= i < SLOTS ==>
            #[trigger] k.caps[u][i] is None,
{
    let s = System {
        kernel: k,
        cpu: Seq::new(CORES as nat, |c: int| k.regs[0]),
        mem: tables.mem(),
        tables,
        devices: |pa: int| false,
    };
    tables.lemma_mem_contains_tables();
    assert(user_mode(k.regs[0]));
    assert(inv(s));
    // So a run exists: at least the one with no steps.
    assert(is_run(seq![s], Seq::empty()));
    // Threads 0 and 1 may pass around whatever concerns endpoint 0.
    let policy: Policy = |t: int, c: Cap| 0 <= t < 2 && c.endpoint == 0;
    assert(allows(policy, k) && is_closed(policy));
    assert(policy(0, k.caps[0][0].unwrap()) && policy(1, k.caps[1][0].unwrap()));
    assert(may_ever_communicate(policy, 0, 1));
    // But nobody can ever influence thread 2, so integrity protects it from all.
    assert forall|a: int| 0 <= a < THREADS && a != 2 implies
        !#[trigger] may_ever_communicate(policy, a, 2) && !can_change_memory(s, a, 2) by {
        assert(k.spaces[a] == space);
        assert forall|pa: int| !#[trigger] can_write(s, a, pa) by {
            assert forall|va: int, rights: Rights|
                !#[trigger] reaches(s, a, va, pa, rights) by {
                tables.theorem_walk(s.mem, space as int, va);
            }
        }
    }
}

} // verus!
