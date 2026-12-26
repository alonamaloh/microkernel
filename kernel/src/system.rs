//! The whole machine, and what is true of everything it can ever do. There is
//! no code here: this is the statement of what the kernel achieves.
//!
//! Read it in this order:
//!   1. Machine    cores, memory, page tables, and the steps they can take
//!   2. Influence  who can affect whom, according to the boot configuration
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

pub open spec fn can_influence(s: System, a: int, v: int) -> bool {
    can_communicate(s, a, v) || can_change_memory(s, a, v)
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

/// Whether `v` is running or only ready to is up to the scheduler.
pub open spec fn can_run(state: State) -> bool {
    state is Running || state is Ready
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

/// INTEGRITY. If thread `a` could not influence thread `v` at boot, then in
/// every run, no step on `a`'s behalf disturbs `v`: not its registers, not its
/// memory, not what it is waiting for. Neither does any step on nobody's
/// behalf, such as an idle core looking for work, or an interrupt from a device
/// that `v` does not serve.
///
/// This is about what `a` does directly. It can still ask a server that both
/// of them use, and what the server then does is up to the server. `a` can also
/// take CPU time from `v`, as far as their priorities allow.
pub proof fn theorem_integrity(states: Seq<System>, steps: Seq<Step>, v: int, i: int)
    requires
        is_run(states, steps), 0 <= v < THREADS, 0 <= i < steps.len(),
        match actor(states[i], steps[i]) {
            Some(a) => a != v && !can_influence(states[0], a as int, v),
            None => true,
        },
        !interrupts(states[i], steps[i], v),
    ensures undisturbed(states[i], states[i + 1], v),
{
    theorem_invariant(states, steps, i);
    let step = steps[i];
    if let Some(a) = actor(states[i], step) {
        assert(a < THREADS);
        theorem_influence_is_fixed(states, steps, i, a as int, v);
    }
    lemma_step_integrity(states[i], states[i + 1], step, v);
}

/// NOBODY GAINS INFLUENCE. What the boot configuration allows is all there
/// will ever be.
pub proof fn theorem_influence_is_fixed(
    states: Seq<System>, steps: Seq<Step>, i: int, a: int, v: int)
    requires
        is_run(states, steps), 0 <= i < states.len(), 0 <= a < THREADS, 0 <= v < THREADS,
    ensures can_influence(states[i], a, v) == can_influence(states[0], a, v),
    decreases i,
{
    if i > 0 {
        theorem_influence_is_fixed(states, steps, i - 1, a, v);
        theorem_invariant(states, steps, i - 1);
        theorem_invariant(states, steps, i);
        let (s, s2, step) = (states[i - 1], states[i], steps[i - 1]);
        lemma_step_authority(s, s2, step);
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

proof fn lemma_step_authority(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures s2.kernel.caps == s.kernel.caps, s2.kernel.spaces == s.kernel.spaces,
{
}

proof fn lemma_step_inv(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures inv(s2),
{
    lemma_step_authority(s, s2, step);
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
        actor(s, step) is Some ==> !can_influence(s, actor(s, step).unwrap() as int, v),
        !interrupts(s, step, v),
    ensures undisturbed(s, s2, v),
{
    lemma_step_authority(s, s2, step);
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
            State::BlockedReceiving { endpoint } => {
                assert(may_receive(k.caps[v], endpoint));
                assert forall|b: u64| !#[trigger] may_send(k.caps[a as int], endpoint, b) by {}
            }
            State::BlockedSending { endpoint, badge, .. } => {
                assert(may_send(k.caps[v], endpoint, badge));
                assert(!may_receive(k.caps[a as int], endpoint));
            }
            _ => {}
        }
    }
    assert(handled.states[v] == k.states[v] && handled.regs[v] == k.regs[v]);
    lemma_schedule_integrity(handled, core, v);
}

// ------------------------------------------------------- 5. Sanity checks

/// A theorem says nothing if its assumptions can never hold. This builds a
/// kernel and page tables with our real code, and checks that they do hold.
/// Thread 0 may send to thread 1; the others are on their own. Never run.
pub fn example(tables: &mut PageTables, base: u64) -> (ok: bool)
    requires base % 4096 == 0, base + TABLES * 4096 <= 0x1_0000_0000_0000,
{
    tables.init(base, base, base + TABLES as u64 * 4096);
    let Some(space) = tables.new_space() else { return false; };
    let send = Some(Cap { endpoint: 0, send: true, receive: false, badge: 1 });
    let receive = Some(Cap { endpoint: 0, send: false, receive: true, badge: 0 });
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
            t > 2 ==> forall|i: int| 0 <= i < SLOTS ==> #[trigger] k@.caps[2][i] is None,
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
        k.caps[0][0] == Some(Cap { endpoint: 0, send: true, receive: false, badge: 1 }),
        k.caps[1][0] == Some(Cap { endpoint: 0, send: false, receive: true, badge: 0 }),
        forall|i: int| 0 <= i < SLOTS ==> #[trigger] k.caps[2][i] is None,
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
    // Thread 0 can influence thread 1...
    assert(may_send(k.caps[0], 0, 1) && may_receive(k.caps[1], 0));
    assert(can_influence(s, 0, 1));
    // ...but nobody can influence thread 2, so integrity protects it from all.
    assert forall|a: int| 0 <= a < THREADS && a != 2 implies
        !#[trigger] can_influence(s, a, 2) by {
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
