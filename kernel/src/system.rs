//! The whole machine, and what is true of everything it can ever do. There is
//! no code here: this is the statement of what the kernel achieves.
//!
//! Read it in this order:
//!   1. Machine    cores, memory, page tables, and the steps they can take
//!   2. Influence  who can affect whom, and who can ever hold what
//!   3. Theorems   the invariant holds forever, and integrity
//!   4. Proofs

use crate::context::*;
use crate::captable::*;
use crate::ipc::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use crate::space::*;
use crate::spaces::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

// ------------------------------------------------------------- 1. Machine

pub ghost struct System {
    pub kernel: Abs,
    /// The registers in each core, while it runs a user thread.
    pub cpu: Seq<Regs>,
    /// Physical memory: the 8 bytes at each address that is a multiple of 8.
    pub mem: spec_fn(int) -> u64,
    /// The page tables of each address space, if it has any. They are in memory
    /// too: `inv` says so.
    pub tables: Seq<Option<Space>>,
    /// The page tables that each core has loaded: the address of the top one. Its
    /// MMU uses whatever is there, even if they are not page tables any more.
    pub roots: Seq<Option<int>>,
    /// The page tables that the IOMMU has loaded for each address space, in the same way.
    /// That is the MMU through which devices access memory. In reality it knows only the
    /// few address spaces that boot has connected with devices, but the proofs need not
    /// know which: here, devices can use all of them.
    pub iommu: Seq<Option<int>>,
    /// Translations that the cores' MMUs and the IOMMU remember. They can use these
    /// instead of the tables, even when the tables have changed.
    pub cached: spec_fn(Cached) -> bool,
    /// Addresses of device registers, which can change by themselves. Some capabilities are
    /// for registers: those below `ram()`. The others here are memory that nobody owns.
    pub devices: spec_fn(int) -> bool,
}

/// Core `core` remembers that in address space `space`, `va` means `pa`. For any other
/// number, it is the IOMMU that does.
pub ghost struct Cached {
    pub core: int,
    pub space: int,
    pub va: int,
    pub pa: int,
    pub rights: Rights,
}

pub ghost enum Step {
    /// User code runs for a while on a core. It can do anything at all to its
    /// registers, and to the memory that the MMU lets it write.
    User { core: int },
    /// A core enters the kernel, which does what its specification says.
    Kernel { core: int, event: Event, luck: Luck },
    /// A device changes its own registers.
    Device,
    /// A device writes to memory, wherever the page tables of the address space let it that
    /// thread `by` is in. It can do so at any time, whether or not this thread runs. It
    /// counts as something that the thread does.
    Dma { by: usize },
}

/// Is this what the MMU finds if it reads the tables in memory now?
pub open spec fn is_current(
    mem: spec_fn(int) -> u64, tables: Seq<Option<Space>>, c: Cached) -> bool {
    &&& 0 <= c.space < threads() && tables[c.space] is Some
    &&& walk(mem, tables[c.space].unwrap().pa(0), c.va)
            == (Walk::Page { pa: c.pa, rights: c.rights })
}

/// Can the MMU of some core find this translation in what it has loaded?
pub open spec fn is_loaded(s: System, c: Cached) -> bool {
    exists|core: int| 0 <= core < cores() && (#[trigger] s.roots[core]) is Some
        && s.kernel.current[core] is Some
        && c.space == s.kernel.spaces[s.kernel.current[core].unwrap() as int]
        && walk(s.mem, s.roots[core].unwrap(), c.va)
            == (Walk::Page { pa: c.pa, rights: c.rights })
}

/// Can the IOMMU find this translation in what it has loaded?
pub open spec fn is_loaded_for_devices(s: System, c: Cached) -> bool {
    0 <= c.space < threads() && s.iommu[c.space] is Some
        && walk(s.mem, s.iommu[c.space].unwrap(), c.va)
            == (Walk::Page { pa: c.pa, rights: c.rights })
}

/// The address of the top page table, if there are any.
pub open spec fn root_of(h: Option<Home>) -> Option<int> {
    match h { Some(h) => Some(h.frame as int), None => None }
}

/// The real MMU of some core translates `va` for thread `t` to physical address
/// `pa` with these rights: from the tables in memory, or because it remembers. Or the
/// IOMMU does that, for a device.
pub open spec fn reaches(s: System, t: int, va: int, pa: int, rights: Rights) -> bool {
    ||| is_current(s.mem, s.tables, translation(s, t, 0, va, pa, rights))
    ||| exists|core: int| (s.cached)(#[trigger] translation(s, t, core, va, pa, rights))
}

pub open spec fn translation(
    s: System, t: int, core: int, va: int, pa: int, rights: Rights) -> Cached {
    Cached { core, space: s.kernel.spaces[t] as int, va, pa, rights }
}

pub open spec fn can_read(s: System, t: int, pa: int) -> bool {
    exists|va: int, rights: Rights| #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access
}

pub open spec fn can_write(s: System, t: int, pa: int) -> bool {
    exists|va: int, rights: Rights| #[trigger] reaches(s, t, va, pa, rights)
        && rights.el0_access && rights.writable
}

pub open spec fn in_home(h: Home, pa: int) -> bool {
    h.frame <= pa < h.frame + h.pages * 4096
}

/// Is this part of some address space's page tables?
pub open spec fn in_tables(k: Abs, pa: int) -> bool {
    exists|x: int| 0 <= x < threads() && (#[trigger] k.homes[x]) is Some
        && in_home(k.homes[x].unwrap(), pa)
}

pub open spec fn in_kernel(s: System, pa: int) -> bool {
    s.kernel.fixed.kernel_lo <= pa < s.kernel.fixed.kernel_hi
}

/// Can the machine go from `s` to `s2` with this step?
pub open spec fn next(s: System, s2: System, step: Step) -> bool {
    &&& s2.devices == s.devices
    // MMUs can remember anything they find in the tables, at any time.
    &&& !(step is Kernel) ==> s2.tables == s.tables && s2.roots == s.roots && s2.iommu == s.iommu
            && forall|c: Cached| #[trigger] (s2.cached)(c)
            ==> (s.cached)(c) || is_current(s.mem, s.tables, c) || is_loaded(s, c)
                || is_loaded_for_devices(s, c)
    &&& match step {
        Step::User { core } => {
            let t = s.kernel.current[core].unwrap() as int;
            &&& 0 <= core < cores() && s.kernel.current[core] is Some
            &&& s2.kernel == s.kernel
            &&& s2.cpu.len() == cores() && user_mode(s2.cpu[core])
            &&& forall|c: int| 0 <= c < cores() && c != core ==> #[trigger] s2.cpu[c] == s.cpu[c]
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==> can_write(s, t, pa)
        }
        Step::Kernel { core, event, luck } => {
            &&& 0 <= core < cores()
            &&& event matches Event::Interrupt { endpoint } ==> endpoint < endpoints()
            &&& s2.kernel == handle_spec(s.kernel, core, s.cpu[core], event, luck)
            &&& s2.cpu == match s2.kernel.current[core] {
                    Some(t) => s.cpu.update(core, s2.kernel.regs[t as int]),
                    None => s.cpu,
                }
            // This core loads the tables of the thread that it runs next.
            &&& s2.roots == s.roots.update(core, match s2.kernel.current[core] {
                    Some(t) => match s2.kernel.homes[s2.kernel.spaces[t as int] as int] {
                        Some(h) => Some(h.frame as int),
                        None => None,
                    },
                    None => None,
                })
            // The IOMMU loads the tables of an address space when the kernel says that
            // there are other ones, or none. (The code is proved to say so: see
            // `Next::tables`. That the IOMMU obeys is trusted.)
            &&& s2.iommu == Seq::new(threads() as nat, |x: int|
                    if s2.kernel.homes[x] == s.kernel.homes[x] { s.iommu[x] }
                    else { root_of(s2.kernel.homes[x]) })
            // The kernel writes only its own memory, and page tables. Afterwards
            // these say what the specification says. (The code is proved to
            // build them. That its writes reach the MMU is trusted.)
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==>
                    in_kernel(s, pa) || in_tables(s.kernel, pa) || in_tables(s2.kernel, pa)
            &&& tables_match(s2.kernel, s2.tables) && in_memory(s2.tables, s2.mem)
            // If pages were removed, the kernel makes all MMUs, and the IOMMU, forget what they
            // remember. (The code is proved to ask for that: see `Next::mmu`.
            // That they do is trusted.) They never remember that nothing was
            // there, so adding pages needs no such thing. And what they remember of other
            // address spaces, they may keep.
            &&& forall|c: Cached| #[trigger] (s2.cached)(c) ==>
                    is_current(s2.mem, s2.tables, c)
                    || (s.cached)(c) && (grew(s.kernel.maps, s2.kernel.maps)
                        || s2.kernel.maps[c.space] == s.kernel.maps[c.space])
        }
        Step::Device => {
            &&& s2.kernel == s.kernel && s2.cpu == s.cpu
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==> (s.devices)(pa)
        }
        Step::Dma { by } => {
            &&& s2.kernel == s.kernel && s2.cpu == s.cpu && by < threads()
            &&& forall|pa: int| #[trigger] (s2.mem)(pa) != (s.mem)(pa) ==>
                    can_write(s, by as int, pa)
        }
    }
}

/// Do these page tables say what the kernel's specification says?
pub open spec fn tables_match(k: Abs, tables: Seq<Option<Space>>) -> bool {
    &&& tables.len() == threads()
    &&& forall|x: int| 0 <= x < threads() ==> {
        &&& k.maps[x] == map_of(#[trigger] tables[x])
        &&& k.homes[x] == home_of(tables[x])
        &&& tables[x] is Some ==> tables[x].unwrap().inv()
    }
}

pub open spec fn in_memory(tables: Seq<Option<Space>>, mem: spec_fn(int) -> u64) -> bool {
    forall|x: int| 0 <= x < threads() && (#[trigger] tables[x]) is Some ==>
        tables[x].unwrap().in_memory(mem)
}

/// What must be true at boot, and then always is.
pub open spec fn inv(s: System) -> bool {
    &&& s.kernel.inv()
    &&& tables_match(s.kernel, s.tables) && in_memory(s.tables, s.mem)
    // The memory that capabilities are for is not part of some program's image.
    &&& images_are_separate(s.kernel)
    // MMUs remember nothing that is no longer true.
    &&& forall|c: Cached| #[trigger] (s.cached)(c) && s.kernel.maps.contains_key(c.space) ==>
            is_current(s.mem, s.tables, c)
    // What a core has loaded are the page tables of the thread that it runs.
    &&& roots_ok(s)
    // The same for the IOMMU.
    &&& s.iommu.len() == threads()
    &&& forall|x: int| 0 <= x < threads() ==> #[trigger] s.iommu[x] == root_of(s.kernel.homes[x])
    &&& s.cpu.len() == cores()
    &&& forall|c: int| 0 <= c < cores() && s.kernel.current[c] is Some ==>
            user_mode(#[trigger] s.cpu[c])
    &&& forall|pa: int| #[trigger] (s.devices)(pa) ==>
            !in_kernel(s, pa) && (pa < ram() || !is_owned(s.kernel, page_of(pa)))
}

pub open spec fn roots_ok(s: System) -> bool {
    &&& s.roots.len() == cores()
    &&& forall|c: int| 0 <= c < cores() && (#[trigger] s.roots[c]) is Some ==> {
            &&& s.kernel.current[c] is Some
            &&& s.kernel.homes[s.kernel.spaces[s.kernel.current[c].unwrap() as int] as int] matches Some(h)
                    && s.roots[c] == Some(h.frame as int)
        }
}

/// Does somebody own this page?
pub open spec fn is_owned(s: Abs, frame: u64) -> bool {
    exists|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        && covers(s.caps[t][i].unwrap().object, frame) && s.caps[t][i].unwrap().own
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

/// Does thread `a` own something that `v` uses? Then it can take that back.
pub open spec fn can_take_back(s: System, a: int, v: int) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] s.kernel.caps[a][i]) is Some
        && s.kernel.caps[a][i].unwrap().own && uses(s.kernel, v, s.kernel.caps[a][i].unwrap().object)
}

/// Does thread `a` control `v`, or another thread in the same address space?
pub open spec fn can_control(s: System, a: int, v: int) -> bool {
    exists|t: usize| t < threads() && #[trigger] may_control(s.kernel.caps[a], t)
        && s.kernel.spaces[t as int] == s.kernel.spaces[v]
}

/// Can thread `a` write memory that `v` can read?
pub open spec fn can_change_memory(s: System, a: int, v: int) -> bool {
    exists|pa: int| #[trigger] can_write(s, a, pa) && can_read(s, v, pa)
}

/// A policy says what may EVER happen.
pub ghost struct Policy {
    /// All the capabilities that each thread may ever hold. (An owner always counts as
    /// having full access: see `full`. Memory is listed page by page: see `unit_of`. So it
    /// does not matter how it is divided.)
    pub list: spec_fn(int, Cap) -> bool,
    /// Threads that may ever be in the same address space are in the same group.
    pub group: spec_fn(int) -> int,
}

impl Policy {
    pub open spec fn may_hold(self, t: int, c: Cap) -> bool { (self.list)(t, c) }

    pub open spec fn same_group(self, t: int, u: int) -> bool {
        (self.group)(t) == (self.group)(u)
    }
}

/// By this policy, may `t` ever read this page, and also write it if `write`?
pub open spec fn may_ever_access(policy: Policy, t: int, frame: u64, write: bool) -> bool {
    exists|c: Cap| #[trigger] policy.may_hold(t, c) && covers(c.object, frame)
        && c.receive && (write ==> c.send)
}

/// Does this slot make `u` available to thread `t`?
pub open spec fn holds(s: Abs, t: int, i: int, u: Cap) -> bool {
    0 <= t < threads() && 0 <= i < slots() && s.caps[t][i] is Some
        && unit_of(u, s.caps[t][i].unwrap())
}

/// Does the policy allow everything that threads have in this state?
pub open spec fn allows(policy: Policy, s: Abs) -> bool {
    // Their capabilities...
    &&& forall|t: int, i: int, u: Cap| #[trigger] holds(s, t, i, u) ==> policy.may_hold(t, u)
    // ...the memory in the address space that was made for each thread...
    &&& forall|x: int, n: int| 0 <= x < threads() && #[trigger] s.maps[x].contains_key(n)
            && s.maps[x][n].perms.user ==>
                may_ever_access(policy, x, s.maps[x][n].frame, s.maps[x][n].perms.write)
    // ...and where they are?
    &&& forall|t: int| 0 <= t < threads() ==>
            #[trigger] policy.same_group(t, s.spaces[t] as int)
}

/// Does the policy take into account what threads can pass on? If it lets `x`
/// hold `d` with the right to grant it, and send to `t`, then it must also let
/// `t` hold any copy of `d`. The same if one of them controls the other. And whoever
/// controls a thread may let it into their own address space, so both are in one group.
pub open spec fn is_closed(policy: Policy) -> bool {
    &&& forall|x: int, t: int, k: Cap, d: Cap, c: Cap|
        #[trigger] controls(policy, x, k, t) && #[trigger] policy.may_hold(x, d) && d.grant
            && #[trigger] weaker(c, d) ==> policy.may_hold(t, c)
    &&& forall|x: int, t: int, k: Cap, d: Cap, c: Cap|
        #[trigger] controls(policy, x, k, t) && #[trigger] policy.may_hold(t, d) && d.grant
            && #[trigger] weaker(c, d) ==> policy.may_hold(x, c)
    &&& forall|x: int, t: int, to: Cap, from: Cap, d: Cap, c: Cap|
        #[trigger] policy.may_hold(x, to) && #[trigger] policy.may_hold(t, from) && #[trigger] policy.may_hold(x, d)
            && to.send && from.receive && to.object is Endpoint && to.object == from.object
            && d.grant && #[trigger] weaker(c, d) ==> policy.may_hold(t, c)
    // Whoever may have a spare endpoint may also use it.
    &&& forall|x: int, d: Cap, c: Cap|
        #[trigger] policy.may_hold(x, d) && #[trigger] converts(d, c) ==> policy.may_hold(x, c)
    &&& forall|x: int, k: Cap, t: int| #[trigger] controls(policy, x, k, t) ==>
        policy.same_group(x, t)
    // What one of a group has in its memory, all may have in theirs.
    &&& forall|t: int, u: int, c: Cap| #[trigger] policy.same_group(t, u)
            && 0 <= t < threads() && 0 <= u < threads()
            && #[trigger] policy.may_hold(t, c) && c.object is Memory ==> policy.may_hold(u, c)
}

/// Does this policy let `x` hold `k`, which allows controlling thread `t`?
pub open spec fn controls(policy: Policy, x: int, k: Cap, t: int) -> bool {
    policy.may_hold(x, k) && k.own && k.object == (Object::Range { of: Kind::Threads, first: t as usize, count: 1 }) && 0 <= t < threads()
}

/// By this policy, can `a` ever influence `v`? That is, by exchanging messages, by writing
/// memory that `v` can read or the other way round, or by taking back something that `v`
/// has. Or because both may be in the same address space, or because `a` may control `v` or
/// somebody there: all of these are in one group.
pub open spec fn may_ever_influence(policy: Policy, a: int, v: int) -> bool {
    ||| exists|c: Cap, d: Cap| #[trigger] policy.may_hold(a, c) && #[trigger] policy.may_hold(v, d)
            && same_object(c.object, d.object)
            && (c.send && d.receive || c.receive && d.send || c.own)
    ||| policy.same_group(a, v)
}

/// The thread on whose behalf a step happens, if any.
pub open spec fn actor(s: System, step: Step) -> Option<usize> {
    match step {
        Step::User { core } => s.kernel.current[core],
        Step::Kernel { core, .. } => s.kernel.current[core],
        Step::Device => None,
        Step::Dma { by } => Some(by),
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
    &&& s2.kernel.maps[s2.kernel.spaces[v] as int] == s.kernel.maps[s.kernel.spaces[v] as int]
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
/// ever holds anything else, or has any other memory in its address space.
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

/// If nobody may pass on anything at boot, then what threads have at boot is already such a
/// policy: nobody ever gains anything, except that threads of one group may get each other's
/// memory. (Owners of endpoints can close them and open them again: see `is_form_of`.)
pub proof fn theorem_nothing_to_grant(s: Abs, group: spec_fn(int) -> int)
    requires
        s.inv(),
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
            && (#[trigger] s.caps[t][i]) is Some ==> !s.caps[t][i].unwrap().grant,
        // The groups take into account where threads are, and who controls whom.
        forall|t: int| 0 <= t < threads() ==> #[trigger] group(t) == group(s.spaces[t] as int),
        forall|x: int, t: usize| 0 <= x < threads() && t < threads()
            && #[trigger] may_control(s.caps[x], t) ==> group(x) == group(t as int),
    ensures allows(held_in(s, group), s), is_closed(held_in(s, group)),
{
    let policy = held_in(s, group);
    lemma_held_converts(s, group);
    lemma_held_in_group(s, group);
    assert forall|x: int, k: Cap, t: int| #[trigger] controls(policy, x, k, t) implies
        policy.same_group(x, t) by {
        let i = choose|i: int| 0 <= i < slots() && #[trigger] holds(s, x, i, k);
        assert(caps_ok(s.caps[x]));
        assert(may_control(s.caps[x], t as usize));
    }
    assert forall|x: int, d: Cap| #[trigger] policy.may_hold(x, d) implies !d.grant by {
        lemma_held_without_grant(s, group, x, d);
    }
    assert forall|x: int, n: int| 0 <= x < threads() && #[trigger] s.maps[x].contains_key(n)
        && s.maps[x][n].perms.user implies
            may_ever_access(policy, x, s.maps[x][n].frame, s.maps[x][n].perms.write) by {
        let c = cap_of(s.maps[x][n]);
        assert(is_in_space(s, x, c));
        assert(has_memory(s, x, c));
        assert(policy.may_hold(x, c));
    }
    assert forall|t: int| 0 <= t < threads() implies
        #[trigger] policy.same_group(t, s.spaces[t] as int) by { assert(group(t) == group(t)); }
}

proof fn lemma_held_without_grant(s: Abs, group: spec_fn(int) -> int, x: int, d: Cap)
    requires
        held_in(s, group).may_hold(x, d),
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
            && (#[trigger] s.caps[t][i]) is Some ==> !s.caps[t][i].unwrap().grant,
    ensures !d.grant,
{
    if exists|i: int| 0 <= i < slots() && #[trigger] holds(s, x, i, d) {
        let i = choose|i: int| 0 <= i < slots() && #[trigger] holds(s, x, i, d);
        assert(s.caps[x][i] is Some);
    } else if exists|i: int, e: Cap| 0 <= i < slots() && #[trigger] holds(s, x, i, e)
        && #[trigger] is_form_of(d, e) {
        let (i, e) = choose|i: int, e: Cap| 0 <= i < slots() && #[trigger] holds(s, x, i, e)
            && #[trigger] is_form_of(d, e);
        assert(s.caps[x][i] is Some);
    } else {
        let u = choose|u: int| 0 <= u < threads() && group(u) == group(x)
            && #[trigger] has_memory(s, u, d);
        if exists|i: int| 0 <= i < slots() && #[trigger] holds(s, u, i, d) {
            let i = choose|i: int| 0 <= i < slots() && #[trigger] holds(s, u, i, d);
            assert(s.caps[u][i] is Some);
        }
    }
}

proof fn lemma_held_converts(s: Abs, group: spec_fn(int) -> int)
    ensures
        forall|x: int, d: Cap, c: Cap| #[trigger] held_in(s, group).may_hold(x, d)
            && #[trigger] converts(d, c) ==> held_in(s, group).may_hold(x, c),
{
    let policy = held_in(s, group);
    assert forall|x: int, d: Cap, c: Cap|
        #[trigger] policy.may_hold(x, d) && #[trigger] converts(d, c) implies policy.may_hold(x, c) by {
        if exists|i: int| 0 <= i < slots() && #[trigger] holds(s, x, i, d) {
            let i = choose|i: int| 0 <= i < slots() && #[trigger] holds(s, x, i, d);
            assert(is_form_of(c, d));
        } else {
            let (i, e) = choose|i: int, e: Cap| 0 <= i < slots() && #[trigger] holds(s, x, i, e)
                && #[trigger] is_form_of(d, e);
            assert(is_form_of(c, e));
        }
    }
}

proof fn lemma_held_in_group(s: Abs, group: spec_fn(int) -> int)
    ensures
        forall|t: int, u: int, c: Cap| #[trigger] held_in(s, group).same_group(t, u)
            && 0 <= t < threads() && 0 <= u < threads()
            && #[trigger] held_in(s, group).may_hold(t, c) && c.object is Memory ==>
                held_in(s, group).may_hold(u, c),
{
    let policy = held_in(s, group);
    assert forall|t: int, u: int, c: Cap| #[trigger] policy.same_group(t, u)
        && 0 <= t < threads() && 0 <= u < threads()
        && #[trigger] policy.may_hold(t, c) && c.object is Memory implies policy.may_hold(u, c) by {
        if exists|i: int| 0 <= i < slots() && #[trigger] holds(s, t, i, c) {
            assert(has_memory(s, t, c));
        }
    }
}

/// Does thread `u` hold this, or is it in the address space that was made for it?
pub open spec fn has_memory(s: Abs, u: int, c: Cap) -> bool {
    (exists|i: int| 0 <= i < slots() && #[trigger] holds(s, u, i, c)) || is_in_space(s, u, c)
}

/// Is this a page in address space `x`?
pub open spec fn is_in_space(s: Abs, x: int, c: Cap) -> bool {
    exists|n: int| #[trigger] s.maps[x].contains_key(n) && c == cap_of(s.maps[x][n])
}

/// Does `c` control the same endpoint as `d`, but opened, closed, or with another badge?
pub open spec fn is_form_of(c: Cap, d: Cap) -> bool {
    let spare = if d.object is Endpoint { closed(d) } else {
        Cap { send: false, receive: false, badge: 0, ..d }
    };
    (d.object is Endpoint && d.own || is_spare(d.object))
        && (c == spare || c.badge != NEWS_BADGE && c == opened(spare, c.badge))
}

/// The policy that allows exactly what threads have in this state: capabilities, and the
/// memory of everybody in their group.
pub open spec fn held_in(s: Abs, group: spec_fn(int) -> int) -> Policy {
    Policy {
        list: |t: int, c: Cap| 0 <= t < threads() && {
            ||| exists|i: int| 0 <= i < slots() && #[trigger] holds(s, t, i, c)
            ||| exists|i: int, d: Cap| 0 <= i < slots() && #[trigger] holds(s, t, i, d)
                    && #[trigger] is_form_of(c, d)
            ||| c.object is Memory && exists|u: int| 0 <= u < threads()
                    && group(u) == group(t) && #[trigger] has_memory(s, u, c)
        },
        group,
    }
}

/// Having a page in your address space is as good as having this.
pub open spec fn cap_of(page: Mapping) -> Cap {
    Cap {
        object: Object::Memory { frame: page.frame, pages: 1, live: false }, send: page.perms.write,
        receive: true, grant: false, own: false, badge: 0, mapped: None,
    }
}

/// INTEGRITY. Suppose that, by a policy as above, thread `a` can never
/// influence thread `v`, neither by messages nor by shared memory nor by taking
/// back what `v` has nor by controlling it, and that they are not in one group. Then in
/// every run, no step on `a`'s behalf disturbs `v`: not its registers, not its memory, not
/// its capabilities, not what it is waiting for. Neither does any step on nobody's behalf, such as an idle core looking for work, or
/// an interrupt from a device that `v` does not serve.
///
/// This is about what `a` does directly. It can still ask a server that both
/// of them use, and what the server then does is up to the server. `a` can also
/// take CPU time from `v`, as far as their priorities allow.
pub proof fn theorem_integrity(
    states: Seq<System>, steps: Seq<Step>, policy: Policy, v: int, i: int)
    requires
        is_run(states, steps), 0 <= v < threads(), 0 <= i < steps.len(),
        allows(policy, states[0].kernel), is_closed(policy),
        match actor(states[i], steps[i]) {
            Some(a) => a != v
                && !may_ever_influence(policy, a as int, v),
            None => true,
        },
        !interrupts(states[i], steps[i], v),
    ensures undisturbed(states[i], states[i + 1], v),
{
    theorem_invariant(states, steps, i);
    let step = steps[i];
    if let Some(a) = actor(states[i], step) {
        assert(a < threads());
        theorem_policy(states, steps, i, policy);
        lemma_policy_communicate(states[i], policy, a as int, v);
        lemma_policy_memory(states[i], policy, a as int, v);
        lemma_policy_take_back(states[i], policy, a as int, v);
        lemma_policy_control(states[i], policy, a as int, v);
        lemma_policy_space(states[i], policy, a as int, v);
    }
    lemma_step_integrity(states[i], states[i + 1], step, v);
}

/// ONE WRITER, for the real machine. Take any page that some capability is for.
/// If one address space can write to it, no other can. And if another can even
/// read it, then the page is live: everybody who has it knows that it changes.
pub proof fn theorem_one_writer_on_machine(
    states: Seq<System>, steps: Seq<Step>, i: int, a: int, v: int, pa: int)
    requires
        is_run(states, steps), 0 <= i < states.len(), 0 <= a < threads(), 0 <= v < threads(),
        states[i].kernel.spaces[a] != states[i].kernel.spaces[v],
        some_cap_for(states[i].kernel, page_of(pa)),
        can_write(states[i], a, pa),
    ensures
        !can_write(states[i], v, pa),
        can_read(states[i], v, pa) ==> is_live(states[i].kernel, page_of(pa)),
{
    theorem_invariant(states, steps, i);
    let s = states[i];
    let (va, ra) = choose|va: int, rights: Rights| #[trigger] reaches(s, a, va, pa, rights)
        && rights.el0_access && rights.writable;
    let n = lemma_mapped(s, a, va, pa, ra);
    assert(s.kernel.maps[s.kernel.spaces[a] as int].contains_key(n));
    assert(n == window_page(n - WINDOW));
    if can_read(s, v, pa) {
        let (vv, rv) = choose|va: int, rights: Rights| #[trigger] reaches(s, v, va, pa, rights)
            && rights.el0_access;
        let m = lemma_mapped(s, v, vv, pa, rv);
        assert(m == window_page(m - WINDOW));
        theorem_one_writer(s.kernel, a, n - WINDOW, v, m - WINDOW);
    }
    if can_write(s, v, pa) {
        let (vv, rv) = choose|va: int, rights: Rights| #[trigger] reaches(s, v, va, pa, rights)
            && rights.el0_access && rights.writable;
        let m = lemma_mapped(s, v, vv, pa, rv);
        assert(m == window_page(m - WINDOW));
        theorem_one_writer(s.kernel, a, n - WINDOW, v, m - WINDOW);
    }
}

pub open spec fn some_cap_for(s: Abs, frame: u64) -> bool {
    exists|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        && covers(s.caps[t][i].unwrap().object, frame)
}

/// Pages that capabilities are for appear only in windows.
pub open spec fn images_are_separate(s: Abs) -> bool {
    forall|x: int, n: int| 0 <= x < threads() && #[trigger] s.maps[x].contains_key(n)
        && some_cap_for(s, s.maps[x][n].frame) ==> WINDOW <= n < WINDOW + WINDOW_PAGES
}

proof fn lemma_step_images(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures
        images_are_separate(s2.kernel),
        forall|frame: u64| #[trigger] is_owned(s2.kernel, frame) ==> is_owned(s.kernel, frame),
{
    let (k, k2) = (s.kernel, s2.kernel);
    if let Step::Kernel { core, event, luck } = step {
        if !is_call(k, core, event) {
            lemma_only_calls_give(k, core, s.cpu[core], event, luck);
        } else {
            let ran = user_ran(k, core, s.cpu[core]);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            assert(k2.maps == syscall_spec(ran, core, luck).maps);
            assert(k2.caps == syscall_spec(ran, core, luck).caps);
            assert forall|frame: u64| #[trigger] some_cap_for(k2, frame) implies
                some_cap_for(k, frame) by { lemma_no_new_pages(ran, core, frame, luck); }
            assert forall|frame: u64| #[trigger] is_owned(k2, frame) implies
                is_owned(k, frame) by { lemma_no_new_owner(ran, core, frame, luck); }
            assert forall|r: int, n: int| 0 <= r < threads()
                && #[trigger] k2.maps[r].contains_key(n) && some_cap_for(k2, k2.maps[r][n].frame)
                implies WINDOW <= n < WINDOW + WINDOW_PAGES by {
                theorem_memory_needs_capabilities(ran, core, r, n, luck);
                lemma_new_pages_in_window(ran, core, r, n, luck);
                if k.maps[r].contains_key(n) && k2.maps[r][n] == k.maps[r][n] {
                    assert(some_cap_for(k, k.maps[r][n].frame));
                }
            }
        }
    }
}

/// Nobody owns a page that nobody owned before.
proof fn lemma_no_new_owner(s: Abs, core: int, frame: u64, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        is_owned(syscall_spec(s, core, luck), frame),
    ensures is_owned(s, frame),
{
    let after = syscall_spec(s, core, luck);
    let (t, i) = choose|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
        && (#[trigger] after.caps[t][i]) is Some
        && covers(after.caps[t][i].unwrap().object, frame) && after.caps[t][i].unwrap().own;
    let u = unit_at(after.caps[t][i].unwrap(), frame);
    theorem_authority_needs_permission(s, core, t, i, u, luck);
    if has_unit(s.caps[t], u) {
        let j = choose|j: int| 0 <= j < slots() && (#[trigger] s.caps[t][j]) is Some
            && unit_of(u, s.caps[t][j].unwrap());
        assert(covers(s.caps[t][j].unwrap().object, frame));
    } else {
        let x = choose|x: int| 0 <= x < threads() && #[trigger] can_pass(s, x, t)
            && may_give(s.caps[x], u);
        let (g, d) = choose|g: int, d: Cap| 0 <= g < slots() && (#[trigger] s.caps[x][g]) is Some
            && s.caps[x][g].unwrap().grant && #[trigger] unit_of(d, s.caps[x][g].unwrap())
            && weaker(u, d);
        assert(covers(s.caps[x][g].unwrap().object, frame));
    }
}

/// A system call never makes capabilities for other pages than before.
proof fn lemma_no_new_pages(s: Abs, core: int, frame: u64, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        some_cap_for(syscall_spec(s, core, luck), frame),
    ensures some_cap_for(s, frame),
{
    let after = syscall_spec(s, core, luck);
    let (t, i) = choose|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
        && (#[trigger] after.caps[t][i]) is Some && covers(after.caps[t][i].unwrap().object, frame);
    let u = unit_at(after.caps[t][i].unwrap(), frame);
    theorem_authority_needs_permission(s, core, t, i, u, luck);
    if has_unit(s.caps[t], u) {
        let j = choose|j: int| 0 <= j < slots() && (#[trigger] s.caps[t][j]) is Some
            && unit_of(u, s.caps[t][j].unwrap());
        assert(covers(s.caps[t][j].unwrap().object, frame));
    } else {
        let x = choose|x: int| 0 <= x < threads() && #[trigger] can_pass(s, x, t)
            && may_give(s.caps[x], u);
        let (g, d) = choose|g: int, d: Cap| 0 <= g < slots() && (#[trigger] s.caps[x][g]) is Some
            && s.caps[x][g].unwrap().grant && #[trigger] unit_of(d, s.caps[x][g].unwrap())
            && weaker(u, d);
        assert(covers(s.caps[x][g].unwrap().object, frame));
    }
}

/// Which system calls can change what is mapped?
spec fn is_about_pages(r: Request) -> bool {
    match r {
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
        | Request::Revoke { .. } | Request::Strip { .. } => true,
        _ => false,
    }
}

proof fn lemma_others_map_nothing(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !is_about_pages(request(s.regs[s.current[core].unwrap() as int])), !is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures syscall_spec(s, core, luck).maps == s.maps,
{
}

proof fn lemma_quiet_map_nothing(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !is_about_pages(request(s.regs[s.current[core].unwrap() as int])), is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures syscall_spec(s, core, luck).maps == s.maps,
{
}

proof fn lemma_new_pages_in_window(s: Abs, core: int, r: int, n: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures ({
        let after = syscall_spec(s, core, luck).maps[r];
        after.contains_key(n) ==> s.maps[r].contains_key(n) && after[n] == s.maps[r][n]
            || WINDOW <= n < WINDOW + WINDOW_PAGES
    }),
{
    let a = s.current[core].unwrap() as int;
    if !is_about_pages(request(s.regs[a])) {
        if is_quiet(request(s.regs[a])) { lemma_quiet_map_nothing(s, core, luck); }
        else { lemma_others_map_nothing(s, core, luck); }
    } else if let Request::Revoke { slot, .. } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) { lemma_revoke(s, core, slot, c, luck); }
    }
}

// -------------------------------------------------------------- 4. Proofs

/// The page tables of the address space that thread `t` is in.
spec fn table_of(s: System, t: int) -> Option<Space> { s.tables[s.kernel.spaces[t] as int] }

/// Whatever an MMU does, the tables in memory say the same.
proof fn lemma_reaches(s: System, t: int, va: int, pa: int, rights: Rights)
    requires inv(s), 0 <= t < threads(), reaches(s, t, va, pa, rights),
    ensures
        0 <= s.kernel.spaces[t] < threads(), table_of(s, t) is Some, table_of(s, t).unwrap().inv(),
        walk(s.mem, table_of(s, t).unwrap().pa(0), va) == (Walk::Page { pa, rights }),
{
    assert(s.kernel.spaces[t] < threads());
    assert(s.kernel.maps.contains_key(s.kernel.spaces[t] as int));
    if !is_current(s.mem, s.tables, translation(s, t, 0, va, pa, rights)) {
        let core = choose|core: int|
            (s.cached)(#[trigger] translation(s, t, core, va, pa, rights));
        assert(is_current(s.mem, s.tables, translation(s, t, core, va, pa, rights)));
    }
}

/// What was true in the tables still is, if pages were only added.
proof fn lemma_still_current(s: System, s2: System, c: Cached)
    requires
        inv(s), in_memory(s2.tables, s2.mem), tables_match(s2.kernel, s2.tables),
        grew(s.kernel.maps, s2.kernel.maps)
            || s2.kernel.maps[c.space] == s.kernel.maps[c.space],
        s.kernel.maps.contains_key(c.space), s2.kernel.maps.contains_key(c.space),
        is_current(s.mem, s.tables, c),
    ensures is_current(s2.mem, s2.tables, c),
{
    let n = c.va / 4096;
    let t = s.tables[c.space].unwrap();
    assert(s.kernel.maps[c.space] == map_of(s.tables[c.space]));
    t.theorem_walk(s.mem, c.va);
    assert(s.kernel.maps[c.space].contains_key(n));
    assert(s2.kernel.maps[c.space].contains_key(n)
        && s2.kernel.maps[c.space][n] == s.kernel.maps[c.space][n]);
    assert(s2.kernel.maps[c.space] == map_of(s2.tables[c.space]));
    s2.tables[c.space].unwrap().theorem_walk(s2.mem, c.va);
}

/// The page that contains a physical address.
pub open spec fn page_of(pa: int) -> u64 { (pa / 4096 * 4096) as u64 }

/// What the MMU lets a thread use, the kernel's specification says is there.
pub proof fn lemma_mapped(s: System, t: int, va: int, pa: int, rights: Rights) -> (n: int)
    requires inv(s), 0 <= t < threads(), reaches(s, t, va, pa, rights), rights.el0_access,
    ensures ({
        let space = s.kernel.maps[s.kernel.spaces[t] as int];
        space.contains_key(n) && space[n].perms.user && space[n].frame == page_of(pa)
            && space[n].perms.write == rights.writable
    }),
{
    lemma_reaches(s, t, va, pa, rights);
    let space = table_of(s, t).unwrap();
    space.theorem_walk(s.mem, va);
    space.theorem_mapping(va / 4096);
    assert(s.kernel.maps[s.kernel.spaces[t] as int] == map_of(table_of(s, t)));
    va / 4096
}

/// If the policy rules out communication, then `a` cannot write what `v` reads.
proof fn lemma_policy_memory(s: System, policy: Policy, a: int, v: int)
    requires
        inv(s), 0 <= a < threads(), 0 <= v < threads(), allows(policy, s.kernel),
        is_closed(policy),
        !may_ever_influence(policy, a, v),
    ensures !can_change_memory(s, a, v),
{
    if can_change_memory(s, a, v) {
        let pa = choose|pa: int| #[trigger] can_write(s, a, pa) && can_read(s, v, pa);
        let (va, ra) = choose|va: int, rights: Rights| #[trigger] reaches(s, a, va, pa, rights)
            && rights.el0_access && rights.writable;
        let (vv, rv) = choose|va: int, rights: Rights| #[trigger] reaches(s, v, va, pa, rights)
            && rights.el0_access;
        let n = lemma_mapped(s, a, va, pa, ra);
        let m = lemma_mapped(s, v, vv, pa, rv);
        let writable = s.kernel.maps[s.kernel.spaces[v] as int][m].perms.write;
        lemma_policy_access(s.kernel, policy, a, n);
        lemma_policy_access(s.kernel, policy, v, m);
        assert(may_ever_access(policy, a, page_of(pa), true));
        assert(may_ever_access(policy, v, page_of(pa), writable));
        let c = choose|c: Cap| #[trigger] policy.may_hold(a, c)
            && covers(c.object, page_of(pa)) && c.receive && c.send;
        let d = choose|d: Cap| #[trigger] policy.may_hold(v, d)
            && covers(d.object, page_of(pa)) && d.receive && (writable ==> d.send);
        assert(policy.may_hold(a, c) && policy.may_hold(v, d));
    }
}

/// What is mapped where thread `t` is, the policy allows it to have.
proof fn lemma_policy_access(k: Abs, policy: Policy, t: int, n: int)
    requires
        k.inv(), 0 <= t < threads(), allows(policy, k), is_closed(policy),
        k.maps[k.spaces[t] as int].contains_key(n), k.maps[k.spaces[t] as int][n].perms.user,
    ensures ({
        let page = k.maps[k.spaces[t] as int][n];
        may_ever_access(policy, t, page.frame, page.perms.write)
    }),
{
    let x = k.spaces[t] as int;
    let page = k.maps[x][n];
    assert(0 <= x < threads());
    assert(may_ever_access(policy, x, page.frame, page.perms.write));
    let c = choose|c: Cap| #[trigger] policy.may_hold(x, c) && covers(c.object, page.frame)
        && c.receive && (page.perms.write ==> c.send);
    assert(policy.same_group(t, x) && policy.same_group(x, t));
    assert(policy.may_hold(t, c));
}

/// They are not in the same address space either.
proof fn lemma_policy_space(s: System, policy: Policy, a: int, v: int)
    requires
        inv(s), 0 <= a < threads(), 0 <= v < threads(), allows(policy, s.kernel),
        !may_ever_influence(policy, a, v),
    ensures s.kernel.spaces[a] != s.kernel.spaces[v],
{
    let k = s.kernel;
    assert(policy.same_group(a, k.spaces[a] as int) && policy.same_group(v, k.spaces[v] as int));
}

/// Nor does `a` control `v`.
proof fn lemma_policy_control(s: System, policy: Policy, a: int, v: int)
    requires
        inv(s), 0 <= a < threads(), 0 <= v < threads(), allows(policy, s.kernel),
        is_closed(policy),
        !may_ever_influence(policy, a, v),
    ensures !can_control(s, a, v),
{
    let k = s.kernel;
    if can_control(s, a, v) {
        let t = choose|t: usize| t < threads() && #[trigger] may_control(k.caps[a], t)
            && k.spaces[t as int] == k.spaces[v];
        let c = lemma_controls(k, policy, a, t);
        assert(controls(policy, a, c, t as int) && policy.same_group(a, t as int));
        assert(policy.same_group(t as int, k.spaces[t as int] as int));
        assert(policy.same_group(v, k.spaces[v] as int));
    }
}

/// Whoever controls a thread now, by the policy may.
proof fn lemma_controls(k: Abs, policy: Policy, a: int, t: usize) -> (c: Cap)
    requires 0 <= a < threads(), t < threads(), allows(policy, k), may_control(k.caps[a], t),
    ensures controls(policy, a, c, t as int),
{
    let i = choose|i: int| 0 <= i < slots() && (#[trigger] k.caps[a][i]) is Some
        && has_thread(k.caps[a][i].unwrap().object, t) && k.caps[a][i].unwrap().own;
    let c = range_unit(k.caps[a][i].unwrap(), t);
    assert(holds(k, a, i, c));
    c
}

/// Nor does `a` own anything that `v` uses.
proof fn lemma_policy_take_back(s: System, policy: Policy, a: int, v: int)
    requires
        inv(s),
        0 <= a < threads(), 0 <= v < threads(), allows(policy, s.kernel),
        is_closed(policy),
        !may_ever_influence(policy, a, v),
    ensures !can_take_back(s, a, v),
{
    let k = s.kernel;
    if can_take_back(s, a, v) {
        let i = choose|i: int| 0 <= i < slots() && (#[trigger] k.caps[a][i]) is Some
            && k.caps[a][i].unwrap().own && uses(k, v, k.caps[a][i].unwrap().object);
        let c = k.caps[a][i].unwrap();
        let (u, j) = choose|u: int, j: int| 0 <= u < threads() && 0 <= j < slots()
            && (#[trigger] k.caps[u][j]) is Some && same_object(k.caps[u][j].unwrap().object, c.object)
            && (u == v || k.spaces[u] == k.spaces[v] && c.object is Memory);
        let d = k.caps[u][j].unwrap();
        // If this is about memory, then there is a page that both have.
        let frame = if c.object is Memory && c.object->Memory_frame < d.object->Memory_frame {
            d.object->Memory_frame
        } else {
            c.object->Memory_frame
        };
        assert(caps_ok(k.caps[a]) && caps_ok(k.caps[u]));
        // The same if it is about threads.
        let t = if c.object is Range && c.object->Range_first < d.object->Range_first {
            d.object->Range_first
        } else {
            c.object->Range_first
        };
        let (x, y) = if c.object is Range {
            (range_unit(c, t), range_unit(d, t))
        } else {
            (unit_at(c, frame), unit_at(d, frame))
        };
        assert(holds(k, a, i, x));
        assert(holds(k, u, j, y));
        assert(policy.may_hold(a, x) && policy.may_hold(u, y));
        assert(policy.same_group(u, k.spaces[u] as int) && policy.same_group(v, k.spaces[v] as int));
        assert(policy.same_group(u, v));
        assert(policy.may_hold(v, y));
        assert(same_object(x.object, y.object) && x.own);
    }
}

/// What a user program can access is never part of page tables.
proof fn lemma_page_is_no_table(k: Abs, t: int, n: int, x: int, pa: int)
    requires
        k.inv(), images_are_separate(k), 0 <= t < threads(),
        k.maps[k.spaces[t] as int].contains_key(n), k.maps[k.spaces[t] as int][n].perms.user,
        k.maps[k.spaces[t] as int][n].frame == page_of(pa), 0 <= pa < 0x1_0000_0000_0000,
        0 <= x < threads(), k.homes[x] is Some,
    ensures !in_home(k.homes[x].unwrap(), pa),
{
    let h = k.homes[x].unwrap();
    let r = k.spaces[t] as int;
    assert(0 <= r < threads());
    assert(page_fits(k.homes[r], k.fixed, n, k.maps[r][n])) by { reveal(maps_ok); }
    if in_home(h, pa) && !in_kernel_home(h, k.fixed) {
        // The memory for these tables has an owner...
        let (u, i) = find_home(k, x);
        let c = k.caps[u][i].unwrap();
        assert(caps_ok(k.caps[u]));
        lemma_page_in_home(c, pa);
        assert(some_cap_for(k, page_of(pa)));
        assert(n == window_page(n - WINDOW));
        // ...and so does what is mapped. But they cannot both exist.
        let (v, j) = find_backing(k, r, n - WINDOW);
        let d = k.caps[v][j].unwrap();
        assert(caps_ok(k.caps[v]));
        lemma_frame_at(d, n - WINDOW);
        assert(d.object matches Object::Memory { .. });
        assert(covers(d.object, page_of(pa)));
        lemma_common_page(c.object, d.object, page_of(pa));
        assert(!(u == v && i == j));
        assert(coexist(k.caps[u][i], k.spaces[u], k.caps[v][j], k.spaces[v])) by {
            reveal(all_compatible);
        }
    }
}

/// The page of an address in this memory is one of its pages.
pub proof fn lemma_page_in_home(c: Cap, pa: int)
    requires cap_ok(c), c.object is Memory, in_home(home_in(c), pa),
    ensures covers(c.object, page_of(pa)),
{
    let f = c.object->Memory_frame;
    assert(f as int % 4096 == 0);
    assert((pa / 4096 * 4096 - f) % 4096 == 0);
}

/// User code can access neither the kernel's memory nor page tables.
pub proof fn lemma_user_cannot_access(s: System, t: int, pa: int)
    requires inv(s), 0 <= t < threads(), can_write(s, t, pa) || can_read(s, t, pa),
    ensures !in_kernel(s, pa), !in_tables(s.kernel, pa), 0 <= pa < 0x1_0000_0000_0000,
{
    let (va, rights) = choose|va: int, rights: Rights|
        #[trigger] reaches(s, t, va, pa, rights) && rights.el0_access;
    let n = lemma_mapped(s, t, va, pa, rights);
    lemma_reaches(s, t, va, pa, rights);
    lemma_pa_is_small(s, t, va, pa, rights);
    let k = s.kernel;
    let r = k.spaces[t] as int;
    assert(0 <= r < threads());
    assert(page_fits(k.homes[r], k.fixed, n, k.maps[r][n])) by { reveal(maps_ok); }
    if in_tables(k, pa) {
        let x = choose|x: int| 0 <= x < threads() && (#[trigger] k.homes[x]) is Some
            && in_home(k.homes[x].unwrap(), pa);
        lemma_page_is_no_table(k, t, n, x, pa);
    }
}

proof fn lemma_pa_is_small(s: System, t: int, va: int, pa: int, rights: Rights)
    requires inv(s), 0 <= t < threads(), reaches(s, t, va, pa, rights),
    ensures 0 <= pa < 0x1_0000_0000_0000,
{
    lemma_reaches(s, t, va, pa, rights);
    let space = table_of(s, t).unwrap();
    space.theorem_walk(s.mem, va);
    space.theorem_mapping(va / 4096);
}

/// If the tables' memory did not change, they are still there.
proof fn lemma_tables_stay(s: System, s2: System)
    requires
        inv(s), s2.tables == s.tables,
        forall|pa: int| in_tables(s.kernel, pa) ==> #[trigger] (s2.mem)(pa) == (s.mem)(pa),
    ensures in_memory(s2.tables, s2.mem),
{
    assert forall|x: int| 0 <= x < threads() && (#[trigger] s2.tables[x]) is Some implies
        s2.tables[x].unwrap().in_memory(s2.mem) by {
        let space = s.tables[x].unwrap();
        assert(space.in_memory(s.mem) && space.inv());
        assert(s.kernel.homes[x] == home_of(s.tables[x]));
        assert forall|t: int, j: int| 0 <= t < space.used && 0 <= j < 512 implies
            (s2.mem)(space.pa(t) + 8 * j) == #[trigger] space.entry(t, j) by {
            assert(in_home(s.kernel.homes[x].unwrap(), space.pa(t) + 8 * j));
            assert(in_tables(s.kernel, space.pa(t) + 8 * j));
            assert((s.mem)(space.pa(t) + 8 * j) == space.entry(t, j));
        }
    }
}

/// Devices are not where page tables are.
proof fn lemma_devices_elsewhere(s: System, pa: int)
    requires inv(s), (s.devices)(pa), in_tables(s.kernel, pa),
    ensures false,
{
    let k = s.kernel;
    let x = choose|x: int| 0 <= x < threads() && (#[trigger] k.homes[x]) is Some
        && in_home(k.homes[x].unwrap(), pa);
    if !in_kernel_home(k.homes[x].unwrap(), k.fixed) {
        let (u, i) = find_home(k, x);
        assert(caps_ok(k.caps[u]));
        lemma_page_in_home(k.caps[u][i].unwrap(), pa);
        assert(is_owned(k, page_of(pa)));
    }
}

/// Threads only move if whoever controls them wants that, and then the memory stays.
proof fn lemma_step_spaces(s: System, s2: System, step: Step, t: int)
    requires inv(s), next(s, s2, step), 0 <= t < threads(),
    ensures
        s2.kernel.spaces[t] != s.kernel.spaces[t] ==> {
            &&& s2.kernel.maps == s.kernel.maps && s2.kernel.caps == s.kernel.caps
            &&& actor(s, step) matches Some(a)
                    && may_move(s.kernel, a as int, t, s2.kernel.spaces[t])
        },
{
    if let Step::Kernel { core, event, luck } = step {
        if is_call(s.kernel, core, event) {
            let ran = user_ran(s.kernel, core, s.cpu[core]);
            theorem_user_code_is_harmless(s.kernel, core, s.cpu[core]);
            lemma_who_moves(ran, core, luck, t);
            let a = s.kernel.current[core].unwrap() as int;
            if s2.kernel.spaces[t] != s.kernel.spaces[t] {
                assert(may_move(ran, a, t, s2.kernel.spaces[t]));
                let x = s2.kernel.spaces[t];
                if x != t {
                    let u = choose|u: int| 0 <= u < threads()
                        && (u == a || may_control(ran.caps[a], u as usize)) && x == #[trigger] ran.spaces[u];
                    assert(x == s.kernel.spaces[u]);
                }
            }
        }
    }
}

/// One step of the policy theorem.
proof fn lemma_step_policy(s: System, s2: System, step: Step, policy: Policy)
    requires inv(s), next(s, s2, step), allows(policy, s.kernel), is_closed(policy),
    ensures allows(policy, s2.kernel),
{
    let (k, k2) = (s.kernel, s2.kernel);
    lemma_step_policy_memory(s, s2, step, policy);
    lemma_step_policy_groups(s, s2, step, policy);
    assert forall|t: int, i: int, u: Cap| #[trigger] holds(k2, t, i, u) implies policy.may_hold(t, u) by {
        if has_unit(k.caps[t], u) {
            let j = choose|j: int| 0 <= j < slots() && (#[trigger] k.caps[t][j]) is Some
                && unit_of(u, k.caps[t][j].unwrap());
            assert(holds(k, t, j, u));
        } else if let Step::Kernel { core, event, luck } = step {
            assert(is_call(k, core, event)) by {
                if !is_call(k, core, event) {
                    lemma_only_calls_give(k, core, s.cpu[core], event, luck);
                    assert(k.caps[t][i] is Some);
                }
            }
            let ran = user_ran(k, core, s.cpu[core]);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            theorem_authority_needs_permission(ran, core, t, i, u, luck);
            assert(k2.caps == syscall_spec(ran, core, luck).caps);
            let c = u;
            if may_be_made(k.caps[t], c) {
                let d = choose|d: Cap| #[trigger] has_unit(k.caps[t], d) && converts(d, c);
                let j = choose|j: int| 0 <= j < slots() && (#[trigger] k.caps[t][j]) is Some
                    && unit_of(d, k.caps[t][j].unwrap());
                assert(holds(k, t, j, d));
                assert(policy.may_hold(t, c));
            } else {
                assert(may_be_given(ran, t, c));
                let x = choose|x: int| 0 <= x < threads() && #[trigger] can_pass(ran, x, t)
                    && may_give(k.caps[x], c);
                let (g, d) = choose|g: int, d: Cap| 0 <= g < slots() && (#[trigger] k.caps[x][g]) is Some
                    && k.caps[x][g].unwrap().grant && #[trigger] unit_of(d, k.caps[x][g].unwrap())
                    && weaker(c, d);
                assert(holds(k, x, g, d));
                assert(policy.may_hold(x, d) && weaker(c, d) && d.grant);
                if may_control(k.caps[x], t as usize) {
                    let h = lemma_controls(k, policy, x, t as usize);
                    assert(controls(policy, x, h, t));
                } else if may_control(k.caps[t], x as usize) {
                    let h = lemma_controls(k, policy, t, x as usize);
                    assert(controls(policy, t, h, x));
                } else {
                    let (e, b) = choose|e: usize, b: u64|
                        #[trigger] may_send(k.caps[x], e, b) && may_receive(k.caps[t], e);
                    let j = choose|j: int| 0 <= j < slots() && (#[trigger] k.caps[x][j]) is Some
                        && k.caps[x][j].unwrap().object == Object::Endpoint(e)
                        && k.caps[x][j].unwrap().send;
                    let l = choose|l: int| 0 <= l < slots() && (#[trigger] k.caps[t][l]) is Some
                        && k.caps[t][l].unwrap().object == Object::Endpoint(e)
                        && k.caps[t][l].unwrap().receive;
                    let (to, from) = (full(k.caps[x][j].unwrap()), full(k.caps[t][l].unwrap()));
                    assert(holds(k, x, j, to) && holds(k, t, l, from));
                    assert(policy.may_hold(x, to) && policy.may_hold(t, from));
                }
            }
        }
    }
}

/// The part about memory: whoever maps a page has a capability for it, and all
/// threads in that address space may have one too.
proof fn lemma_step_policy_groups(s: System, s2: System, step: Step, policy: Policy)
    requires inv(s), next(s, s2, step), allows(policy, s.kernel), is_closed(policy),
    ensures
        forall|t: int| 0 <= t < threads() ==>
            #[trigger] policy.same_group(t, s2.kernel.spaces[t] as int),
{
    let (k, k2) = (s.kernel, s2.kernel);
    assert forall|t: int| 0 <= t < threads() implies
        #[trigger] policy.same_group(t, k2.spaces[t] as int) by {
        lemma_step_spaces(s, s2, step, t);
        assert(policy.same_group(t, k.spaces[t] as int));
        if k2.spaces[t] != k.spaces[t] && k2.spaces[t] != t {
            // Whoever moved it controls it, and whomever it joins.
            let a = actor(s, step).unwrap() as int;
            let x = k2.spaces[t];
            let u = choose|u: int| 0 <= u < threads()
                && (u == a || may_control(k.caps[a], u as usize)) && x == #[trigger] k.spaces[u];
            assert(0 <= a < threads()) by {
                if let Step::Kernel { core, .. } = step {}
            }
            let c = lemma_controls(k, policy, a, t as usize);
            assert(controls(policy, a, c, t) && policy.same_group(a, t));
            if u != a {
                let d = lemma_controls(k, policy, a, u as usize);
                assert(controls(policy, a, d, u) && policy.same_group(a, u));
            }
            assert(policy.same_group(u, k.spaces[u] as int));
        }
    }
}

proof fn lemma_step_policy_memory(s: System, s2: System, step: Step, policy: Policy)
    requires inv(s), next(s, s2, step), allows(policy, s.kernel), is_closed(policy),
    ensures
        forall|r: int, n: int| 0 <= r < threads() && #[trigger] s2.kernel.maps[r].contains_key(n)
            && s2.kernel.maps[r][n].perms.user ==> {
                let page = s2.kernel.maps[r][n];
                may_ever_access(policy, r, page.frame, page.perms.write)
            },
{
    let (k, k2) = (s.kernel, s2.kernel);
    assert forall|r: int, n: int| 0 <= r < threads() && #[trigger] k2.maps[r].contains_key(n)
        && k2.maps[r][n].perms.user implies
            may_ever_access(policy, r, k2.maps[r][n].frame, k2.maps[r][n].perms.write) by {
        let page = k2.maps[r][n];
        if k2.maps == k.maps {
            assert(k.maps[r].contains_key(n));
        } else if let Step::Kernel { core, event, luck } = step {
            if !is_call(k, core, event) {
                lemma_only_calls_give(k, core, s.cpu[core], event, luck);
            }
            let ran = user_ran(k, core, s.cpu[core]);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            theorem_memory_needs_capabilities(ran, core, r, n, luck);
            assert(k2.maps == syscall_spec(ran, core, luck).maps);
            if k.maps[r].contains_key(n) && page == k.maps[r][n] {
                assert(k.maps[r][n].perms.user);
            } else {
                let a = k.current[core].unwrap() as int;
                assert(new_page_ok(ran, a, r, page));
                let x = choose|x: int| 0 <= x < threads()
                    && (x == a || may_control(ran.caps[a], x as usize))
                    && r == #[trigger] ran.spaces[x]
                    && may_access(ran.caps[x], page.frame, page.perms.write);
                let i = choose|i: int| 0 <= i < slots() && (#[trigger] k.caps[x][i]) is Some
                    && covers(k.caps[x][i].unwrap().object, page.frame)
                    && k.caps[x][i].unwrap().receive
                    && (page.perms.write ==> k.caps[x][i].unwrap().send);
                let c = unit_at(k.caps[x][i].unwrap(), page.frame);
                assert(caps_ok(k.caps[x]));
                assert(holds(k, x, i, c));
                assert(policy.may_hold(x, c));
                assert(policy.same_group(x, k.spaces[x] as int) && k.spaces[x] == r);
                assert(policy.may_hold(r, c));
            }
        }
    }
}

proof fn lemma_pages_keep_fixed(k: Abs, core: int, luck: Luck)
    requires
        k.inv(), 0 <= core < cores(), k.current[core] is Some,
        match request(k.regs[k.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
            | Request::Furnish { .. } | Request::Strip { .. } => true,
            _ => false,
        },
    ensures
        syscall_spec(k, core, luck).fixed == k.fixed,
        syscall_spec(k, core, luck).spaces == k.spaces,
        forall|c: int| 0 <= c < cores() && c != core ==>
            #[trigger] syscall_spec(k, core, luck).current[c] == k.current[c],
{
}

proof fn lemma_quiet_keeps_fixed(k: Abs, core: int, luck: Luck)
    requires
        k.inv(), 0 <= core < cores(), k.current[core] is Some,
        is_quiet(request(k.regs[k.current[core].unwrap() as int])),
        match request(k.regs[k.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
            | Request::Furnish { .. } | Request::Strip { .. } => false,
            _ => true,
        },
    ensures
        syscall_spec(k, core, luck).fixed == k.fixed,
        syscall_spec(k, core, luck).spaces == k.spaces,
        forall|c: int| 0 <= c < cores() && c != core ==>
            #[trigger] syscall_spec(k, core, luck).current[c] == k.current[c],
{
}

/// System calls leave other cores alone.
pub proof fn lemma_calls_keep_fixed(k: Abs, core: int, luck: Luck)
    requires k.inv(), 0 <= core < cores(), k.current[core] is Some,
    ensures
        syscall_spec(k, core, luck).fixed == k.fixed,
        forall|c: int| 0 <= c < cores() && c != core ==>
            #[trigger] syscall_spec(k, core, luck).current[c] == k.current[c],
{
    let a = k.current[core].unwrap() as int;
    if let Request::Revoke { slot, .. } = request(k.regs[a]) {
        if let Some(c) = cap_at(k.caps[a], slot) { lemma_revoke(k, core, slot, c, luck); }
    } else if is_quiet(request(k.regs[a])) {
        match request(k.regs[a]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
            | Request::Furnish { .. } | Request::Strip { .. } => {
                lemma_pages_keep_fixed(k, core, luck);
            }
            _ => { lemma_quiet_keeps_fixed(k, core, luck); }
        }
    }
}

/// No event but a system call changes anyone's capabilities or memory.
pub proof fn lemma_only_calls_give(k: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires
        k.inv(), 0 <= core < cores(), event_ok(k, core, regs, event),
        !is_call(k, core, event),
    ensures
        handle_spec(k, core, regs, event, luck).caps =~= k.caps,
        handle_spec(k, core, regs, event, luck).maps == k.maps,
{
}

/// If the policy rules out communication, then it is impossible right now.
proof fn lemma_policy_communicate(s: System, policy: Policy, a: int, v: int)
    requires
        0 <= a < threads(), 0 <= v < threads(), allows(policy, s.kernel),
        !may_ever_influence(policy, a, v),
    ensures !can_communicate(s, a, v),
{
    let (ca, cv) = (s.kernel.caps[a], s.kernel.caps[v]);
    assert forall|e: usize, b: u64| !(#[trigger] may_send(ca, e, b) && may_receive(cv, e)) by {
        if may_send(ca, e, b) && may_receive(cv, e) {
            let i = choose|i: int| 0 <= i < slots() && (#[trigger] ca[i]) is Some
                && ca[i].unwrap().object == Object::Endpoint(e) && ca[i].unwrap().send;
            let j = choose|j: int| 0 <= j < slots() && (#[trigger] cv[j]) is Some
                && cv[j].unwrap().object == Object::Endpoint(e) && cv[j].unwrap().receive;
            assert(holds(s.kernel, a, i, full(s.kernel.caps[a][i].unwrap())));
            assert(policy.may_hold(a, full(s.kernel.caps[a][i].unwrap())));
            assert(holds(s.kernel, v, j, full(s.kernel.caps[v][j].unwrap())));
            assert(policy.may_hold(v, full(s.kernel.caps[v][j].unwrap())));
        }
    }
    assert forall|e: usize, b: u64| !(#[trigger] may_send(cv, e, b) && may_receive(ca, e)) by {
        if may_send(cv, e, b) && may_receive(ca, e) {
            let i = choose|i: int| 0 <= i < slots() && (#[trigger] cv[i]) is Some
                && cv[i].unwrap().object == Object::Endpoint(e) && cv[i].unwrap().send;
            let j = choose|j: int| 0 <= j < slots() && (#[trigger] ca[j]) is Some
                && ca[j].unwrap().object == Object::Endpoint(e) && ca[j].unwrap().receive;
            assert(holds(s.kernel, v, i, full(s.kernel.caps[v][i].unwrap())));
            assert(policy.may_hold(v, full(s.kernel.caps[v][i].unwrap())));
            assert(holds(s.kernel, a, j, full(s.kernel.caps[a][j].unwrap())));
            assert(policy.may_hold(a, full(s.kernel.caps[a][j].unwrap())));
        }
    }
}

/// After every step, MMUs still remember only what is true.
proof fn lemma_step_caches(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures
        forall|c: Cached| #[trigger] (s2.cached)(c) && s2.kernel.maps.contains_key(c.space) ==>
            is_current(s2.mem, s2.tables, c),
{
    match step {
        Step::User { core } => {
            let t = s.kernel.current[core].unwrap() as int;
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_user_cannot_access(s, t, pa); }
            }
            lemma_tables_stay(s, s2);
        }
        Step::Kernel { core, event, luck } => {
            lemma_kernel_step(s, core, event, luck);
            lemma_maps_keep_spaces(s, s2, core, event, luck);
        }
        Step::Dma { by } => {
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_user_cannot_access(s, by as int, pa); }
            }
            lemma_tables_stay(s, s2);
        }
        Step::Device => {
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_devices_elsewhere(s, pa); }
            }
            lemma_tables_stay(s, s2);
        }
    }
    assert forall|c: Cached| #[trigger] (s2.cached)(c) && s2.kernel.maps.contains_key(c.space)
        implies is_current(s2.mem, s2.tables, c) by {
        if !is_current(s2.mem, s2.tables, c) {
            assert((s.cached)(c) || is_current(s.mem, s.tables, c));
            assert(is_current(s.mem, s.tables, c));
            lemma_still_current(s, s2, c);
        }
    }
}

/// A kernel entry neither adds nor removes address spaces.
proof fn lemma_maps_keep_spaces(s: System, s2: System, core: int, event: Event, luck: Luck)
    requires inv(s), next(s, s2, Step::Kernel { core, event, luck }),
    ensures
        s2.kernel.maps.dom() =~= s.kernel.maps.dom(), s2.kernel.fixed == s.kernel.fixed,
{
    let k = s.kernel;
    if !is_call(k, core, event) {
        lemma_only_calls_give(k, core, s.cpu[core], event, luck);
    } else {
        let ran = user_ran(k, core, s.cpu[core]);
        theorem_user_code_is_harmless(k, core, s.cpu[core]);
        theorem_memory_needs_capabilities(ran, core, 0, 0, luck);
        assert(s2.kernel.maps == syscall_spec(ran, core, luck).maps);
        lemma_calls_keep_fixed(ran, core, luck);
    }
}

/// So an MMU finds nothing there but what is in the current page tables.
proof fn lemma_loaded_is_current(s: System, c: Cached)
    requires inv(s), is_loaded(s, c),
    ensures is_current(s.mem, s.tables, c),
{
    let core = choose|core: int| 0 <= core < cores() && (#[trigger] s.roots[core]) is Some
        && s.kernel.current[core] is Some
        && c.space == s.kernel.spaces[s.kernel.current[core].unwrap() as int]
        && walk(s.mem, s.roots[core].unwrap(), c.va)
            == (Walk::Page { pa: c.pa, rights: c.rights });
    let t = s.kernel.current[core].unwrap() as int;
    let x = s.kernel.spaces[t] as int;
    assert(0 <= x < threads());
    assert(s.kernel.homes[x] == home_of(s.tables[x]));
}

/// No core is left with page tables that its thread no longer has.
proof fn lemma_step_roots(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures roots_ok(s2),
{
    if let Step::Kernel { core, event, luck } = step {
        assert forall|c: int| 0 <= c < cores() && (#[trigger] s2.roots[c]) is Some implies {
            &&& s2.kernel.current[c] is Some
            &&& s2.kernel.homes[s2.kernel.spaces[s2.kernel.current[c].unwrap() as int] as int] matches Some(h)
                    && s2.roots[c] == Some(h.frame as int)
        } by {
            if c != core {
                assert(s2.roots[c] == s.roots[c]);
                lemma_others_keep_tables(s.kernel, core, s.cpu[core], event, luck, c);
            }
        }
    }
}

pub proof fn lemma_step_inv(s: System, s2: System, step: Step)
    requires inv(s), next(s, s2, step),
    ensures inv(s2),
{
    lemma_step_caches(s, s2, step);
    lemma_step_images(s, s2, step);
    lemma_step_roots(s, s2, step);
    match step {
        Step::User { core } => {
            let t = s.kernel.current[core].unwrap() as int;
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_user_cannot_access(s, t, pa); }
            }
            lemma_tables_stay(s, s2);
            assert forall|c: int| 0 <= c < cores() && s2.kernel.current[c] is Some implies
                user_mode(#[trigger] s2.cpu[c]) by {
                if c != core { assert(s2.cpu[c] == s.cpu[c]); }
            }
        }
        Step::Kernel { core, event, luck } => {
            lemma_kernel_step(s, core, event, luck);
            lemma_maps_keep_spaces(s, s2, core, event, luck);
            assert forall|c: int| 0 <= c < cores() && s2.kernel.current[c] is Some implies
                user_mode(#[trigger] s2.cpu[c]) by {
                if c == core {
                    assert(user_mode(s2.kernel.regs[s2.kernel.current[c].unwrap() as int]));
                } else {
                    assert(user_mode(s.cpu[c]));
                }
            }
        }
        Step::Dma { by } => {
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_user_cannot_access(s, by as int, pa); }
            }
            lemma_tables_stay(s, s2);
        }
        Step::Device => {
            assert forall|pa: int| in_tables(s.kernel, pa) implies
                #[trigger] (s2.mem)(pa) == (s.mem)(pa) by {
                if (s2.mem)(pa) != (s.mem)(pa) { lemma_devices_elsewhere(s, pa); }
            }
            lemma_tables_stay(s, s2);
        }
    }
    assert(s2.kernel.inv());
    assert(tables_match(s2.kernel, s2.tables) && in_memory(s2.tables, s2.mem));
    assert(s2.cpu.len() == cores());
    assert forall|pa: int| #[trigger] (s2.devices)(pa) implies
        !in_kernel(s2, pa) && (pa < ram() || !is_owned(s2.kernel, page_of(pa))) by {
        assert((s.devices)(pa));
    }
}

/// A kernel entry keeps the invariant, and leaves other cores' threads alone.
proof fn lemma_kernel_step(s: System, core: int, event: Event, luck: Luck)
    requires
        inv(s), 0 <= core < cores(),
        event matches Event::Interrupt { endpoint } ==> endpoint < endpoints(),
    ensures ({
        let k2 = handle_spec(s.kernel, core, s.cpu[core], event, luck);
        &&& k2.inv()
        &&& forall|c: int| 0 <= c < cores() && c != core ==>
                #[trigger] k2.current[c] == s.kernel.current[c]
    }),
{
    theorem_entries_keep_invariant(s.kernel, core, s.cpu[core], event, luck);
    if s.kernel.current[core] is Some {
        theorem_user_code_is_harmless(s.kernel, core, s.cpu[core]);
        lemma_calls_keep_fixed(user_ran(s.kernel, core, s.cpu[core]), core, luck);
    }
}

/// One step of the integrity theorem.
/// What `v` can read does not become part of page tables either.
proof fn lemma_not_in_new_tables(s: System, s2: System, step: Step, v: int, pa: int)
    requires
        inv(s), next(s, s2, step), 0 <= v < threads(), can_read(s, v, pa),
        s2.kernel.maps[s.kernel.spaces[v] as int] == s.kernel.maps[s.kernel.spaces[v] as int],
        s2.kernel.spaces[v] == s.kernel.spaces[v],
    ensures !in_tables(s2.kernel, pa),
{
    let k2 = s2.kernel;
    let (va, rights) = choose|va: int, rights: Rights|
        #[trigger] reaches(s, v, va, pa, rights) && rights.el0_access;
    let n = lemma_mapped(s, v, va, pa, rights);
    lemma_reaches(s, v, va, pa, rights);
    lemma_pa_is_small(s, v, va, pa, rights);
    lemma_step_inv(s, s2, step);
    if in_tables(k2, pa) {
        let x = choose|x: int| 0 <= x < threads() && (#[trigger] k2.homes[x]) is Some
            && in_home(k2.homes[x].unwrap(), pa);
        lemma_page_is_no_table(k2, v, n, x, pa);
    }
}

proof fn lemma_step_integrity(s: System, s2: System, step: Step, v: int)
    requires
        inv(s), next(s, s2, step), 0 <= v < threads(),
        actor(s, step) != Some(v as usize),
        actor(s, step) is Some ==> !can_communicate(s, actor(s, step).unwrap() as int, v)
            && !can_change_memory(s, actor(s, step).unwrap() as int, v)
            && !can_take_back(s, actor(s, step).unwrap() as int, v)
            && !can_control(s, actor(s, step).unwrap() as int, v)
            && s.kernel.spaces[actor(s, step).unwrap() as int] != s.kernel.spaces[v],
        !interrupts(s, step, v),
    ensures undisturbed(s, s2, v),
{
    lemma_step_spaces(s, s2, step, v);
    if s2.kernel.spaces[v] != s.kernel.spaces[v] {
        assert(can_control(s, actor(s, step).unwrap() as int, v));
    }
    lemma_step_keeps_space(s, s2, step, v);
    assert forall|pa: int| #[trigger] can_read(s, v, pa) && !(s.devices)(pa) implies
        (s2.mem)(pa) == (s.mem)(pa) by {
        lemma_user_cannot_access(s, v, pa);
        if (s2.mem)(pa) != (s.mem)(pa) {
            if step is Kernel { lemma_not_in_new_tables(s, s2, step, v, pa); }
            if let Step::User { core } = step {
                let a = s.kernel.current[core].unwrap() as int;
                assert(can_write(s, a, pa) && can_read(s, v, pa));
                assert(can_change_memory(s, a, v));
            }
            if let Step::Dma { by } = step {
                assert(can_write(s, by as int, pa) && can_read(s, v, pa));
                assert(can_change_memory(s, by as int, v));
            }
        }
    }
    if let Step::Kernel { core, event, luck } = step {
        lemma_kernel_step(s, core, event, luck);
        lemma_kernel_integrity(s, core, event, v, luck);
        if let State::Running(c) = s.kernel.states[v] {
            assert(s.kernel.current[c as int] == Some(v as usize));
        }
        if let State::Running(c) = s2.kernel.states[v] {
            assert(s2.kernel.current[c as int] == Some(v as usize));
        }
    }
}

/// A thread that cannot take back anything `v` uses does not disturb it with
/// this system call.
proof fn lemma_not_taken_back(s: System, ran: Abs, core: int, v: int, luck: Luck)
    requires
        ran.inv(), 0 <= core < cores(), s.kernel.current[core] is Some, 0 <= v < threads(),
        ran == user_ran(s.kernel, core, ran.regs[s.kernel.current[core].unwrap() as int]),
        s.kernel.current[core] != Some(v as usize),
        !can_take_back(s, s.kernel.current[core].unwrap() as int, v),
        s.kernel.spaces[s.kernel.current[core].unwrap() as int] != s.kernel.spaces[v],
    ensures
        request(ran.regs[s.kernel.current[core].unwrap() as int]) is Revoke ==> {
            let after = syscall_spec(ran, core, luck);
            &&& after.states[v] == ran.states[v] && after.regs[v] == ran.regs[v]
            &&& after.caps[v] == ran.caps[v]
            &&& after.maps[ran.spaces[v] as int] == ran.maps[ran.spaces[v] as int]
        },
{
    let a = s.kernel.current[core].unwrap() as int;
    if let Request::Revoke { slot, force } = request(ran.regs[a]) {
        if let Some(c) = cap_at(ran.caps[a], slot) {
            assert(s.kernel.caps[a][slot as int] == Some(c));
            if uses(ran, v, c.object) { assert(uses(s.kernel, v, c.object)); }
        }
        theorem_revoke_is_fair(ran, core, slot, force, v, luck);
    }
}

/// Only threads in an address space can change it, or owners of what is there.
proof fn lemma_step_keeps_space(s: System, s2: System, step: Step, v: int)
    requires
        inv(s), next(s, s2, step), 0 <= v < threads(),
        actor(s, step) != Some(v as usize),
        actor(s, step) is Some ==> !can_take_back(s, actor(s, step).unwrap() as int, v)
            && !can_control(s, actor(s, step).unwrap() as int, v)
            && s.kernel.spaces[actor(s, step).unwrap() as int] != s.kernel.spaces[v],
    ensures
        s2.kernel.maps[s.kernel.spaces[v] as int] == s.kernel.maps[s.kernel.spaces[v] as int],
{
    if let Step::Kernel { core, event, luck } = step {
        let (k, k2) = (s.kernel, s2.kernel);
        if !is_call(k, core, event) {
            lemma_only_calls_give(k, core, s.cpu[core], event, luck);
        } else {
            let ran = user_ran(k, core, s.cpu[core]);
            assert(k2.maps == syscall_spec(ran, core, luck).maps);
            assert(ran.maps == k.maps && ran.spaces == k.spaces);
            theorem_user_code_is_harmless(k, core, s.cpu[core]);
            lemma_not_taken_back(s, ran, core, v, luck);
            let a = k.current[core].unwrap() as int;
            assert forall|t: usize| t < threads() && #[trigger] may_control(ran.caps[a], t)
                implies ran.spaces[t as int] != ran.spaces[v] by {
                assert(may_control(k.caps[a], t));
            }
            if !(request(ran.regs[a]) is Revoke) {
                lemma_other_spaces(ran, core, k.spaces[v] as int, luck);
            }
        }
    }
}

/// Mapping and unmapping changes only the address space of the caller, or of a
/// thread that it controls.
pub proof fn lemma_other_spaces(s: Abs, core: int, r: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
        r != s.spaces[s.current[core].unwrap() as int],
        forall|t: usize| t < threads()
            && #[trigger] may_control(s.caps[s.current[core].unwrap() as int], t) ==>
                s.spaces[t as int] != r,
    ensures syscall_spec(s, core, luck).maps[r] == s.maps[r],
{
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

/// The kernel's part: neither handling the event nor scheduling disturbs `v`.
proof fn lemma_kernel_integrity(s: System, core: int, event: Event, v: int, luck: Luck)
    requires
        inv(s), 0 <= core < cores(), 0 <= v < threads(),
        s.kernel.current[core] != Some(v as usize),
        s.kernel.current[core] is Some ==>
            !can_communicate(s, s.kernel.current[core].unwrap() as int, v)
            && !can_take_back(s, s.kernel.current[core].unwrap() as int, v)
            && !can_control(s, s.kernel.current[core].unwrap() as int, v)
            && s.kernel.spaces[s.kernel.current[core].unwrap() as int] != s.kernel.spaces[v],
        event matches Event::Interrupt { endpoint } ==>
            endpoint < endpoints() && !may_receive(s.kernel.caps[v], endpoint),
    ensures ({
        let k2 = handle_spec(s.kernel, core, s.cpu[core], event, luck);
        &&& k2.regs[v] == s.kernel.regs[v]
        &&& k2.caps[v] == s.kernel.caps[v]
        &&& k2.states[v] == s.kernel.states[v]
                || s.kernel.states[v] is Ready && k2.states[v] == State::Running(core as usize)
    }),
{
    let k = s.kernel;
    let handled = event_spec(k, core, s.cpu[core], event, luck);
    theorem_entries_keep_invariant(k, core, s.cpu[core], event, luck);
    if let Event::Interrupt { endpoint } = event {
        // Whoever gets the message was waiting there, so may receive there.
        let waiting = k.endpoints[endpoint as int].waiting;
        if waiting.len() > 0 { assert(waiting.contains(waiting[0])); }
    } else if let Some(a) = k.current[core] {
        let ran = user_ran(k, core, s.cpu[core]);
        theorem_user_code_is_harmless(k, core, s.cpu[core]);
        if is_call(k, core, event) {
            lemma_not_taken_back(s, ran, core, v, luck);
            assert(!may_control(ran.caps[a as int], v as usize));
            if !(request(ran.regs[a as int]) is Revoke) { theorem_isolation(ran, core, v, luck); }
        } else {
            lemma_end_isolation(ran, core, State::Inactive, v);
            lemma_end_isolation(ran, core, State::Faulted, v);
        }
        // Whoever waits on an endpoint has a capability for it, so if `a` had
        // been able to wake `v`, they could communicate.
        match k.states[v] {
            State::BlockedReceiving { endpoint, .. } => {
                assert(may_receive(k.caps[v], endpoint));
                assert forall|b: u64|
                    !#[trigger] may_send(k.caps[a as int], endpoint, b) by {}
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

/// Address spaces for that: the first has page tables, and all are empty.
fn example_spaces(tables: &'static mut [[u64; 512]], base: u64,
    list: &'static mut [Option<Space>], ram_start: u64) -> (spaces: Spaces)
    requires
        ram_start == ram(),
        old(list)@.len() == threads(),
        0 < old(tables)@.len(), base % 4096 == 0,
        base + old(tables)@.len() * 4096 <= 0x1_0000_0000_0000,
    ensures
        spaces.inv(), maps_ok(spaces.maps(), spaces.homes(), fixed_of(spaces)),
        starts_empty(spaces),
        spaces.list@[0] is Some,
        forall|x: int| 1 <= x < threads() ==> (#[trigger] spaces.list@[x]) is None,
        forall|x: int| 0 <= x < threads() ==>
            #[trigger] map_of(spaces.list@[x]) == IMap::<int, Mapping>::empty(),
{
    let end = base + tables.len() as u64 * 4096;
    let first = Space::new(tables, base);
    let n = list.len();
    let mut x: usize = 0;
    while x < n
        invariant
            x <= n, n == list@.len(), n == threads(),
            forall|y: int| 0 <= y < x ==> (#[trigger] list@[y]) is None,
        decreases n - x,
    {
        list[x] = None;
        x += 1;
    }
    list[0] = Some(first);
    let spaces = Spaces {
        list,
        kernel_lo: base, kernel_hi: end, ram: ram_start,
    };
    proof {
        spaces.lemma_maps();
        assert(first.map() =~= IMap::<int, Mapping>::empty());
        assert(maps_ok(spaces.maps(), spaces.homes(), fixed_of(spaces))) by { reveal(maps_ok); }
    }
    spaces
}

/// A theorem says nothing if its assumptions can never hold. This builds a
/// kernel and page tables with our real code, and checks that they do hold.
/// Thread 0 may send to thread 1, and pass on that right; the others are on
/// their own. Thread 0 has page tables. Never run.
pub fn example(tables: &'static mut [[u64; 512]], base: u64,
    list: &'static mut [Option<Space>], room: Tables, ram_start: u64) -> (ok: bool)
    requires
        ram_start == ram(),
        old(list)@.len() == threads(), room.fit(),
        0 < old(tables)@.len(), base % 4096 == 0,
        base + old(tables)@.len() * 4096 <= 0x1_0000_0000_0000,
{
    let spaces = example_spaces(tables, base, list, ram_start);
    let mut k = Kernel::new(&[], spaces, room);
    let object = Object::Endpoint(0);
    let boot = Context::starting_at(0);
    let _ = k.give_slots(0, Segment { first: 0, count: BOOT_SLOTS });
    let _ = k.give_slots(1, Segment { first: BOOT_SLOTS, count: BOOT_SLOTS });
    let _ = k.give_slots(2, Segment { first: 2 * BOOT_SLOTS, count: BOOT_SLOTS });
    let mut caps = [None; BOOT_SLOTS];
    if !k.start(2, boot, 2, caps, 1) { return false; }
    caps[0] = Some(Cap {
        object, send: true, receive: false, grant: true, own: false, badge: 1, mapped: None,
    });
    if !k.start(0, boot, 0, caps, 1) { return false; }
    caps[0] = Some(Cap {
        object, send: false, receive: true, grant: false, own: true, badge: 0, mapped: None,
    });
    if !k.start(1, boot, 1, caps, 1) { return false; }
    proof {
        k.spaces.lemma_maps();
        lemma_example(k@, k.spaces.list@);
    }
    true
}

proof fn lemma_example(k: Abs, tables: Seq<Option<Space>>)
    requires
        k.inv(), tables_match(k, tables), tables[0] is Some,
        forall|t: int| 1 <= t < threads() ==> (#[trigger] tables[t]) is None,
        forall|t: int| 0 <= t < threads() ==> k.maps[t] =~= IMap::<int, Mapping>::empty(),
        forall|t: int| 0 <= t < threads() ==> #[trigger] k.spaces[t] == t,
        k.caps[0][0] is Some,
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
            && (#[trigger] k.caps[t][i]) is Some ==> k.caps[t][i].unwrap().object is Endpoint,
        forall|i: int| 0 <= i < slots() ==> (#[trigger] k.caps[2][i]) is None,
{
    let first = tables[0].unwrap();
    let s = System {
        kernel: k,
        cpu: Seq::new(cores() as nat, |c: int| k.regs[0]),
        mem: first.mem(),
        tables,
        roots: Seq::new(cores() as nat, |c: int| None),
        iommu: Seq::new(threads() as nat, |x: int| root_of(k.homes[x])),
        cached: |c: Cached| false,
        devices: |pa: int| false,
    };
    first.lemma_mem_contains_tables();
    assert(user_mode(k.regs[0]));
    assert(inv(s));
    // So a run exists: at least the one with no steps.
    assert(is_run(seq![s], Seq::empty()));
    // Let every thread but number 2 have anything at all, and be in any address space.
    let policy = Policy {
        list: |t: int, c: Cap| t != 2 && !has_thread(c.object, 2),
        group: |t: int| if t == 2 { 2 } else { 0 },
    };
    assert forall|t: int| 0 <= t < threads() implies
        #[trigger] policy.same_group(t, k.spaces[t] as int) by { assert(k.spaces[t] == t); }
    assert forall|x: int, n: int| 0 <= x < threads() && #[trigger] k.maps[x].contains_key(n)
        && k.maps[x][n].perms.user implies
            may_ever_access(policy, x, k.maps[x][n].frame, k.maps[x][n].perms.write) by {
        assert(policy.may_hold(x, cap_of(k.maps[x][n])));
    }
    assert(allows(policy, k) && is_closed(policy));
    // Still, integrity protects thread 2 from all of them.
    assert forall|a: int| 0 <= a < threads() && a != 2 implies
        !#[trigger] may_ever_influence(policy, a, 2) by {}
}

} // verus!
