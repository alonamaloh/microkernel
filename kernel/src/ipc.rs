//! Threads, endpoints, capabilities, messages and scheduling. Portable.
//!
//! Read it in this order:
//!   1. Data       what the kernel stores
//!   2. Spec       what each operation is supposed to do
//!   3. Invariant  what is always true between operations
//!   4. Theorems   what the specification guarantees to user programs
//!   5. Queue      a linked list threaded through the thread table
//!   6. Kernel     the operations, proved to match the spec

use crate::context::*;
use crate::paging::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- 1. Data

pub const THREADS: usize = 8;
pub const CORES: usize = 2;
pub const ENDPOINTS: usize = 12;
pub const SLOTS: usize = 8;  // capabilities per thread
pub const LEVELS: usize = 4; // priorities, 0 to 3; higher ones run first

/// The badge on messages that say only that something happened, not from a `send`.
/// The message is a set of bits that says who signalled. No capability can have
/// this badge.
pub const NEWS_BADGE: u64 = 0xffff_ffff_ffff_ffff;
/// The endpoint's device has interrupted. The other bits are for threads.
pub const DEVICE_BIT: u64 = 0x8000_0000_0000_0000;

#[derive(Clone, Copy)]
pub enum Object {
    Endpoint(usize),
    /// A page, by its physical address. If it is `live`, some can read it while
    /// another writes to it. If not, whoever reads it knows that it is not
    /// changing: see `compatible`.
    Memory { frame: u64, live: bool },
}

/// Permission to use one object. Threads never see these, only the number of
/// the slot holding one, so they cannot forge or alter them.
///
/// `send` is the right to put information in: to send, or to write to memory.
/// `receive` is the right to get it out: to receive, or to read.
#[derive(Clone, Copy)]
pub struct Cap {
    pub object: Object,
    pub send: bool,
    pub receive: bool,
    pub grant: bool,  // may its holder pass on copies?
    pub own: bool,    // may its holder take back all copies? Never copied itself
    pub badge: u64,   // tells the receiver who is sending
    pub mapped: Option<usize>,  // for memory: where, in the holder's window
}

pub type Caps = [Option<Cap>; SLOTS];

/// A capability on its way from one thread's slot to another's.
#[derive(Clone, Copy)]
pub struct Move {
    pub from: usize,
    pub to: usize,
    pub left: Option<Cap>,  // what the sender keeps
    pub new: Cap,           // what the receiver gets
}

#[derive(Clone, Copy)]
pub enum State {
    Inactive,
    Ready,
    Running(usize),                                 // on which core
    /// With `reply`, it will wait there once its message is taken (a call).
    /// `into`: the slot for a capability that comes with what it receives.
    BlockedSending {
        endpoint: usize, badge: u64, pass: Option<Pass>,
        reply: Option<usize>, into: Option<usize>,
    },
    BlockedReceiving { endpoint: usize, into: Option<usize> },
    Faulted,                                        // never runs again
}

pub struct Thread {
    pub ctx: Context,         // registers, while it is not running
    pub state: State,
    pub space: usize,         // its address space
    pub caps: Caps,
    pub priority: usize,
    pub next: Option<usize>,  // next thread in whichever queue holds this one
}

pub struct Queue {
    pub head: Option<usize>,
    pub tail: Option<usize>,
    pub items: Ghost<Seq<usize>>,  // proof-only: the queue as a plain sequence
}

pub struct Endpoint {
    pub waiting: Queue,
    pub receivers: bool,  // are the waiters receivers, or senders?
    pub device: bool,     // does a device send its interrupts here?
    pub pending: u64,     // who has signalled, that nobody has heard about yet
}

pub struct Kernel {
    pub threads: [Thread; THREADS],
    pub ready: [Queue; LEVELS],  // one per priority
    pub endpoints: [Endpoint; ENDPOINTS],
    pub current: [Option<usize>; CORES],
    pub tables: &'static mut PageTables,
}

/// Why a core entered the kernel.
#[derive(Clone, Copy)]
pub enum Event {
    SystemCall,
    Fault,
    TimeUp,
    Interrupt { endpoint: usize },  // from the device that uses this endpoint
    Nothing,  // only look again at who should run
}

/// How the page tables changed.
#[derive(Clone, Copy)]
pub enum MmuChange {
    Nothing,
    Added,    // pages were only added
    Removed,  // MMUs may remember pages that are gone, so they must forget them
}

/// What a core must do after leaving the kernel's state.
pub struct Next {
    pub space: Option<usize>,      // continue in this address space, or else idle
    pub changed: bool,             // is it a different thread from before?
    pub interrupt: Option<usize>,  // a core that should look at who should run
    pub stopped: Option<usize>,    // a thread that was stopped for a fault
    pub rearm: Option<usize>,      // allow this endpoint's device to interrupt again
    pub mmu: MmuChange,            // what all cores' MMUs have to notice
    pub finished: bool,            // nothing runs, and no device can change that
}

// ---------------------------------------------------------------- 2. Spec

/// The kernel as a specification sees it: no links, only sequences.
#[verifier::ext_equal]
pub struct Abs {
    pub states: Seq<State>,
    pub regs: Seq<Regs>,
    pub spaces: Seq<usize>,
    pub caps: Seq<Seq<Option<Cap>>>,
    pub priorities: Seq<usize>,
    pub ready: Seq<Seq<usize>>,
    pub endpoints: Seq<AbsEndpoint>,
    pub current: Seq<Option<usize>>,
    /// Every address space: page number -> what is mapped there.
    pub maps: Map<int, Map<int, Mapping>>,
    pub fixed: Fixed,
}

/// Where the kernel is in physical memory.
pub ghost struct Fixed {
    pub tables: int,
    pub kernel_lo: int,
    pub kernel_hi: int,
}

#[verifier::ext_equal]
pub struct AbsEndpoint {
    pub waiting: Seq<usize>,
    pub receivers: bool,
    pub device: bool,
    pub pending: u64,
}

/// The capability in a slot, if the number makes sense and the slot is full.
pub open spec fn cap_at(caps: Seq<Option<Cap>>, slot: u64) -> Option<Cap> {
    if slot < SLOTS { caps[slot as int] } else { None }
}

/// If a slot allows sending to an endpoint: which one, and with which badge.
pub open spec fn send_right(caps: Seq<Option<Cap>>, slot: u64) -> Option<(usize, u64)> {
    match cap_at(caps, slot) {
        Some(c) => match c.object {
            Object::Endpoint(e) => if c.send { Some((e, c.badge)) } else { None },
            _ => None,
        },
        None => None,
    }
}

pub open spec fn receive_right(caps: Seq<Option<Cap>>, slot: u64) -> Option<usize> {
    match cap_at(caps, slot) {
        Some(c) => match c.object {
            Object::Endpoint(e) => if c.receive { Some(e) } else { None },
            _ => None,
        },
        None => None,
    }
}

/// THE SHARING RULE. Can these two capabilities exist at the same time? A page
/// never has more than one writer. And unless it is live, nobody else can read
/// it while it has one. (For memory only: endpoints can have many senders.)
pub open spec fn compatible(c: Cap, d: Cap) -> bool {
    match (c.object, d.object) {
        (Object::Memory { frame: f, live }, Object::Memory { frame: g, live: l }) => f == g ==> {
            &&& live == l
            &&& !(c.own && d.own)
            &&& !(c.send && d.send)
            &&& live || !(c.send && d.receive) && !(d.send && c.receive)
        },
        _ => true,
    }
}

/// Passing on `c`: what its holder keeps, and what the other thread gets. `None`
/// if that is not possible (now).
///
/// Lending a page that is not live works like borrowing in Rust. While somebody
/// can write, its owner has no access at all. While somebody can read, its owner
/// can only read. The page must not be mapped in a way that this forbids.
pub open spec fn share(c: Cap, p: Pass) -> Option<(Option<Cap>, Cap)> {
    let copy = Cap { grant: p.grant, own: false, mapped: None, ..c };
    if !c.grant { None } else {
        match c.object {
            Object::Endpoint(_) => if p.whole { None } else {
                Some((Some(c),
                    Cap { send: c.send && p.send, receive: c.receive && p.receive, ..copy }))
            },
            Object::Memory { live, .. } => if p.whole {
                if c.mapped is None { Some((None, c)) } else { None }
            } else if p.send {
                if c.own && c.send && c.receive && c.mapped is None {
                    Some((Some(Cap { send: false, receive: live, ..c }), copy))
                } else { None }
            } else if c.receive && (live || !c.send || c.own && c.mapped is None) {
                Some((Some(Cap { send: c.send && live, ..c }), Cap { send: false, ..copy }))
            } else { None },
        }
    }
}

/// Can a thread with these capabilities pass that on now?
pub open spec fn check_pass(caps: Seq<Option<Cap>>, pass: Option<Pass>) -> u64 {
    match pass {
        None => OK,
        Some(p) => match cap_at(caps, p.slot) {
            Some(c) if c.grant => if share(c, p) is Some { OK } else { IN_USE },
            _ => NO_CAPABILITY,
        },
    }
}

/// What moves when a message from `a` reaches `b`. Nothing, unless `a` passes on
/// something that it (still) can, and `b` has a slot for it. That must not hold
/// a page, which would be lost.
pub open spec fn moved(
    caps: Seq<Seq<Option<Cap>>>, a: int, pass: Option<Pass>, b: int, into: Option<usize>)
    -> Option<Move> {
    match (pass, into) {
        (Some(p), Some(i)) => match cap_at(caps[a], p.slot) {
            Some(c) => match share(c, p) {
                Some((left, new)) =>
                    if caps[b][i as int] is Some
                        && caps[b][i as int].unwrap().object is Memory { None }
                    else { Some(Move { from: p.slot as usize, to: i, left, new }) },
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// Check the number of the slot for an incoming capability, in the same way.
pub open spec fn into_spec(into: Option<u64>) -> Option<Option<usize>> {
    match into {
        None => Some(None),
        Some(i) => if i < SLOTS { Some(Some(i as usize)) } else { None },
    }
}

/// The ready queues after `t` joins the back of the one for its priority.
pub open spec fn enqueue(s: Abs, t: usize) -> Seq<Seq<usize>> {
    let p = s.priorities[t as int] as int;
    s.ready.update(p, s.ready[p].push(t))
}

/// The highest priority below `n` at which a thread is ready.
pub open spec fn top(ready: Seq<Seq<usize>>, n: int) -> Option<int>
    decreases n,
{
    if n <= 0 { None }
    else if ready[n - 1].len() > 0 { Some(n - 1) }
    else { top(ready, n - 1) }
}

/// The current thread's call returns `v`.
pub open spec fn result_spec(s: Abs, core: int, v: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    Abs { regs: s.regs.update(a, with_result(s.regs[a], v)), ..s }
}

/// The current thread stops running and joins the queue its new state names.
pub open spec fn block_spec(s: Abs, core: int, e: int, state: State) -> Abs {
    let a = s.current[core].unwrap();
    Abs {
        states: s.states.update(a as int, state),
        endpoints: s.endpoints.update(e, AbsEndpoint {
            waiting: s.endpoints[e].waiting.push(a),
            receivers: state is BlockedReceiving,
            ..s.endpoints[e]
        }),
        current: s.current.update(core, None),
        ..s
    }
}

/// The first thread waiting on endpoint `e` becomes ready.
pub open spec fn wake_spec(s: Abs, e: int) -> Abs {
    let b = s.endpoints[e].waiting[0];
    Abs {
        states: s.states.update(b as int, State::Ready),
        endpoints: s.endpoints.update(e, AbsEndpoint {
            waiting: s.endpoints[e].waiting.drop_first(), ..s.endpoints[e]
        }),
        ready: enqueue(s, b),
        ..s
    }
}

/// Is there already something to receive on `r`? Then nobody can wait there
/// for a reply.
pub open spec fn reply_busy(s: Abs, r: int) -> bool {
    s.endpoints[r].pending != 0
        || s.endpoints[r].waiting.len() > 0 && !s.endpoints[r].receivers
}

/// The bit for a thread that signals with this badge.
pub open spec fn bit_of(badge: u64) -> u64 { 1u64 << (badge % 63) }

/// A device interrupts, or a thread signals. The news goes to the first thread
/// waiting to receive on `e`, or else the endpoint remembers it.
pub open spec fn signal_spec(s: Abs, e: int, bits: u64) -> Abs {
    let ep = s.endpoints[e];
    if ep.waiting.len() > 0 && ep.receivers {
        arrive_spec(s, e, bits, NEWS_BADGE, 0, None)
    } else {
        pending_spec(s, e, ep.pending | bits)
    }
}

/// Thread `t` learns that the call it was making did not work out.
pub open spec fn fail_spec(s: Abs, t: int, v: u64) -> Abs {
    Abs { regs: s.regs.update(t, with_result(s.regs[t], v)), ..s }
}

/// The message of the first sender waiting on `e` has been taken. A plain
/// sender becomes ready. A caller goes straight on to wait for its reply.
pub open spec fn release_spec(s: Abs, e: int) -> Abs {
    let b = s.endpoints[e].waiting[0];
    let popped = Abs {
        endpoints: s.endpoints.update(e, AbsEndpoint {
            waiting: s.endpoints[e].waiting.drop_first(), ..s.endpoints[e]
        }),
        ..s
    };
    match s.states[b as int]->BlockedSending_reply {
        None => wake_spec(s, e),
        Some(r) => if reply_busy(popped, r as int) {
            fail_spec(wake_spec(s, e), b as int, REPLY_BUSY)
        } else if !may_receive(s.caps[b as int], r) {
            fail_spec(wake_spec(s, e), b as int, REVOKED)
        } else {
            Abs {
                states: s.states.update(b as int, State::BlockedReceiving {
                    endpoint: r, into: s.states[b as int]->BlockedSending_into,
                }),
                endpoints: popped.endpoints.update(r as int, AbsEndpoint {
                    waiting: popped.endpoints[r as int].waiting.push(b),
                    receivers: true,
                    ..popped.endpoints[r as int]
                }),
                ..s
            }
        },
    }
}

/// Thread `t` finds the message in its registers.
pub open spec fn message_spec(s: Abs, t: usize, msg: u64, badge: u64, gift: bool) -> Abs {
    Abs { regs: s.regs.update(t as int, with_message(s.regs[t as int], msg, badge, gift)), ..s }
}

/// A capability goes from `a` to `b`, if one can.
pub open spec fn transfer_spec(s: Abs, a: int, b: int, m: Option<Move>) -> Abs {
    match m {
        None => s,
        Some(m) => Abs {
            caps: s.caps.update(a, s.caps[a].update(m.from as int, m.left))
                .update(b, s.caps[b].update(m.to as int, Some(m.new))),
            ..s
        },
    }
}

/// The first thread waiting to receive on `e` gets this message from `a`, and
/// becomes ready.
pub open spec fn arrive_spec(
    s: Abs, e: int, msg: u64, badge: u64, a: int, pass: Option<Pass>) -> Abs {
    let b = s.endpoints[e].waiting[0];
    let m = moved(s.caps, a, pass, b as int, s.states[b as int]->BlockedReceiving_into);
    transfer_spec(wake_spec(message_spec(s, b, msg, badge, m is Some), e), a, b as int, m)
}

pub open spec fn send_spec(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool) -> Abs {
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        arrive_spec(result_spec(s, core, OK), e as int, msg, badge,
            s.current[core].unwrap() as int, pass)
    } else if wait {
        block_spec(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge, pass, reply: None, into: None,
        })
    } else {
        result_spec(s, core, WOULD_BLOCK)
    }
}

/// Send to `e`, then wait on `r`, with no moment in between when a reply could
/// find nobody waiting.
pub open spec fn call_spec(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, r: usize,
    into: Option<usize>) -> Abs {
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        let sent = send_spec(s, core, e, badge, msg, pass, true);
        if reply_busy(sent, r as int) {
            result_spec(sent, core, REPLY_BUSY)
        } else {
            block_spec(sent, core, r as int, State::BlockedReceiving { endpoint: r, into })
        }
    } else {
        block_spec(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge, pass, reply: Some(r), into,
        })
    }
}

pub open spec fn receive_spec(s: Abs, core: int, e: usize, into: Option<usize>) -> Abs {
    let a = s.current[core].unwrap();
    let ep = s.endpoints[e as int];
    if ep.pending != 0 {
        let s = message_spec(result_spec(s, core, OK), a, ep.pending, NEWS_BADGE, false);
        pending_spec(s, e as int, 0)
    } else if ep.waiting.len() > 0 && !ep.receivers {
        let b = ep.waiting[0] as int;
        let m = moved(s.caps, b, s.states[b]->BlockedSending_pass, a as int, into);
        let received = message_spec(result_spec(s, core, OK), a,
            message(s.regs[b]), s.states[b]->BlockedSending_badge, m is Some);
        release_spec(transfer_spec(received, b, a as int, m), e as int)
    } else {
        block_spec(result_spec(s, core, OK), core, e as int,
            State::BlockedReceiving { endpoint: e, into })
    }
}

/// Put `new` in a slot. If the capability that was there is for a page that is
/// mapped, unmap it.
pub open spec fn replace_spec(s: Abs, t: int, i: int, new: Option<Cap>) -> Abs {
    let space = s.spaces[t] as int;
    Abs {
        caps: s.caps.update(t, s.caps[t].update(i, new)),
        maps: match s.caps[t][i].unwrap().mapped {
            Some(k) => s.maps.insert(space, s.maps[space].remove(WINDOW + k)),
            None => s.maps,
        },
        ..s
    }
}

/// Make a page visible to all threads in the caller's address space.
///
/// The caller has to know how the page is shared. So nobody can take a page that
/// changes under their feet for one that cannot.
pub open spec fn map_spec(
    s: Abs, core: int, slot: u64, address: u64, write: bool, live: bool) -> Abs {
    let a = s.current[core].unwrap() as int;
    let space = s.spaces[a] as int;
    let n = address as int / 4096;
    match cap_at(s.caps[a], slot) {
        Some(c) => match c.object {
            Object::Memory { frame, live: l } => {
                let page = user_page(frame, write);
                if !c.receive || c.send != write || l != live || c.mapped is Some {
                    result_spec(s, core, IN_USE)
                } else if address % 4096 == 0 && WINDOW <= n < WINDOW + WINDOW_PAGES
                    && allowed(page, s.fixed.kernel_lo, s.fixed.kernel_hi)
                    && !s.maps[space].contains_key(n) {
                    let c2 = Cap { mapped: Some((n - WINDOW) as usize), ..c };
                    Abs {
                        maps: s.maps.insert(space, s.maps[space].insert(n, page)),
                        caps: s.caps.update(a, s.caps[a].update(slot as int, Some(c2))),
                        ..result_spec(s, core, OK)
                    }
                } else {
                    result_spec(s, core, CANNOT_MAP)
                }
            },
            _ => result_spec(s, core, NO_CAPABILITY),
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn unmap_spec(s: Abs, core: int, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if c.mapped is Some {
            replace_spec(result_spec(s, core, OK), a, slot as int, Some(Cap { mapped: None, ..c }))
        } else { result_spec(s, core, CANNOT_MAP) },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// Owners cannot do this: the page would be lost.
pub open spec fn drop_spec(s: Abs, core: int, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if c.own { result_spec(s, core, IN_USE) } else {
            replace_spec(result_spec(s, core, OK), a, slot as int, None)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// Everyone waiting on endpoint `e` wakes up, and learns why.
pub open spec fn drain_spec(s: Abs, e: int) -> Abs
    decreases s.endpoints[e].waiting.len(),
{
    if s.endpoints[e].waiting.len() == 0 || !(0 <= e < s.endpoints.len()) { s } else {
        let b = s.endpoints[e].waiting[0] as int;
        drain_spec(fail_spec(wake_spec(s, e), b, REVOKED), e)
    }
}

pub open spec fn same_object(a: Object, b: Object) -> bool {
    match (a, b) {
        (Object::Endpoint(e), Object::Endpoint(f)) => e == f,
        (Object::Memory { frame: f, .. }, Object::Memory { frame: g, .. }) => f == g,
        _ => false,
    }
}

/// Is there a copy of a capability for this in slot `i` of thread `t`?
pub open spec fn is_copy(caps: Seq<Seq<Option<Cap>>>, t: int, i: int, o: Object) -> bool {
    caps[t][i] is Some && !caps[t][i].unwrap().own && same_object(caps[t][i].unwrap().object, o)
}

/// Is there a copy anywhere?
pub open spec fn is_lent(caps: Seq<Seq<Option<Cap>>>, o: Object) -> bool {
    exists|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && #[trigger] is_copy(caps, t, i, o)
}

/// All slots, counted from 0 to `ALL_SLOTS`, lose their copies up to `n`.
pub open spec fn sweep_spec(s: Abs, o: Object, n: int) -> Abs
    decreases n,
{
    if n <= 0 { s } else {
        let before = sweep_spec(s, o, n - 1);
        let (t, i) = ((n - 1) / SLOTS as int, (n - 1) % SLOTS as int);
        if is_copy(before.caps, t, i, o) { replace_spec(before, t, i, None) } else { before }
    }
}
pub const ALL_SLOTS: usize = THREADS * SLOTS;

/// The owner has the page to itself again.
pub open spec fn restored(c: Cap) -> Cap {
    if c.object is Memory { Cap { send: true, receive: true, ..c } } else { c }
}

/// Take back all copies of a capability. Without `force`, only see to it that
/// there are none.
pub open spec fn revoke_spec(s: Abs, core: int, slot: u64, force: bool) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if !c.own {
            result_spec(s, core, NO_CAPABILITY)
        } else if c.mapped is Some && !c.send || !force && is_lent(s.caps, c.object) {
            result_spec(s, core, IN_USE)
        } else {
            let drained = match c.object {
                Object::Endpoint(e) => drain_spec(s, e as int),
                _ => s,
            };
            let swept = sweep_spec(drained, c.object, ALL_SLOTS as int);
            result_spec(Abs {
                caps: swept.caps.update(a, swept.caps[a].update(slot as int, Some(restored(c)))),
                ..swept
            }, core, OK)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// What `svc` does, whatever the thread put in its registers.
pub open spec fn syscall_spec(s: Abs, core: int) -> Abs {
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Send { slot, msg, wait, pass } => match send_right(s.caps[a], slot) {
            Some((e, badge)) => if check_pass(s.caps[a], pass) == OK {
                send_spec(s, core, e, badge, msg, pass, wait)
            } else {
                result_spec(s, core, check_pass(s.caps[a], pass))
            },
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Receive { slot, into } => match (receive_right(s.caps[a], slot), into_spec(into)) {
            (Some(e), Some(into)) => receive_spec(s, core, e, into),
            _ => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Yield => preempt_spec(result_spec(s, core, OK), core),
        Request::Call { slot, msg, reply_slot, pass, into } =>
            match (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                into_spec(into)) {
                (Some((e, badge)), Some(r), Some(into)) =>
                    if check_pass(s.caps[a], pass) == OK {
                        call_spec(s, core, e, badge, msg, pass, r, into)
                    } else {
                        result_spec(s, core, check_pass(s.caps[a], pass))
                    },
                _ => result_spec(s, core, NO_CAPABILITY),
            },
        // Whoever may receive a device's messages may also acknowledge them.
        Request::Acknowledge { slot } => match receive_right(s.caps[a], slot) {
            Some(_) => result_spec(s, core, OK),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Signal { slot } => match send_right(s.caps[a], slot) {
            Some((e, badge)) => signal_spec(result_spec(s, core, OK), e as int, bit_of(badge)),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Map { slot, address, write, live } =>
            map_spec(s, core, slot, address, write, live),
        Request::Unmap { slot } => unmap_spec(s, core, slot),
        Request::Drop { slot } => drop_spec(s, core, slot),
        Request::Revoke { slot, force } => revoke_spec(s, core, slot, force),
        Request::Unknown => result_spec(s, core, BAD_CALL),
    }
}

/// The current thread goes to the back of the ready queue for its priority.
pub open spec fn preempt_spec(s: Abs, core: int) -> Abs {
    let a = s.current[core].unwrap();
    Abs {
        states: s.states.update(a as int, State::Ready),
        ready: enqueue(s, a),
        current: s.current.update(core, None),
        ..s
    }
}

/// The current thread did something illegal.
pub open spec fn fault_spec(s: Abs, core: int) -> Abs {
    let a = s.current[core].unwrap();
    Abs {
        states: s.states.update(a as int, State::Faulted),
        current: s.current.update(core, None),
        ..s
    }
}

pub open spec fn start_spec(
    s: Abs, t: usize, regs: Regs, space: usize, caps: Seq<Option<Cap>>, priority: usize) -> Abs {
    Abs {
        states: s.states.update(t as int, State::Ready),
        regs: s.regs.update(t as int, regs),
        spaces: s.spaces.update(t as int, space),
        caps: s.caps.update(t as int, caps),
        priorities: s.priorities.update(t as int, priority),
        ready: s.ready.update(priority as int, s.ready[priority as int].push(t)),
        ..s
    }
}

/// An idle core takes the first ready thread with priority `p`.
pub open spec fn dispatch_spec(s: Abs, core: int, p: int) -> Abs {
    let t = s.ready[p][0];
    Abs {
        states: s.states.update(t as int, State::Running(core as usize)),
        ready: s.ready.update(p, s.ready[p].drop_first()),
        current: s.current.update(core, Some(t)),
        ..s
    }
}

/// Decide who runs next. The current thread continues unless one with a higher
/// priority is ready.
pub open spec fn schedule_spec(s: Abs, core: int) -> Abs {
    match (top(s.ready, LEVELS as int), s.current[core]) {
        (None, _) => s,
        (Some(p), None) => dispatch_spec(s, core, p),
        (Some(p), Some(a)) => if s.priorities[a as int] < p {
            dispatch_spec(preempt_spec(s, core), core, p)
        } else {
            s
        },
    }
}

/// The current thread ran for a while in user mode: its registers can now
/// hold anything, but nothing else has changed.
pub open spec fn user_ran(s: Abs, core: int, regs: Regs) -> Abs {
    Abs { regs: s.regs.update(s.current[core].unwrap() as int, regs), ..s }
}

/// ONE KERNEL ENTRY. All a core ever does to the kernel's state, in one step.
/// `regs` are the registers with which its thread stopped running.
pub open spec fn handle_spec(s: Abs, core: int, regs: Regs, event: Event) -> Abs {
    schedule_spec(event_spec(s, core, regs, event), core)
}

/// The first half: everything but scheduling.
pub open spec fn event_spec(s: Abs, core: int, regs: Regs, event: Event) -> Abs {
    if s.current[core] is None {
        match event {
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int, DEVICE_BIT),
            _ => s,
        }
    } else {
        let s = user_ran(s, core, regs);
        match event {
            Event::SystemCall => syscall_spec(s, core),
            Event::Fault => fault_spec(s, core),
            Event::TimeUp => preempt_spec(s, core),
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int, DEVICE_BIT),
            Event::Nothing => s,
        }
    }
}

/// One kernel entry: which core, the registers it brought, and why.
pub ghost struct Entry {
    pub core: int,
    pub regs: Regs,
    pub event: Event,
}

/// The state after a sequence of kernel entries, starting from `boot`.
pub open spec fn replay(boot: Abs, entries: Seq<Entry>) -> Abs
    decreases entries.len(),
{
    if entries.len() == 0 { boot } else {
        let e = entries.last();
        handle_spec(replay(boot, entries.drop_last()), e.core, e.regs, e.event)
    }
}

/// Can kernel entries alone, one at a time, lead from `boot` to `now`?
pub open spec fn reachable(boot: Abs, now: Abs) -> bool {
    exists|entries: Seq<Entry>| now == #[trigger] replay(boot, entries)
}

/// Is a ready thread more important than what `core` is doing?
pub open spec fn outranked(s: Abs, core: int) -> bool {
    match (top(s.ready, LEVELS as int), s.current[core]) {
        (None, _) => false,
        (Some(_), None) => true,
        (Some(p), Some(t)) => s.priorities[t as int] < p,
    }
}

// ----------------------------------------------------------- 3. Invariant

impl Queue {
    /// The links in the thread table really do spell out `items`.
    /// Opaque: only the queue's own proofs may look inside.
    #[verifier::opaque]
    pub open spec fn wf(self, ts: Seq<Thread>) -> bool {
        let q = self.items@;
        &&& q.no_duplicates()
        &&& forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i]) < ts.len()
        &&& self.head == (if q.len() > 0 { Some(q[0]) } else { None })
        &&& self.tail == (if q.len() > 0 { Some(q.last()) } else { None })
        &&& forall|i: int| 0 <= i < q.len() ==>
            ts[(#[trigger] q[i]) as int].next == (if i + 1 < q.len() { Some(q[i + 1]) } else { None })
    }
}

impl Kernel {
    pub open spec fn view(self) -> Abs {
        Abs {
            states: self.threads@.map_values(|t: Thread| t.state),
            regs: self.threads@.map_values(|t: Thread| t.ctx@),
            spaces: self.threads@.map_values(|t: Thread| t.space),
            caps: self.threads@.map_values(|t: Thread| t.caps@),
            priorities: self.threads@.map_values(|t: Thread| t.priority),
            ready: self.ready@.map_values(|q: Queue| q.items@),
            endpoints: self.endpoints@.map_values(|e: Endpoint| e@),
            current: self.current@,
            maps: self.tables.maps@,
            fixed: Fixed {
                tables: self.tables.base as int,
                kernel_lo: self.tables.kernel_lo as int,
                kernel_hi: self.tables.kernel_hi as int,
            },
        }
    }

    pub open spec fn inv(self) -> bool {
        &&& forall|p: int| 0 <= p < LEVELS ==> (#[trigger] self.ready@[p]).wf(self.threads@)
        &&& forall|e: int| 0 <= e < ENDPOINTS ==>
            (#[trigger] self.endpoints@[e]).waiting.wf(self.threads@)
        &&& tables_ok(*self.tables, self@.spaces)
        &&& self@.inv()
    }
}

/// The page tables are right, and every thread has a window to map things in.
#[verifier::opaque]
pub open spec fn tables_ok(tables: PageTables, spaces: Seq<usize>) -> bool {
    tables.inv() && forall|t: int| 0 <= t < spaces.len() ==>
        tables.has_window(#[trigger] spaces[t] as int)
}

impl Endpoint {
    pub open spec fn view(self) -> AbsEndpoint {
        AbsEndpoint {
            waiting: self.waiting.items@, receivers: self.receivers, device: self.device,
            pending: self.pending,
        }
    }
}

pub open spec fn caps_ok(caps: Seq<Option<Cap>>) -> bool {
    &&& caps.len() == SLOTS
    &&& forall|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some ==>
        cap_ok(caps[i].unwrap())
}

pub open spec fn cap_ok(c: Cap) -> bool {
    &&& c.object matches Object::Endpoint(e) ==> e < ENDPOINTS && c.mapped is None
    &&& c.object is Memory ==> (c.send ==> c.receive) && (!c.own ==> c.receive)
    &&& c.mapped matches Some(k) ==> k < WINDOW_PAGES && c.receive
    &&& c.badge != NEWS_BADGE
}

/// Do these capabilities allow sending to `e` with this badge?
pub open spec fn may_send(caps: Seq<Option<Cap>>, e: usize, badge: u64) -> bool {
    exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().send
        && caps[i].unwrap().badge == badge
}

pub open spec fn may_receive(caps: Seq<Option<Cap>>, e: usize) -> bool {
    exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().receive
}

/// What the numbers of slots give access to, the capabilities allow.
proof fn lemma_rights(caps: Seq<Option<Cap>>, slot: u64)
    requires caps_ok(caps),
    ensures
        send_right(caps, slot) matches Some((e, badge)) ==>
            e < ENDPOINTS && may_send(caps, e, badge),
        receive_right(caps, slot) matches Some(e) ==> e < ENDPOINTS && may_receive(caps, e),
{
    if slot < SLOTS { assert(caps[slot as int] == cap_at(caps, slot)); }
}

/// What this capability is worth in the long run: an owner can always get back
/// full access, and where it is mapped does not matter.
pub open spec fn full(c: Cap) -> Cap { Cap { mapped: None, ..if c.own { restored(c) } else { c } } }

/// Can `c` come from passing on `d`? It has at most the same rights. Owning a
/// page can be passed on, but only by moving it.
pub open spec fn weaker(c: Cap, d: Cap) -> bool {
    &&& c.object == d.object && c.badge == d.badge
    &&& c.send ==> d.send
    &&& c.receive ==> d.receive
    &&& c.grant ==> d.grant
    &&& c.own ==> d.own && d.object is Memory
    &&& c.mapped is None
}

/// Do these capabilities allow passing on `c`?
pub open spec fn may_give(caps: Seq<Option<Cap>>, c: Cap) -> bool {
    exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().grant && weaker(c, full(caps[i].unwrap()))
}

pub open spec fn slot_ok(into: Option<usize>) -> bool {
    into is Some ==> into.unwrap() < SLOTS
}

/// THE STATE OF MEMORY. Every two capabilities obey the sharing rule. And in
/// every window, there is exactly what current capabilities say: when one goes
/// away, so does the page.
pub open spec fn memory_ok(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, Map<int, Mapping>>) -> bool {
    all_compatible(caps, spaces) && all_shown(caps, spaces, maps) && all_backed(caps, spaces, maps)
}

/// Can these two be in different slots, of threads in these address spaces?
pub open spec fn coexist(c: Option<Cap>, x: usize, d: Option<Cap>, y: usize) -> bool {
    c is Some && d is Some ==> compatible(c.unwrap(), d.unwrap())
        && (x == y && c.unwrap().mapped is Some ==> c.unwrap().mapped != d.unwrap().mapped)
}

#[verifier::opaque]
pub open spec fn all_compatible(caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>) -> bool {
    forall|t: int, i: int, u: int, j: int|
        0 <= t < THREADS && 0 <= i < SLOTS && 0 <= u < THREADS && 0 <= j < SLOTS
            && !(t == u && i == j) ==>
            coexist(#[trigger] caps[t][i], spaces[t], #[trigger] caps[u][j], spaces[u])
}

/// Everything that is mapped, according to capabilities, really is.
#[verifier::opaque]
pub open spec fn all_shown(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, Map<int, Mapping>>) -> bool {
    forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
        && (#[trigger] caps[t][i]) is Some && caps[t][i].unwrap().mapped is Some ==>
            shown(caps[t][i].unwrap(), maps[spaces[t] as int])
}

/// Nothing else is.
#[verifier::opaque]
pub open spec fn all_backed(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, Map<int, Mapping>>) -> bool {
    forall|t: int, k: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
        && #[trigger] maps[spaces[t] as int].contains_key(window_page(k)) ==>
            is_backed(caps, spaces, spaces[t], k)
}

/// Does some thread in this address space have a capability mapped there?
pub closed spec fn is_backed(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, space: usize, k: int) -> bool {
    exists|u: int, i: int| #[trigger] backs(caps, spaces, space, k, u, i)
}

pub open spec fn backs(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, space: usize, k: int, u: int, i: int) -> bool {
    0 <= u < THREADS && 0 <= i < SLOTS && spaces[u] == space && caps[u][i] is Some
        && caps[u][i].unwrap().mapped == Some(k as usize)
}

/// The slot that explains why something is mapped at place `k`.
proof fn find_backing(s: Abs, t: int, k: int) -> (r: (int, int))
    requires
        s.inv(), 0 <= t < THREADS, 0 <= k < WINDOW_PAGES,
        s.maps[s.spaces[t] as int].contains_key(window_page(k)),
    ensures
        backs(s.caps, s.spaces, s.spaces[t], k, r.0, r.1),
        shown(s.caps[r.0][r.1].unwrap(), s.maps[s.spaces[t] as int]),
{
    reveal(all_backed);
    reveal(all_shown);
    assert(is_backed(s.caps, s.spaces, s.spaces[t], k));
    let (u, i) = choose|u: int, i: int|
        #[trigger] backs(s.caps, s.spaces, s.spaces[t], k, u, i);
    assert(s.caps[u][i] is Some);
    (u, i)
}

/// The mappings after a change are backed, if every slot that backed one still
/// does, or its page is gone.
proof fn lemma_backed(s: Abs, s2: Abs)
    requires
        s.inv(), s2.spaces == s.spaces,
        forall|t: int, k: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
            && #[trigger] s2.maps[s.spaces[t] as int].contains_key(window_page(k)) ==>
                s.maps[s.spaces[t] as int].contains_key(window_page(k))
                || is_backed(s2.caps, s2.spaces, s.spaces[t], k),
        forall|t: int, k: int, u: int, i: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
            && #[trigger] s2.maps[s.spaces[t] as int].contains_key(window_page(k))
            && #[trigger] backs(s.caps, s.spaces, s.spaces[t], k, u, i) ==>
                backs(s2.caps, s2.spaces, s.spaces[t], k, u, i),
    ensures all_backed(s2.caps, s2.spaces, s2.maps),
{
    reveal(all_backed);
    assert forall|t: int, k: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
        && #[trigger] s2.maps[s2.spaces[t] as int].contains_key(window_page(k)) implies
            is_backed(s2.caps, s2.spaces, s2.spaces[t], k) by {
        if !is_backed(s2.caps, s2.spaces, s.spaces[t], k) {
            let (u, i) = find_backing(s, t, k);
            assert(backs(s2.caps, s2.spaces, s.spaces[t], k, u, i));
        }
    }
}

pub open spec fn window_page(k: int) -> int { WINDOW + k }

/// Is the page that `c` says is mapped really there, with the same rights?
pub open spec fn shown(c: Cap, space: Map<int, Mapping>) -> bool {
    let n = window_page(c.mapped.unwrap() as int);
    c.object matches Object::Memory { frame, .. }
        && space.contains_key(n) && space[n] == user_page(frame, c.send)
}

/// Is a thread in this state waiting on endpoint `e`?
pub open spec fn waits_on(state: State, e: int) -> bool {
    match state {
        State::BlockedSending { endpoint, .. } => endpoint == e,
        State::BlockedReceiving { endpoint, .. } => endpoint == e,
        _ => false,
    }
}

impl Abs {
    pub open spec fn inv(self) -> bool {
        &&& self.states.len() == THREADS && self.regs.len() == THREADS
        &&& self.spaces.len() == THREADS && self.caps.len() == THREADS
        &&& self.current.len() == CORES && self.endpoints.len() == ENDPOINTS
        &&& self.priorities.len() == THREADS && self.ready.len() == LEVELS
        &&& forall|t: int| 0 <= t < THREADS ==> #[trigger] self.priorities[t] < LEVELS
        // No thread can ever be resumed with the kernel's privileges.
        &&& forall|t: int| 0 <= t < THREADS ==> user_mode(#[trigger] self.regs[t])
        &&& forall|t: int| 0 <= t < THREADS ==> caps_ok(#[trigger] self.caps[t])
        &&& forall|t: int| 0 <= t < THREADS ==>
                self.maps.contains_key(#[trigger] self.spaces[t] as int)
        &&& memory_ok(self.caps, self.spaces, self.maps)
        // A thread is in a queue exactly when its state says so.
        &&& forall|p: int, t: usize| 0 <= p < LEVELS ==>
                (#[trigger] self.ready[p].contains(t) <==> t < THREADS
                    && self.states[t as int] == State::Ready && self.priorities[t as int] == p)
        &&& forall|e: int, t: usize| 0 <= e < ENDPOINTS ==>
                (#[trigger] self.endpoints[e].waiting.contains(t)
                    <==> t < THREADS && waits_on(self.states[t as int], e))
        &&& forall|p: int| 0 <= p < LEVELS ==> (#[trigger] self.ready[p]).no_duplicates()
        &&& forall|e: int| 0 <= e < ENDPOINTS ==>
                (#[trigger] self.endpoints[e]).waiting.no_duplicates()
        // Nobody waits for something that has already arrived.
        &&& forall|e: int| 0 <= e < ENDPOINTS && (#[trigger] self.endpoints[e]).pending != 0 ==>
                self.endpoints[e].waiting.len() == 0 || !self.endpoints[e].receivers
        // Whoever waits is allowed to, and waits in the endpoint's direction.
        &&& forall|t: int| 0 <= t < THREADS ==> match #[trigger] self.states[t] {
                State::BlockedSending { endpoint, badge, reply, into, .. } =>
                    endpoint < ENDPOINTS && slot_ok(into)
                    && (reply is Some ==> reply.unwrap() < ENDPOINTS)
                    && !self.endpoints[endpoint as int].receivers
                    && may_send(self.caps[t], endpoint, badge),
                State::BlockedReceiving { endpoint, into } =>
                    endpoint < ENDPOINTS && slot_ok(into)
                    && self.endpoints[endpoint as int].receivers
                    && may_receive(self.caps[t], endpoint),
                _ => true,
            }
        // Cores and running threads match one to one.
        &&& forall|c: int| 0 <= c < CORES && (#[trigger] self.current[c]) is Some ==>
            self.current[c].unwrap() < THREADS
            && self.states[self.current[c].unwrap() as int] == State::Running(c as usize)
        &&& forall|t: int| 0 <= t < THREADS && (#[trigger] self.states[t]) is Running ==>
            self.states[t]->Running_0 < CORES
            && self.current[self.states[t]->Running_0 as int] == Some(t as usize)
    }
}

// ------------------------------------------------------------ 4. Theorems

/// Running user code cannot break the kernel, whatever that code does.
pub proof fn theorem_user_code_is_harmless(s: Abs, core: int, regs: Regs)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some, user_mode(regs),
    ensures user_ran(s, core, regs).inv(),
{
    let s2 = user_ran(s, core, regs);
    assert forall|t: int| 0 <= t < THREADS implies user_mode(#[trigger] s2.regs[t]) by {
        assert(user_mode(s.regs[t]));
    }
}

/// After scheduling, no ready thread has a higher priority than the running
/// one, and a core is idle only if nobody is ready.
pub proof fn theorem_highest_priority_runs(s: Abs, core: int, u: int)
    requires s.inv(), 0 <= core < CORES, 0 <= u < THREADS,
    ensures ({
        let after = schedule_spec(s, core);
        after.states[u] == State::Ready ==> match after.current[core] {
            Some(t) => after.priorities[u] <= after.priorities[t as int],
            None => false,
        }
    }),
{
    lemma_top(s.ready, LEVELS as int);
    let after = schedule_spec(s, core);
    let level = s.priorities[u] as int;
    if s.states[u] == State::Ready { assert(s.ready[level].contains(u as usize)); }
    if let Some(p) = top(s.ready, LEVELS as int) {
        let t = s.ready[p][0];
        assert(s.ready[p].contains(t));
    }
}

/// The same for all cores together: unless `whom_to_interrupt` names a core, no
/// ready thread has a higher priority than any running one.
pub proof fn theorem_no_core_is_outranked(s: Abs, u: int, core: int)
    requires
        s.inv(), 0 <= core < CORES, 0 <= u < THREADS, s.states[u] == State::Ready,
        !outranked(s, core),
    ensures
        s.current[core] is Some,
        s.priorities[u] <= s.priorities[s.current[core].unwrap() as int],
{
    lemma_top(s.ready, LEVELS as int);
    assert(s.priorities[u] < LEVELS);
    assert(s.ready[s.priorities[u] as int].contains(u as usize));
}

/// Threads of equal priority take turns. If nobody with a higher priority is
/// ready, each time slice moves every thread waiting at level `p` one place
/// forward, and the first one runs. (Lower levels have to wait: a busy thread
/// can starve those below it.)
pub proof fn theorem_everyone_gets_a_turn(s: Abs, core: int, p: int, i: int)
    requires
        s.inv(), 0 <= core < CORES, 0 <= p < LEVELS, 0 <= i < s.ready[p].len(),
        s.current[core] is Some,
        s.priorities[s.current[core].unwrap() as int] <= p,
        forall|q: int| p < q < LEVELS ==> (#[trigger] s.ready[q]).len() == 0,
    ensures ({
        let after = schedule_spec(preempt_spec(s, core), core);
        if i == 0 { after.current[core] == Some(s.ready[p][0]) }
        else { after.ready[p][i - 1] == s.ready[p][i] }
    }),
{
    let waiting = preempt_spec(s, core);
    lemma_top(waiting.ready, LEVELS as int);
    let a = s.current[core].unwrap();
    assert forall|q: int| p < q < LEVELS implies (#[trigger] waiting.ready[q]).len() == 0 by {
        assert(s.ready[q].len() == 0);
    }
    assert(waiting.ready[p].len() > 0);
    assert(top(waiting.ready, LEVELS as int) == Some(p));
}

/// ISOLATION. A system call by thread `a` can touch another thread `t` only if
/// `t` was waiting on an endpoint for which `a` holds the matching capability.
/// (Or if `a` takes back what it owns: `theorem_revoke` is about that.)
pub proof fn theorem_isolation(s: Abs, core: int, t: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some,
        0 <= t < THREADS, t != s.current[core].unwrap(),
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = syscall_spec(s, core);
        let untouched = after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
            && after.caps[t] == s.caps[t];
        match s.states[t] {
            // It was waiting to receive: only a permitted sender can wake it.
            // The badge, and the capability that comes with the message if `t`
            // has agreed to accept one, are the sender's to give.
            State::BlockedReceiving { endpoint, into } => untouched
                || after.states[t] == State::Ready && exists|badge: u64|
                    #[trigger] may_send(s.caps[a], endpoint, badge)
                    && if request(s.regs[a]) is Signal {
                        after.caps[t] == s.caps[t] && after.regs[t]
                            == with_message(s.regs[t], bit_of(badge), NEWS_BADGE, false)
                    } else {
                        let m = moved(s.caps, a, pass(s.regs[a]), t, into);
                        &&& after.regs[t] == with_message(
                                s.regs[t], message(s.regs[a]), badge, m is Some)
                        &&& after.caps[t] == transfer_spec(s, a, t, m).caps[t]
                    },
            // It was waiting to send: only a permitted receiver can take the
            // message, and what comes with it. Then `t` continues, or waits for
            // its reply as it asked.
            State::BlockedSending { endpoint, reply, into, pass, .. } => untouched
                || may_receive(s.caps[a], endpoint)
                && (exists|slot: Option<usize>| after.caps[t] == (#[trigger]
                    transfer_spec(s, t, a, moved(s.caps, t, pass, a, slot))).caps[t])
                && match after.states[t] {
                    State::Ready => after.regs[t] == s.regs[t] || reply is Some
                        && (after.regs[t] == with_result(s.regs[t], REPLY_BUSY)
                            || after.regs[t] == with_result(s.regs[t], REVOKED)),
                    State::BlockedReceiving { endpoint: r, into: i } =>
                        reply == Some(r) && i == into
                        && after.regs[t] == s.regs[t],
                    _ => false,
                },
            // Otherwise, nothing can touch it.
            _ => untouched,
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Send { slot, .. } => { lemma_isolation_send(s, core, slot); }
        Request::Call { slot, .. } => { lemma_isolation_send(s, core, slot); }
        Request::Signal { slot } => { lemma_isolation_send(s, core, slot); }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(into)) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 {
                    let b = ep.waiting[0] as int;
                    assert(ep.waiting.contains(ep.waiting[0]));
                    if ep.pending == 0 && !ep.receivers && b == t {
                        let m = moved(s.caps, b, s.states[b]->BlockedSending_pass, a, into);
                        assert(syscall_spec(s, core).caps[t] == transfer_spec(s, t, a, m).caps[t]);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The first half of a send or a call: whom it can wake.
proof fn lemma_isolation_send(s: Abs, core: int, slot: u64)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let caps = s.caps[s.current[core].unwrap() as int];
        match send_right(caps, slot) {
            Some((e, badge)) => {
                let ep = s.endpoints[e as int];
                &&& may_send(caps, e, badge)
                &&& ep.waiting.len() > 0 && ep.receivers ==> ep.waiting[0] < THREADS
                    && ep.waiting[0] != s.current[core].unwrap()
                    && s.states[ep.waiting[0] as int] is BlockedReceiving
                    && s.states[ep.waiting[0] as int]->BlockedReceiving_endpoint == e
            },
            _ => true,
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_rights(s.caps[a], slot);
    if let Some((e, _)) = send_right(s.caps[a], slot) {
        let ep = s.endpoints[e as int];
        if ep.waiting.len() > 0 { assert(ep.waiting.contains(ep.waiting[0])); }
    }
}

/// Could thread `t` be given capability `c` now? Some thread `x` must have it,
/// be allowed to pass it on, and be allowed to send to `t`.
pub open spec fn may_be_given(s: Abs, t: int, c: Cap) -> bool {
    exists|x: int, e: usize, b: u64| 0 <= x < THREADS
        && #[trigger] may_send(s.caps[x], e, b) && may_receive(s.caps[t], e)
        && may_give(s.caps[x], c)
}

/// Is this slot no better than before?
pub open spec fn no_gain(before: Option<Cap>, now: Option<Cap>) -> bool {
    now is Some ==> before is Some && full(now.unwrap()) == full(before.unwrap())
}

/// AUTHORITY SPREADS ONLY WITH PERMISSION. After a system call, every slot of
/// every thread is no better than it was, or holds something that its owner was
/// allowed to pass on. Address spaces and priorities never change.
pub proof fn theorem_authority_needs_permission(s: Abs, core: int, t: int, i: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, 0 <= t < THREADS, 0 <= i < SLOTS,
    ensures ({
        let after = syscall_spec(s, core);
        &&& after.spaces == s.spaces && after.priorities == s.priorities
        &&& no_gain(s.caps[t][i], after.caps[t][i])
                || may_be_given(s, t, full(after.caps[t][i].unwrap()))
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Send { slot, pass, .. } => {
            lemma_isolation_send(s, core, slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                let b = s.endpoints[e as int].waiting[0] as int;
                if after.caps != s.caps {
                    lemma_gift(s, a, pass, b, s.states[b]->BlockedReceiving_into, e, badge, t, i);
                }
            }
        }
        Request::Call { slot, pass, .. } => {
            lemma_isolation_send(s, core, slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                let b = s.endpoints[e as int].waiting[0] as int;
                if after.caps != s.caps {
                    lemma_gift(s, a, pass, b, s.states[b]->BlockedReceiving_into, e, badge, t, i);
                }
            }
        }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(into)) {
                let ep = s.endpoints[e as int];
                let b = ep.waiting[0] as int;
                if after.caps != s.caps {
                    assert(ep.waiting.contains(ep.waiting[0]));
                    assert(s.states[b] is BlockedSending);
                    let badge = s.states[b]->BlockedSending_badge;
                    lemma_gift(s, b, s.states[b]->BlockedSending_pass, a, into, e, badge, t, i);
                }
            }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                let _ = lemma_revoke(s, core, slot, c);
            }
        }
        _ => {}
    }
}

/// What a transfer from `x` to `y` does to any slot.
proof fn lemma_gift(
    s: Abs, x: int, pass: Option<Pass>, y: int, into: Option<usize>, e: usize, badge: u64,
    t: int, i: int)
    requires
        s.inv(), 0 <= x < THREADS, 0 <= y < THREADS, x != y, slot_ok(into),
        may_send(s.caps[x], e, badge), may_receive(s.caps[y], e),
        0 <= t < THREADS, 0 <= i < SLOTS,
    ensures ({
        let after = transfer_spec(s, x, y, moved(s.caps, x, pass, y, into));
        no_gain(s.caps[t][i], after.caps[t][i])
            || may_be_given(s, t, full(after.caps[t][i].unwrap()))
    }),
{
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
    if let Some(m) = moved(s.caps, x, pass, y, into) {
        let c = s.caps[x][m.from as int].unwrap();
        lemma_share(c, pass.unwrap());
        assert(may_give(s.caps[x], full(m.new)));
        if t == y { assert(may_be_given(s, y, full(m.new))); }
    }
}

/// Passing something on never creates rights.
proof fn lemma_share(c: Cap, p: Pass)
    requires cap_ok(c),
    ensures share(c, p) matches Some((left, new)) ==> {
        &&& c.grant && cap_ok(new) && new.mapped is None && weaker(full(new), full(c))
        &&& compatible(new, c) || c.object is Memory
        &&& left matches Some(l) ==> cap_ok(l) && full(l) == full(c) && compatible(l, new)
                && l.mapped == c.mapped && (l.mapped is Some ==> l == c)
        &&& left is None ==> c.mapped is None && new == c
        &&& c.object is Endpoint ==> left == Some(c)
        &&& new.object == c.object
        // Whatever was compatible with the original still is.
        &&& forall|d: Cap| cap_ok(d) && #[trigger] compatible(c, d) ==> compatible(new, d)
                && (left is Some ==> compatible(left.unwrap(), d))
    },
{
}

/// MEMORY NEEDS CAPABILITIES. After a system call, every page of every address
/// space was there before, or it is in the caller's, and the caller has a
/// capability for exactly this use of it.
pub proof fn theorem_memory_needs_capabilities(s: Abs, core: int, r: int, n: int)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let (before, after) = (s.maps[r], syscall_spec(s, core).maps[r]);
        &&& syscall_spec(s, core).maps.dom() =~= s.maps.dom()
        &&& after.contains_key(n) ==> {
            ||| before.contains_key(n) && after[n] == before[n]
            ||| r == s.spaces[a] && may_access(s.caps[a], after[n].frame, after[n].perms.write)
                    && after[n] == user_page(after[n].frame, after[n].perms.write)
                    && allowed(after[n], s.fixed.kernel_lo, s.fixed.kernel_hi)
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    assert(s.maps.contains_key(s.spaces[a] as int));
    match request(s.regs[a]) {
        Request::Map { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { assert(s.caps[a][slot as int] == Some(c)); }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c); }
        }
        _ => {}
    }
}

/// Do these capabilities allow using this page, also for writing if `write`?
pub open spec fn may_access(caps: Seq<Option<Cap>>, frame: u64, write: bool) -> bool {
    exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && is_page(caps[i].unwrap().object, frame) && caps[i].unwrap().receive
        && (write ==> caps[i].unwrap().send)
}

pub open spec fn is_page(o: Object, frame: u64) -> bool {
    o matches Object::Memory { frame: f, .. } && f == frame
}

/// ONE WRITER. If the same page of memory is in the windows of two address
/// spaces (or twice in one), then at most one of them can write to it. And if
/// one can, then the page is live, and both sides know that.
pub proof fn theorem_one_writer(s: Abs, t: int, k: int, u: int, j: int)
    requires
        s.inv(), 0 <= t < THREADS, 0 <= u < THREADS, 0 <= k < WINDOW_PAGES, 0 <= j < WINDOW_PAGES,
        s.spaces[t] != s.spaces[u] || k != j,
        s.maps[s.spaces[t] as int].contains_key(window_page(k)),
        s.maps[s.spaces[u] as int].contains_key(window_page(j)),
        s.maps[s.spaces[t] as int][window_page(k)].frame
            == s.maps[s.spaces[u] as int][window_page(j)].frame,
        s.maps[s.spaces[t] as int][window_page(k)].perms.write,
    ensures
        !s.maps[s.spaces[u] as int][window_page(j)].perms.write,
        is_live(s, s.maps[s.spaces[t] as int][window_page(k)].frame),
{
    let (x, i) = find_backing(s, t, k);
    let (y, l) = find_backing(s, u, j);
    assert(coexist(s.caps[x][i], s.spaces[x], s.caps[y][l], s.spaces[y])) by {
        reveal(all_compatible);
    }
    assert(compatible(s.caps[x][i].unwrap(), s.caps[y][l].unwrap()));
}

/// Is this a live page?
pub open spec fn is_live(s: Abs, frame: u64) -> bool {
    exists|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && (#[trigger] s.caps[t][i]) is Some
        && s.caps[t][i].unwrap().object == (Object::Memory { frame, live: true })
}

/// Does thread `t` have anything to do with `o`?
pub open spec fn uses(s: Abs, t: int, o: Object) -> bool {
    exists|u: int, i: int| 0 <= u < THREADS && 0 <= i < SLOTS
        && (#[trigger] s.caps[u][i]) is Some && same_object(s.caps[u][i].unwrap().object, o)
        && (u == t || s.spaces[u] == s.spaces[t] && o is Memory)
}

/// Does the caller take back this now?
pub open spec fn takes_back(s: Abs, core: int, o: Object) -> bool {
    let a = s.current[core].unwrap() as int;
    request(s.regs[a]) matches Request::Revoke { slot, force }
        && cap_at(s.caps[a], slot) is Some && cap_at(s.caps[a], slot).unwrap().object == o
        && revoke_spec(s, core, slot, force) != result_spec(s, core, NO_CAPABILITY)
        && revoke_spec(s, core, slot, force) != result_spec(s, core, IN_USE)
}

/// NOTHING STAYS BEHIND. If an owner takes back something, then no copy is left
/// anywhere, and nobody waits for it. If it is a page, then no other address
/// space has it in its window, and the owner can read and write it.
pub proof fn theorem_revoke(s: Abs, core: int, o: Object)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, takes_back(s, core, o),
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = syscall_spec(s, core);
        &&& forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS ==>
                !#[trigger] is_copy(after.caps, t, i, o)
        &&& o matches Object::Endpoint(e) ==> after.endpoints[e as int].waiting.len() == 0
        &&& o matches Object::Memory { frame, .. } ==> may_access(after.caps[a], frame, true)
                && forall|t: int, k: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
                    && s.spaces[t] != s.spaces[a]
                    && #[trigger] after.maps[s.spaces[t] as int].contains_key(window_page(k)) ==>
                        after.maps[s.spaces[t] as int][window_page(k)].frame != frame
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core);
    assert(caps_ok(s.caps[a]));
    let slot = request(s.regs[a])->Revoke_slot;
    let c = cap_at(s.caps[a], slot).unwrap();
    let _ = lemma_revoke(s, core, slot, c);
    assert(after.caps[a][slot as int] == Some(restored(c)));
    if let Object::Memory { frame, .. } = o {
        assert forall|t: int, k: int| 0 <= t < THREADS && 0 <= k < WINDOW_PAGES
            && s.spaces[t] != s.spaces[a]
            && #[trigger] after.maps[s.spaces[t] as int].contains_key(window_page(k)) implies
                after.maps[s.spaces[t] as int][window_page(k)].frame != frame by {
            let (u, i) = find_backing(after, t, k);
            let d = after.caps[u][i].unwrap();
            assert(!is_copy(after.caps, u, i, o));
            reveal(all_compatible);
            assert(coexist(after.caps[u][i], after.spaces[u],
                after.caps[a][slot as int], after.spaces[a]));
            assert(compatible(d, after.caps[a][slot as int].unwrap()));
        }
    }
}

/// And whoever has nothing to do with it does not notice.
pub proof fn theorem_revoke_is_fair(s: Abs, core: int, slot: u64, force: bool, t: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, 0 <= t < THREADS,
        t != s.current[core].unwrap(), s.spaces[t] != s.spaces[s.current[core].unwrap() as int],
        request(s.regs[s.current[core].unwrap() as int]) == (Request::Revoke { slot, force }),
        cap_at(s.caps[s.current[core].unwrap() as int], slot) matches Some(c)
            ==> c.own ==> !uses(s, t, c.object),
    ensures ({
        let after = syscall_spec(s, core);
        &&& after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
        &&& after.caps[t] =~= s.caps[t]
        &&& after.maps[s.spaces[t] as int] == s.maps[s.spaces[t] as int]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Some(c) = cap_at(s.caps[a], slot) {
        let _ = lemma_revoke(s, core, slot, c);
        if c.own {
            if let Object::Endpoint(e) = c.object { lemma_no_wait_without_cap(s, t, e); }
            assert forall|i: int| 0 <= i < SLOTS implies !#[trigger] is_copy(s.caps, t, i, c.object)
                by {
                if is_copy(s.caps, t, i, c.object) { assert(s.caps[t][i] is Some); }
            }
            assert forall|u: int, i: int| 0 <= u < THREADS && 0 <= i < SLOTS
                && s.spaces[u] == s.spaces[t] && #[trigger] is_copy(s.caps, u, i, c.object)
                implies s.caps[u][i].unwrap().mapped is None by {
                assert(s.caps[u][i] is Some);
                assert(caps_ok(s.caps[u]));
            }
        }
    }
}

/// Whoever waits on an endpoint has a capability for it.
proof fn lemma_no_wait_without_cap(s: Abs, t: int, e: usize)
    requires s.inv(), 0 <= t < THREADS, !uses(s, t, Object::Endpoint(e)),
    ensures !waits_on(s.states[t], e as int),
{
    if waits_on(s.states[t], e as int) {
        let caps = s.caps[t];
        let i = if s.states[t] is BlockedReceiving {
            choose|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
                && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().receive
        } else {
            choose|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
                && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().send
                && caps[i].unwrap().badge == s.states[t]->BlockedSending_badge
        };
        assert(s.caps[t][i] is Some);
    }
}

/// Is some thread, whose message the caller may receive, making a call with
/// its reply expected on `e`?
pub open spec fn call_in_progress(s: Abs, a: int, e: usize) -> bool {
    exists|t: int| 0 <= t < THREADS && (#[trigger] s.states[t]) is BlockedSending
        && s.states[t]->BlockedSending_reply == Some(e)
        && may_receive(s.caps[a], s.states[t]->BlockedSending_endpoint)
}

/// ISOLATION, for endpoints: one for which the caller has no capability at all
/// is exactly as it was. (Unless the caller receives a message from a thread
/// making a call: that thread then starts to wait on its own reply endpoint.)
pub proof fn theorem_endpoints_need_capabilities(s: Abs, core: int, e: usize)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, e < ENDPOINTS,
        !may_receive(s.caps[s.current[core].unwrap() as int], e),
        forall|b: u64| !may_send(s.caps[s.current[core].unwrap() as int], e, b),
        !call_in_progress(s, s.current[core].unwrap() as int, e),
        !takes_back(s, core, Object::Endpoint(e)),
    ensures syscall_spec(s, core).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Send { slot, .. } => { lemma_rights(s.caps[a], slot); }
        Request::Signal { slot } => { lemma_rights(s.caps[a], slot); }
        Request::Call { slot, reply_slot, .. } => {
            lemma_rights(s.caps[a], slot);
            lemma_rights(s.caps[a], reply_slot);
        }
        Request::Receive { slot, .. } => {
            lemma_rights(s.caps[a], slot);
            if let Some(f) = receive_right(s.caps[a], slot) {
                let ep = s.endpoints[f as int];
                if ep.waiting.len() > 0 && !ep.receivers {
                    let b = ep.waiting[0];
                    assert(ep.waiting.contains(b));
                    assert(s.states[b as int]->BlockedSending_endpoint == f);
                }
            }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c); }
        }
        _ => {}
    }
}

/// NO LOST SIGNALS. News, whether from a device or a thread, reaches a waiting
/// thread at once, or else the next thread that receives on that endpoint. It
/// may come together with earlier news, and that is not lost either.
pub proof fn theorem_signal_is_not_lost(
    s: Abs, e: usize, bits: u64, core: int, into: Option<usize>)
    requires s.inv(), e < ENDPOINTS, bits != 0, 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let after = signal_spec(s, e as int, bits);
        let ep = s.endpoints[e as int];
        let hears = |r: Regs| badge(r) == NEWS_BADGE
            && message(r) & bits == bits && message(r) & ep.pending == ep.pending;
        if ep.waiting.len() > 0 && ep.receivers {
            let t = ep.waiting[0] as int;
            after.states[t] == State::Ready && hears(after.regs[t])
        } else {
            hears(receive_spec(after, core, e, into).regs[s.current[core].unwrap() as int])
        }
    }),
{
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 { assert(ep.waiting.contains(ep.waiting[0])); }
    let a = s.current[core].unwrap() as int;
    assert(user_mode(s.regs[a]));
    let old = ep.pending;
    assert(bits & bits == bits && (old | bits) & bits == bits
        && (old | bits) & old == old && bits & 0 == 0) by (bit_vector);
    assert(bits != 0 ==> (old | bits) != 0) by (bit_vector);
}

/// NO FORGED INTERRUPTS. No thread can send a message with that badge, and when
/// it signals, that is never taken for a device.
pub proof fn theorem_interrupts_are_genuine(s: Abs, t: int, e: usize, badge: u64)
    requires s.inv(), 0 <= t < THREADS,
    ensures
        !may_send(s.caps[t], e, NEWS_BADGE),
        bit_of(badge) & DEVICE_BIT == 0,
        bit_of(badge) != 0,
{
    assert(caps_ok(s.caps[t]));
    assert((1u64 << (badge % 63)) & 0x8000_0000_0000_0000 == 0
        && (1u64 << (badge % 63)) != 0) by (bit_vector);
}

/// NO LOST REPLIES. Once a server has taken a caller's message, a reply that
/// the server sends without waiting always reaches the caller, provided that
/// nobody else is using the reply endpoint.
pub proof fn theorem_reply_is_not_lost(
    s: Abs, core: int, e: usize, into: Option<usize>, r: usize, badge: u64, reply: u64,
    pass: Option<Pass>)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, e < ENDPOINTS, r < ENDPOINTS,
        slot_ok(into), e != r, s.endpoints[r as int].waiting.len() == 0, s.endpoints[r as int].pending == 0,
        s.endpoints[e as int].pending == 0,
        // The first thread in the server's queue is making a call.
        s.endpoints[e as int].waiting.len() > 0, !s.endpoints[e as int].receivers,
        s.states[s.endpoints[e as int].waiting[0] as int] is BlockedSending,
        s.states[s.endpoints[e as int].waiting[0] as int]->BlockedSending_reply == Some(r),
        // It still may receive there: nobody has revoked that.
        may_receive(s.caps[s.endpoints[e as int].waiting[0] as int], r),
    ensures ({
        let caller = s.endpoints[e as int].waiting[0] as int;
        let served = receive_spec(s, core, e, into);
        let after = send_spec(served, core, r, badge, reply, pass, false);
        &&& after.states[caller] == State::Ready
        &&& message(after.regs[caller]) == reply
    }),
{
    let ep = s.endpoints[e as int];
    let caller = ep.waiting[0];
    assert(ep.waiting.contains(caller));
    assert(s.states[caller as int] is BlockedSending);
    let served = receive_spec(s, core, e, into);
    let a = s.current[core].unwrap();
    assert(a != caller);
    let from = s.states[caller as int];
    let m = moved(s.caps, caller as int, from->BlockedSending_pass, a as int, into);
    let taken = transfer_spec(message_spec(result_spec(s, core, OK), a,
        message(s.regs[caller as int]), from->BlockedSending_badge, m is Some),
        caller as int, a as int, m);
    lemma_transfer_keeps_endpoints(s, caller as int, from->BlockedSending_pass, a as int, into);
    assert(served == release_spec(taken, e as int));
    assert(taken.endpoints == s.endpoints && taken.states == s.states);
    assert(!reply_busy(taken, r as int));
    assert(may_receive(taken.caps[caller as int], r)) by {
        let same = transfer_spec(s, caller as int, a as int, m);
        assert(taken.caps == same.caps);
        assert(may_receive(same.caps[caller as int], r));
    }
    assert(served.endpoints[r as int].waiting =~= seq![caller]);
    assert(served.endpoints[r as int].receivers);
    // The server is still running, so its reply finds the caller waiting.
    assert(served.current[core] == Some(a));
    let after = send_spec(served, core, r, badge, reply, pass, false);
    assert(message(after.regs[caller as int]) == reply);
    assert(served.regs[caller as int].x == s.regs[caller as int].x);
}

// --------------------------------------------------------------- 5. Queue

pub open spec fn disjoint(a: Seq<usize>, b: Seq<usize>) -> bool {
    forall|x: usize| !(#[trigger] a.contains(x) && b.contains(x))
}

/// Only the links may differ between these tables.
pub open spec fn only_links_changed(a: Seq<Thread>, b: Seq<Thread>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==>
        (#[trigger] b[i]).state == a[i].state && b[i].ctx == a[i].ctx && b[i].space == a[i].space
        && b[i].caps == a[i].caps && b[i].priority == a[i].priority
}

/// Every queue that shares no thread with `members` survives the change.
pub open spec fn others_kept(a: Seq<Thread>, b: Seq<Thread>, members: Seq<usize>) -> bool {
    forall|o: Queue| o.wf(a) && disjoint(o.items@, members) ==> #[trigger] o.wf(b)
}

impl Queue {
    pub fn empty() -> (q: Queue)
        ensures
            q.items@ == Seq::<usize>::empty(),
            forall|ts: Seq<Thread>| #[trigger] q.wf(ts),
    {
        let q = Queue { head: None, tail: None, items: Ghost(Seq::empty()) };
        proof { reveal(Queue::wf); }
        q
    }

    pub fn is_empty(&self, Ghost(ts): Ghost<Seq<Thread>>) -> (r: bool)
        requires self.wf(ts),
        ensures r == (self.items@.len() == 0),
    {
        proof { reveal(Queue::wf); }
        self.head.is_none()
    }

    /// Add `t` at the back.
    pub fn push(&mut self, ts: &mut [Thread; THREADS], t: usize)
        requires
            old(self).wf(old(ts)@),
            t < THREADS,
            !old(self).items@.contains(t),
        ensures
            final(self).wf(final(ts)@),
            final(self).items@ == old(self).items@.push(t),
            forall|x: usize| #[trigger] final(self).items@.contains(x)
                <==> old(self).items@.contains(x) || x == t,
            only_links_changed(old(ts)@, final(ts)@),
            others_kept(old(ts)@, final(ts)@, final(self).items@),
    {
        let ghost q = self.items@;
        let ghost ts0 = ts@;
        proof { reveal(Queue::wf); lemma_push(q, t); }
        ts[t].next = None;
        match self.tail {
            None => { self.head = Some(t); }
            Some(last) => { ts[last].next = Some(t); }
        }
        self.tail = Some(t);
        self.items = Ghost(q.push(t));
        proof { lemma_others_kept(ts0, ts@, q.push(t)); }
    }

    /// Remove the front thread, if there is one.
    pub fn pop(&mut self, ts: &mut [Thread; THREADS]) -> (r: Option<usize>)
        requires old(self).wf(old(ts)@),
        ensures
            final(self).wf(final(ts)@),
            only_links_changed(old(ts)@, final(ts)@),
            others_kept(old(ts)@, final(ts)@, old(self).items@),
            match r {
                None => old(self).items@.len() == 0 && final(self).items@ == old(self).items@,
                Some(t) => {
                    &&& t < THREADS
                    &&& old(self).items@.len() > 0
                    &&& t == old(self).items@[0]
                    &&& old(self).items@.contains(t)
                    &&& final(self).items@ == old(self).items@.drop_first()
                    &&& forall|x: usize| #[trigger] final(self).items@.contains(x)
                        <==> old(self).items@.contains(x) && x != t
                },
            },
    {
        let ghost q = self.items@;
        let ghost ts0 = ts@;
        proof { reveal(Queue::wf); }
        match self.head {
            None => None,
            Some(t) => {
                proof { lemma_drop_first(q); }
                self.head = ts[t].next;
                if self.head.is_none() { self.tail = None; }
                ts[t].next = None;
                self.items = Ghost(q.drop_first());
                proof { lemma_others_kept(ts0, ts@, q); }
                Some(t)
            }
        }
    }
}

/// Everything about the table except thread `t` is the same, and no queue can
/// notice the difference.
pub open spec fn only_thread_changed(a: Seq<Thread>, b: Seq<Thread>, t: int) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() && i != t ==> #[trigger] b[i] == a[i]
    &&& forall|o: Queue| o.wf(a) ==> #[trigger] o.wf(b)
}

pub fn set_program(
    ts: &mut [Thread; THREADS], t: usize, ctx: Context, space: usize, caps: Caps, priority: usize)
    requires t < THREADS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx == ctx,
        final(ts)@[t as int].space == space,
        final(ts)@[t as int].caps == caps,
        final(ts)@[t as int].priority == priority,
{
    ts[t].ctx = ctx;
    ts[t].space = space;
    ts[t].caps = caps;
    ts[t].priority = priority;
    proof { reveal(Queue::wf); }
}

pub fn set_state(ts: &mut [Thread; THREADS], t: usize, state: State)
    requires t < THREADS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == state,
        final(ts)@[t as int].ctx == old(ts)@[t as int].ctx,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].caps == old(ts)@[t as int].caps,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].state = state;
    proof { reveal(Queue::wf); }
}

pub fn set_context(ts: &mut [Thread; THREADS], t: usize, ctx: Context)
    requires t < THREADS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].ctx == ctx,
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].caps == old(ts)@[t as int].caps,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].ctx = ctx;
    proof { reveal(Queue::wf); }
}

pub fn set_cap(ts: &mut [Thread; THREADS], t: usize, slot: usize, cap: Option<Cap>)
    requires t < THREADS, slot < SLOTS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].caps@ == old(ts)@[t as int].caps@.update(slot as int, cap),
        final(ts)@[t as int].ctx == old(ts)@[t as int].ctx,
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].caps[slot] = cap;
    proof { reveal(Queue::wf); }
}

pub fn set_message(ts: &mut [Thread; THREADS], t: usize, m: u64, badge: u64, gift: bool)
    requires t < THREADS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx@ == with_message(old(ts)@[t as int].ctx@, m, badge, gift),
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].caps == old(ts)@[t as int].caps,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].ctx.set_message(m, badge, gift);
    proof { reveal(Queue::wf); }
}

pub fn set_result(ts: &mut [Thread; THREADS], t: usize, v: u64)
    requires t < THREADS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx@ == with_result(old(ts)@[t as int].ctx@, v),
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].caps == old(ts)@[t as int].caps,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].ctx.set_result(v);
    proof { reveal(Queue::wf); }
}

proof fn lemma_push(q: Seq<usize>, t: usize)
    ensures
        forall|x: usize| #[trigger] q.push(t).contains(x) <==> q.contains(x) || x == t,
        q.no_duplicates() && !q.contains(t) ==> q.push(t).no_duplicates(),
{
    assert forall|x: usize| #[trigger] q.push(t).contains(x) <==> q.contains(x) || x == t by {
        if q.contains(x) { let i = q.index_of(x); assert(q.push(t)[i] == x); }
        assert(q.push(t)[q.len() as int] == t);
    }
}

proof fn lemma_drop_first(q: Seq<usize>)
    requires q.no_duplicates(), q.len() > 0,
    ensures
        forall|x: usize| #[trigger] q.drop_first().contains(x) <==> q.contains(x) && x != q[0],
        q.drop_first().no_duplicates(),
{
    assert forall|x: usize| #[trigger] q.drop_first().contains(x)
        <==> q.contains(x) && x != q[0] by {
        if q.contains(x) && x != q[0] {
            let i = q.index_of(x);
            assert(q.drop_first()[i - 1] == x);
        }
        if q.drop_first().contains(x) {
            let i = q.drop_first().index_of(x);
            assert(q[i + 1] == x);
        }
    }
}

proof fn lemma_others_kept(a: Seq<Thread>, b: Seq<Thread>, members: Seq<usize>)
    requires
        a.len() == b.len() == THREADS,
        forall|i: int| 0 <= i < a.len() && !members.contains(i as usize) ==> #[trigger] b[i] == a[i],
    ensures others_kept(a, b, members),
{
    reveal(Queue::wf);
    assert forall|o: Queue| o.wf(a) && disjoint(o.items@, members) implies #[trigger] o.wf(b) by {
        assert forall|i: int| 0 <= i < o.items@.len() implies
            b[(#[trigger] o.items@[i]) as int] == a[o.items@[i] as int] by {
            assert(o.items@.contains(o.items@[i]));
        }
    }
}

// -------------------------------------------------------------- 6. Kernel

impl Kernel {
    /// Boot: every thread inactive, every core idle.
    /// `devices` says which endpoints receive a device's interrupts, and `space`
    /// is an address space for threads that do not exist yet.
    pub fn new(devices: [bool; ENDPOINTS], tables: &'static mut PageTables, space: usize)
        -> (k: Kernel)
        requires
            old(tables).inv(), old(tables).has_window(space as int),
            window_is_empty(old(tables).maps@[space as int]),
        ensures
            k.inv(),
            *k.tables == *old(tables),
            forall|t: int| 0 <= t < THREADS ==> #[trigger] k@.spaces[t] == space,
            forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS ==>
                (#[trigger] k@.caps[t][i]) is None,
            k@.states =~= Seq::new(THREADS as nat, |i: int| State::Inactive),
            k@.current =~= Seq::new(CORES as nat, |i: int| None::<usize>),
            forall|p: int| 0 <= p < LEVELS ==> (#[trigger] k@.ready[p]).len() == 0,
            top(k@.ready, LEVELS as int) is None,
            forall|e: int| 0 <= e < ENDPOINTS ==> (#[trigger] k@.endpoints[e]).waiting.len() == 0
                && k@.endpoints[e].pending == 0 && k@.endpoints[e].device == devices[e],
    {
        let k = Kernel {
            threads: [
                Self::unused(space), Self::unused(space), Self::unused(space),
                Self::unused(space), Self::unused(space), Self::unused(space),
                Self::unused(space), Self::unused(space),
            ],
            ready: [Queue::empty(), Queue::empty(), Queue::empty(), Queue::empty()],
            endpoints: [
                Self::quiet(devices[0]), Self::quiet(devices[1]), Self::quiet(devices[2]),
                Self::quiet(devices[3]), Self::quiet(devices[4]), Self::quiet(devices[5]),
                Self::quiet(devices[6]), Self::quiet(devices[7]), Self::quiet(devices[8]),
                Self::quiet(devices[9]), Self::quiet(devices[10]), Self::quiet(devices[11]),
            ],
            current: [None; CORES],
            tables,
        };
        proof { k.tables.lemma_roots(space as int); }
        assert(memory_ok(k@.caps, k@.spaces, k@.maps)) by {
            reveal(all_compatible); reveal(all_shown); reveal(all_backed);
        }
        assert(k@.inv());
        assert(tables_ok(*k.tables, k@.spaces)) by { reveal(tables_ok); }
        proof { lemma_top(k@.ready, LEVELS as int); }
        k
    }

    fn unused(space: usize) -> (t: Thread)
        ensures
            t.state == State::Inactive, user_mode(t.ctx@), caps_ok(t.caps@), t.priority == 0,
            t.space == space, forall|i: int| 0 <= i < SLOTS ==> (#[trigger] t.caps@[i]) is None,
    {
        Thread {
            ctx: Context::starting_at(0), state: State::Inactive, space,
            caps: [None; SLOTS], priority: 0, next: None,
        }
    }

    fn quiet(device: bool) -> (e: Endpoint)
        ensures
            e.waiting.items@.len() == 0, e.pending == 0, e.device == device,
            forall|ts: Seq<Thread>| #[trigger] e.waiting.wf(ts),
    {
        Endpoint { waiting: Queue::empty(), receivers: false, device, pending: 0 }
    }

    /// Do everything that one kernel entry does. Returns `None`, having changed
    /// nothing, if the event makes no sense: that would be a bug in the
    /// unverified code that called us.
    pub fn handle(&mut self, core: usize, ctx: &mut Context, event: Event) -> (r: Option<Next>)
        requires old(self).inv(), core < CORES,
        ensures
            final(self).inv(),
            match r {
                None => final(self)@ == old(self)@,
                Some(next) => {
                    let after = final(self)@;
                    &&& after == handle_spec(old(self)@, core as int, old(ctx)@, event)
                    &&& match after.current[core as int] {
                        None => next.space is None,
                        Some(t) => next.space == Some(after.spaces[t as int])
                            && final(ctx)@ == after.regs[t as int] && user_mode(final(ctx)@),
                    }
                    &&& next.interrupt is None ==>
                        forall|c: int| 0 <= c < CORES ==> !#[trigger] outranked(after, c)
                    &&& match next.mmu {
                        MmuChange::Nothing => after.maps == old(self)@.maps,
                        MmuChange::Added => grew(old(self)@.maps, after.maps),
                        MmuChange::Removed => true,
                    }
                    &&& next.finished ==> {
                        &&& forall|c: int| 0 <= c < CORES ==> #[trigger] after.current[c] is None
                        &&& forall|e: int| 0 <= e < ENDPOINTS
                                && (#[trigger] after.endpoints[e]).device ==>
                                after.endpoints[e].waiting.len() == 0
                                    || !after.endpoints[e].receivers
                    }
                    // Only a thread that may receive a device's messages can
                    // allow it to interrupt again.
                    &&& next.rearm is Some ==> old(self)@.current[core as int] is Some
                        && may_receive(old(self)@.caps[
                            old(self)@.current[core as int].unwrap() as int], next.rearm.unwrap())
                },
            },
    {
        let before = self.current[core];
        let mut stopped = None;
        let mut rearm = None;
        let mut mmu = MmuChange::Nothing;
        if let Event::Interrupt { endpoint } = event {
            if endpoint >= ENDPOINTS { return None; }
        }
        match before {
            Some(t) => {
                if !ctx.is_user_mode() { return None; }
                self.save(core, *ctx);
                match event {
                    Event::SystemCall => {
                        rearm = self.acknowledged(core);
                        mmu = self.mmu_change(core);
                        self.syscall(core);
                    }
                    Event::Fault => {
                        self.fault(core);
                        stopped = Some(t);
                    }
                    Event::TimeUp => self.preempt(core),
                    Event::Interrupt { endpoint } => self.signal(endpoint, DEVICE_BIT),
                    Event::Nothing => {}
                }
            }
            None => {
                if let Event::Interrupt { endpoint } = event {
                    self.signal(endpoint, DEVICE_BIT);
                }
            }
        }
        self.schedule(core);
        let interrupt = self.whom_to_interrupt();
        let finished = self.is_finished();
        match self.current[core] {
            Some(t) => {
                assert(user_mode(self@.regs[t as int]));
                *ctx = self.threads[t].ctx;
                let changed = match before { Some(b) => b != t, None => true };
                Some(Next {
                    space: Some(self.threads[t].space), changed, interrupt, stopped, rearm,
                    mmu, finished,
                })
            }
            None => {
                Some(Next {
                    space: None, changed: true, interrupt, stopped, rearm, mmu, finished,
                })
            }
        }
    }

    /// What the current thread's system call will do to the page tables.
    fn mmu_change(&self, core: usize) -> (m: MmuChange)
        requires self.inv(), core < CORES, self@.current[core as int] is Some,
        ensures match m {
            MmuChange::Nothing => syscall_spec(self@, core as int).maps == self@.maps,
            MmuChange::Added => grew(self@.maps, syscall_spec(self@, core as int).maps),
            MmuChange::Removed => true,
        },
    {
        match self.threads[self.current[core].unwrap()].ctx.request() {
            Request::Map { .. } => MmuChange::Added,
            Request::Unmap { .. } | Request::Drop { .. } | Request::Revoke { .. } =>
                MmuChange::Removed,
            _ => MmuChange::Nothing,
        }
    }

    /// The endpoint whose device the current thread is acknowledging, if it is
    /// allowed to.
    fn acknowledged(&self, core: usize) -> (r: Option<usize>)
        requires self.inv(), core < CORES, self@.current[core as int] is Some,
        ensures r is Some ==> may_receive(
            self@.caps[self@.current[core as int].unwrap() as int], r.unwrap()),
    {
        let a = self.current[core].unwrap();
        if let Request::Acknowledge { slot } = self.threads[a].ctx.request() {
            return self.receive_right(a, slot);
        }
        None
    }

    /// Something happened that whoever receives on `e` should know about.
    fn signal(&mut self, e: usize, bits: u64)
        requires old(self).inv(), e < ENDPOINTS,
        ensures final(self).inv(), final(self)@ == signal_spec(old(self)@, e as int, bits),
    {
        match self.first_waiter(e) {
            Some(_) if self.endpoints[e].receivers => {
                self.arrive(e, bits, NEWS_BADGE, 0, None);
            }
            _ => self.set_pending(e, self.endpoints[e].pending | bits),
        }
        assert(self@ =~= signal_spec(old(self)@, e as int, bits));
    }

    fn set_pending(&mut self, e: usize, pending: u64)
        requires
            old(self).inv(), e < ENDPOINTS,
            pending != 0 ==> old(self)@.endpoints[e as int].waiting.len() == 0
                || !old(self)@.endpoints[e as int].receivers,
        ensures
            final(self).inv(),
            final(self)@ == pending_spec(old(self)@, e as int, pending),
    {
        self.endpoints[e].pending = pending;
        assert(self@ =~= pending_spec(old(self)@, e as int, pending));
        proof { lemma_pending_inv(old(self)@, e as int, pending); }
        assert forall|f: int| 0 <= f < ENDPOINTS implies
            (#[trigger] self.endpoints@[f]).waiting.wf(self.threads@) by {
            assert(old(self).endpoints@[f].waiting.wf(old(self).threads@));
        }
    }

    /// The thread on `core` has been running, and left these registers.
    fn save(&mut self, core: usize, ctx: Context)
        requires
            old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
            user_mode(ctx@),
        ensures
            final(self).inv(),
            final(self)@ == user_ran(old(self)@, core as int, ctx@),
    {
        let t = self.current[core].unwrap();
        set_context(&mut self.threads, t, ctx);
        assert(self@ =~= user_ran(old(self)@, core as int, ctx@));
        proof { theorem_user_code_is_harmless(old(self)@, core as int, ctx@); }
    }

    /// A core whose thread is less important than a ready one, if any: the
    /// one doing the least important thing.
    fn whom_to_interrupt(&self) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r {
            None => forall|c: int| 0 <= c < CORES ==> !#[trigger] outranked(self@, c),
            Some(c) => c < CORES && outranked(self@, c as int),
        },
    {
        let Some(p) = self.top() else { return None; };
        let mut victim: Option<usize> = None;
        let mut lowest = p;  // the victim's priority; only lower ones qualify
        let mut c = 0;
        while c < CORES
            invariant
                self.inv(), c <= CORES, lowest <= p < LEVELS,
                top(self@.ready, LEVELS as int) == Some(p as int),
                match victim {
                    None => lowest == p
                        && forall|d: int| 0 <= d < c ==> !#[trigger] outranked(self@, d),
                    Some(v) => v < CORES && outranked(self@, v as int),
                },
            decreases CORES - c,
        {
            match self.current[c] {
                None => return Some(c),
                Some(t) => {
                    assert(self@.current[c as int] == Some(t));
                    if self.threads[t].priority < lowest {
                        lowest = self.threads[t].priority;
                        victim = Some(c);
                    }
                }
            }
            c += 1;
        }
        victim
    }

    fn is_finished(&self) -> (r: bool)
        requires self.inv(),
        ensures r ==> {
            &&& forall|c: int| 0 <= c < CORES ==> #[trigger] self@.current[c] is None
            &&& forall|e: int| 0 <= e < ENDPOINTS && (#[trigger] self@.endpoints[e]).device ==>
                    self@.endpoints[e].waiting.len() == 0 || !self@.endpoints[e].receivers
        },
    {
        let mut c = 0;
        while c < CORES
            invariant
                c <= CORES, forall|d: int| 0 <= d < c ==> #[trigger] self@.current[d] is None,
            decreases CORES - c,
        {
            if self.current[c].is_some() { return false; }
            c += 1;
        }
        let mut e = 0;
        while e < ENDPOINTS
            invariant
                self.inv(), e <= ENDPOINTS,
                forall|d: int| 0 <= d < CORES ==> #[trigger] self@.current[d] is None,
                forall|f: int| 0 <= f < e && (#[trigger] self@.endpoints[f]).device ==>
                    self@.endpoints[f].waiting.len() == 0 || !self@.endpoints[f].receivers,
            decreases ENDPOINTS - e,
        {
            if self.endpoints[e].device && self.endpoints[e].receivers
                && self.first_waiter(e).is_some() { return false; }
            e += 1;
        }
        true
    }

    /// Make an inactive thread ready to run. Fails if its capabilities break the
    /// sharing rule, together with those of other threads.
    pub fn start(&mut self, t: usize, ctx: Context, space: usize, caps: Caps, priority: usize)
        -> (ok: bool)
        requires
            old(self).inv(), t < THREADS, old(self)@.states[t as int] == State::Inactive,
            user_mode(ctx@), caps_ok(caps@), priority < LEVELS,
            old(self).tables.has_window(space as int),
            window_is_empty(old(self)@.maps[space as int]),
            forall|i: int| 0 <= i < SLOTS ==> (#[trigger] old(self)@.caps[t as int][i]) is None,
        ensures
            final(self).inv(),
            *final(self).tables == *old(self).tables,
            ok == fits(old(self)@.caps, t as int, caps@),
            final(self)@ == (if ok {
                start_spec(old(self)@, t, ctx@, space, caps@, priority)
            } else {
                old(self)@
            }),
    {
        if !self.does_fit(t, &caps) { return false; }
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(t); }
        set_program(&mut self.threads, t, ctx, space, caps, priority);
        set_state(&mut self.threads, t, State::Ready);
        self.ready[priority].push(&mut self.threads, t);
        assert(self@ =~= start_spec(old(self)@, t, ctx@, space, caps@, priority));
        proof {
            assert(self.tables.inv()) by { reveal(tables_ok); }
            self.tables.lemma_roots(space as int);
            lemma_start_inv(old(self)@, t, ctx@, space, caps@, priority);
            assert(tables_ok(*self.tables, self@.spaces)) by { reveal(tables_ok); }
        }
        true
    }

    /// Can thread `t` have these capabilities, given what the others have?
    fn does_fit(&self, t: usize, caps: &Caps) -> (ok: bool)
        requires self.inv(), t < THREADS,
        ensures ok == fits(self@.caps, t as int, caps@),
    {
        let mut i: usize = 0;
        while i < SLOTS
            invariant
                self.inv(), t < THREADS, i <= SLOTS,
                forall|l: int| 0 <= l < i ==> #[trigger] fits_one(self@.caps, t as int, caps@, l),
            decreases SLOTS - i,
        {
            if let Some(c) = caps[i] {
                if c.mapped.is_some() {
                    assert(!fits_one(self@.caps, t as int, caps@, i as int));
                    return false;
                }
                let mut n: usize = 0;
                while n < ALL_SLOTS
                    invariant
                        self.inv(), t < THREADS, i < SLOTS, n <= ALL_SLOTS,
                        caps@[i as int] == Some(c), c.mapped is None,
                        forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS
                            && u * SLOTS + j < n ==>
                            #[trigger] fits_two(self@.caps, t as int, caps@, i as int, u, j),
                    decreases ALL_SLOTS - n,
                {
                    let (u, j) = (n / SLOTS, n % SLOTS);
                    let other = if u == t { caps[j] } else { self.threads[u].caps[j] };
                    assert(other == (if u == t { caps@ } else { self@.caps[u as int] })[j as int]);
                    if let Some(d) = other {
                        if !(u == t && i == j) && !are_compatible(&c, &d) {
                            assert(!fits_two(self@.caps, t as int, caps@, i as int, u as int,
                                j as int));
                            assert(!fits_one(self@.caps, t as int, caps@, i as int));
                            return false;
                        }
                    }
                    assert(fits_two(self@.caps, t as int, caps@, i as int, u as int, j as int));
                    n += 1;
                }
            }
            assert(fits_one(self@.caps, t as int, caps@, i as int));
            i += 1;
        }
        true
    }

    /// Decide who runs next on `core`.
    pub fn schedule(&mut self, core: usize)
        requires old(self).inv(), core < CORES,
        ensures final(self).inv(), final(self)@ == schedule_spec(old(self)@, core as int),
    {
        let Some(p) = self.top() else { return; };
        if let Some(a) = self.current[core] {
            assert(self@.priorities[a as int] < LEVELS);
            if self.threads[a].priority >= p { return; }
            self.preempt(core);
        }
        self.dispatch(core, p);
    }

    /// The highest priority at which a thread is ready.
    fn top(&self) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r {
            None => top(self@.ready, LEVELS as int) is None,
            Some(p) => p < LEVELS && top(self@.ready, LEVELS as int) == Some(p as int)
                && self@.ready[p as int].len() > 0,
        },
    {
        let mut n = LEVELS;
        while n > 0
            invariant
                self.inv(), n <= LEVELS,
                top(self@.ready, LEVELS as int) == top(self@.ready, n as int),
            decreases n,
        {
            assert(self.ready@[n - 1].wf(self.threads@));
            if !self.ready[n - 1].is_empty(Ghost(self.threads@)) {
                return Some(n - 1);
            }
            n -= 1;
        }
        None
    }

    fn dispatch(&mut self, core: usize, p: usize)
        requires
            old(self).inv(), core < CORES, p < LEVELS, old(self)@.current[core as int] is None,
            old(self)@.ready[p as int].len() > 0,
        ensures
            final(self).inv(),
            final(self)@ == dispatch_spec(old(self)@, core as int, p as int),
    {
        proof { self.lemma_queues_disjoint(); }
        assert(self@.ready[p as int].no_duplicates()) by {
            reveal(Queue::wf);
            assert(self.ready@[p as int].wf(self.threads@));
        }
        let t = self.ready[p].pop(&mut self.threads).unwrap();
        set_state(&mut self.threads, t, State::Running(core));
        self.current[core] = Some(t);
        assert(self@ =~= dispatch_spec(old(self)@, core as int, p as int));
        proof { lemma_dispatch_inv(old(self)@, core as int, p as int); }
    }

    /// Carry out the system call the thread on `core` has just made.
    pub fn syscall(&mut self, core: usize)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == syscall_spec(old(self)@, core as int),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        match self.threads[a].ctx.request() {
            Request::Send { slot, msg, wait, pass } => match self.send_right(a, slot) {
                Some((e, badge)) => {
                    let v = self.check_pass(a, pass);
                    if v == OK { self.send(core, e, badge, msg, pass, wait) }
                    else { self.finish(core, v) }
                }
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Receive { slot, into } => {
                match (self.receive_right(a, slot), check_slot(into)) {
                    (Some(e), Some(into)) => self.receive(core, e, into),
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
            Request::Yield => {
                self.finish(core, OK);
                self.preempt(core);
            }
            Request::Call { slot, msg, reply_slot, pass, into } => {
                match (self.send_right(a, slot), self.receive_right(a, reply_slot),
                    check_slot(into)) {
                    (Some((e, badge)), Some(r), Some(into)) => {
                        let v = self.check_pass(a, pass);
                        if v == OK { self.call(core, e, badge, msg, pass, r, into) }
                        else { self.finish(core, v) }
                    }
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
            Request::Acknowledge { slot } => match self.receive_right(a, slot) {
                Some(_) => self.finish(core, OK),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Signal { slot } => match self.send_right(a, slot) {
                Some((e, badge)) => {
                    self.finish(core, OK);
                    self.signal(e, 1u64 << (badge % 63));
                }
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Map { slot, address, write, live } =>
                self.map(core, slot, address, write, live),
            Request::Unmap { slot } => self.unmap(core, slot),
            Request::Drop { slot } => self.drop_cap(core, slot),
            Request::Revoke { slot, force } => self.revoke(core, slot, force),
            Request::Unknown => self.finish(core, BAD_CALL),
        }
    }

    fn lookup(&self, t: usize, slot: u64) -> (c: Option<Cap>)
        requires self.inv(), t < THREADS,
        ensures c == cap_at(self@.caps[t as int], slot),
    {
        if slot < SLOTS as u64 { self.threads[t].caps[slot as usize] } else { None }
    }

    fn send_right(&self, t: usize, slot: u64) -> (r: Option<(usize, u64)>)
        requires self.inv(), t < THREADS,
        ensures
            r == send_right(self@.caps[t as int], slot),
            r matches Some((e, badge)) ==>
                e < ENDPOINTS && may_send(self@.caps[t as int], e, badge),
    {
        proof { lemma_rights(self@.caps[t as int], slot); }
        match self.lookup(t, slot) {
            Some(Cap { object: Object::Endpoint(e), send, badge, .. }) =>
                if send { Some((e, badge)) } else { None },
            _ => None,
        }
    }

    fn receive_right(&self, t: usize, slot: u64) -> (r: Option<usize>)
        requires self.inv(), t < THREADS,
        ensures
            r == receive_right(self@.caps[t as int], slot),
            r matches Some(e) ==> e < ENDPOINTS && may_receive(self@.caps[t as int], e),
    {
        proof { lemma_rights(self@.caps[t as int], slot); }
        match self.lookup(t, slot) {
            Some(Cap { object: Object::Endpoint(e), receive, .. }) =>
                if receive { Some(e) } else { None },
            _ => None,
        }
    }

    /// Map a page for the thread on `core`.
    fn map(&mut self, core: usize, slot: u64, address: u64, write: bool, live: bool)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            final(self)@ == map_spec(old(self)@, core as int, slot, address, write, live),
    {
        let a = self.current[core].unwrap();
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        let (frame, is_live) = match c.object {
            Object::Memory { frame, live } => (frame, live),
            _ => return self.finish(core, NO_CAPABILITY),
        };
        if !c.receive || c.send != write || is_live != live || c.mapped.is_some() {
            return self.finish(core, IN_USE);
        }
        let space = self.threads[a].space;
        proof {
            reveal(tables_ok);
            assert(self@.spaces[a as int] == space);
        }
        let n = address / 4096;
        let sensible = address % 4096 == 0 && WINDOW <= n && n < WINDOW + WINDOW_PAGES
            && frame % 4096 == 0 && frame < 0x1_0000_0000_0000
            && (frame + 4096 <= self.tables.kernel_lo || self.tables.kernel_hi <= frame);
        if !sensible { return self.finish(core, CANNOT_MAP); }
        let page = Mapping { frame, perms: Perms { user: true, write, exec: false, device: false } };
        let k = (n - WINDOW) as usize;
        if !self.tables.map_in_window(space, k, page) {
            assert(self.threads@ == old(self).threads@);
            assert(self@ =~= old(self)@);
            return self.finish(core, CANNOT_MAP);
        }
        set_cap(&mut self.threads, a, slot as usize, Some(Cap { mapped: Some(k), ..c }));
        proof {
            let s2 = place_spec(old(self)@, a as int, slot as int, c, k as int, page);
            assert(self@ =~= s2);
            lemma_place_inv(old(self)@, a as int, slot as int, c, k as int, page);
        }
        self.finish(core, OK);
        assert(self@ =~= map_spec(old(self)@, core as int, slot, address, write, live));
    }

    /// Put `new` in a slot, and unmap the page that belonged to the old one.
    fn replace(&mut self, t: usize, i: usize, new: Option<Cap>)
        requires
            old(self).inv(), t < THREADS, i < SLOTS, may_replace(old(self)@, t as int, i as int, new),
        ensures
            final(self).inv(),
            final(self)@ == replace_spec(old(self)@, t as int, i as int, new),
    {
        assert(caps_ok(self@.caps[t as int]));
        assert(self@.caps[t as int][i as int] == self.threads@[t as int].caps@[i as int]);
        let c = self.threads[t].caps[i].unwrap();
        let space = self.threads[t].space;
        proof {
            reveal(tables_ok);
            assert(self@.spaces[t as int] == space);
        }
        if let Some(k) = c.mapped { self.tables.unmap_in_window(space, k); }
        set_cap(&mut self.threads, t, i, new);
        assert(self@ =~= replace_spec(old(self)@, t as int, i as int, new));
        proof { lemma_replace_inv(old(self)@, t as int, i as int, new); }
    }

    fn unmap(&mut self, core: usize, slot: u64)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == unmap_spec(old(self)@, core as int, slot),
    {
        let a = self.current[core].unwrap();
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        if c.mapped.is_none() { return self.finish(core, CANNOT_MAP); }
        self.finish(core, OK);
        self.replace(a, slot as usize, Some(Cap { mapped: None, ..c }));
    }

    fn drop_cap(&mut self, core: usize, slot: u64)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == drop_spec(old(self)@, core as int, slot),
    {
        let a = self.current[core].unwrap();
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        if c.own { return self.finish(core, IN_USE); }
        self.finish(core, OK);
        self.replace(a, slot as usize, None);
    }

    fn revoke(&mut self, core: usize, slot: u64, force: bool)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            final(self)@ == revoke_spec(old(self)@, core as int, slot, force),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        if !c.own { return self.finish(core, NO_CAPABILITY); }
        if c.mapped.is_some() && !c.send { return self.finish(core, IN_USE); }
        if !force && self.is_lent(c.object) { return self.finish(core, IN_USE); }
        if let Object::Endpoint(e) = c.object {
            self.drain(e);
            proof { lemma_drain(old(self)@, e as int); }
        }
        let ghost drained = self@;
        self.sweep(c.object);
        proof {
            lemma_sweep(drained, c.object, ALL_SLOTS as int);
            assert(!is_copy(drained.caps, a as int, slot as int, c.object));
            assert(self@.caps[a as int][slot as int] == Some(c));
            lemma_restore_inv(self@, a as int, slot as int, c);
        }
        let ghost swept = self@;
        let new = if let Object::Memory { .. } = c.object {
            Cap { send: true, receive: true, ..c }
        } else { c };
        set_cap(&mut self.threads, a, slot as usize, Some(new));
        assert(self@ =~= restore_spec(swept, a as int, slot as int, c));
        self.finish(core, OK);
        assert(self@ =~= revoke_spec(old(self)@, core as int, slot, force));
    }

    fn is_lent(&self, o: Object) -> (b: bool)
        requires self.inv(),
        ensures b == is_lent(self@.caps, o),
    {
        let mut n: usize = 0;
        while n < ALL_SLOTS
            invariant
                self.inv(), n <= ALL_SLOTS,
                forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && t * SLOTS + i < n ==>
                    !#[trigger] is_copy(self@.caps, t, i, o),
            decreases ALL_SLOTS - n,
        {
            if self.has_copy(n / SLOTS, n % SLOTS, o) { return true; }
            n += 1;
        }
        false
    }

    fn has_copy(&self, t: usize, i: usize, o: Object) -> (b: bool)
        requires self.inv(), t < THREADS, i < SLOTS,
        ensures b == is_copy(self@.caps, t as int, i as int, o),
    {
        assert(self@.caps[t as int] == self.threads@[t as int].caps@);
        match self.threads[t].caps[i] {
            Some(c) => !c.own && is_same_object(c.object, o),
            None => false,
        }
    }

    /// Remove all copies of capabilities for `o`.
    fn sweep(&mut self, o: Object)
        requires old(self).inv(), nobody_waits_for(old(self)@, o),
        ensures
            final(self).inv(),
            final(self)@ == sweep_spec(old(self)@, o, ALL_SLOTS as int),
    {
        let mut n: usize = 0;
        while n < ALL_SLOTS
            invariant
                self.inv(), n <= ALL_SLOTS, nobody_waits_for(old(self)@, o), old(self)@.inv(),
                self@ == sweep_spec(old(self)@, o, n as int),
            decreases ALL_SLOTS - n,
        {
            let (t, i) = (n / SLOTS, n % SLOTS);
            proof { lemma_sweep(old(self)@, o, n as int); }
            if self.has_copy(t, i, o) { self.replace(t, i, None); }
            n += 1;
        }
    }

    /// Wake up everyone who waits on `e`, and tell them why.
    fn drain(&mut self, e: usize)
        requires old(self).inv(), e < ENDPOINTS,
        ensures final(self).inv(), final(self)@ == drain_spec(old(self)@, e as int),
    {
        while let Some(b) = self.first_waiter(e)
            invariant
                self.inv(), e < ENDPOINTS,
                drain_spec(self@, e as int) == drain_spec(old(self)@, e as int),
            ensures self@.endpoints[e as int].waiting.len() == 0,
            decreases self@.endpoints[e as int].waiting.len(),
        {
            self.wake(e);
            self.fail(b, REVOKED);
        }
    }

    fn fail(&mut self, t: usize, v: u64)
        requires old(self).inv(), t < THREADS,
        ensures final(self).inv(), final(self)@ == fail_spec(old(self)@, t as int, v),
    {
        set_result(&mut self.threads, t, v);
        assert(self@ =~= fail_spec(old(self)@, t as int, v));
        proof {
            assert(user_mode(old(self)@.regs[t as int]));
            lemma_regs_inv(old(self)@, t as int, with_result(old(self)@.regs[t as int], v));
        }
    }

    fn check_pass(&self, t: usize, pass: Option<Pass>) -> (v: u64)
        requires self.inv(), t < THREADS,
        ensures v == check_pass(self@.caps[t as int], pass),
    {
        let Some(p) = pass else { return OK; };
        match self.lookup(t, p.slot) {
            Some(c) if c.grant => if do_share(c, p).is_some() { OK } else { IN_USE },
            _ => NO_CAPABILITY,
        }
    }

    /// What will move from `a` to `b`?
    fn moved(&self, a: usize, pass: Option<Pass>, b: usize, into: Option<usize>)
        -> (m: Option<Move>)
        requires self.inv(), a < THREADS, b < THREADS, slot_ok(into),
        ensures m == moved(self@.caps, a as int, pass, b as int, into),
    {
        let (Some(p), Some(i)) = (pass, into) else { return None; };
        let c = self.lookup(a, p.slot)?;
        let (left, new) = do_share(c, p)?;
        assert(self@.caps[b as int] == self.threads@[b as int].caps@);
        if let Some(old) = self.threads[b].caps[i] {
            if let Object::Memory { .. } = old.object { return None; }
        }
        Some(Move { from: p.slot as usize, to: i, left, new })
    }

    fn transfer(&mut self, a: usize, b: usize, m: Option<Move>,
        Ghost(pass): Ghost<Option<Pass>>, Ghost(into): Ghost<Option<usize>>)
        requires
            old(self).inv(), a < THREADS, b < THREADS, m is Some ==> a != b,
            can_run(old(self)@.states[b as int]), slot_ok(into),
            m == moved(old(self)@.caps, a as int, pass, b as int, into),
        ensures
            final(self).inv(),
            final(self)@ == transfer_spec(old(self)@, a as int, b as int, m),
    {
        let Some(x) = m else { return; };
        set_cap(&mut self.threads, a, x.from, x.left);
        set_cap(&mut self.threads, b, x.to, Some(x.new));
        assert(self@ =~= transfer_spec(old(self)@, a as int, b as int, m));
        proof { lemma_transfer_inv(old(self)@, a as int, pass, b as int, into); }
    }

    /// Send the thread on `core` to the back of the ready queue for its priority.
    pub fn preempt(&mut self, core: usize)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == preempt_spec(old(self)@, core as int),
    {
        let a = self.current[core].unwrap();
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(a); }
        set_state(&mut self.threads, a, State::Ready);
        let p = self.threads[a].priority;
        assert(old(self)@.priorities[a as int] < LEVELS);
        self.ready[p].push(&mut self.threads, a);
        self.current[core] = None;
        assert(self@ =~= preempt_spec(old(self)@, core as int));
        proof { lemma_preempt_inv(old(self)@, core as int); }
    }

    /// Stop the thread on `core` for good.
    pub fn fault(&mut self, core: usize)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == fault_spec(old(self)@, core as int),
    {
        let a = self.current[core].unwrap();
        set_state(&mut self.threads, a, State::Faulted);
        self.current[core] = None;
        assert(self@ =~= fault_spec(old(self)@, core as int));
    }

    fn finish(&mut self, core: usize, v: u64)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == result_spec(old(self)@, core as int, v),
    {
        let a = self.current[core].unwrap();
        set_result(&mut self.threads, a, v);
        assert(self@ =~= result_spec(old(self)@, core as int, v));
    }

    fn deliver(&mut self, t: usize, msg: u64, badge: u64, gift: bool)
        requires old(self).inv(), t < THREADS,
        ensures
            final(self).inv(), final(self)@ == message_spec(old(self)@, t, msg, badge, gift),
    {
        set_message(&mut self.threads, t, msg, badge, gift);
        assert(self@ =~= message_spec(old(self)@, t, msg, badge, gift));
        proof { lemma_message_inv(old(self)@, t, msg, badge, gift); }
    }

    /// The first thread waiting to receive on `e` gets this from `a`.
    fn arrive(&mut self, e: usize, msg: u64, badge: u64, a: usize, pass: Option<Pass>)
        requires
            old(self).inv(), e < ENDPOINTS, old(self)@.endpoints[e as int].waiting.len() > 0,
            old(self)@.endpoints[e as int].receivers, a < THREADS,
            pass is Some ==> !waits_on(old(self)@.states[a as int], e as int),
        ensures
            final(self).inv(),
            final(self)@ == arrive_spec(old(self)@, e as int, msg, badge, a as int, pass),
    {
        let b = self.first_waiter(e).unwrap();
        assert(self@.states[b as int] is BlockedReceiving);
        let into = match self.threads[b].state {
            State::BlockedReceiving { into, .. } => into,
            _ => None,  // proved impossible
        };
        let m = self.moved(a, pass, b, into);
        self.deliver(b, msg, badge, m.is_some());
        self.wake(e);
        // Only now: while it waits, it must keep the capability it waits with.
        self.transfer(a, b, m, Ghost(pass), Ghost(into));
    }

    fn block(&mut self, core: usize, e: usize, state: State)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS,
            old(self)@.current[core as int] is Some,
            may_block(old(self)@, core as int, e as int, state),
        ensures
            final(self).inv(),
            final(self)@ == block_spec(old(self)@, core as int, e as int, state),
    {
        let a = self.current[core].unwrap();
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(a); }
        let receiving = matches!(state, State::BlockedReceiving { .. });
        set_state(&mut self.threads, a, state);
        self.endpoints[e].waiting.push(&mut self.threads, a);
        self.endpoints[e].receivers = receiving;
        self.current[core] = None;
        assert(self@ =~= block_spec(old(self)@, core as int, e as int, state));
        proof { lemma_block_inv(old(self)@, core as int, e as int, state); }
    }

    fn wake(&mut self, e: usize)
        requires
            old(self).inv(), e < ENDPOINTS, old(self)@.endpoints[e as int].waiting.len() > 0,
        ensures final(self).inv(), final(self)@ == wake_spec(old(self)@, e as int),
    {
        proof { self.lemma_queues_disjoint(); }
        assert(self@.endpoints[e as int].waiting.no_duplicates()) by {
            reveal(Queue::wf);
            assert(self.endpoints@[e as int].waiting.wf(self.threads@));
        }
        let b = self.endpoints[e].waiting.pop(&mut self.threads).unwrap();
        let p = self.threads[b].priority;
        assert(old(self)@.priorities[b as int] < LEVELS);
        set_state(&mut self.threads, b, State::Ready);
        self.ready[p].push(&mut self.threads, b);
        assert(self@ =~= wake_spec(old(self)@, e as int));
        proof { lemma_wake_inv(old(self)@, e as int); }
    }

    fn is_reply_busy(&self, r: usize) -> (b: bool)
        requires self.inv(), r < ENDPOINTS,
        ensures b == reply_busy(self@, r as int),
    {
        let first = self.first_waiter(r);
        self.endpoints[r].pending != 0 || first.is_some() && !self.endpoints[r].receivers
    }

    /// The first sender waiting on `e` has had its message taken.
    fn release(&mut self, e: usize)
        requires
            old(self).inv(), e < ENDPOINTS, old(self)@.endpoints[e as int].waiting.len() > 0,
            !old(self)@.endpoints[e as int].receivers,
        ensures final(self).inv(), final(self)@ == release_spec(old(self)@, e as int),
    {
        let b = self.first_waiter(e).unwrap();
        assert(self@.states[b as int] is BlockedSending);
        let (reply, into) = match self.threads[b].state {
            State::BlockedSending { reply, into, .. } => (reply, into),
            _ => (None, None),  // proved impossible
        };
        let Some(r) = reply else {
            self.wake(e);
            return;
        };
        proof {
            self.lemma_queues_disjoint();
            assert(self@.endpoints[e as int].waiting.no_duplicates()) by {
                reveal(Queue::wf);
                assert(self.endpoints@[e as int].waiting.wf(self.threads@));
            }
        }
        let _ = self.endpoints[e].waiting.pop(&mut self.threads);
        assert forall|f: int| 0 <= f < ENDPOINTS implies
            (#[trigger] self.endpoints@[f]).waiting.wf(self.threads@) by {}
        let busy = self.endpoints[r].pending != 0 || !self.endpoints[r].receivers
            && !self.endpoints[r].waiting.is_empty(Ghost(self.threads@));
        let allowed = has_receive(&self.threads[b].caps, r);
        assert(self@.caps[b as int] == self.threads@[b as int].caps@);
        if busy || !allowed {
            set_state(&mut self.threads, b, State::Ready);
            set_result(&mut self.threads, b, if busy { REPLY_BUSY } else { REVOKED });
            let p = self.threads[b].priority;
            assert(old(self)@.priorities[b as int] < LEVELS);
            self.ready[p].push(&mut self.threads, b);
        } else {
            set_state(&mut self.threads, b, State::BlockedReceiving { endpoint: r, into });
            self.endpoints[r].waiting.push(&mut self.threads, b);
            self.endpoints[r].receivers = true;
        }
        assert(self@ =~= release_spec(old(self)@, e as int));
        proof { lemma_release_inv(old(self)@, e as int); }
    }

    fn call(&mut self, core: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>,
        r: usize, into: Option<usize>)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS, r < ENDPOINTS, slot_ok(into),
            old(self)@.current[core as int] is Some,
            may_send(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e, badge),
            may_receive(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], r),
        ensures
            final(self).inv(),
            final(self)@ == call_spec(old(self)@, core as int, e, badge, msg, pass, r, into),
    {
        let receiver = self.first_waiter(e);
        if receiver.is_some() && self.endpoints[e].receivers {
            self.send(core, e, badge, msg, pass, true);
            proof { lemma_sender_keeps_endpoints(old(self)@, core as int, e, badge, msg, pass); }
            if self.is_reply_busy(r) {
                self.finish(core, REPLY_BUSY);
            } else {
                self.block(core, r, State::BlockedReceiving { endpoint: r, into });
            }
        } else {
            self.finish(core, OK);
            self.block(core, e, State::BlockedSending {
                endpoint: e, badge, pass, reply: Some(r), into,
            });
        }
    }

    fn first_waiter(&self, e: usize) -> (r: Option<usize>)
        requires self.inv(), e < ENDPOINTS,
        ensures match r {
            None => self@.endpoints[e as int].waiting.len() == 0,
            Some(b) => self@.endpoints[e as int].waiting.len() > 0
                && b == self@.endpoints[e as int].waiting[0] && b < THREADS
                && self@.endpoints[e as int].waiting.contains(b),
        },
    {
        proof { reveal(Queue::wf); }
        assert(self.endpoints@[e as int].waiting.wf(self.threads@));
        self.endpoints[e].waiting.head
    }

    fn send(&mut self, core: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS,
            old(self)@.current[core as int] is Some,
            may_send(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e, badge),
        ensures
            final(self).inv(),
            final(self)@ == send_spec(old(self)@, core as int, e, badge, msg, pass, wait),
    {
        let a = self.current[core].unwrap();
        match self.first_waiter(e) {
            Some(_) if self.endpoints[e].receivers => {
                self.finish(core, OK);
                self.arrive(e, msg, badge, a, pass);
            }
            _ => {
                if wait {
                    self.finish(core, OK);
                    self.block(core, e, State::BlockedSending {
                        endpoint: e, badge, pass, reply: None, into: None,
                    });
                } else {
                    self.finish(core, WOULD_BLOCK);
                }
            }
        }
    }

    fn receive(&mut self, core: usize, e: usize, into: Option<usize>)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS, slot_ok(into),
            old(self)@.current[core as int] is Some,
            may_receive(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e),
        ensures
            final(self).inv(),
            final(self)@ == receive_spec(old(self)@, core as int, e, into),
    {
        let a = self.current[core].unwrap();
        let news = self.endpoints[e].pending;
        if news != 0 {
            self.finish(core, OK);
            self.deliver(a, news, NEWS_BADGE, false);
            self.set_pending(e, 0);
            assert(self@ =~= receive_spec(old(self)@, core as int, e, into));
            return;
        }
        match self.first_waiter(e) {
            Some(b) if !self.endpoints[e].receivers => {
                let msg = self.threads[b].ctx.message();
                assert(self@.states[b as int] is BlockedSending);
                let (badge, pass) = match self.threads[b].state {
                    State::BlockedSending { badge, pass, .. } => (badge, pass),
                    _ => (0, None),  // proved impossible
                };
                let m = self.moved(b, pass, a, into);
                self.finish(core, OK);
                self.deliver(a, msg, badge, m.is_some());
                self.transfer(b, a, m, Ghost(pass), Ghost(into));
                self.release(e);
            }
            _ => {
                self.finish(core, OK);
                self.block(core, e, State::BlockedReceiving { endpoint: e, into });
            }
        }
    }

    /// A thread that is neither ready nor blocked is in no queue.
    proof fn lemma_not_queued(self, t: usize)
        requires
            self.inv(), t < THREADS,
            self@.states[t as int] is Running || self@.states[t as int] is Inactive,
        ensures
            forall|p: int| 0 <= p < LEVELS ==> !(#[trigger] self.ready@[p]).items@.contains(t),
            forall|e: int| 0 <= e < ENDPOINTS ==>
                !(#[trigger] self.endpoints@[e]).waiting.items@.contains(t),
    {
        assert forall|p: int| 0 <= p < LEVELS implies
            !(#[trigger] self.ready@[p]).items@.contains(t) by {
            assert(!self@.ready[p].contains(t));
        }
        assert forall|e: int| 0 <= e < ENDPOINTS implies
            !(#[trigger] self.endpoints@[e]).waiting.items@.contains(t) by {
            assert(!self@.endpoints[e].waiting.contains(t));
        }
    }

    /// Nobody is in two queues at once.
    proof fn lemma_queues_disjoint(self)
        requires self.inv(),
        ensures
            forall|p: int, e: int| 0 <= p < LEVELS && 0 <= e < ENDPOINTS ==>
                disjoint((#[trigger] self.ready@[p]).items@,
                    (#[trigger] self.endpoints@[e]).waiting.items@)
                && disjoint(self.endpoints@[e].waiting.items@, self.ready@[p].items@),
            forall|p: int, q: int| 0 <= p < LEVELS && 0 <= q < LEVELS && p != q ==>
                disjoint((#[trigger] self.ready@[p]).items@, (#[trigger] self.ready@[q]).items@),
            forall|e: int, f: int| 0 <= e < ENDPOINTS && 0 <= f < ENDPOINTS && e != f ==>
                disjoint((#[trigger] self.endpoints@[e]).waiting.items@,
                    (#[trigger] self.endpoints@[f]).waiting.items@),
    {
        assert forall|e: int, t: usize| 0 <= e < ENDPOINTS
            && #[trigger] self.endpoints@[e].waiting.items@.contains(t) implies
            t < THREADS && waits_on(self@.states[t as int], e) by {
            assert(self@.endpoints[e].waiting.contains(t));
        }
        assert forall|p: int, t: usize| 0 <= p < LEVELS
            && #[trigger] self.ready@[p].items@.contains(t) implies
            t < THREADS && self@.states[t as int] == State::Ready
                && self@.priorities[t as int] == p by {
            assert(self@.ready[p].contains(t));
        }
    }
}

fn is_same_object(a: Object, b: Object) -> (r: bool)
    ensures r == same_object(a, b),
{
    match (a, b) {
        (Object::Endpoint(e), Object::Endpoint(f)) => e == f,
        (Object::Memory { frame: f, .. }, Object::Memory { frame: g, .. }) => f == g,
        _ => false,
    }
}

fn are_compatible(c: &Cap, d: &Cap) -> (r: bool)
    ensures r == compatible(*c, *d),
{
    match (c.object, d.object) {
        (Object::Memory { frame: f, live }, Object::Memory { frame: g, live: l }) => f != g || {
            live == l && !(c.own && d.own) && !(c.send && d.send)
                && (live || !(c.send && d.receive) && !(d.send && c.receive))
        },
        _ => true,
    }
}

fn do_share(c: Cap, p: Pass) -> (r: Option<(Option<Cap>, Cap)>)
    ensures r == share(c, p),
{
    if !c.grant { return None; }
    let copy = Cap { grant: p.grant, own: false, mapped: None, ..c };
    match c.object {
        Object::Endpoint(_) => if p.whole { None } else {
            Some((Some(c), Cap { send: c.send && p.send, receive: c.receive && p.receive, ..copy }))
        },
        Object::Memory { live, .. } => if p.whole {
            if c.mapped.is_none() { Some((None, c)) } else { None }
        } else if p.send {
            if c.own && c.send && c.receive && c.mapped.is_none() {
                Some((Some(Cap { send: false, receive: live, ..c }), copy))
            } else { None }
        } else if c.receive && (live || !c.send || c.own && c.mapped.is_none()) {
            Some((Some(Cap { send: c.send && live, ..c }), Cap { send: false, ..copy }))
        } else { None },
    }
}

/// Do these capabilities allow receiving on `e`?
fn has_receive(caps: &Caps, e: usize) -> (r: bool)
    ensures r == may_receive(caps@, e),
{
    let mut i = 0;
    while i < SLOTS
        invariant
            i <= SLOTS,
            forall|j: int| 0 <= j < i && (#[trigger] caps@[j]) is Some ==>
                !(caps@[j].unwrap().object == Object::Endpoint(e) && caps@[j].unwrap().receive),
        decreases SLOTS - i,
    {
        if let Some(c) = caps[i] {
            if let Object::Endpoint(f) = c.object {
                if e == f && c.receive {
                    assert(caps@[i as int] == Some(c));
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

/// Check the number of the slot for an incoming capability.
fn check_slot(into: Option<u64>) -> (r: Option<Option<usize>>)
    ensures r == into_spec(into), r is Some ==> slot_ok(r.unwrap()),
{
    match into {
        None => Some(None),
        Some(i) => if i < SLOTS as u64 { Some(Some(i as usize)) } else { None },
    }
}

// The specification by itself preserves the invariant.

/// Whether a thread is running or only ready to is up to the scheduler.
pub open spec fn can_run(state: State) -> bool {
    state is Running || state is Ready
}

/// Is there nothing in the window yet?
pub open spec fn window_is_empty(space: Map<int, Mapping>) -> bool {
    forall|k: int| 0 <= k < WINDOW_PAGES ==> !space.contains_key(#[trigger] window_page(k))
}

/// Can thread `t` have these capabilities, given what the others have?
pub open spec fn fits(all: Seq<Seq<Option<Cap>>>, t: int, caps: Seq<Option<Cap>>) -> bool {
    forall|i: int| 0 <= i < SLOTS ==> #[trigger] fits_one(all, t, caps, i)
}

pub open spec fn fits_one(
    all: Seq<Seq<Option<Cap>>>, t: int, caps: Seq<Option<Cap>>, i: int) -> bool {
    caps[i] is Some ==> caps[i].unwrap().mapped is None
        && forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS ==>
            #[trigger] fits_two(all, t, caps, i, u, j)
}

pub open spec fn fits_two(
    all: Seq<Seq<Option<Cap>>>, t: int, caps: Seq<Option<Cap>>, i: int, u: int, j: int) -> bool {
    let other = if u == t { caps[j] } else { all[u][j] };
    !(u == t && i == j) && caps[i] is Some && other is Some ==>
        compatible(caps[i].unwrap(), other.unwrap())
}

/// Changing capabilities and mappings, but not those that threads wait with.
proof fn lemma_caps_inv(s: Abs, s2: Abs)
    requires
        s.inv(), s2 == (Abs { caps: s2.caps, maps: s2.maps, ..s }), s2.caps.len() == THREADS,
        forall|t: int| 0 <= t < THREADS ==> caps_ok(#[trigger] s2.caps[t]),
        s2.maps.dom() =~= s.maps.dom(),
        memory_ok(s2.caps, s2.spaces, s2.maps),
        forall|t: int| 0 <= t < THREADS ==> match #[trigger] s.states[t] {
            State::BlockedSending { endpoint, badge, .. } => may_send(s2.caps[t], endpoint, badge),
            State::BlockedReceiving { endpoint, .. } => may_receive(s2.caps[t], endpoint),
            _ => true,
        },
    ensures s2.inv(),
{
    assert forall|t: int| 0 <= t < THREADS implies
        s2.maps.contains_key(#[trigger] s2.spaces[t] as int) by {
        assert(s.maps.contains_key(s.spaces[t] as int));
    }
}

/// A thread's rights to endpoints stay the same if only slot `i` changes, and
/// that did not hold an endpoint, or still holds the same thing.
proof fn lemma_same_rights(caps: Seq<Option<Cap>>, i: int, new: Option<Cap>, e: usize)
    requires
        caps.len() == SLOTS, 0 <= i < SLOTS,
        new == caps[i] || {
            &&& caps[i] is Some ==> caps[i].unwrap().object != Object::Endpoint(e)
            &&& new is Some ==> new.unwrap().object != Object::Endpoint(e)
        },
    ensures
        may_receive(caps.update(i, new), e) == may_receive(caps, e),
        forall|b: u64| #[trigger] may_send(caps.update(i, new), e, b) == may_send(caps, e, b),
{
    let caps2 = caps.update(i, new);
    assert(new == caps[i] ==> caps2 =~= caps);
    if may_receive(caps, e) {
        let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] caps[j]) is Some
            && caps[j].unwrap().object == Object::Endpoint(e) && caps[j].unwrap().receive;
        assert(caps2[j] == caps[j]);
    }
    if may_receive(caps2, e) {
        let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] caps2[j]) is Some
            && caps2[j].unwrap().object == Object::Endpoint(e) && caps2[j].unwrap().receive;
        assert(caps2[j] == caps[j]);
    }
    assert forall|b: u64| #[trigger] may_send(caps2, e, b) == may_send(caps, e, b) by {
        if may_send(caps, e, b) {
            let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] caps[j]) is Some
                && caps[j].unwrap().object == Object::Endpoint(e) && caps[j].unwrap().send
                && caps[j].unwrap().badge == b;
            assert(caps2[j] == caps[j]);
        }
        if may_send(caps2, e, b) {
            let j = choose|j: int| 0 <= j < SLOTS && (#[trigger] caps2[j]) is Some
                && caps2[j].unwrap().object == Object::Endpoint(e) && caps2[j].unwrap().send
                && caps2[j].unwrap().badge == b;
            assert(caps2[j] == caps[j]);
        }
    }
}

/// Passing something on does not change what the sender can do with endpoints.
proof fn lemma_transfer_keeps_endpoints(
    s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>)
    requires s.inv(), 0 <= a < THREADS, 0 <= b < THREADS, a != b, slot_ok(into),
    ensures
        forall|e: usize| #[trigger] may_receive(
            transfer_spec(s, a, b, moved(s.caps, a, pass, b, into)).caps[a], e)
                == may_receive(s.caps[a], e),
        forall|e: usize, g: u64| #[trigger] may_send(
            transfer_spec(s, a, b, moved(s.caps, a, pass, b, into)).caps[a], e, g)
                == may_send(s.caps[a], e, g),
{
    assert(caps_ok(s.caps[a]));
    if let Some(m) = moved(s.caps, a, pass, b, into) {
        let c = s.caps[a][m.from as int].unwrap();
        lemma_share(c, pass.unwrap());
        assert(transfer_spec(s, a, b, Some(m)).caps[a]
            == s.caps[a].update(m.from as int, m.left));
        assert forall|e: usize, g: u64| #[trigger] may_send(
            transfer_spec(s, a, b, Some(m)).caps[a], e, g) == may_send(s.caps[a], e, g) by {
            lemma_same_rights(s.caps[a], m.from as int, m.left, e);
        }
        assert forall|e: usize| #[trigger] may_receive(
            transfer_spec(s, a, b, Some(m)).caps[a], e) == may_receive(s.caps[a], e) by {
            lemma_same_rights(s.caps[a], m.from as int, m.left, e);
        }
    }
}

proof fn lemma_transfer_inv(s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>)
    requires
        s.inv(), 0 <= a < THREADS, 0 <= b < THREADS, slot_ok(into), can_run(s.states[b]),
        moved(s.caps, a, pass, b, into) is Some ==> a != b,
    ensures transfer_spec(s, a, b, moved(s.caps, a, pass, b, into)).inv(),
{
    if let Some(m) = moved(s.caps, a, pass, b, into) {
        let s2 = transfer_spec(s, a, b, Some(m));
        assert(caps_ok(s.caps[a]) && caps_ok(s.caps[b]));
        lemma_share(s.caps[a][m.from as int].unwrap(), pass.unwrap());
        lemma_transfer_keeps_endpoints(s, a, pass, b, into);
        assert forall|t: int| 0 <= t < THREADS implies caps_ok(#[trigger] s2.caps[t]) by {
            assert(caps_ok(s.caps[t]));
        }
        lemma_transfer_memory(s, a, pass, b, into, m);
        assert forall|t: int| 0 <= t < THREADS && t != a && t != b implies
            #[trigger] s2.caps[t] == s.caps[t] by {}
        lemma_caps_inv(s, s2);
    }
}

proof fn lemma_transfer_memory(
    s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>, m: Move)
    requires
        s.inv(), 0 <= a < THREADS, 0 <= b < THREADS, slot_ok(into), a != b,
        moved(s.caps, a, pass, b, into) == Some(m),
    ensures ({
        let s2 = transfer_spec(s, a, b, Some(m));
        memory_ok(s2.caps, s2.spaces, s2.maps)
    }),
{
    let s2 = transfer_spec(s, a, b, Some(m));
    let (x, y) = (m.from as int, m.to as int);
    let c = s.caps[a][x].unwrap();
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[b]));
    lemma_share(c, pass.unwrap());
    assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && !(t == a && i == x)
        && !(t == b && i == y) implies #[trigger] s2.caps[t][i] == s.caps[t][i] by {}
    assert(s2.caps[a][x] == m.left && s2.caps[b][y] == Some(m.new));
    // Slot `y` held no page, so no mapping depended on it.
    assert(s.caps[b][y] is Some ==> s.caps[b][y].unwrap().mapped is None);
    assert(all_compatible(s2.caps, s2.spaces)) by {
        assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && !(t == a && i == x)
            implies coexist(s.caps[a][x], s.spaces[a], #[trigger] s.caps[t][i], s.spaces[t])
                && coexist(s.caps[t][i], s.spaces[t], s.caps[a][x], s.spaces[a])
                && (s.caps[t][i] is Some ==> cap_ok(s.caps[t][i].unwrap())) by {
            reveal(all_compatible);
            assert(caps_ok(s.caps[t]));
        }
        assert forall|t: int, i: int, u: int, j: int|
            0 <= t < THREADS && 0 <= i < SLOTS && 0 <= u < THREADS && 0 <= j < SLOTS
                && !(t == u && i == j) implies
                coexist(#[trigger] s2.caps[t][i], s2.spaces[t], #[trigger] s2.caps[u][j],
                    s2.spaces[u]) by {
            lemma_transfer_pair(s, s2, a, x, b, y, pass.unwrap(), m, t, i, u, j);
        }
        reveal(all_compatible);
    }
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
}

/// Any two slots after a transfer.
proof fn lemma_transfer_pair(
    s: Abs, s2: Abs, a: int, x: int, b: int, y: int, p: Pass, m: Move,
    t: int, i: int, u: int, j: int)
    requires
        s.inv(), s2.caps.len() == THREADS, s2.spaces == s.spaces,
        0 <= a < THREADS, 0 <= b < THREADS, a != b, 0 <= x < SLOTS, 0 <= y < SLOTS,
        0 <= t < THREADS, 0 <= i < SLOTS, 0 <= u < THREADS, 0 <= j < SLOTS, !(t == u && i == j),
        s.caps[a][x] is Some, share(s.caps[a][x].unwrap(), p) == Some((m.left, m.new)),
        s2.caps[a][x] == m.left, s2.caps[b][y] == Some(m.new),
        !(t == a && i == x) && !(t == b && i == y) ==> s2.caps[t][i] == s.caps[t][i],
        !(u == a && j == x) && !(u == b && j == y) ==> s2.caps[u][j] == s.caps[u][j],
    ensures coexist(s2.caps[t][i], s2.spaces[t], s2.caps[u][j], s2.spaces[u]),
{
    reveal(all_compatible);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]) && caps_ok(s.caps[u]));
    lemma_share(s.caps[a][x].unwrap(), p);
    assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]));
    if !(t == a && i == x) {
        assert(coexist(s.caps[a][x], s.spaces[a], s.caps[t][i], s.spaces[t]));
        assert(coexist(s.caps[t][i], s.spaces[t], s.caps[a][x], s.spaces[a]));
    }
    if !(u == a && j == x) {
        assert(coexist(s.caps[a][x], s.spaces[a], s.caps[u][j], s.spaces[u]));
        assert(coexist(s.caps[u][j], s.spaces[u], s.caps[a][x], s.spaces[a]));
    }
}

/// May slot `i` of thread `t` change to `new`? That has to be nothing, or the
/// same capability without its mapping. The thread may not be waiting with it.
pub open spec fn may_replace(s: Abs, t: int, i: int, new: Option<Cap>) -> bool {
    &&& s.caps[t][i] is Some
    &&& new is Some ==> new == Some(Cap { mapped: None, ..s.caps[t][i].unwrap() })
    &&& !is_wait_with(s, t, i)
}

proof fn lemma_replace_inv(s: Abs, t: int, i: int, new: Option<Cap>)
    requires s.inv(), 0 <= t < THREADS, 0 <= i < SLOTS, may_replace(s, t, i, new),
    ensures replace_spec(s, t, i, new).inv(),
{
    let s2 = replace_spec(s, t, i, new);
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int| 0 <= u < THREADS implies caps_ok(#[trigger] s2.caps[u]) by {
        assert(caps_ok(s.caps[u]));
    }
    match s.states[t] {
        State::BlockedSending { endpoint, .. } => {
            assert(s.caps[t][i].unwrap().object != Object::Endpoint(endpoint));
            lemma_same_rights(s.caps[t], i, new, endpoint);
        }
        State::BlockedReceiving { endpoint, .. } => {
            assert(s.caps[t][i].unwrap().object != Object::Endpoint(endpoint));
            lemma_same_rights(s.caps[t], i, new, endpoint);
        }
        _ => {}
    }
    lemma_replace_memory(s, t, i, new);
    assert forall|u: int| 0 <= u < THREADS && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

proof fn lemma_replace_memory(s: Abs, t: int, i: int, new: Option<Cap>)
    requires s.inv(), 0 <= t < THREADS, 0 <= i < SLOTS, may_replace(s, t, i, new),
    ensures ({
        let s2 = replace_spec(s, t, i, new);
        memory_ok(s2.caps, s2.spaces, s2.maps)
    }),
{
    let s2 = replace_spec(s, t, i, new);
    let c = s.caps[t][i].unwrap();
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
    }
    assert(s2.caps[t][i] == new);
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
}

/// Changing one slot is fine if it stays compatible with the others.
proof fn lemma_one_changed(s: Abs, s2: Abs, t: int, i: int)
    requires
        s.inv(), 0 <= t < THREADS, 0 <= i < SLOTS, s2.spaces == s.spaces,
        forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS && !(u == t && j == i) ==>
            #[trigger] s2.caps[u][j] == s.caps[u][j],
        forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS && !(u == t && j == i) ==>
            coexist(s2.caps[t][i], s.spaces[t], #[trigger] s2.caps[u][j], s.spaces[u]),
    ensures all_compatible(s2.caps, s2.spaces),
{
    reveal(all_compatible);
    assert forall|v: int, l: int, u: int, j: int|
        0 <= v < THREADS && 0 <= l < SLOTS && 0 <= u < THREADS && 0 <= j < SLOTS
            && !(v == u && l == j) implies
            coexist(#[trigger] s2.caps[v][l], s2.spaces[v], #[trigger] s2.caps[u][j], s2.spaces[u])
        by {
        if u == t && j == i {
            assert(coexist(s2.caps[t][i], s.spaces[t], s2.caps[v][l], s.spaces[v]));
        } else if v == t && l == i {
            assert(coexist(s2.caps[t][i], s.spaces[t], s2.caps[u][j], s.spaces[u]));
        } else {
            assert(coexist(s.caps[v][l], s.spaces[v], s.caps[u][j], s.spaces[u]));
        }
    }
}

/// `s` after page `page` was mapped at place `k`, with capability `c`.
pub open spec fn place_spec(s: Abs, t: int, i: int, c: Cap, k: int, page: Mapping) -> Abs {
    let space = s.spaces[t] as int;
    Abs {
        maps: s.maps.insert(space, s.maps[space].insert(WINDOW + k, page)),
        caps: s.caps.update(t, s.caps[t].update(i, Some(Cap { mapped: Some(k as usize), ..c }))),
        ..s
    }
}

proof fn lemma_place_inv(s: Abs, t: int, i: int, c: Cap, k: int, page: Mapping)
    requires
        s.inv(), 0 <= t < THREADS, 0 <= i < SLOTS, s.caps[t][i] == Some(c), c.receive,
        c.object is Memory, c.mapped is None, 0 <= k < WINDOW_PAGES,
        page == user_page(c.object->Memory_frame, c.send),
        !s.maps[s.spaces[t] as int].contains_key(WINDOW + k),
    ensures place_spec(s, t, i, c, k, page).inv(),
{
    let s2 = place_spec(s, t, i, c, k, page);
    let new = Some(Cap { mapped: Some(k as usize), ..c });
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int| 0 <= u < THREADS implies caps_ok(#[trigger] s2.caps[u]) by {
        assert(caps_ok(s.caps[u]));
    }
    match s.states[t] {
        State::BlockedSending { endpoint, .. } => {
            lemma_same_rights(s.caps[t], i, new, endpoint);
        }
        State::BlockedReceiving { endpoint, .. } => {
            lemma_same_rights(s.caps[t], i, new, endpoint);
        }
        _ => {}
    }
    assert(s2.caps[t][i] == new);
    assert forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(new, s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
        reveal(all_shown);
        assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]));
    }
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    assert(backs(s2.caps, s2.spaces, s.spaces[t], k, t, i));
    lemma_backed(s, s2);
    assert forall|u: int| 0 <= u < THREADS && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

pub open spec fn restore_spec(s: Abs, t: int, i: int, c: Cap) -> Abs {
    Abs { caps: s.caps.update(t, s.caps[t].update(i, Some(restored(c)))), ..s }
}

/// Once there are no copies, the owner can have full access.
proof fn lemma_restore_inv(s: Abs, t: int, i: int, c: Cap)
    requires
        s.inv(), 0 <= t < THREADS, 0 <= i < SLOTS, s.caps[t][i] == Some(c), c.own,
        c.mapped is Some ==> c.send,
        forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS ==>
            !#[trigger] is_copy(s.caps, u, j, c.object),
    ensures restore_spec(s, t, i, c).inv(),
{
    let s2 = restore_spec(s, t, i, c);
    let new = restored(c);
    assert(caps_ok(s.caps[t]));
    assert forall|u: int| 0 <= u < THREADS implies caps_ok(#[trigger] s2.caps[u]) by {
        assert(caps_ok(s.caps[u]));
    }
    match s.states[t] {
        State::BlockedSending { endpoint, .. } => {
            lemma_same_rights(s.caps[t], i, Some(new), endpoint);
        }
        State::BlockedReceiving { endpoint, .. } => {
            lemma_same_rights(s.caps[t], i, Some(new), endpoint);
        }
        _ => {}
    }
    assert(s2.caps[t][i] == Some(new));
    assert forall|u: int, j: int| 0 <= u < THREADS && 0 <= j < SLOTS && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(Some(new), s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
        assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]));
        assert(!is_copy(s.caps, u, j, c.object));
    }
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
    assert forall|u: int| 0 <= u < THREADS && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

pub open spec fn nobody_waits_for(s: Abs, o: Object) -> bool {
    o matches Object::Endpoint(e) ==>
        forall|t: int| 0 <= t < THREADS ==> !waits_on(#[trigger] s.states[t], e as int)
}

/// What a sweep does: copies are gone, with their mappings, and nothing else
/// has changed.
proof fn lemma_sweep(s: Abs, o: Object, n: int)
    requires s.inv(), 0 <= n <= ALL_SLOTS, nobody_waits_for(s, o),
    ensures ({
        let after = sweep_spec(s, o, n);
        &&& after.inv()
        &&& after == (Abs { caps: after.caps, maps: after.maps, ..s })
        &&& forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS ==>
                #[trigger] after.caps[t][i] == (
                    if t * SLOTS + i < n && is_copy(s.caps, t, i, o) { None } else { s.caps[t][i] })
        &&& after.maps.dom() =~= s.maps.dom()
        &&& forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
                s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p]
        // An address space changes only if one of its threads had a copy mapped.
        &&& forall|r: int| (forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
                && s.spaces[t] == r && #[trigger] is_copy(s.caps, t, i, o) ==>
                    s.caps[t][i].unwrap().mapped is None) ==>
                #[trigger] after.maps[r] == s.maps[r]
    }),
    decreases n,
{
    if n > 0 {
        lemma_sweep(s, o, n - 1);
        let before = sweep_spec(s, o, n - 1);
        let (t, i) = ((n - 1) / SLOTS as int, (n - 1) % SLOTS as int);
        assert(t * SLOTS + i == n - 1);
        assert(before.caps[t][i] == s.caps[t][i]);
        assert(is_copy(before.caps, t, i, o) == is_copy(s.caps, t, i, o));
        assert(before.maps.contains_key(before.spaces[t] as int));
        assert(caps_ok(before.caps[t]) && caps_ok(s.caps[t]));
        if is_copy(before.caps, t, i, o) {
            assert(may_replace(before, t, i, None)) by {
                assert(!is_wait_with(before, t, i));
            }
            lemma_replace_inv(before, t, i, None);
        }
    }
}

/// Is thread `t` waiting with the capability in this slot?
pub open spec fn is_wait_with(s: Abs, t: int, i: int) -> bool {
    s.caps[t][i].unwrap().object matches Object::Endpoint(e) && waits_on(s.states[t], e as int)
}

/// What draining does: whoever waited on `e` is ready, and knows why.
proof fn lemma_drain(s: Abs, e: int)
    requires s.inv(), 0 <= e < ENDPOINTS,
    ensures ({
        let after = drain_spec(s, e);
        &&& after.inv()
        &&& after == (Abs {
                states: after.states, regs: after.regs, ready: after.ready,
                endpoints: after.endpoints, ..s
            })
        &&& after.endpoints[e].waiting.len() == 0
        &&& forall|f: int| 0 <= f < ENDPOINTS && f != e ==>
                #[trigger] after.endpoints[f] == s.endpoints[f]
        &&& forall|t: int| 0 <= t < THREADS && !waits_on(s.states[t], e) ==>
                #[trigger] after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
        &&& forall|t: int| 0 <= t < THREADS ==> !waits_on(#[trigger] after.states[t], e)
    }),
    decreases s.endpoints[e].waiting.len(),
{
    if s.endpoints[e].waiting.len() > 0 {
        let b = s.endpoints[e].waiting[0] as int;
        assert(s.endpoints[e].waiting.contains(b as usize));
        lemma_wake_inv(s, e);
        let woken = wake_spec(s, e);
        assert(user_mode(woken.regs[b]));
        lemma_regs_inv(woken, b, with_result(woken.regs[b], REVOKED));
        let next = fail_spec(woken, b, REVOKED);
        lemma_drain(next, e);
        assert forall|t: int| 0 <= t < THREADS && !waits_on(s.states[t], e) implies
            #[trigger] drain_spec(s, e).states[t] == s.states[t]
                && drain_spec(s, e).regs[t] == s.regs[t] by {
            assert(t != b);
            assert(next.states[t] == s.states[t]);
        }
    } else {
        lemma_nobody_waiting(s, e);
    }
}

/// Will the caller's request to take back `c` be refused?
pub open spec fn is_refused(s: Abs, core: int, c: Cap) -> bool {
    let force = request(s.regs[s.current[core].unwrap() as int])->Revoke_force;
    !c.own || c.mapped is Some && !c.send || !force && is_lent(s.caps, c.object)
}

/// Everything about taking back `c`, in one place.
pub proof fn lemma_revoke(s: Abs, core: int, slot: u64, c: Cap) -> (after: Abs)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
        request(s.regs[s.current[core].unwrap() as int])->Revoke_slot == slot,
        cap_at(s.caps[s.current[core].unwrap() as int], slot) == Some(c),
    ensures
        after.inv() && after == syscall_spec(s, core),
        after.spaces == s.spaces && after.priorities == s.priorities,
        after.current == s.current && after.fixed == s.fixed,
        after.maps.dom() =~= s.maps.dom(),
        is_refused(s, core, c) ==> after == result_spec(s, core, NO_CAPABILITY)
                || after == result_spec(s, core, IN_USE),
        forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
                s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p],
        forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS ==>
                no_gain(s.caps[t][i], #[trigger] after.caps[t][i]),
        !is_refused(s, core, c) ==> {
            &&& after.caps[s.current[core].unwrap() as int][slot as int] == Some(restored(c))
            &&& forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
                    && !(t == s.current[core].unwrap() && i == slot) ==> #[trigger] after.caps[t][i] == (
                        if is_copy(s.caps, t, i, c.object) { None } else { s.caps[t][i] })
            &&& forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS ==>
                    !#[trigger] is_copy(after.caps, t, i, c.object)
            &&& forall|r: int| (forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS
                    && s.spaces[t] == r && #[trigger] is_copy(s.caps, t, i, c.object) ==>
                        s.caps[t][i].unwrap().mapped is None) ==>
                    #[trigger] after.maps[r] == s.maps[r]
            &&& c.object matches Object::Endpoint(e) ==>
                    after.endpoints[e as int].waiting.len() == 0
        },
        forall|f: int| 0 <= f < ENDPOINTS && (is_refused(s, core, c) || c.object != Object::Endpoint(f as usize))
                ==> #[trigger] after.endpoints[f] == s.endpoints[f],
        forall|t: int| 0 <= t < THREADS && t != s.current[core].unwrap()
                && (c.own && c.object is Endpoint ==>
                    !waits_on(s.states[t], c.object->Endpoint_0 as int)) ==>
                #[trigger] after.states[t] == s.states[t] && after.regs[t] == s.regs[t],
{
    let a = s.current[core].unwrap() as int;
    let force = request(s.regs[a])->Revoke_force;
    let refused = is_refused(s, core, c);
    assert(caps_ok(s.caps[a]));
    assert(s.caps[a][slot as int] == Some(c));
    assert(s.states[a] == State::Running(core as usize));
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    assert(request(s.regs[a]) == (Request::Revoke { slot, force }));
    if refused {
        let after = revoke_spec(s, core, slot, force);
        assert(after == result_spec(s, core, NO_CAPABILITY)
            || after == result_spec(s, core, IN_USE));
        assert(after.maps == s.maps && after.caps == s.caps);
        assert(after.states == s.states && after.endpoints == s.endpoints);
    }
    if !refused {
        let drained = match c.object {
            Object::Endpoint(e) => drain_spec(s, e as int),
            _ => s,
        };
        if let Object::Endpoint(e) = c.object { lemma_drain(s, e as int); }
        lemma_sweep(drained, c.object, ALL_SLOTS as int);
        let swept = sweep_spec(drained, c.object, ALL_SLOTS as int);
        assert(!is_copy(s.caps, a, slot as int, c.object));
        assert(swept.caps[a][slot as int] == Some(c));
        assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS implies
            !#[trigger] is_copy(swept.caps, t, i, c.object) by {
            assert(t * SLOTS + i < ALL_SLOTS);
            assert(swept.caps[t][i] == None::<Cap> || !is_copy(s.caps, t, i, c.object));
        }
        lemma_restore_inv(swept, a, slot as int, c);
        let whole = restore_spec(swept, a, slot as int, c);
        lemma_result_inv(whole, core, OK);
        let after = revoke_spec(s, core, slot, force);
        assert(after == result_spec(whole, core, OK));
        assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS && !(t == a && i == slot)
            implies #[trigger] after.caps[t][i] == (
                if is_copy(s.caps, t, i, c.object) { None } else { s.caps[t][i] }) by {
            assert(t * SLOTS + i < ALL_SLOTS);
            assert(after.caps[t][i] == swept.caps[t][i]);
        }
        assert(after.states == drained.states);
        assert forall|t: int| 0 <= t < THREADS && t != a
            && (c.object is Endpoint ==> !waits_on(s.states[t], c.object->Endpoint_0 as int))
            implies #[trigger] after.states[t] == s.states[t] && after.regs[t] == s.regs[t] by {
            assert(after.regs[t] == drained.regs[t]);
            if let Object::Endpoint(e) = c.object {
                assert(drain_spec(s, e as int).states[t] == s.states[t]);
            }
        }
        assert forall|t: int, i: int| 0 <= t < THREADS && 0 <= i < SLOTS implies
            !#[trigger] is_copy(after.caps, t, i, c.object) by {
            assert(after.caps[t][i] == swept.caps[t][i] || (t == a && i == slot));
            assert(!is_copy(swept.caps, t, i, c.object));
        }
    }
    syscall_spec(s, core)
}

proof fn lemma_arrive_inv(s: Abs, e: int, msg: u64, badge: u64, a: int, pass: Option<Pass>)
    requires
        s.inv(), 0 <= e < ENDPOINTS, s.endpoints[e].waiting.len() > 0, s.endpoints[e].receivers,
        0 <= a < THREADS, pass is Some ==> !waits_on(s.states[a], e),
    ensures
        arrive_spec(s, e, msg, badge, a, pass).inv(),
        arrive_spec(s, e, msg, badge, a, pass).current == s.current,
{
    let b = s.endpoints[e].waiting[0];
    assert(s.endpoints[e].waiting.contains(b));
    assert(s.states[b as int] is BlockedReceiving);
    let into = s.states[b as int]->BlockedReceiving_into;
    let m = moved(s.caps, a, pass, b as int, into);
    lemma_message_inv(s, b, msg, badge, m is Some);
    let s1 = message_spec(s, b, msg, badge, m is Some);
    lemma_wake_inv(s1, e);
    lemma_transfer_inv(wake_spec(s1, e), a, pass, b as int, into);
}

/// Sending does not change what the sender can do with endpoints.
proof fn lemma_sender_keeps_endpoints(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, s.current[core] is Some,
        s.endpoints[e as int].waiting.len() > 0, s.endpoints[e as int].receivers,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = send_spec(s, core, e, badge, msg, pass, true);
        forall|f: usize| #[trigger] may_receive(after.caps[a], f) == may_receive(s.caps[a], f)
    }),
{
    let a = s.current[core].unwrap() as int;
    let b = s.endpoints[e as int].waiting[0];
    assert(s.endpoints[e as int].waiting.contains(b));
    assert(s.states[b as int] is BlockedReceiving);
    let into = s.states[b as int]->BlockedReceiving_into;
    lemma_transfer_keeps_endpoints(s, a, pass, b as int, into);
    assert(send_spec(s, core, e, badge, msg, pass, true).caps
        == transfer_spec(s, a, b as int, moved(s.caps, a, pass, b as int, into)).caps);
}

/// May the current thread go to sleep on endpoint `e` in this state?
pub open spec fn may_block(s: Abs, core: int, e: int, state: State) -> bool {
    let caps = s.caps[s.current[core].unwrap() as int];
    &&& s.endpoints[e].waiting.len() == 0
            || s.endpoints[e].receivers == (state is BlockedReceiving)
    &&& state is BlockedReceiving ==> s.endpoints[e].pending == 0
    &&& match state {
        State::BlockedSending { endpoint, badge, reply, into, .. } =>
            endpoint == e && may_send(caps, endpoint, badge) && slot_ok(into)
                && (reply is Some ==> reply.unwrap() < ENDPOINTS),
        State::BlockedReceiving { endpoint, into } =>
            endpoint == e && may_receive(caps, endpoint) && slot_ok(into),
        _ => false,
    }
}

pub proof fn lemma_reachable_start(boot: Abs)
    ensures reachable(boot, boot),
{
    assert(replay(boot, Seq::empty()) == boot);
}

pub proof fn lemma_reachable_step(boot: Abs, s: Abs, core: int, regs: Regs, event: Event)
    requires reachable(boot, s),
    ensures reachable(boot, handle_spec(s, core, regs, event)),
{
    let before = choose|entries: Seq<Entry>| s == #[trigger] replay(boot, entries);
    let after = before.push(Entry { core, regs, event });
    assert(after.drop_last() =~= before);
    assert(replay(boot, after) == handle_spec(s, core, regs, event));
}

/// May this event happen on this core?
pub open spec fn event_ok(s: Abs, core: int, regs: Regs, event: Event) -> bool {
    &&& s.current[core] is Some ==> user_mode(regs)
    &&& event matches Event::Interrupt { endpoint } ==> endpoint < ENDPOINTS
}

/// Every kernel entry keeps the invariant, whatever the user program did.
pub proof fn theorem_entries_keep_invariant(s: Abs, core: int, regs: Regs, event: Event)
    requires s.inv(), 0 <= core < CORES, event_ok(s, core, regs, event),
    ensures
        event_spec(s, core, regs, event).inv(),
        handle_spec(s, core, regs, event).inv(),
{
    if s.current[core] is Some {
        theorem_user_code_is_harmless(s, core, regs);
        let ran = user_ran(s, core, regs);
        match event {
            Event::SystemCall => { lemma_syscall_inv(ran, core); }
            Event::Fault => { lemma_fault_inv(ran, core); }
            Event::TimeUp => { lemma_preempt_inv(ran, core); }
            Event::Interrupt { endpoint } => { lemma_signal_inv(ran, endpoint as int, DEVICE_BIT); }
            Event::Nothing => {}
        }
    } else if let Event::Interrupt { endpoint } = event {
        lemma_signal_inv(s, endpoint as int, DEVICE_BIT);
    }
    lemma_schedule_inv(event_spec(s, core, regs, event), core);
}

/// Scheduling gives ready threads a core, and does nothing else to anyone but
/// the current thread.
pub proof fn lemma_schedule_integrity(s: Abs, core: int, v: int)
    requires
        s.inv(), 0 <= core < CORES, 0 <= v < THREADS, s.current[core] != Some(v as usize),
    ensures ({
        let s2 = schedule_spec(s, core);
        &&& s2.regs[v] == s.regs[v]
        &&& s2.states[v] == s.states[v]
                || s.states[v] is Ready && s2.states[v] == State::Running(core as usize)
    }),
{
    lemma_top(s.ready, LEVELS as int);
    if let Some(p) = top(s.ready, LEVELS as int) {
        assert(s.ready[p].contains(s.ready[p][0]));
    }
}

proof fn lemma_schedule_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < CORES,
    ensures schedule_spec(s, core).inv(),
{
    lemma_top(s.ready, LEVELS as int);
    if let Some(p) = top(s.ready, LEVELS as int) {
        match s.current[core] {
            None => { lemma_dispatch_inv(s, core, p); }
            Some(a) => {
                if s.priorities[a as int] < p {
                    lemma_preempt_inv(s, core);
                    lemma_dispatch_inv(preempt_spec(s, core), core, p);
                }
            }
        }
    }
}

proof fn lemma_fault_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures fault_spec(s, core).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = fault_spec(s, core);
    assert forall|i: int| 0 <= i < THREADS && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

pub open spec fn pending_spec(s: Abs, e: int, pending: u64) -> Abs {
    Abs { endpoints: s.endpoints.update(e, AbsEndpoint { pending, ..s.endpoints[e] }), ..s }
}

proof fn lemma_pending_inv(s: Abs, e: int, pending: u64)
    requires
        s.inv(), 0 <= e < ENDPOINTS,
        pending != 0 ==> s.endpoints[e].waiting.len() == 0 || !s.endpoints[e].receivers,
    ensures pending_spec(s, e, pending).inv(),
{
    let s2 = pending_spec(s, e, pending);
    assert forall|f: int| 0 <= f < ENDPOINTS implies
        (#[trigger] s2.endpoints[f]).waiting == s.endpoints[f].waiting
            && s2.endpoints[f].receivers == s.endpoints[f].receivers by {}
}

proof fn lemma_signal_inv(s: Abs, e: int, bits: u64)
    requires s.inv(), 0 <= e < ENDPOINTS,
    ensures signal_spec(s, e, bits).inv(),
{
    let ep = s.endpoints[e];
    if ep.waiting.len() > 0 && ep.receivers {
        lemma_arrive_inv(s, e, bits, NEWS_BADGE, 0, None);
    } else {
        lemma_pending_inv(s, e, ep.pending | bits);
    }
}

/// Changing a thread's registers, but not its mode, is harmless.
proof fn lemma_regs_inv(s: Abs, t: int, regs: Regs)
    requires s.inv(), 0 <= t < THREADS, user_mode(regs),
    ensures (Abs { regs: s.regs.update(t, regs), ..s }).inv(),
{
    let s2 = Abs { regs: s.regs.update(t, regs), ..s };
    assert forall|i: int| 0 <= i < THREADS implies user_mode(#[trigger] s2.regs[i]) by {
        assert(user_mode(s.regs[i]));
    }
}

proof fn lemma_result_inv(s: Abs, core: int, v: u64)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures result_spec(s, core, v).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(user_mode(s.regs[a]));
    lemma_regs_inv(s, a, with_result(s.regs[a], v));
}

proof fn lemma_message_inv(s: Abs, t: usize, msg: u64, badge: u64, gift: bool)
    requires s.inv(), t < THREADS,
    ensures message_spec(s, t, msg, badge, gift).inv(),
{
    assert(user_mode(s.regs[t as int]));
    lemma_regs_inv(s, t as int, with_message(s.regs[t as int], msg, badge, gift));
}

proof fn lemma_send_inv(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, s.current[core] is Some,
        may_send(s.caps[s.current[core].unwrap() as int], e, badge),
    ensures
        send_spec(s, core, e, badge, msg, pass, wait).inv(),
        s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers ==>
            send_spec(s, core, e, badge, msg, pass, wait).current == s.current,
{
    let ep = s.endpoints[e as int];
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, WOULD_BLOCK);
    let s1 = result_spec(s, core, OK);
    if ep.waiting.len() > 0 && ep.receivers {
        let a = s.current[core].unwrap() as int;
        assert(s.states[a] is Running);
        lemma_arrive_inv(s1, e as int, msg, badge, a, pass);
    } else if wait {
        lemma_block_inv(s1, core, e as int, State::BlockedSending {
            endpoint: e, badge, pass, reply: None, into: None,
        });
    }
}

proof fn lemma_receive_inv(s: Abs, core: int, e: usize, into: Option<usize>)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, s.current[core] is Some, slot_ok(into),
        may_receive(s.caps[s.current[core].unwrap() as int], e),
    ensures receive_spec(s, core, e, into).inv(),
{
    let ep = s.endpoints[e as int];
    let a = s.current[core].unwrap();
    lemma_result_inv(s, core, OK);
    let s1 = result_spec(s, core, OK);
    if ep.pending != 0 {
        lemma_message_inv(s1, a, ep.pending, NEWS_BADGE, false);
        lemma_pending_inv(message_spec(s1, a, ep.pending, NEWS_BADGE, false), e as int, 0);
    } else if ep.waiting.len() > 0 && !ep.receivers {
        let b = ep.waiting[0] as int;
        assert(ep.waiting.contains(ep.waiting[0]));
        assert(s.states[b] is BlockedSending);
        let from = s.states[b];
        let m = moved(s.caps, b, from->BlockedSending_pass, a as int, into);
        let (msg, badge) = (message(s.regs[b]), from->BlockedSending_badge);
        lemma_message_inv(s1, a, msg, badge, m is Some);
        let s2 = message_spec(s1, a, msg, badge, m is Some);
        lemma_transfer_inv(s2, b, from->BlockedSending_pass, a as int, into);
        lemma_release_inv(transfer_spec(s2, b, a as int, m), e as int);
    } else {
        lemma_block_inv(s1, core, e as int, State::BlockedReceiving { endpoint: e, into });
    }
}

proof fn lemma_call_inv(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, r: usize,
    into: Option<usize>)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, r < ENDPOINTS, s.current[core] is Some,
        slot_ok(into),
        may_send(s.caps[s.current[core].unwrap() as int], e, badge),
        may_receive(s.caps[s.current[core].unwrap() as int], r),
    ensures call_spec(s, core, e, badge, msg, pass, r, into).inv(),
{
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        lemma_send_inv(s, core, e, badge, msg, pass, true);
        lemma_sender_keeps_endpoints(s, core, e, badge, msg, pass);
        let sent = send_spec(s, core, e, badge, msg, pass, true);
        if reply_busy(sent, r as int) {
            lemma_result_inv(sent, core, REPLY_BUSY);
        } else {
            lemma_block_inv(sent, core, r as int, State::BlockedReceiving { endpoint: r, into });
        }
    } else {
        lemma_result_inv(s, core, OK);
        lemma_block_inv(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge, pass, reply: Some(r), into,
        });
    }
}

/// The calls that change capabilities or memory without sending anything.
proof fn lemma_memory_call_inv(s: Abs, core: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
            | Request::Revoke { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, NO_CAPABILITY);
    match request(s.regs[a]) {
        Request::Map { slot, address, write, live } => {
            lemma_result_inv(s, core, IN_USE);
            lemma_result_inv(s, core, CANNOT_MAP);
            if let Some(c) = cap_at(s.caps[a], slot) {
                let s2 = map_spec(s, core, slot, address, write, live);
                if s2.maps != s.maps {
                    let k = address as int / 4096 - WINDOW;
                    let page = user_page(c.object->Memory_frame, write);
                    lemma_place_inv(s, a, slot as int, c, k, page);
                    let placed = place_spec(s, a, slot as int, c, k, page);
                    lemma_result_inv(placed, core, OK);
                    assert(s2 =~= result_spec(placed, core, OK));
                }
            }
        }
        Request::Unmap { slot } => {
            lemma_result_inv(s, core, CANNOT_MAP);
            if let Some(c) = cap_at(s.caps[a], slot) {
                if c.mapped is Some {
                    lemma_replace_inv(result_spec(s, core, OK), a, slot as int,
                        Some(Cap { mapped: None, ..c }));
                }
            }
        }
        Request::Drop { slot } => {
            lemma_result_inv(s, core, IN_USE);
            if let Some(c) = cap_at(s.caps[a], slot) {
                if !c.own { lemma_replace_inv(result_spec(s, core, OK), a, slot as int, None); }
            }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c); }
        }
        _ => {}
    }
}

proof fn lemma_syscall_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures syscall_spec(s, core).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, BAD_CALL);
    match request(s.regs[a]) {
        Request::Send { slot, msg, wait, pass } => {
            lemma_rights(s.caps[a], slot);
            lemma_result_inv(s, core, IN_USE);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                lemma_send_inv(s, core, e, badge, msg, pass, wait);
            }
        }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(into)) {
                lemma_receive_inv(s, core, e, into);
            }
        }
        Request::Call { slot, msg, reply_slot, pass, into } => {
            lemma_rights(s.caps[a], slot);
            lemma_rights(s.caps[a], reply_slot);
            lemma_result_inv(s, core, IN_USE);
            if let (Some((e, badge)), Some(r), Some(into)) =
                (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                    into_spec(into)) {
                lemma_call_inv(s, core, e, badge, msg, pass, r, into);
            }
        }
        Request::Signal { slot } => {
            lemma_rights(s.caps[a], slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                lemma_signal_inv(result_spec(s, core, OK), e as int, bit_of(badge));
            }
        }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
        | Request::Revoke { .. } => { lemma_memory_call_inv(s, core); }
        Request::Yield => { lemma_preempt_inv(result_spec(s, core, OK), core); }
        Request::Acknowledge { .. } => {}
        Request::Unknown => {}
    }
}

proof fn lemma_start_inv(
    s: Abs, t: usize, regs: Regs, space: usize, caps: Seq<Option<Cap>>, priority: usize)
    requires
        s.inv(), t < THREADS, s.states[t as int] == State::Inactive,
        user_mode(regs), caps_ok(caps), priority < LEVELS, s.maps.contains_key(space as int),
        window_is_empty(s.maps[space as int]), fits(s.caps, t as int, caps),
        forall|i: int| 0 <= i < SLOTS ==> (#[trigger] s.caps[t as int][i]) is None,
    ensures start_spec(s, t, regs, space, caps, priority).inv(),
{
    let s2 = start_spec(s, t, regs, space, caps, priority);
    lemma_start_memory(s, t, regs, space, caps, priority);
    lemma_push(s.ready[priority as int], t);
    assert forall|p: int| 0 <= p < LEVELS implies !(#[trigger] s.ready[p]).contains(t) by {}
    assert forall|i: int| 0 <= i < THREADS && i != t implies #[trigger] s2.states[i] == s.states[i]
        && s2.caps[i] == s.caps[i] && s2.regs[i] == s.regs[i]
        && s2.priorities[i] == s.priorities[i] && s2.spaces[i] == s.spaces[i] by {}
}

proof fn lemma_start_memory(
    s: Abs, t: usize, regs: Regs, space: usize, caps: Seq<Option<Cap>>, priority: usize)
    requires
        s.inv(), t < THREADS, caps_ok(caps),
        window_is_empty(s.maps[space as int]), fits(s.caps, t as int, caps),
        forall|i: int| 0 <= i < SLOTS ==> (#[trigger] s.caps[t as int][i]) is None,
    ensures ({
        let s2 = start_spec(s, t, regs, space, caps, priority);
        memory_ok(s2.caps, s2.spaces, s2.maps)
    }),
{
    let s2 = start_spec(s, t, regs, space, caps, priority);
    assert forall|u: int| 0 <= u < THREADS && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] && s2.spaces[u] == s.spaces[u] by {}
    assert(s2.caps[t as int] == caps && s2.spaces[t as int] == space);
    assert forall|v: int, i: int, u: int, j: int|
        0 <= v < THREADS && 0 <= i < SLOTS && 0 <= u < THREADS && 0 <= j < SLOTS
            && !(v == u && i == j) implies
            coexist(#[trigger] s2.caps[v][i], s2.spaces[v], #[trigger] s2.caps[u][j], s2.spaces[u])
        by {
        if v == t {
            assert(fits_one(s.caps, t as int, caps, i));
            assert(fits_two(s.caps, t as int, caps, i, u, j));
        } else if u == t {
            assert(fits_one(s.caps, t as int, caps, j));
            assert(fits_two(s.caps, t as int, caps, j, v, i));
        } else {
            reveal(all_compatible);
            assert(coexist(s.caps[v][i], s.spaces[v], s.caps[u][j], s.spaces[u]));
        }
    }
    assert(all_compatible(s2.caps, s2.spaces)) by { reveal(all_compatible); }
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by {
        reveal(all_shown);
        assert forall|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some implies
            caps[i].unwrap().mapped is None by { assert(fits_one(s.caps, t as int, caps, i)); }
    }
    assert forall|u: int, k: int| 0 <= u < THREADS && 0 <= k < WINDOW_PAGES
        && #[trigger] s2.maps[s2.spaces[u] as int].contains_key(window_page(k)) implies
            is_backed(s2.caps, s2.spaces, s2.spaces[u], k) by {
        assert(u != t);
        let (v, j) = find_backing(s, u, k);
        assert(s.caps[v][j] is Some);
        assert(v != t);
        assert(backs(s2.caps, s2.spaces, s2.spaces[u], k, v, j));
    }
    assert(all_backed(s2.caps, s2.spaces, s2.maps)) by { reveal(all_backed); }
}

proof fn lemma_preempt_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures preempt_spec(s, core).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = preempt_spec(s, core);
    assert(s.priorities[a as int] < LEVELS);
    lemma_push(s.ready[s.priorities[a as int] as int], a);
    assert forall|i: int| 0 <= i < THREADS && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

proof fn lemma_dispatch_inv(s: Abs, core: int, p: int)
    requires
        s.inv(), 0 <= core < CORES, 0 <= p < LEVELS, s.current[core] is None,
        s.ready[p].len() > 0,
    ensures dispatch_spec(s, core, p).inv(),
{
    let t = s.ready[p][0];
    let s2 = dispatch_spec(s, core, p);
    assert(s.ready[p].contains(t));
    lemma_drop_first(s.ready[p]);
    assert forall|i: int| 0 <= i < THREADS && i != t implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

/// What `top` means: that level has someone, and the ones above have nobody.
proof fn lemma_top(ready: Seq<Seq<usize>>, n: int)
    requires 0 <= n <= ready.len(),
    ensures match top(ready, n) {
        Some(p) => 0 <= p < n && ready[p].len() > 0
            && forall|q: int| p < q < n ==> (#[trigger] ready[q]).len() == 0,
        None => forall|q: int| 0 <= q < n ==> (#[trigger] ready[q]).len() == 0,
    },
    decreases n,
{
    if n > 0 && ready[n - 1].len() == 0 { lemma_top(ready, n - 1); }
}

proof fn lemma_wake_inv(s: Abs, e: int)
    requires s.inv(), 0 <= e < ENDPOINTS, s.endpoints[e].waiting.len() > 0,
    ensures wake_spec(s, e).inv(),
{
    let b = s.endpoints[e].waiting[0];
    let s2 = wake_spec(s, e);
    assert(s.endpoints[e].waiting.contains(b));
    assert(s.priorities[b as int] < LEVELS);
    lemma_push(s.ready[s.priorities[b as int] as int], b);
    lemma_drop_first(s.endpoints[e].waiting);
    assert forall|i: int| 0 <= i < THREADS && i != b implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

proof fn lemma_release_inv(s: Abs, e: int)
    requires
        s.inv(), 0 <= e < ENDPOINTS, s.endpoints[e].waiting.len() > 0,
        !s.endpoints[e].receivers,
    ensures release_spec(s, e).inv(),
{
    let b = s.endpoints[e].waiting[0];
    assert(s.endpoints[e].waiting.contains(b));
    let s2 = release_spec(s, e);
    lemma_wake_inv(s, e);
    lemma_drop_first(s.endpoints[e].waiting);
    if let Some(r) = s.states[b as int]->BlockedSending_reply {
        let rest = s.endpoints[e].waiting.drop_first();
        let before = if r == e { rest } else { s.endpoints[r as int].waiting };
        lemma_push(before, b);
        lemma_nobody_waiting(s, r as int);
        assert forall|i: int| 0 <= i < THREADS && i != b implies
            #[trigger] s2.states[i] == s.states[i] by {}
        if r == e && rest.len() == 0 {
            assert forall|i: int| 0 <= i < THREADS && i != b implies
                !waits_on(#[trigger] s.states[i], e) by {
                assert(!rest.contains(i as usize));
            }
        }
    }
}

proof fn lemma_block_inv(s: Abs, core: int, e: int, state: State)
    requires
        s.inv(), 0 <= core < CORES, 0 <= e < ENDPOINTS, s.current[core] is Some,
        may_block(s, core, e, state),
    ensures block_spec(s, core, e, state).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = block_spec(s, core, e, state);
    lemma_push(s.endpoints[e].waiting, a);
    lemma_nobody_waiting(s, e);
    assert forall|i: int| 0 <= i < THREADS && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
    assert forall|f: int| 0 <= f < ENDPOINTS && f != e implies
        #[trigger] s2.endpoints[f] == s.endpoints[f] by {}
}

/// If an endpoint's queue is empty, nobody's state says they are in it.
proof fn lemma_nobody_waiting(s: Abs, e: int)
    requires s.inv(), 0 <= e < ENDPOINTS,
    ensures s.endpoints[e].waiting.len() == 0 ==> forall|t: int| 0 <= t < THREADS ==>
        !waits_on(#[trigger] s.states[t], e),
{
    assert forall|t: int| 0 <= t < THREADS && s.endpoints[e].waiting.len() == 0 implies
        !waits_on(#[trigger] s.states[t], e) by {
        assert(!s.endpoints[e].waiting.contains(t as usize));
    }
}

// --------------------------------------------------------- 7. Walkthrough

/// B waits, A sends 42 using a capability with badge 7, and passes on a copy
/// of that capability, but not the right to grant it. Never run: it checks that
/// the contracts above are strong enough to predict what happens.
pub fn walkthrough(tables: &'static mut PageTables, space: usize)
    -> (r: (u64, u64, Option<Cap>))
    requires
        old(tables).inv(), old(tables).has_window(space as int),
        window_is_empty(old(tables).maps@[space as int]),
    ensures
        r == (42u64, 7u64,
            Some(Cap {
                object: Object::Endpoint(2), send: true, receive: false, grant: false, own: false,
                badge: 7, mapped: None,
            })),
{
    let (a, b) = (0, 1);
    let object = Object::Endpoint(2);
    let sender = Cap {
        object, send: true, receive: false, grant: true, own: false, badge: 7, mapped: None,
    };
    let receiver = Cap {
        object, send: false, receive: true, grant: false, own: false, badge: 0, mapped: None,
    };
    let mut k = Kernel::new([false; ENDPOINTS], tables, space);
    proof { reveal_with_fuel(top, 5); }
    let mut caps = [None; SLOTS];
    caps[0] = Some(receiver);
    let _ = k.start(b, Context::starting_at(0), space, caps, 1);
    caps[0] = Some(sender);
    let _ = k.start(a, Context::starting_at(0), space, caps, 1);
    let ghost caps = k@.caps;
    assert(caps[a as int][0] == Some(sender) && caps[b as int][0] == Some(receiver));
    assert(may_send(caps[a as int], 2, 7) && may_receive(caps[b as int], 2));
    assert(k@.ready[1] =~= seq![b, a]);
    k.schedule(0);
    assert(k@.current[0] == Some(b) && k@.caps == caps);
    k.receive(0, 2, Some(3));
    assert(k@.endpoints[2].waiting =~= seq![b] && k@.caps == caps);
    assert(k@.ready[1] =~= seq![a]);
    k.schedule(0);
    assert(k@.current[0] == Some(a) && k@.caps == caps);
    let pass = Pass { slot: 0, send: true, receive: true, grant: false, whole: false };
    assert(k@.states[b as int] == State::BlockedReceiving { endpoint: 2, into: Some(3) });
    assert(k@.caps[b as int][3] is None);
    assert(share(sender, pass) is Some);
    k.send(0, 2, 7, 42, Some(pass), true);
    assert(message(k@.regs[b as int]) == 42 && badge(k@.regs[b as int]) == 7);
    assert(k@.caps[b as int] == k.threads@[b as int].caps@);
    assert(k@.caps[b as int][3] == Some(Cap { grant: false, ..sender }));
    (k.threads[b].ctx.message(), k.threads[b].ctx.badge(), k.threads[b].caps[3])
}

} // verus!
