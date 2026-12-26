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
pub const ENDPOINTS: usize = 8;
pub const SLOTS: usize = 8;  // capabilities per thread
pub const LEVELS: usize = 4; // priorities, 0 to 3; higher ones run first

/// The badge on messages that come from a device. No capability can have it.
pub const INTERRUPT_BADGE: u64 = 0xffff_ffff_ffff_ffff;

#[derive(Clone, Copy)]
pub enum Object {
    Endpoint(usize),
    Memory(u64),  // the physical address of a page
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
    pub badge: u64,   // tells the receiver who is sending
}

pub type Caps = [Option<Cap>; SLOTS];

/// What travels from a sender to a receiver.
#[derive(Clone, Copy)]
pub struct Mail {
    pub msg: u64,
    pub badge: u64,
    pub gift: Option<Cap>,  // a copy of one of the sender's capabilities
}

#[derive(Clone, Copy)]
pub enum State {
    Inactive,
    Ready,
    Running(usize),                                 // on which core
    /// With `reply`, it will wait there once its message is taken (a call).
    /// `into`: the slot for a capability that comes with what it receives.
    BlockedSending {
        endpoint: usize, badge: u64, gift: Option<Cap>,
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
    pub pending: bool,    // an interrupt that nobody has received yet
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

/// What a core must do after leaving the kernel's state.
pub struct Next {
    pub space: Option<usize>,      // continue in this address space, or else idle
    pub changed: bool,             // is it a different thread from before?
    pub interrupt: Option<usize>,  // a core that should look at who should run
    pub stopped: Option<usize>,    // a thread that was stopped for a fault
    pub rearm: Option<usize>,      // allow this endpoint's device to interrupt again
    pub mapped: bool,              // the page tables may have changed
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
    pub pending: bool,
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

/// If a slot allows reading a page, and also writing it if `write`: which one.
pub open spec fn memory_right(caps: Seq<Option<Cap>>, slot: u64, write: bool) -> Option<u64> {
    match cap_at(caps, slot) {
        Some(c) => match c.object {
            Object::Memory(frame) =>
                if c.receive && (write ==> c.send) { Some(frame) } else { None },
            _ => None,
        },
        None => None,
    }
}

/// The copy that a thread with these capabilities passes on: `Some(None)` if it
/// asks for nothing, and `None` if it asks for something it may not do.
pub open spec fn gift_spec(caps: Seq<Option<Cap>>, pass: Option<Pass>) -> Option<Option<Cap>> {
    match pass {
        None => Some(None),
        Some(p) => match cap_at(caps, p.slot) {
            Some(c) if c.grant => Some(Some(Cap {
                send: c.send && p.send,
                receive: c.receive && p.receive,
                grant: p.grant,
                ..c
            })),
            _ => None,
        },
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
    s.endpoints[r].pending
        || s.endpoints[r].waiting.len() > 0 && !s.endpoints[r].receivers
}

pub open spec fn interrupt_mail() -> Mail {
    Mail { msg: 0, badge: INTERRUPT_BADGE, gift: None }
}

/// A device interrupts. Its message goes to the first thread waiting to receive
/// on `e`, or else the endpoint remembers it.
pub open spec fn signal_spec(s: Abs, e: int) -> Abs {
    let ep = s.endpoints[e];
    if ep.waiting.len() > 0 && ep.receivers {
        arrive_spec(s, e, interrupt_mail())
    } else {
        Abs { endpoints: s.endpoints.update(e, AbsEndpoint { pending: true, ..ep }), ..s }
    }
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
            let s2 = wake_spec(s, e);
            Abs { regs: s2.regs.update(b as int, with_result(s2.regs[b as int], REPLY_BUSY)), ..s2 }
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
pub open spec fn message_spec(s: Abs, t: usize, mail: Mail, into: Option<usize>) -> Abs {
    let regs = with_message(
        s.regs[t as int], mail.msg, mail.badge, mail.gift is Some && into is Some);
    Abs { regs: s.regs.update(t as int, regs), ..s }
}

/// A thread's capabilities after it receives `mail`. It gets a capability only
/// if the sender passed one on, and the receiver has said where to put it.
pub open spec fn with_gift(
    caps: Seq<Option<Cap>>, mail: Mail, into: Option<usize>) -> Seq<Option<Cap>> {
    match (mail.gift, into) {
        (Some(c), Some(i)) => caps.update(i as int, Some(c)),
        _ => caps,
    }
}

pub open spec fn give_spec(s: Abs, t: usize, mail: Mail, into: Option<usize>) -> Abs {
    Abs { caps: s.caps.update(t as int, with_gift(s.caps[t as int], mail, into)), ..s }
}

/// The first thread waiting to receive on `e` gets this, and becomes ready.
pub open spec fn arrive_spec(s: Abs, e: int, mail: Mail) -> Abs {
    let b = s.endpoints[e].waiting[0];
    let into = s.states[b as int]->BlockedReceiving_into;
    give_spec(wake_spec(message_spec(s, b, mail, into), e), b, mail, into)
}

/// What a blocked sender is sending.
pub open spec fn mail_of(s: Abs, b: int) -> Mail {
    Mail {
        msg: message(s.regs[b]),
        badge: s.states[b]->BlockedSending_badge,
        gift: s.states[b]->BlockedSending_gift,
    }
}

pub open spec fn send_spec(s: Abs, core: int, e: usize, mail: Mail, wait: bool) -> Abs {
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        arrive_spec(result_spec(s, core, OK), e as int, mail)
    } else if wait {
        block_spec(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge: mail.badge, gift: mail.gift, reply: None, into: None,
        })
    } else {
        result_spec(s, core, WOULD_BLOCK)
    }
}

/// Send to `e`, then wait on `r`, with no moment in between when a reply could
/// find nobody waiting.
pub open spec fn call_spec(
    s: Abs, core: int, e: usize, mail: Mail, r: usize, into: Option<usize>) -> Abs {
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        let sent = send_spec(s, core, e, mail, true);
        if reply_busy(sent, r as int) {
            result_spec(sent, core, REPLY_BUSY)
        } else {
            block_spec(sent, core, r as int, State::BlockedReceiving { endpoint: r, into })
        }
    } else {
        block_spec(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge: mail.badge, gift: mail.gift, reply: Some(r), into,
        })
    }
}

pub open spec fn receive_spec(s: Abs, core: int, e: usize, into: Option<usize>) -> Abs {
    let a = s.current[core].unwrap();
    let ep = s.endpoints[e as int];
    if ep.pending {
        let s = message_spec(result_spec(s, core, OK), a, interrupt_mail(), into);
        Abs { endpoints: s.endpoints.update(e as int, AbsEndpoint { pending: false, ..ep }), ..s }
    } else if ep.waiting.len() > 0 && !ep.receivers {
        let mail = mail_of(s, ep.waiting[0] as int);
        let received = message_spec(result_spec(s, core, OK), a, mail, into);
        release_spec(give_spec(received, a, mail, into), e as int)
    } else {
        block_spec(result_spec(s, core, OK), core, e as int,
            State::BlockedReceiving { endpoint: e, into })
    }
}

/// Make a page visible to all threads in the caller's address space.
pub open spec fn map_spec(s: Abs, core: int, frame: u64, address: u64, write: bool) -> Abs {
    let space = s.spaces[s.current[core].unwrap() as int] as int;
    let n = address as int / 4096;
    let page = user_page(frame, write);
    if address % 4096 == 0 && WINDOW <= n < WINDOW + WINDOW_PAGES
        && allowed(page, s.fixed.kernel_lo, s.fixed.kernel_hi)
        && !s.maps[space].contains_key(n) {
        Abs { maps: s.maps.insert(space, s.maps[space].insert(n, page)), ..result_spec(s, core, OK) }
    } else {
        result_spec(s, core, CANNOT_MAP)
    }
}

/// What `svc` does, whatever the thread put in its registers.
pub open spec fn syscall_spec(s: Abs, core: int) -> Abs {
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Send { slot, msg, wait, pass } =>
            match (send_right(s.caps[a], slot), gift_spec(s.caps[a], pass)) {
                (Some((e, badge)), Some(gift)) =>
                    send_spec(s, core, e, Mail { msg, badge, gift }, wait),
                _ => result_spec(s, core, NO_CAPABILITY),
            },
        Request::Receive { slot, into } => match (receive_right(s.caps[a], slot), into_spec(into)) {
            (Some(e), Some(into)) => receive_spec(s, core, e, into),
            _ => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Yield => preempt_spec(result_spec(s, core, OK), core),
        Request::Call { slot, msg, reply_slot, pass, into } =>
            match (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                gift_spec(s.caps[a], pass), into_spec(into)) {
                (Some((e, badge)), Some(r), Some(gift), Some(into)) =>
                    call_spec(s, core, e, Mail { msg, badge, gift }, r, into),
                _ => result_spec(s, core, NO_CAPABILITY),
            },
        // Whoever may receive a device's messages may also acknowledge them.
        Request::Acknowledge { slot } => match receive_right(s.caps[a], slot) {
            Some(_) => result_spec(s, core, OK),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Map { slot, address, write } => match memory_right(s.caps[a], slot, write) {
            Some(frame) => map_spec(s, core, frame, address, write),
            None => result_spec(s, core, NO_CAPABILITY),
        },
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
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int),
            _ => s,
        }
    } else {
        let s = user_ran(s, core, regs);
        match event {
            Event::SystemCall => syscall_spec(s, core),
            Event::Fault => fault_spec(s, core),
            Event::TimeUp => preempt_spec(s, core),
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int),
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
    &&& c.object matches Object::Endpoint(e) ==> e < ENDPOINTS
    &&& c.badge != INTERRUPT_BADGE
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

/// Do these capabilities allow using this page, also for writing if `write`?
pub open spec fn may_access(caps: Seq<Option<Cap>>, frame: u64, write: bool) -> bool {
    exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().object == Object::Memory(frame) && caps[i].unwrap().receive
        && (write ==> caps[i].unwrap().send)
}

/// What the numbers of slots give access to, the capabilities allow.
proof fn lemma_rights(caps: Seq<Option<Cap>>, slot: u64)
    requires caps_ok(caps),
    ensures
        send_right(caps, slot) matches Some((e, badge)) ==>
            e < ENDPOINTS && may_send(caps, e, badge),
        receive_right(caps, slot) matches Some(e) ==> e < ENDPOINTS && may_receive(caps, e),
        forall|write: bool| #[trigger] memory_right(caps, slot, write) is Some ==>
            may_access(caps, memory_right(caps, slot, write).unwrap(), write),
{
    if slot < SLOTS { assert(caps[slot as int] == cap_at(caps, slot)); }
}

/// Is `c` a copy of `d`, perhaps with fewer rights?
pub open spec fn weaker(c: Cap, d: Cap) -> bool {
    &&& c.object == d.object && c.badge == d.badge
    &&& c.send ==> d.send
    &&& c.receive ==> d.receive
    &&& c.grant ==> d.grant
}

/// Do these capabilities allow passing on `gift`?
pub open spec fn may_give(caps: Seq<Option<Cap>>, gift: Option<Cap>) -> bool {
    gift is Some ==> exists|i: int| 0 <= i < SLOTS && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().grant && weaker(gift.unwrap(), caps[i].unwrap())
}

/// Do these capabilities allow sending all this to `e`?
pub open spec fn may_mail(caps: Seq<Option<Cap>>, e: usize, mail: Mail) -> bool {
    may_send(caps, e, mail.badge) && may_give(caps, mail.gift)
}

pub open spec fn slot_ok(into: Option<usize>) -> bool {
    into is Some ==> into.unwrap() < SLOTS
}

pub open spec fn may_wait_for_reply(caps: Seq<Option<Cap>>, reply: Option<usize>) -> bool {
    reply is Some ==> reply.unwrap() < ENDPOINTS && may_receive(caps, reply.unwrap())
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
        &&& forall|e: int| 0 <= e < ENDPOINTS && (#[trigger] self.endpoints[e]).pending ==>
                self.endpoints[e].waiting.len() == 0 || !self.endpoints[e].receivers
        // Whoever waits is allowed to, and waits in the endpoint's direction.
        &&& forall|t: int| 0 <= t < THREADS ==> match #[trigger] self.states[t] {
                State::BlockedSending { endpoint, badge, gift, reply, into } =>
                    endpoint < ENDPOINTS && slot_ok(into)
                    && !self.endpoints[endpoint as int].receivers
                    && may_send(self.caps[t], endpoint, badge)
                    && may_give(self.caps[t], gift)
                    && may_wait_for_reply(self.caps[t], reply),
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
pub proof fn theorem_isolation(s: Abs, core: int, t: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some,
        0 <= t < THREADS, t != s.current[core].unwrap(),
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
                || after.states[t] == State::Ready && exists|mail: Mail|
                    #[trigger] may_mail(s.caps[a], endpoint, mail)
                    && mail.msg == message(s.regs[a])
                    && after.regs[t] == with_message(s.regs[t], mail.msg, mail.badge,
                        mail.gift is Some && into is Some)
                    && after.caps[t] == with_gift(s.caps[t], mail, into),
            // It was waiting to send: only a permitted receiver can take the
            // message. Then it continues, or waits for its reply as it asked.
            State::BlockedSending { endpoint, reply, into, .. } => untouched
                || after.caps[t] == s.caps[t]
                && may_receive(s.caps[a], endpoint) && match after.states[t] {
                    State::Ready => after.regs[t] == s.regs[t] || reply is Some
                        && after.regs[t] == with_result(s.regs[t], REPLY_BUSY),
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
        Request::Send { slot, msg, pass, .. } => {
            lemma_isolation_send(s, core, slot, msg, pass);
        }
        Request::Call { slot, msg, pass, .. } => {
            lemma_isolation_send(s, core, slot, msg, pass);
        }
        Request::Receive { slot, .. } => {
            lemma_rights(s.caps[a], slot);
            if let Some(e) = receive_right(s.caps[a], slot) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 { assert(ep.waiting.contains(ep.waiting[0])); }
            }
        }
        _ => {}
    }
}

/// The first half of a send or a call: whom it can wake.
proof fn lemma_isolation_send(s: Abs, core: int, slot: u64, msg: u64, pass: Option<Pass>)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let caps = s.caps[s.current[core].unwrap() as int];
        match (send_right(caps, slot), gift_spec(caps, pass)) {
            (Some((e, badge)), Some(gift)) => {
                let ep = s.endpoints[e as int];
                &&& may_mail(caps, e, Mail { msg, badge, gift })
                &&& ep.waiting.len() > 0 && ep.receivers ==> ep.waiting[0] < THREADS
                    && s.states[ep.waiting[0] as int] is BlockedReceiving
                    && s.states[ep.waiting[0] as int]->BlockedReceiving_endpoint == e
            },
            _ => true,
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_gift(s.caps[a], pass);
    lemma_rights(s.caps[a], slot);
    if let Some((e, _)) = send_right(s.caps[a], slot) {
        let ep = s.endpoints[e as int];
        if ep.waiting.len() > 0 { assert(ep.waiting.contains(ep.waiting[0])); }
    }
}

/// A gift is always a weaker copy of something that the giver may pass on.
proof fn lemma_gift(caps: Seq<Option<Cap>>, pass: Option<Pass>)
    ensures gift_spec(caps, pass) is Some ==> may_give(caps, gift_spec(caps, pass).unwrap()),
{
    if let Some(p) = pass {
        if let Some(c) = cap_at(caps, p.slot) {
            assert(caps[p.slot as int] == Some(c));
        }
    }
}

/// Could thread `t` be given capability `c` now? Some thread `x` must have it,
/// be allowed to pass it on, and be allowed to send to `t`.
pub open spec fn may_be_given(s: Abs, t: int, c: Cap) -> bool {
    exists|x: int, e: usize, b: u64| 0 <= x < THREADS
        && #[trigger] may_send(s.caps[x], e, b) && may_receive(s.caps[t], e)
        && may_give(s.caps[x], Some(c))
}

/// AUTHORITY SPREADS ONLY WITH PERMISSION. After a system call, every slot of
/// every thread is as it was, or holds something that its owner was allowed to
/// pass on. Address spaces and priorities never change.
pub proof fn theorem_authority_needs_permission(s: Abs, core: int, t: int, i: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, 0 <= t < THREADS, 0 <= i < SLOTS,
    ensures ({
        let after = syscall_spec(s, core);
        &&& after.spaces == s.spaces && after.priorities == s.priorities
        &&& after.caps[t][i] == s.caps[t][i]
                || after.caps[t][i] is Some && may_be_given(s, t, after.caps[t][i].unwrap())
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    if after.caps[t][i] != s.caps[t][i] {
        let c = after.caps[t][i].unwrap();
        if t != a {
            // It was waiting to receive, and `a` sent it something.
            theorem_isolation(s, core, t);
            let e = s.states[t]->BlockedReceiving_endpoint;
            let into = s.states[t]->BlockedReceiving_into;
            let mail = choose|mail: Mail| #[trigger] may_mail(s.caps[a], e, mail)
                && after.caps[t] == with_gift(s.caps[t], mail, into);
            assert(mail.gift == Some(c));
            assert(may_send(s.caps[a], e, mail.badge) && may_receive(s.caps[t], e));
        } else {
            // It received something from a thread that was waiting to send.
            lemma_own_gift(s, core, i);
        }
    }
}

/// MEMORY NEEDS CAPABILITIES. After a system call, every page of every address
/// space is as it was, or it is in the caller's, and the caller has a capability
/// for exactly this use of it.
pub proof fn theorem_memory_needs_capabilities(s: Abs, core: int, r: int, n: int)
    requires s.inv(), 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let (before, after) = (s.maps[r], syscall_spec(s, core).maps[r]);
        &&& syscall_spec(s, core).maps.dom() =~= s.maps.dom()
        &&& before.contains_key(n) ==> after.contains_key(n) && after[n] == before[n]
        &&& after.contains_key(n) && !before.contains_key(n) ==>
                r == s.spaces[a] && may_access(s.caps[a], after[n].frame, after[n].perms.write)
                && after[n] == user_page(after[n].frame, after[n].perms.write)
                && allowed(after[n], s.fixed.kernel_lo, s.fixed.kernel_hi)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    assert(s.maps.contains_key(s.spaces[a] as int));
    if let Request::Map { slot, .. } = request(s.regs[a]) { lemma_rights(s.caps[a], slot); }
}

/// If a system call changes its caller's capabilities, then it was a receive,
/// and somebody was waiting to send that capability.
proof fn lemma_own_gift(s: Abs, core: int, i: int)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, 0 <= i < SLOTS,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let now = syscall_spec(s, core).caps[a][i];
        now == s.caps[a][i] || now is Some && may_be_given(s, a, now.unwrap())
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Send { slot, msg, pass, .. } => {
            lemma_isolation_send(s, core, slot, msg, pass);
        }
        Request::Call { slot, msg, pass, .. } => {
            lemma_isolation_send(s, core, slot, msg, pass);
        }
        Request::Receive { slot, .. } => {
            lemma_rights(s.caps[a], slot);
            if let Some(e) = receive_right(s.caps[a], slot) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 && !ep.receivers {
                    let b = ep.waiting[0];
                    assert(ep.waiting.contains(b));
                    assert(s.states[b as int] is BlockedSending);
                    let mail = mail_of(s, b as int);
                    assert(may_receive(s.caps[a], e));
                    assert(may_send(s.caps[b as int], e, mail.badge));
                    assert(may_give(s.caps[b as int], mail.gift));
                }
            }
        }
        _ => {}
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
    ensures syscall_spec(s, core).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Send { slot, .. } => { lemma_rights(s.caps[a], slot); }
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
        _ => {}
    }
}

/// NO LOST INTERRUPTS. An interrupt's message reaches a waiting thread at once,
/// or else the next thread that receives on that endpoint.
pub proof fn theorem_interrupt_is_not_lost(s: Abs, e: usize, core: int, into: Option<usize>)
    requires s.inv(), e < ENDPOINTS, 0 <= core < CORES, s.current[core] is Some,
    ensures ({
        let after = signal_spec(s, e as int);
        let ep = s.endpoints[e as int];
        if ep.waiting.len() > 0 && ep.receivers {
            let t = ep.waiting[0] as int;
            after.states[t] == State::Ready && badge(after.regs[t]) == INTERRUPT_BADGE
        } else {
            badge(receive_spec(after, core, e, into).regs[s.current[core].unwrap() as int])
                == INTERRUPT_BADGE
        }
    }),
{
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 { assert(ep.waiting.contains(ep.waiting[0])); }
    let a = s.current[core].unwrap() as int;
    assert(user_mode(s.regs[a]));
}

/// NO FORGED INTERRUPTS. No thread can send a message with that badge.
pub proof fn theorem_interrupts_are_genuine(s: Abs, t: int, e: usize)
    requires s.inv(), 0 <= t < THREADS,
    ensures !may_send(s.caps[t], e, INTERRUPT_BADGE),
{
    assert(caps_ok(s.caps[t]));
}

/// NO LOST REPLIES. Once a server has taken a caller's message, a reply that
/// the server sends without waiting always reaches the caller, provided that
/// nobody else is using the reply endpoint.
pub proof fn theorem_reply_is_not_lost(
    s: Abs, core: int, e: usize, into: Option<usize>, r: usize, reply: Mail)
    requires
        s.inv(), 0 <= core < CORES, s.current[core] is Some, e < ENDPOINTS, r < ENDPOINTS,
        e != r, s.endpoints[r as int].waiting.len() == 0, !s.endpoints[r as int].pending,
        !s.endpoints[e as int].pending,
        // The first thread in the server's queue is making a call.
        s.endpoints[e as int].waiting.len() > 0, !s.endpoints[e as int].receivers,
        s.states[s.endpoints[e as int].waiting[0] as int] is BlockedSending,
        s.states[s.endpoints[e as int].waiting[0] as int]->BlockedSending_reply == Some(r),
    ensures ({
        let caller = s.endpoints[e as int].waiting[0] as int;
        let served = receive_spec(s, core, e, into);
        let after = send_spec(served, core, r, reply, false);
        &&& after.states[caller] == State::Ready
        &&& message(after.regs[caller]) == reply.msg
    }),
{
    let ep = s.endpoints[e as int];
    let caller = ep.waiting[0];
    assert(ep.waiting.contains(caller));
    assert(s.states[caller as int] is BlockedSending);
    let served = receive_spec(s, core, e, into);
    let a = s.current[core].unwrap();
    assert(a != caller);
    let mail = mail_of(s, caller as int);
    let taken = give_spec(message_spec(result_spec(s, core, OK), a, mail, into), a, mail, into);
    assert(served == release_spec(taken, e as int));
    assert(taken.endpoints == s.endpoints && taken.states == s.states);
    assert(!reply_busy(taken, r as int));
    assert(served.endpoints[r as int].waiting =~= seq![caller]);
    assert(served.endpoints[r as int].receivers);
    // The server is still running, so its reply finds the caller waiting.
    assert(served.current[core] == Some(a));
    let after = send_spec(served, core, r, reply, false);
    assert(message(after.regs[caller as int]) == reply.msg);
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

pub fn set_cap(ts: &mut [Thread; THREADS], t: usize, slot: usize, cap: Cap)
    requires t < THREADS, slot < SLOTS,
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].caps@ == old(ts)@[t as int].caps@.update(slot as int, Some(cap)),
        final(ts)@[t as int].ctx == old(ts)@[t as int].ctx,
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
{
    ts[t].caps[slot] = Some(cap);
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
        requires old(tables).inv(), old(tables).has_window(space as int),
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
                && !k@.endpoints[e].pending && k@.endpoints[e].device == devices[e],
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
                Self::quiet(devices[6]), Self::quiet(devices[7]),
            ],
            current: [None; CORES],
            tables,
        };
        proof { k.tables.lemma_roots(space as int); }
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
            e.waiting.items@.len() == 0, !e.pending, e.device == device,
            forall|ts: Seq<Thread>| #[trigger] e.waiting.wf(ts),
    {
        Endpoint { waiting: Queue::empty(), receivers: false, device, pending: false }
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
                    &&& !next.mapped ==> after.maps == old(self)@.maps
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
        let mut mapped = false;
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
                        mapped = matches!(self.threads[t].ctx.request(), Request::Map { .. });
                        self.syscall(core);
                    }
                    Event::Fault => {
                        self.fault(core);
                        stopped = Some(t);
                    }
                    Event::TimeUp => self.preempt(core),
                    Event::Interrupt { endpoint } => self.signal(endpoint),
                    Event::Nothing => {}
                }
            }
            None => {
                if let Event::Interrupt { endpoint } = event { self.signal(endpoint); }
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
                    mapped, finished,
                })
            }
            None => {
                Some(Next {
                    space: None, changed: true, interrupt, stopped, rearm, mapped, finished,
                })
            }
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

    /// A device that uses endpoint `e` interrupts.
    fn signal(&mut self, e: usize)
        requires old(self).inv(), e < ENDPOINTS,
        ensures final(self).inv(), final(self)@ == signal_spec(old(self)@, e as int),
    {
        match self.first_waiter(e) {
            Some(_) if self.endpoints[e].receivers => {
                self.arrive(e, Mail { msg: 0, badge: INTERRUPT_BADGE, gift: None });
            }
            _ => self.set_pending(e, true),
        }
        assert(self@ =~= signal_spec(old(self)@, e as int));
    }

    fn set_pending(&mut self, e: usize, pending: bool)
        requires
            old(self).inv(), e < ENDPOINTS,
            pending ==> old(self)@.endpoints[e as int].waiting.len() == 0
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

    /// Make an inactive thread ready to run.
    pub fn start(&mut self, t: usize, ctx: Context, space: usize, caps: Caps, priority: usize)
        requires
            old(self).inv(), t < THREADS, old(self)@.states[t as int] == State::Inactive,
            user_mode(ctx@), caps_ok(caps@), priority < LEVELS,
            old(self).tables.has_window(space as int),
        ensures
            final(self).inv(),
            *final(self).tables == *old(self).tables,
            final(self)@ == start_spec(old(self)@, t, ctx@, space, caps@, priority),
    {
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
            Request::Send { slot, msg, wait, pass } => {
                match (self.send_right(a, slot), self.gift(a, pass)) {
                    (Some((e, badge)), Some(gift)) =>
                        self.send(core, e, Mail { msg, badge, gift }, wait),
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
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
                    self.gift(a, pass), check_slot(into)) {
                    (Some((e, badge)), Some(r), Some(gift), Some(into)) =>
                        self.call(core, e, Mail { msg, badge, gift }, r, into),
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
            Request::Acknowledge { slot } => match self.receive_right(a, slot) {
                Some(_) => self.finish(core, OK),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Map { slot, address, write } => match self.memory_right(a, slot, write) {
                Some(frame) => self.map(core, frame, address, write),
                None => self.finish(core, NO_CAPABILITY),
            },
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

    fn memory_right(&self, t: usize, slot: u64, write: bool) -> (r: Option<u64>)
        requires self.inv(), t < THREADS,
        ensures r == memory_right(self@.caps[t as int], slot, write),
    {
        match self.lookup(t, slot) {
            Some(Cap { object: Object::Memory(frame), send, receive, .. }) =>
                if receive && (!write || send) { Some(frame) } else { None },
            _ => None,
        }
    }

    /// Map a page for the thread on `core`, which may use it like this.
    fn map(&mut self, core: usize, frame: u64, address: u64, write: bool)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            final(self)@ == map_spec(old(self)@, core as int, frame, address, write),
    {
        let a = self.current[core].unwrap();
        let space = self.threads[a].space;
        proof {
            reveal(tables_ok);
            assert(self@.spaces[a as int] == space);
        }
        let n = address / 4096;
        let sensible = address % 4096 == 0 && WINDOW <= n && n < WINDOW + WINDOW_PAGES
            && frame % 4096 == 0 && frame < 0x1_0000_0000_0000
            && (frame + 4096 <= self.tables.kernel_lo || self.tables.kernel_hi <= frame);
        if !sensible {
            self.finish(core, CANNOT_MAP);
            return;
        }
        let page = Mapping { frame, perms: Perms { user: true, write, exec: false, device: false } };
        let ok = self.tables.map_in_window(space, (n - WINDOW) as usize, page);
        proof {
            assert(self.threads@ == old(self).threads@);
            assert(self@.spaces == old(self)@.spaces);
            lemma_map_inv(old(self)@, self@);
        }
        self.finish(core, if ok { OK } else { CANNOT_MAP });
        assert(self@ =~= map_spec(old(self)@, core as int, frame, address, write));
    }

    /// The copy of a capability that thread `t` wants to pass on, if it may.
    fn gift(&self, t: usize, pass: Option<Pass>) -> (g: Option<Option<Cap>>)
        requires self.inv(), t < THREADS,
        ensures
            g == gift_spec(self@.caps[t as int], pass),
            g is Some ==> may_give(self@.caps[t as int], g.unwrap()),
    {
        proof { lemma_gift(self@.caps[t as int], pass); }
        let Some(p) = pass else { return Some(None); };
        match self.lookup(t, p.slot) {
            Some(c) if c.grant => Some(Some(Cap {
                object: c.object,
                send: c.send && p.send,
                receive: c.receive && p.receive,
                grant: p.grant,
                badge: c.badge,
            })),
            _ => None,
        }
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

    fn deliver(&mut self, t: usize, mail: Mail, into: Option<usize>)
        requires old(self).inv(), t < THREADS,
        ensures final(self).inv(), final(self)@ == message_spec(old(self)@, t, mail, into),
    {
        let gift = mail.gift.is_some() && into.is_some();
        set_message(&mut self.threads, t, mail.msg, mail.badge, gift);
        assert(self@ =~= message_spec(old(self)@, t, mail, into));
    }

    /// Put the capability that came with `mail`, if any, where `t` wants it.
    fn give(&mut self, t: usize, mail: Mail, into: Option<usize>)
        requires
            old(self).inv(), t < THREADS, can_run(old(self)@.states[t as int]),
            slot_ok(into), mail_ok(mail),
        ensures final(self).inv(), final(self)@ == give_spec(old(self)@, t, mail, into),
    {
        if let (Some(c), Some(i)) = (mail.gift, into) {
            set_cap(&mut self.threads, t, i, c);
        }
        assert(self@ =~= give_spec(old(self)@, t, mail, into));
        proof { lemma_give_inv(old(self)@, t, mail, into); }
    }

    /// The first thread waiting to receive on `e` gets this.
    fn arrive(&mut self, e: usize, mail: Mail)
        requires
            old(self).inv(), e < ENDPOINTS, old(self)@.endpoints[e as int].waiting.len() > 0,
            old(self)@.endpoints[e as int].receivers, mail_ok(mail),
        ensures final(self).inv(), final(self)@ == arrive_spec(old(self)@, e as int, mail),
    {
        let b = self.first_waiter(e).unwrap();
        assert(self@.states[b as int] is BlockedReceiving);
        let into = match self.threads[b].state {
            State::BlockedReceiving { into, .. } => into,
            _ => None,  // proved impossible
        };
        self.deliver(b, mail, into);
        self.wake(e);
        // Only now: while it waits, it must keep the capability it waits with.
        self.give(b, mail, into);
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
        self.endpoints[r].pending || first.is_some() && !self.endpoints[r].receivers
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
        let busy = self.endpoints[r].pending || !self.endpoints[r].receivers
            && !self.endpoints[r].waiting.is_empty(Ghost(self.threads@));
        if busy {
            set_state(&mut self.threads, b, State::Ready);
            set_result(&mut self.threads, b, REPLY_BUSY);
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

    fn call(&mut self, core: usize, e: usize, mail: Mail, r: usize, into: Option<usize>)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS, r < ENDPOINTS, slot_ok(into),
            old(self)@.current[core as int] is Some,
            may_mail(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e, mail),
            may_receive(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], r),
        ensures
            final(self).inv(),
            final(self)@ == call_spec(old(self)@, core as int, e, mail, r, into),
    {
        let receiver = self.first_waiter(e);
        if receiver.is_some() && self.endpoints[e].receivers {
            self.send(core, e, mail, true);
            proof { lemma_sender_keeps_caps(old(self)@, core as int, e, mail); }
            if self.is_reply_busy(r) {
                self.finish(core, REPLY_BUSY);
            } else {
                self.block(core, r, State::BlockedReceiving { endpoint: r, into });
            }
        } else {
            self.finish(core, OK);
            self.block(core, e, State::BlockedSending {
                endpoint: e, badge: mail.badge, gift: mail.gift, reply: Some(r), into,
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

    fn send(&mut self, core: usize, e: usize, mail: Mail, wait: bool)
        requires
            old(self).inv(), core < CORES, e < ENDPOINTS,
            old(self)@.current[core as int] is Some,
            may_mail(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e, mail),
        ensures
            final(self).inv(),
            final(self)@ == send_spec(old(self)@, core as int, e, mail, wait),
    {
        proof { lemma_mail_ok(self@, self@.current[core as int].unwrap() as int, e, mail); }
        match self.first_waiter(e) {
            Some(_) if self.endpoints[e].receivers => {
                self.finish(core, OK);
                self.arrive(e, mail);
            }
            _ => {
                if wait {
                    self.finish(core, OK);
                    self.block(core, e, State::BlockedSending {
                        endpoint: e, badge: mail.badge, gift: mail.gift, reply: None, into: None,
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
        if self.endpoints[e].pending {
            self.finish(core, OK);
            self.deliver(a, Mail { msg: 0, badge: INTERRUPT_BADGE, gift: None }, into);
            self.set_pending(e, false);
            assert(self@ =~= receive_spec(old(self)@, core as int, e, into));
            return;
        }
        match self.first_waiter(e) {
            Some(b) if !self.endpoints[e].receivers => {
                let msg = self.threads[b].ctx.message();
                assert(self@.states[b as int] is BlockedSending);
                let (badge, gift) = match self.threads[b].state {
                    State::BlockedSending { badge, gift, .. } => (badge, gift),
                    _ => (0, None),  // proved impossible
                };
                let mail = Mail { msg, badge, gift };
                proof { lemma_mail_ok(self@, b as int, e, mail); }
                self.finish(core, OK);
                self.deliver(a, mail, into);
                self.give(a, mail, into);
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

/// Does this carry a capability that a thread can have, if any?
pub open spec fn mail_ok(mail: Mail) -> bool {
    mail.gift is Some ==> cap_ok(mail.gift.unwrap())
}

proof fn lemma_mail_ok(s: Abs, t: int, e: usize, mail: Mail)
    requires s.inv(), 0 <= t < THREADS, may_mail(s.caps[t], e, mail),
    ensures mail_ok(mail),
{
    assert(caps_ok(s.caps[t]));
}

/// Mapping a page does not affect anything else.
proof fn lemma_map_inv(s: Abs, s2: Abs)
    requires s.inv(), s2 == (Abs { maps: s2.maps, ..s }), s2.maps.dom() =~= s.maps.dom(),
    ensures s2.inv(),
{
    assert forall|t: int| 0 <= t < THREADS implies
        s2.maps.contains_key(#[trigger] s2.spaces[t] as int) by {
        assert(s.maps.contains_key(s.spaces[t] as int));
    }
}

/// Receiving a capability is harmless, once the thread is not waiting.
proof fn lemma_give_inv(s: Abs, t: usize, mail: Mail, into: Option<usize>)
    requires s.inv(), t < THREADS, can_run(s.states[t as int]), slot_ok(into), mail_ok(mail),
    ensures give_spec(s, t, mail, into).inv(),
{
    let s2 = give_spec(s, t, mail, into);
    assert(caps_ok(s.caps[t as int]));
    assert forall|i: int| 0 <= i < THREADS implies caps_ok(#[trigger] s2.caps[i]) by {
        assert(caps_ok(s.caps[i]));
    }
}

proof fn lemma_arrive_inv(s: Abs, e: int, mail: Mail)
    requires
        s.inv(), 0 <= e < ENDPOINTS, s.endpoints[e].waiting.len() > 0, s.endpoints[e].receivers,
        mail_ok(mail),
    ensures arrive_spec(s, e, mail).inv(), arrive_spec(s, e, mail).current == s.current,
{
    let b = s.endpoints[e].waiting[0];
    assert(s.endpoints[e].waiting.contains(b));
    assert(s.states[b as int] is BlockedReceiving);
    let into = s.states[b as int]->BlockedReceiving_into;
    lemma_message_inv(s, b, mail, into);
    lemma_wake_inv(message_spec(s, b, mail, into), e);
    lemma_give_inv(wake_spec(message_spec(s, b, mail, into), e), b, mail, into);
}

/// Only the receiver's capabilities change when a message arrives.
proof fn lemma_sender_keeps_caps(s: Abs, core: int, e: usize, mail: Mail)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, s.current[core] is Some,
        s.endpoints[e as int].waiting.len() > 0, s.endpoints[e as int].receivers,
    ensures ({
        let a = s.current[core].unwrap() as int;
        send_spec(s, core, e, mail, true).caps[a] == s.caps[a]
    }),
{
    let b = s.endpoints[e as int].waiting[0];
    assert(s.endpoints[e as int].waiting.contains(b));
    assert(s.states[b as int] is BlockedReceiving);
}

/// May the current thread go to sleep on endpoint `e` in this state?
pub open spec fn may_block(s: Abs, core: int, e: int, state: State) -> bool {
    let caps = s.caps[s.current[core].unwrap() as int];
    &&& s.endpoints[e].waiting.len() == 0
            || s.endpoints[e].receivers == (state is BlockedReceiving)
    &&& state is BlockedReceiving ==> !s.endpoints[e].pending
    &&& match state {
        State::BlockedSending { endpoint, badge, gift, reply, into } =>
            endpoint == e && may_send(caps, endpoint, badge) && may_give(caps, gift)
                && may_wait_for_reply(caps, reply) && slot_ok(into),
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
            Event::Interrupt { endpoint } => { lemma_signal_inv(ran, endpoint as int); }
            Event::Nothing => {}
        }
    } else if let Event::Interrupt { endpoint } = event {
        lemma_signal_inv(s, endpoint as int);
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

pub open spec fn pending_spec(s: Abs, e: int, pending: bool) -> Abs {
    Abs { endpoints: s.endpoints.update(e, AbsEndpoint { pending, ..s.endpoints[e] }), ..s }
}

proof fn lemma_pending_inv(s: Abs, e: int, pending: bool)
    requires
        s.inv(), 0 <= e < ENDPOINTS,
        pending ==> s.endpoints[e].waiting.len() == 0 || !s.endpoints[e].receivers,
    ensures pending_spec(s, e, pending).inv(),
{
    let s2 = pending_spec(s, e, pending);
    assert forall|f: int| 0 <= f < ENDPOINTS implies
        (#[trigger] s2.endpoints[f]).waiting == s.endpoints[f].waiting
            && s2.endpoints[f].receivers == s.endpoints[f].receivers by {}
}

proof fn lemma_signal_inv(s: Abs, e: int)
    requires s.inv(), 0 <= e < ENDPOINTS,
    ensures signal_spec(s, e).inv(),
{
    let ep = s.endpoints[e];
    if ep.waiting.len() > 0 && ep.receivers {
        lemma_arrive_inv(s, e, interrupt_mail());
    } else {
        lemma_pending_inv(s, e, true);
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

proof fn lemma_message_inv(s: Abs, t: usize, mail: Mail, into: Option<usize>)
    requires s.inv(), t < THREADS,
    ensures message_spec(s, t, mail, into).inv(),
{
    assert(user_mode(s.regs[t as int]));
    lemma_regs_inv(s, t as int, message_spec(s, t, mail, into).regs[t as int]);
}

proof fn lemma_send_inv(s: Abs, core: int, e: usize, mail: Mail, wait: bool)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, s.current[core] is Some,
        may_mail(s.caps[s.current[core].unwrap() as int], e, mail),
    ensures
        send_spec(s, core, e, mail, wait).inv(),
        s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers ==>
            send_spec(s, core, e, mail, wait).current == s.current,
{
    let ep = s.endpoints[e as int];
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, WOULD_BLOCK);
    let s1 = result_spec(s, core, OK);
    if ep.waiting.len() > 0 && ep.receivers {
        lemma_mail_ok(s, s.current[core].unwrap() as int, e, mail);
        lemma_arrive_inv(s1, e as int, mail);
    } else if wait {
        lemma_block_inv(s1, core, e as int, State::BlockedSending {
            endpoint: e, badge: mail.badge, gift: mail.gift, reply: None, into: None,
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
    if ep.pending {
        lemma_message_inv(s1, a, interrupt_mail(), into);
        lemma_pending_inv(message_spec(s1, a, interrupt_mail(), into), e as int, false);
    } else if ep.waiting.len() > 0 && !ep.receivers {
        let b = ep.waiting[0] as int;
        assert(ep.waiting.contains(ep.waiting[0]));
        assert(s.states[b] is BlockedSending);
        let mail = mail_of(s, b);
        lemma_mail_ok(s, b, e, mail);
        lemma_message_inv(s1, a, mail, into);
        let s2 = message_spec(s1, a, mail, into);
        lemma_give_inv(s2, a, mail, into);
        lemma_release_inv(give_spec(s2, a, mail, into), e as int);
    } else {
        lemma_block_inv(s1, core, e as int, State::BlockedReceiving { endpoint: e, into });
    }
}

proof fn lemma_call_inv(
    s: Abs, core: int, e: usize, mail: Mail, r: usize, into: Option<usize>)
    requires
        s.inv(), 0 <= core < CORES, e < ENDPOINTS, r < ENDPOINTS, s.current[core] is Some,
        slot_ok(into),
        may_mail(s.caps[s.current[core].unwrap() as int], e, mail),
        may_receive(s.caps[s.current[core].unwrap() as int], r),
    ensures call_spec(s, core, e, mail, r, into).inv(),
{
    let ep = s.endpoints[e as int];
    if ep.waiting.len() > 0 && ep.receivers {
        lemma_send_inv(s, core, e, mail, true);
        lemma_sender_keeps_caps(s, core, e, mail);
        let sent = send_spec(s, core, e, mail, true);
        if reply_busy(sent, r as int) {
            lemma_result_inv(sent, core, REPLY_BUSY);
        } else {
            lemma_block_inv(sent, core, r as int, State::BlockedReceiving { endpoint: r, into });
        }
    } else {
        lemma_result_inv(s, core, OK);
        lemma_block_inv(result_spec(s, core, OK), core, e as int, State::BlockedSending {
            endpoint: e, badge: mail.badge, gift: mail.gift, reply: Some(r), into,
        });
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
            lemma_gift(s.caps[a], pass);
            lemma_rights(s.caps[a], slot);
            if let (Some((e, badge)), Some(gift)) =
                (send_right(s.caps[a], slot), gift_spec(s.caps[a], pass)) {
                lemma_send_inv(s, core, e, Mail { msg, badge, gift }, wait);
            }
        }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(into)) {
                lemma_receive_inv(s, core, e, into);
            }
        }
        Request::Call { slot, msg, reply_slot, pass, into } => {
            lemma_gift(s.caps[a], pass);
            lemma_rights(s.caps[a], slot);
            lemma_rights(s.caps[a], reply_slot);
            if let (Some((e, badge)), Some(r), Some(gift), Some(into)) =
                (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                    gift_spec(s.caps[a], pass), into_spec(into)) {
                lemma_call_inv(s, core, e, Mail { msg, badge, gift }, r, into);
            }
        }
        Request::Map { slot, address, write } => {
            if let Some(frame) = memory_right(s.caps[a], slot, write) {
                let s1 = result_spec(s, core, OK);
                let s2 = map_spec(s, core, frame, address, write);
                lemma_result_inv(s, core, CANNOT_MAP);
                assert(s.maps.contains_key(s.spaces[a] as int));
                if s2.maps != s.maps { lemma_map_inv(s1, s2); }
            }
        }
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
    ensures start_spec(s, t, regs, space, caps, priority).inv(),
{
    let s2 = start_spec(s, t, regs, space, caps, priority);
    lemma_push(s.ready[priority as int], t);
    assert forall|p: int| 0 <= p < LEVELS implies !(#[trigger] s.ready[p]).contains(t) by {}
    assert forall|i: int| 0 <= i < THREADS && i != t implies #[trigger] s2.states[i] == s.states[i]
        && s2.caps[i] == s.caps[i] && s2.regs[i] == s.regs[i]
        && s2.priorities[i] == s.priorities[i] && s2.spaces[i] == s.spaces[i] by {}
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
    requires old(tables).inv(), old(tables).has_window(space as int),
    ensures
        r == (42u64, 7u64,
            Some(Cap { object: Object::Endpoint(2), send: true, receive: false, grant: false, badge: 7 })),
{
    let (a, b) = (0, 1);
    let sender = Cap { object: Object::Endpoint(2), send: true, receive: false, grant: true, badge: 7 };
    let receiver = Cap { object: Object::Endpoint(2), send: false, receive: true, grant: false, badge: 0 };
    let mut k = Kernel::new([false; ENDPOINTS], tables, space);
    proof { reveal_with_fuel(top, 5); }
    let mut caps = [None; SLOTS];
    caps[0] = Some(receiver);
    k.start(b, Context::starting_at(0), space, caps, 1);
    caps[0] = Some(sender);
    k.start(a, Context::starting_at(0), space, caps, 1);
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
    let pass = Pass { slot: 0, send: true, receive: true, grant: false };
    let gift = k.gift(a, Some(pass)).unwrap();
    k.send(0, 2, Mail { msg: 42, badge: 7, gift }, true);
    assert(message(k@.regs[b as int]) == 42 && badge(k@.regs[b as int]) == 7);
    assert(k@.caps[b as int][3] == gift);
    (k.threads[b].ctx.message(), k.threads[b].ctx.badge(), k.threads[b].caps[3])
}

} // verus!
