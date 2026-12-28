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
use crate::space::*;
use crate::captable::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use crate::spaces::*;
use vstd::prelude::*;

verus! {

broadcast use group_sizes;

// ---------------------------------------------------------------- 1. Data

/// A thread's last slot. If that allows sending somewhere, then the kernel sends a
/// signal there when the thread ends, however that happens.
pub const LAST_WORDS: usize = 15;
pub const LEVELS: usize = 4; // priorities, 0 to 3; higher ones run first

/// The part of each address space where its programs can map memory at run time,
/// as page numbers: from 1 GB up to 128 TB. What a program has at boot is below.
pub const WINDOW: u64 = 0x4_0000;
pub const WINDOW_PAGES: u64 = 0x8_0000_0000 - WINDOW;

/// The badge on messages that say only that something happened, not from a `send`.
/// The message is a set of bits that says who signalled. No capability can have
/// this badge.
pub const NEWS_BADGE: u64 = 0xffff_ffff_ffff_ffff;
/// The endpoint's device has interrupted. The other bits are for threads.
pub const DEVICE_BIT: u64 = 0x8000_0000_0000_0000;

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
#[verifier::ext_equal]
pub enum Kind {
    /// Control over these threads, and over their address spaces.
    Threads,
    /// Endpoints that nobody can use yet: see `opened`.
    Endpoints,
    /// Slots for capabilities, for threads that do not have any yet: see `equip_spec`.
    Slots,
}

/// How many of them there are.
pub open spec fn all_of(k: Kind) -> int {
    match k { Kind::Threads => threads(), Kind::Endpoints => endpoints(), Kind::Slots => slots() }
}

#[derive(Clone, Copy)]
pub enum Object {
    Endpoint(usize),
    /// So many pages, from this physical address. If they are `live`, some can
    /// read them while another writes to them. If not, whoever reads them knows
    /// that they are not changing: see `compatible`.
    Memory { frame: u64, pages: u64, live: bool },
    /// So many of these things, from number `first`. Only one capability for each
    /// exists: it can move, and be split, but not be copied. System calls say which of
    /// them they mean: see `pick`.
    Range { of: Kind, first: usize, count: usize },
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
    pub mapped: Option<At>,  // for memory: what it is being used for
}

/// What memory is being used for. In the meantime, its holder can do little else
/// with it.
#[derive(Clone, Copy)]
pub enum At {
    /// It is visible in the holder's window, from this page. With `code`, it can
    /// be executed.
    Window { page: u64, code: bool },
    /// This address space has its page tables there.
    Tables { space: usize },
}

pub type Caps = [Option<Cap>; BOOT_SLOTS];

/// So many slots of a program that is there from the start get capabilities at boot.
pub const BOOT_SLOTS: usize = 16;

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
        /// The slot that allows it to receive the reply.
        reply_slot: u64,
    },
    BlockedReceiving { endpoint: usize, into: Option<usize> },
    Faulted,                                        // it did something illegal
}

pub struct Thread {
    pub ctx: Context,         // registers, while it is not running
    pub state: State,
    pub space: usize,         // its address space
    pub priority: usize,
    pub stopping: bool,       // it has to stop when its core next enters the kernel
    pub credit: usize,        // how often it may still go on at once when it gets a message
    pub next: Option<usize>,  // its neighbours in whichever queue holds it
    pub prev: Option<usize>,
}

pub struct Queue {
    pub head: Option<usize>,
    pub tail: Option<usize>,
    pub items: Ghost<Seq<usize>>,  // proof-only: the queue as a plain sequence
}

pub struct Endpoint {
    pub waiting: Queue,
    pub receivers: bool,  // are the waiters receivers, or senders?
    pub pending: u64,     // who has signalled, that nobody has heard about yet
}

/// Memory for the tables of the kernel.
pub struct Tables {
    pub threads: &'static mut [Thread],
    pub endpoints: &'static mut [Endpoint],
    pub cells: &'static mut [Option<Cap>],  // from here: one for each slot
    pub holders: &'static mut [usize],
    pub next: &'static mut [usize],
    pub prev: &'static mut [usize],
    pub segments: &'static mut [Segment],  // one for each thread
    /// One for each endpoint and then for each page of memory, from address 0.
    pub closing: &'static mut [bool],
    pub current: &'static mut [Option<usize>],  // one for each core
    pub guests: &'static mut [usize],  // one for each thread
}

impl Tables {
    /// Their sizes decide how many threads and endpoints there are, and how many cores.
    pub open spec fn fit(self) -> bool {
        &&& self.threads@.len() == threads() && self.endpoints@.len() == endpoints()
        &&& self.cells@.len() == slots() && self.holders@.len() == slots()
        &&& self.next@.len() == slots() && self.prev@.len() == slots()
        &&& self.segments@.len() == threads() && self.closing@.len() >= endpoints()
        &&& self.current@.len() == cores() && self.guests@.len() == threads()
    }
}

pub struct Kernel {
    pub threads: &'static mut [Thread],
    pub ready: [Queue; LEVELS],  // one per priority
    pub endpoints: &'static mut [Endpoint],
    pub guests: &'static mut [usize],  // how many each address space has: see `guests_in`
    pub current: &'static mut [Option<usize>],  // what each core runs
    /// The endpoints that devices send their interrupts to. This never changes.
    pub devices: &'static [usize],
    pub spaces: Spaces,
    pub table: CapTable,  // the slots of all threads
    pub closing: &'static mut [bool],  // for every endpoint, and every page of memory
}

/// What the kernel needs from the unverified code.
pub trait Machine {
    /// Access to physical memory that is to hold page tables. Its contents do not
    /// matter. Nobody else can access it, until `strip` gives it back.
    fn table_memory(&self, frame: u64, pages: u64) -> (r: &'static mut [[u64; 512]])
        requires
            0 < pages, frame % 4096 == 0, frame + pages * 4096 <= 0x1_0000_0000_0000,
        ensures r@.len() == pages;

    /// Make all cores' MMUs notice how the page tables have changed.
    fn update_mmu(&self, change: MmuChange);

    /// From now on, this address space has its page tables at `root`, or has none. If a
    /// device uses it, make the IOMMU notice.
    fn load_tables(&self, space: usize, root: Option<u64>);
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
    Added { code: bool },  // pages were only added, perhaps with instructions
    /// Address spaces with these numbers may have lost pages, or their page tables, and no
    /// others. MMUs may remember those, so they must forget them.
    Removed(Lost),
}

/// Address spaces from number `from` up to but not including `to`.
#[derive(Clone, Copy)]
pub struct Lost { pub from: usize, pub to: usize }

impl Lost {
    pub open spec fn has(self, r: int) -> bool { self.from <= r < self.to }

    /// Have all the others kept what they had?
    pub open spec fn covers(
        self, a: Map<int, IMap<int, Mapping>>, b: Map<int, IMap<int, Mapping>>) -> bool {
        &&& a.dom() =~= b.dom()
        &&& forall|r: int| !self.has(r) ==> #[trigger] b[r] == a[r]
    }

    fn nothing() -> (l: Lost)
        ensures forall|r: int| !l.has(r),
    {
        Lost { from: 0, to: 0 }
    }

    fn one(x: usize) -> (l: Lost)
        requires x < usize::MAX,
        ensures forall|r: int| l.has(r) <==> r == x,
    {
        Lost { from: x, to: x + 1 }
    }

    /// The same, and this one, and perhaps some that lie between.
    fn and(self, x: usize) -> (l: Lost)
        requires x < usize::MAX,
        ensures l.has(x as int), forall|r: int| self.has(r) ==> l.has(r),
    {
        if self.from >= self.to { return Self::one(x); }
        Lost {
            from: if x < self.from { x } else { self.from },
            to: if x >= self.to { x + 1 } else { self.to },
        }
    }

    fn change(self) -> (m: MmuChange)
        ensures match m {
            MmuChange::Nothing => forall|r: int| !self.has(r),
            MmuChange::Removed(lost) => lost == self,
            _ => false,
        },
    {
        if self.from >= self.to { MmuChange::Nothing } else { MmuChange::Removed(self) }
    }
}

/// Did thread `t`, which is running, get told to stop?
#[verifier::opaque]
pub open spec fn must_halt(before: Abs, after: Abs, t: int) -> bool {
    0 <= t < threads() && after.states[t] is Running && after.stopping[t] && !before.stopping[t]
}

/// If the current thread's system call stops one that is running: on which core.
pub open spec fn halt_spec(s: Abs, core: int) -> Option<usize> {
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Stop { thread } => match thread_right(s.caps[a], thread) {
            Some(t) => match s.states[t as int] { State::Running(c) => Some(c), _ => None },
            None => None,
        },
        _ => None,
    }
}

/// If the current thread's system call can change where an address space has its page
/// tables: which one.
pub open spec fn moved_spec(s: Abs, core: int) -> Option<usize> {
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Furnish { thread, .. } | Request::Strip { thread, .. } =>
            whom(s, a, Some(thread)),
        _ => None,
    }
}

/// What an event asks for, besides changing the kernel's state. See `Next`.
struct Effects {
    stopped: Option<usize>,
    rearm: Option<usize>,
    mmu: MmuChange,
    halt: Option<usize>,
    moved: Option<usize>,
    luck: Ghost<Luck>,
}

/// What a core must do after leaving the kernel's state.
pub struct Next {
    pub space: Option<usize>,      // continue in this address space, or else idle
    pub thread: Option<usize>,     // and this is the thread
    pub root: Option<u64>,         // where its page tables are, if it has any
    pub changed: bool,             // is it a different thread from before?
    pub interrupt: Option<usize>,  // a core that should look at who should run
    pub halt: Option<usize>,       // a core that should look, as its thread has to stop
    pub stopped: Option<usize>,    // a thread that was stopped for a fault
    pub rearm: Option<usize>,      // allow this endpoint's device to interrupt again
    pub mmu: MmuChange,            // what all cores' MMUs have to notice
    /// This address space got other page tables, or lost them: where they are now. If a
    /// device uses it, then the IOMMU has to know.
    pub tables: Option<(usize, Option<u64>)>,
    pub luck: Ghost<Luck>,         // proof-only: see `Luck`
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
    /// Which slots each thread really has. The others are always empty.
    pub segments: Seq<Segment>,
    pub priorities: Seq<usize>,
    pub stopping: Seq<bool>,
    /// How often each may still get in front of others: see `wake_spec`.
    pub credits: Seq<usize>,
    pub ready: Seq<Seq<usize>>,
    pub endpoints: Seq<AbsEndpoint>,
    pub devices: Seq<usize>,  // the endpoints that devices use
    pub current: Seq<Option<usize>>,
    /// Which objects are being taken back: see `is_closing`.
    pub closing: Seq<bool>,
    /// Every address space: page number -> what is mapped there.
    pub maps: Map<int, IMap<int, Mapping>>,
    /// Where each address space has its page tables, if it has any.
    pub homes: Seq<Option<Home>>,
    pub fixed: Fixed,
}

/// Where the kernel is in physical memory.
pub ghost struct Fixed {
    pub kernel_lo: int,
    pub kernel_hi: int,
}

#[verifier::ext_equal]
/// Could an interrupt of the device that uses endpoint `e` wake somebody up?
pub open spec fn waits_for_device(s: Abs, e: usize) -> bool {
    e < endpoints() && s.endpoints[e as int].waiting.len() > 0 && s.endpoints[e as int].receivers
}

pub struct AbsEndpoint {
    pub waiting: Seq<usize>,
    pub receivers: bool,
    pub pending: u64,
}

/// The capability in a slot, if the number makes sense and the slot is full.
pub open spec fn cap_at(caps: Seq<Option<Cap>>, slot: u64) -> Option<Cap> {
    if slot < slots() { caps[slot as int] } else { None }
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

/// If a slot allows controlling a thread: which one.
pub open spec fn thread_right(caps: Seq<Option<Cap>>, who: u64) -> Option<usize> {
    let (slot, index) = pick(who);
    match cap_at(caps, slot) {
        Some(c) => match c.object {
            Object::Range { of: Kind::Threads, first, count } =>
                if c.own && index < count { Some((first + index) as usize) } else { None },
            _ => None,
        },
        None => None,
    }
}

/// How a system call names a thread: the slot is in the lower half of the register, and
/// which of the threads there in the upper half, from 0.
pub open spec fn pick(who: u64) -> (u64, u64) { (who % 0x1_0000_0000, who / 0x1_0000_0000) }

pub open spec fn has_thread(o: Object, t: usize) -> bool {
    o matches Object::Range { of: Kind::Threads, first, count } && first <= t < first + count
}

/// Is this a range of spare endpoints that contains `e`?
pub open spec fn has_endpoint(o: Object, e: usize) -> bool {
    o matches Object::Range { of: Kind::Endpoints, first, count } && first <= e < first + count
}

/// Do these ranges have nothing in common?
pub open spec fn disjoint_ranges(f: usize, p: usize, g: usize, q: usize) -> bool {
    f + p <= g || g + q <= f
}

/// Only then can another thread change its slots or page tables, or start it.
pub open spec fn is_off(state: State) -> bool {
    state is Inactive || state is Faulted
}

/// Whose slots a call is about: the caller's, or those of a thread it controls.
pub open spec fn whom(s: Abs, a: int, target: Option<u64>) -> Option<usize> {
    match target {
        None => Some(a as usize),
        Some(slot) => match thread_right(s.caps[a], slot) {
            Some(t) => if is_off(s.states[t as int]) { Some(t) } else { None },
            None => None,
        },
    }
}

/// Have these two pieces of memory nothing in common?
pub open spec fn apart(f: u64, p: u64, g: u64, q: u64) -> bool {
    f + p * 4096 <= g || g + q * 4096 <= f
}

pub open spec fn size(o: Object) -> int {
    match o {
        Object::Memory { pages, .. } => pages as int,
        Object::Range { count, .. } => count as int,
        _ => 0,
    }
}

/// Is this page part of that object?
pub open spec fn covers(o: Object, frame: u64) -> bool {
    o matches Object::Memory { frame: f, pages, .. }
        && f <= frame < f + pages * 4096 && (frame - f) % 4096 == 0
}

/// THE SHARING RULE. Can these two capabilities exist at the same time? A page
/// never has more than one writer. And unless it is live, nobody else can read
/// it while it has one. A thread is controlled by at most one other. (Endpoints
/// have no such rule: they can have many senders.)
pub open spec fn compatible(c: Cap, d: Cap) -> bool {
    match (c.object, d.object) {
        (Object::Memory { frame: f, pages: p, live },
            Object::Memory { frame: g, pages: q, live: l }) => apart(f, p, g, q) || {
            &&& f == g && p == q && live == l
            &&& !(c.own && d.own)
            &&& !(c.send && d.send)
            &&& live || !(c.send && d.receive) && !(d.send && c.receive)
        },
        (Object::Range { of: k, first: f, count: p }, Object::Range { of: l, first: g, count: q }) =>
            k != l || disjoint_ranges(f, p, g, q),
        (Object::Endpoint(e), Object::Range { .. }) => !has_endpoint(d.object, e),
        (Object::Range { .. }, Object::Endpoint(e)) => !has_endpoint(c.object, e),
        (Object::Endpoint(e), Object::Endpoint(f)) => e != f || !(c.own && d.own),
        _ => true,
    }
}

/// Passing on `c`: what its holder keeps, and what the other thread gets. `None`
/// if that is not possible (now).
///
/// The badge on a copy is that of `c`, unless the owner of the endpoint wants another one.
///
/// Lending a page that is not live works like borrowing in Rust. While somebody
/// can write, its owner has no access at all. While somebody can read, its owner
/// can only read. The page must not be mapped in a way that this forbids.
pub open spec fn share(c: Cap, p: Pass) -> Option<(Option<Cap>, Cap)> {
    let copy = Cap { grant: p.grant, own: false, mapped: None, ..c };
    if !c.grant { None } else {
        match c.object {
            Object::Endpoint(_) => if p.whole || p.badge is Some && !may_choose_badge(c, p.badge.unwrap()) {
                None
            } else {
                Some((Some(c), Cap {
                    send: c.send && p.send, receive: c.receive && p.receive,
                    badge: match p.badge { Some(b) => b, None => c.badge }, ..copy
                }))
            },
            Object::Range { .. } => if p.whole { Some((None, c)) } else { None },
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

/// Owners decide about badges. So servers can tell their clients apart, and no client can
/// pretend to be another. (Nobody can have the badge that is for news.)
pub open spec fn may_choose_badge(c: Cap, badge: u64) -> bool { c.own && badge != NEWS_BADGE }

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

/// What our specification does not decide about a system call, because it depends on how
/// the kernel stores things.
pub ghost struct Luck {
    /// If page tables had to grow, could they?
    pub room: bool,
    /// Which copies were taken back in this call, one after the other.
    pub order: Seq<(int, int)>,
}

/// For calls that this does not matter for.
fn no_luck() -> (r: Ghost<Luck>)
    ensures r@ == (Luck { room: true, order: Seq::empty() }),
{
    Ghost(Luck { room: true, order: Seq::empty() })
}

/// The place of an object in `closing`.
pub open spec fn mark_of(o: Object) -> int {
    match o {
        Object::Endpoint(e) => e as int,
        Object::Memory { frame, .. } => endpoints() + frame as int / 4096,
        Object::Range { .. } => 0,
    }
}

/// Is somebody taking this back, in several steps? In the meantime, nobody can pass it on.
/// So it has fewer and fewer copies: see `theorem_closing`.
pub open spec fn is_closing(s: Abs, o: Object) -> bool {
    !(o is Range) && (mark_of(o) < s.closing.len() ==> s.closing[mark_of(o)])
}

pub open spec fn marked(s: Abs, o: Object, closing: bool) -> Abs {
    if !(o is Range) && mark_of(o) < s.closing.len() {
        Abs { closing: s.closing.update(mark_of(o), closing), ..s }
    } else { s }
}

/// Is it a server that waits for requests, or takes one? All that it gets with them is the right to answer, or to use
/// some other endpoint. If others could put memory into its slots, then nothing would fit there any more, as only
/// endpoints are replaced: one client could stop a server for all others. (Memory comes with answers, and from
/// whoever controls a thread.)
pub open spec fn is_serving(s: Abs, b: int) -> bool { !is_off(s.states[b]) && s.regs[b].x[7] == RECEIVE }

/// What moves when a message from `a` reaches `b`. Nothing, unless `a` passes on
/// something that it (still) can, and `b` has a slot for it. That must not hold
/// a page or a thread, which would be lost.
pub open spec fn moved(
    s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>)
    -> Option<Move> {
    match (pass, into) {
        (Some(p), Some(i)) => match cap_at(s.caps[a], p.slot) {
            // Even the owner cannot make copies while it takes them back.
            Some(c) => if is_closing(s, c.object) && !(p.whole && c.own) { None }
            else { match share(c, p) {
                Some((left, new)) =>
                    if s.caps[b][i as int] is Some
                        && !(s.caps[b][i as int].unwrap().object is Endpoint)
                        || !(new.object is Endpoint) && is_serving(s, b) { None }
                    else { Some(Move { from: p.slot as usize, to: i, left, new }) },
                None => None,
            } },
            None => None,
        },
        _ => None,
    }
}

/// A slot of a thread with these slots, for a capability that it may get.
pub open spec fn into_spec(seg: Segment, into: Option<u64>) -> Option<Option<usize>> {
    match into {
        None => Some(None),
        Some(i) => if i < seg.count { Some(Some(i as usize)) } else { None },
    }
}

/// The same for a thread that may not exist.
pub open spec fn into_of(s: Abs, who: Option<usize>, into: Option<u64>) -> Option<Option<usize>> {
    match who { Some(t) => into_spec(s.segments[t as int], into), None => None }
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

/// So often in a row, a thread can go on at once when it gets a message.
pub const CREDIT: usize = 1000;

/// To the front of the queue for its priority.
pub open spec fn enqueue_first(s: Abs, t: usize) -> Seq<Seq<usize>> {
    let p = s.priorities[t as int] as int;
    s.ready.update(p, seq![t] + s.ready[p])
}

/// The first thread that waits at endpoint `e` can go on: at once, before others with the same priority. Otherwise,
/// whoever asks servers for something would have to wait for all others after each answer. But this costs credit,
/// and without that, it goes to the end like everybody else. (It does not get more time either: see `Turns` in turns.rs
/// and `enter` in main.rs.)
pub open spec fn wake_spec(s: Abs, e: int) -> Abs {
    let b = s.endpoints[e].waiting[0];
    let credit = s.credits[b as int];
    Abs {
        states: s.states.update(b as int, State::Ready),
        endpoints: s.endpoints.update(e, AbsEndpoint {
            waiting: s.endpoints[e].waiting.drop_first(), ..s.endpoints[e]
        }),
        ready: if credit > 0 { enqueue_first(s, b) } else { enqueue(s, b) },
        credits: s.credits.update(b as int, if credit > 0 { (credit - 1) as usize } else { CREDIT }),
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
        // Without the right to receive there, it learns nothing about that endpoint.
        Some(r) => if receive_right(s.caps[b as int], s.states[b as int]->BlockedSending_reply_slot)
            != Some(r) {
            fail_spec(wake_spec(s, e), b as int, REVOKED)
        } else if reply_busy(popped, r as int) {
            fail_spec(wake_spec(s, e), b as int, REPLY_BUSY)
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
    let m = moved(s, a, pass, b as int, s.states[b as int]->BlockedReceiving_into);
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
            endpoint: e, badge, pass, reply: None, into: None, reply_slot: 0,
        })
    } else {
        result_spec(s, core, WOULD_BLOCK)
    }
}

/// Send to `e`, then wait on `r`, with no moment in between when a reply could
/// find nobody waiting.
pub open spec fn call_spec(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, r: usize,
    reply_slot: u64, into: Option<usize>) -> Abs {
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
            endpoint: e, badge, pass, reply: Some(r), into, reply_slot,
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
        let m = moved(s, b, s.states[b]->BlockedSending_pass, a as int, into);
        let received = message_spec(result_spec(s, core, OK), a,
            message(s.regs[b]), s.states[b]->BlockedSending_badge, m is Some);
        release_spec(transfer_spec(received, b, a as int, m), e as int)
    } else {
        block_spec(result_spec(s, core, OK), core, e as int,
            State::BlockedReceiving { endpoint: e, into })
    }
}

/// Where `c` begins in its holder's window, if it is there.
pub open spec fn place(c: Cap) -> Option<u64> {
    match c.mapped { Some(At::Window { page, .. }) => Some(page), _ => None }
}

/// Is what begins at this physical address the registers of a device?
pub open spec fn is_registers(frame: int) -> bool { frame < ram() }

/// Is this only memory, or only registers?
pub open spec fn is_one_kind(frame: int, pages: int) -> bool {
    is_registers(frame) ==> frame + pages * 4096 <= ram()
}

/// What the page tables have to say if `c` is mapped from this page of the window.
pub open spec fn range_for(c: Cap, page: int, code: bool) -> Range {
    Range {
        start: (WINDOW + page) as u64, pages: size(c.object) as u64,
        frame: c.object->Memory_frame,
        perms: Perms {
            user: true, write: c.send, exec: code,
            device: is_registers(c.object->Memory_frame as int),
        },
    }
}

/// The same for how it is mapped now.
pub open spec fn range_of(c: Cap) -> Range {
    range_for(c, c.mapped.unwrap()->Window_page as int, c.mapped.unwrap()->Window_code)
}

/// Is this memory entirely outside the kernel?
pub open spec fn is_outside(s: Abs, frame: int, pages: int) -> bool {
    frame + pages * 4096 <= s.fixed.kernel_lo || s.fixed.kernel_hi <= frame
}

/// Put `new` in a slot. If the capability that was there is for a page that is
/// mapped, unmap it.
pub open spec fn replace_spec(s: Abs, t: int, i: int, new: Option<Cap>) -> Abs {
    let space = s.spaces[t] as int;
    Abs {
        caps: s.caps.update(t, s.caps[t].update(i, new)),
        maps: match place(s.caps[t][i].unwrap()) {
            Some(_) => s.maps.insert(space, without_range(
                s.maps[space], range_of(s.caps[t][i].unwrap()))),
            None => s.maps,
        },
        ..s
    }
}

/// Do large pages fit, if memory from this frame is mapped at page `n`? A large piece of
/// memory has to go where they do. Then no request takes long, and there is always such a
/// place: there are far more addresses than memory.
pub open spec fn is_good_place(frame: int, pages: int, n: int) -> bool {
    &&& pages >= 0x200 ==> n % 0x200 == frame / 4096 % 0x200         // of 2 MB
    &&& pages >= 0x10_0000 ==> n % 0x4_0000 == frame / 4096 % 0x4_0000  // of 1 GB
}

/// Make a page visible in the address space of thread `t`, which has it in this
/// slot.
///
/// The caller has to know how the page is shared. So nobody can take a page that
/// changes under their feet for one that cannot. Code must never change. The registers of
/// devices do change, so capabilities for them have to be live.
pub open spec fn map_spec(
    s: Abs, core: int, t: int, slot: u64, address: u64, write: bool, live: bool, exec: bool, luck: Luck) -> Abs
{
    let space = s.spaces[t] as int;
    let n = address as int / 4096;
    match cap_at(s.caps[t], slot) {
        Some(c) => match c.object {
            Object::Memory { frame, pages, live: l } => {
                if !c.receive || c.send != write || l != live || c.mapped is Some
                    || exec && (write || live) {
                    result_spec(s, core, IN_USE)
                } else if address % 4096 == 0 && WINDOW <= n
                    && n + pages <= WINDOW + WINDOW_PAGES
                    && is_good_place(frame as int, pages as int, n)
                    && is_outside(s, frame as int, pages as int)
                    && is_one_kind(frame as int, pages as int)
                    && (is_registers(frame as int) ==> live)
                    && is_free(s.maps[space], range_for(c, n - WINDOW, exec))
                    // If they have to grow, is there room in the page tables?
                    && s.homes[space] is Some && luck.room {
                    result_spec(place_spec(s, t, slot as int, c, n - WINDOW, exec), core, OK)
                } else {
                    result_spec(s, core, CANNOT_MAP)
                }
            },
            _ => result_spec(s, core, NO_CAPABILITY),
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn unmap_spec(s: Abs, core: int, t: int, slot: u64) -> Abs {
    match cap_at(s.caps[t], slot) {
        Some(c) => if place(c) is Some {
            replace_spec(result_spec(s, core, OK), t, slot as int, Some(Cap { mapped: None, ..c }))
        } else { result_spec(s, core, CANNOT_MAP) },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// What a thread owns cannot be dropped: it would be lost.
pub open spec fn drop_spec(s: Abs, core: int, t: int, slot: u64) -> Abs {
    match cap_at(s.caps[t], slot) {
        Some(c) => if c.own { result_spec(s, core, IN_USE) } else {
            replace_spec(result_spec(s, core, OK), t, slot as int, None)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// Move or copy a capability between two threads that are not waiting: the
/// caller, and one that it controls.
pub open spec fn hand_over_spec(
    s: Abs, core: int, x: int, pass: Option<Pass>, y: int, into: Option<usize>) -> Abs {
    let m = moved(s, x, pass, y, into);
    if check_pass(s.caps[x], pass) != OK { result_spec(s, core, check_pass(s.caps[x], pass)) }
    else if m is None { result_spec(s, core, IN_USE) }
    else { transfer_spec(result_spec(s, core, OK), x, y, m) }
}

pub open spec fn whole(slot: u64) -> Option<Pass> {
    Some(Pass { slot, send: false, receive: false, grant: false, whole: true, badge: None })
}

/// Thread `t`, which is off, begins at `pc`. It keeps its slots and its memory.
pub open spec fn run_spec(
    s: Abs, core: int, t: usize, pc: u64, argument: u64, priority: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    if priority > s.priorities[a] { result_spec(s, core, NO_CAPABILITY) } else {
        result_spec(begin_spec(s, t, with_result(fresh(pc), argument), priority as usize), core, OK)
    }
}

pub open spec fn begin_spec(s: Abs, t: usize, regs: Regs, priority: usize) -> Abs {
    Abs {
        states: s.states.update(t as int, State::Ready),
        regs: s.regs.update(t as int, regs),
        priorities: s.priorities.update(t as int, priority),
        stopping: s.stopping.update(t as int, false),
        ready: s.ready.update(priority as int, s.ready[priority as int].push(t)),
        ..s
    }
}

/// A queue without `t`.
pub open spec fn without(q: Seq<usize>, t: usize) -> Seq<usize> {
    q.filter(|x: usize| x != t)
}

/// Thread `t`, which is on no core, leaves whichever queue it is in.
pub open spec fn unqueue_spec(s: Abs, t: usize) -> Abs {
    let state = s.states[t as int];
    let p = s.priorities[t as int] as int;
    let e = match state {
        State::BlockedSending { endpoint, .. } => endpoint as int,
        State::BlockedReceiving { endpoint, .. } => endpoint as int,
        _ => -1,
    };
    Abs {
        states: s.states.update(t as int, State::Inactive),
        stopping: s.stopping.update(t as int, false),
        ready: if state is Ready { s.ready.update(p, without(s.ready[p], t)) } else { s.ready },
        endpoints: if e < 0 { s.endpoints } else {
            s.endpoints.update(e, AbsEndpoint {
                waiting: without(s.endpoints[e].waiting, t), ..s.endpoints[e]
            })
        },
        ..s
    }
}

/// Stop thread `t`. If a core is running it, then that has to happen there.
pub open spec fn stop_spec(s: Abs, core: int, t: usize) -> Abs {
    if s.states[t as int] is Running {
        result_spec(Abs { stopping: s.stopping.update(t as int, true), ..s }, core, WOULD_BLOCK)
    } else {
        result_spec(unqueue_spec(s, t), core, OK)
    }
}

/// The current thread ends, and whoever wants to know gets a signal.
pub open spec fn end_spec(s: Abs, core: int, state: State) -> Abs {
    let a = s.current[core].unwrap() as int;
    let ended = Abs {
        states: s.states.update(a, state),
        current: s.current.update(core, None),
        stopping: s.stopping.update(a, false),
        ..s
    };
    match send_right(s.caps[a], LAST_WORDS as u64) {
        Some((e, badge)) => signal_spec(ended, e as int, bit_of(badge)),
        None => ended,
    }
}

pub open spec fn same_object(a: Object, b: Object) -> bool {
    match (a, b) {
        (Object::Endpoint(e), Object::Endpoint(f)) => e == f,
        (Object::Memory { frame: f, pages: p, .. }, Object::Memory { frame: g, pages: q, .. }) =>
            !apart(f, p, g, q),
        (Object::Range { of: k, first: f, count: p }, Object::Range { of: l, first: g, count: q }) =>
            k == l && !disjoint_ranges(f, p, g, q),
        _ => false,
    }
}

/// Is there a copy of a capability for this in slot `i` of thread `t`?
pub open spec fn is_copy(caps: Seq<Seq<Option<Cap>>>, t: int, i: int, o: Object) -> bool {
    caps[t][i] is Some && !caps[t][i].unwrap().own && same_object(caps[t][i].unwrap().object, o)
}

/// Is there a copy anywhere?
pub open spec fn is_lent(caps: Seq<Seq<Option<Cap>>>, o: Object) -> bool {
    exists|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && #[trigger] is_copy(caps, t, i, o)
}

/// Thread `t` waits somewhere, and has lost the right to. It continues with an error.
pub open spec fn interrupt_spec(s: Abs, t: usize) -> Abs {
    let out = unqueue_spec(s, t);
    Abs {
        states: out.states.update(t as int, State::Ready),
        ready: enqueue(out, t),
        regs: out.regs.update(t as int, with_result(out.regs[t as int], REVOKED)),
        ..out
    }
}

/// Thread `t` loses what is in its slot `i`. If it waits at that endpoint, that ends.
pub open spec fn lose_spec(s: Abs, t: int, i: int) -> Abs {
    replace_spec(if is_wait_with(s, t, i) { interrupt_spec(s, t as usize) } else { s }, t, i, None)
}

/// These copies of `o` are gone. (Other slots in the list do not matter.)
pub open spec fn lose_all_spec(s: Abs, o: Object, order: Seq<(int, int)>) -> Abs
    decreases order.len(),
{
    if order.len() == 0 { s } else {
        let before = lose_all_spec(s, o, order.drop_last());
        let (t, i) = order.last();
        if is_copy_at(before, t, i, o) { lose_spec(before, t, i) } else { before }
    }
}

pub open spec fn is_copy_at(s: Abs, t: int, i: int, o: Object) -> bool {
    0 <= t < threads() && 0 <= i < slots() && is_copy(s.caps, t, i, o)
}

/// Which copies go first is up to the kernel. But if there are any, at least one goes.
pub open spec fn some_copies(s: Abs, o: Object, order: Seq<(int, int)>) -> Seq<(int, int)> {
    if !is_lent(s.caps, o) || order.len() > 0 && is_copy_at(s, order[0].0, order[0].1, o) {
        order
    } else {
        seq![choose|x: (int, int)| #[trigger] is_copy_at(s, x.0, x.1, o)]
    }
}
/// Does its holder own this memory, without having lent or mapped it?
pub open spec fn is_undivided(s: Abs, c: Cap) -> bool {
    c.own && !(c.object is Endpoint) && (c.object is Memory ==> c.send && c.receive)
        && c.mapped is None && !is_lent(s.caps, c.object) && !is_closing(s, c.object)
}

pub open spec fn set_spec(s: Abs, t: int, i: int, new: Option<Cap>) -> Abs {
    Abs { caps: s.caps.update(t, s.caps[t].update(i, new)), ..s }
}

/// The two parts of `c`, if the first has `at` pages.
pub open spec fn parts(c: Cap, at: u64) -> (Cap, Cap) {
    match c.object {
        Object::Memory { frame, pages, live } => (
            Cap { object: Object::Memory { frame, pages: at, live }, ..c },
            Cap {
                object: Object::Memory {
                    frame: (frame + at * 4096) as u64, pages: (pages - at) as u64, live,
                },
                ..c
            },
        ),
        Object::Range { of, first, count } => (
            Cap { object: Object::Range { of, first, count: at as usize }, ..c },
            Cap {
                object: Object::Range {
                    of,
                    first: (first + at) as usize, count: (count - at) as usize,
                },
                ..c
            },
        ),
        _ => (c, c),
    }
}

pub open spec fn split_spec(s: Abs, core: int, slot: u64, at: u64, into: Option<usize>) -> Abs {
    let a = s.current[core].unwrap() as int;
    match (cap_at(s.caps[a], slot), into) {
        (Some(c), Some(i)) => if is_undivided(s, c) && 0 < at < size(c.object)
            && s.caps[a][i as int] is None {
            let (first, rest) = parts(c, at);
            result_spec(set_spec(set_spec(
                s, a, slot as int, Some(first)), a, i as int, Some(rest)), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        _ => result_spec(s, core, NO_CAPABILITY),
    }
}

/// Can `d` be added to the end of `c`? Returns the capability for both.
pub open spec fn joined(c: Cap, d: Cap) -> Option<Cap> {
    match (c.object, d.object) {
        (Object::Memory { frame: f, pages: p, live }, Object::Memory { pages: q, .. }) =>
            if p + q <= u64::MAX && parts(Cap {
                object: Object::Memory { frame: f, pages: (p + q) as u64, live }, ..c
            }, p) == (c, d) {
                Some(Cap { object: Object::Memory { frame: f, pages: (p + q) as u64, live }, ..c })
            } else { None },
        (Object::Range { of, first: f, count: p }, Object::Range { count: q, .. }) =>
            if p + q <= usize::MAX && parts(Cap {
                object: Object::Range { of, first: f, count: (p + q) as usize }, ..c
            }, p as u64) == (c, d) {
                Some(Cap { object: Object::Range { of, first: f, count: (p + q) as usize }, ..c })
            } else { None },
        _ => None,
    }
}

pub open spec fn merge_spec(s: Abs, core: int, slot: u64, other: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match (cap_at(s.caps[a], slot), cap_at(s.caps[a], other)) {
        (Some(c), Some(d)) => if slot != other && is_undivided(s, c) && is_undivided(s, d)
            && joined(c, d) is Some {
            result_spec(set_spec(set_spec(
                s, a, other as int, None), a, slot as int, joined(c, d)), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        _ => result_spec(s, core, NO_CAPABILITY),
    }
}

/// The page tables that would fit exactly in this memory.
pub open spec fn home_in(c: Cap) -> Home {
    Home { frame: c.object->Memory_frame as int, pages: size(c.object) }
}

/// Give the address space of thread `t` page tables, in memory of the caller.
pub open spec fn furnish_spec(s: Abs, core: int, t: usize, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if is_undivided(s, c) && c.object is Memory && !c.object->Memory_live && s.homes[t as int] is None
            && is_outside(s, c.object->Memory_frame as int, size(c.object))
            && !is_registers(c.object->Memory_frame as int) {
            result_spec(furnished_spec(s, a, slot as int, c, t), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn furnished_spec(s: Abs, a: int, i: int, c: Cap, t: usize) -> Abs {
    Abs {
        homes: s.homes.update(t as int, Some(home_in(c))),
        ..set_spec(s, a, i, Some(Cap { mapped: Some(At::Tables { space: t }), ..c }))
    }
}

/// Is nobody in address space `x`, except perhaps thread `x`?
pub open spec fn has_no_guests(spaces: Seq<usize>, x: int) -> bool {
    forall|u: int| 0 <= u < threads() && u != x ==> #[trigger] spaces[u] != x
}

/// Take that back. Thread `t` may not have anything mapped, and nobody else may be in its
/// address space.
pub open spec fn strip_spec(s: Abs, core: int, t: usize, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if c.mapped == Some(At::Tables { space: t })
            && s.homes[t as int] == Some(home_in(c))
            && is_outside(s, c.object->Memory_frame as int, size(c.object))
            && s.segments[t as int].count == 0 && has_nothing_mapped(s.caps[t as int])
            && has_no_guests(s.spaces, t as int) {
            result_spec(stripped_spec(s, a, slot as int, c, t), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}


/// So many slots at most are given or taken in one call, so that no call takes long.
pub const SLOTS_AT_ONCE: usize = 4096;

/// Taking back a copy counts as 1, or as 16 if it is mapped. One call does so much.
pub const WORK_AT_ONCE: usize = 64;

pub open spec fn at_most(n: int, limit: usize) -> usize {
    if n <= limit { n as usize } else { limit }
}

/// Thread `t` gets these slots, if nobody else has any of them. If there are many, then
/// only some of them for now. The same call continues.
pub open spec fn equip_spec(s: Abs, core: int, t: usize, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    let have = s.segments[t as int];
    match cap_at(s.caps[a], slot) {
        Some(c) => match c.object {
            Object::Range { of: Kind::Slots, first, count } => {
                let n = at_most(count - have.count, SLOTS_AT_ONCE);
                let more = Segment { first: (first + have.count) as usize, count: n };
                if (have.count == 0 || have.first == first) && have.count < count
                    && CapTable::is_free(s.segments, more) {
                    let now = (have.count + n) as usize;
                    result_spec(with_segment(s, t as int, Segment { first, count: now }), core,
                        if now == count { OK } else { UNFINISHED })
                } else {
                    result_spec(s, core, IN_USE)
                }
            },
            _ => result_spec(s, core, IN_USE),
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}


/// It loses them again, from the last one, and only so many in one call. They have to be
/// empty.
pub open spec fn unequip_spec(s: Abs, core: int, t: usize) -> Abs {
    let have = s.segments[t as int];
    let left = (have.count - at_most(have.count as int, SLOTS_AT_ONCE)) as usize;
    if forall|i: int| left <= i < slots() ==> (#[trigger] s.caps[t as int][i]) is None {
        result_spec(with_segment(s, t as int, Segment { count: left, ..have }), core,
            if left == 0 { OK } else { UNFINISHED })
    } else {
        result_spec(s, core, IN_USE)
    }
}


/// The address space that JOIN names: ours, that of a thread that we control, or the one
/// that was made for thread `t` itself.
pub open spec fn space_to_join(s: Abs, a: int, t: usize, target: Option<u64>) -> Option<usize> {
    match target {
        None => Some(s.spaces[a]),
        Some(who) => match thread_right(s.caps[a], who) {
            Some(u) => Some(if u == t { t } else { s.spaces[u as int] }),
            None => None,
        },
    }
}

/// Thread `t` moves to another address space. From now on, it shares all memory with the
/// threads there. As it has no slots yet, it cannot leave anything mapped behind.
pub open spec fn join_spec(s: Abs, core: int, t: usize, target: Option<u64>) -> Abs {
    match space_to_join(s, s.current[core].unwrap() as int, t, target) {
        Some(x) => if s.segments[t as int].count == 0 && has_nothing_mapped(s.caps[t as int]) {
            result_spec(moved_to(s, t as int, x), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn moved_to(s: Abs, t: int, x: usize) -> Abs {
    Abs { spaces: s.spaces.update(t, x), ..s }
}

/// A spare endpoint, ready for use: its owner may do everything with it.
pub open spec fn opened(c: Cap, badge: u64) -> Cap {
    Cap { object: Object::Endpoint(c.object->Range_first), send: true, receive: true, badge, ..c }
}

/// The reverse.
pub open spec fn closed(c: Cap) -> Cap {
    let object = Object::Range { of: Kind::Endpoints, first: c.object->Endpoint_0, count: 1 };
    Cap { object, send: false, receive: false, badge: 0, ..c }
}

pub open spec fn is_spare(o: Object) -> bool {
    o matches Object::Range { of: Kind::Endpoints, count, .. } && count == 1
}

/// Nothing is left from before: no signals, and no mark (see `is_closing`).
pub open spec fn renewed(s: Abs, e: usize) -> Abs {
    marked(pending_spec(s, e as int, 0), Object::Endpoint(e), false)
}

pub open spec fn open_spec(s: Abs, core: int, slot: u64, badge: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if is_spare(c.object) && badge != NEWS_BADGE {
            result_spec(set_spec(renewed(s, c.object->Range_first),
                a, slot as int, Some(opened(c, badge))), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn close_spec(s: Abs, core: int, slot: u64) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if c.own && c.object is Endpoint && !is_lent(s.caps, c.object) {
            result_spec(set_spec(s, a, slot as int, Some(closed(c))), core, OK)
        } else {
            result_spec(s, core, IN_USE)
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

pub open spec fn stripped_spec(s: Abs, a: int, i: int, c: Cap, t: usize) -> Abs {
    Abs {
        homes: s.homes.update(t as int, None),
        ..set_spec(s, a, i, Some(Cap { mapped: None, ..c }))
    }
}

pub open spec fn has_nothing_mapped(caps: Seq<Option<Cap>>) -> bool {
    forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some ==> place(caps[i].unwrap()) is None
}

/// The owner has the page to itself again.
pub open spec fn restored(c: Cap) -> Cap {
    if c.object is Memory { Cap { send: true, receive: true, ..c } } else { c }
}

/// Take back all copies of what is in this slot. If there are many, this call only takes
/// some: then the result is `UNFINISHED`, and the same call continues.
pub open spec fn revoke_spec(s: Abs, core: int, slot: u64, force: bool, luck: Luck) -> Abs {
    let a = s.current[core].unwrap() as int;
    match cap_at(s.caps[a], slot) {
        Some(c) => if !c.own {
            result_spec(s, core, NO_CAPABILITY)
        } else if c.mapped is Some && !c.send || !force && is_lent(s.caps, c.object) {
            result_spec(s, core, IN_USE)
        } else {
            let after = lose_all_spec(s, c.object, some_copies(s, c.object, luck.order));
            if is_lent(after.caps, c.object) {
                result_spec(marked(after, c.object, true), core, UNFINISHED)
            } else {
                result_spec(marked(restore_spec(after, a, slot as int, c), c.object, false), core, OK)
            }
        },
        None => result_spec(s, core, NO_CAPABILITY),
    }
}

/// What `svc` does, whatever the thread put in its registers.
pub open spec fn syscall_spec(s: Abs, core: int, luck: Luck) -> Abs {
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
        Request::Receive { slot, into } => match (receive_right(s.caps[a], slot), into_spec(s.segments[a], into)) {
            (Some(e), Some(into)) => receive_spec(s, core, e, into),
            _ => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Yield => preempt_spec(result_spec(s, core, OK), core),
        Request::Call { slot, msg, reply_slot, pass, into } =>
            match (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                into_spec(s.segments[a], into)) {
                (Some((e, badge)), Some(r), Some(into)) =>
                    if check_pass(s.caps[a], pass) == OK {
                        call_spec(s, core, e, badge, msg, pass, r, reply_slot, into)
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
        Request::Map { target, slot, address, write, live, exec } => match whom(s, a, target) {
            Some(t) => map_spec(s, core, t as int, slot, address, write, live, exec, luck),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Unmap { target, slot } => match whom(s, a, target) {
            Some(t) => unmap_spec(s, core, t as int, slot),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Drop { target, slot } => match whom(s, a, target) {
            Some(t) => drop_spec(s, core, t as int, slot),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Give { thread, pass, into } =>
            match (whom(s, a, Some(thread)), into_of(s, whom(s, a, Some(thread)), into)) {
                (Some(t), Some(into)) => hand_over_spec(s, core, a, pass, t as int, into),
                _ => result_spec(s, core, NO_CAPABILITY),
            },
        Request::Take { thread, slot, into } =>
            match (whom(s, a, Some(thread)), into_spec(s.segments[a], into)) {
                (Some(t), Some(into)) => hand_over_spec(s, core, t as int, whole(slot), a, into),
                _ => result_spec(s, core, NO_CAPABILITY),
            },
        Request::Start { thread, pc, argument, priority } => match whom(s, a, Some(thread)) {
            Some(t) => run_spec(s, core, t, pc, argument, priority),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Stop { thread } => match thread_right(s.caps[a], thread) {
            Some(t) => stop_spec(s, core, t),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Exit => end_spec(s, core, State::Inactive),
        Request::Split { slot, at, into } => match into_spec(s.segments[a], into) {
            Some(into) => split_spec(s, core, slot, at, into),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Merge { slot, other } => merge_spec(s, core, slot, other),
        Request::Furnish { thread, slot } => match whom(s, a, Some(thread)) {
            Some(t) => furnish_spec(s, core, t, slot),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Strip { thread, slot } => match whom(s, a, Some(thread)) {
            Some(t) => strip_spec(s, core, t, slot),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Equip { thread, slot } => match whom(s, a, Some(thread)) {
            Some(t) => equip_spec(s, core, t, slot),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Unequip { thread } => match whom(s, a, Some(thread)) {
            Some(t) => unequip_spec(s, core, t),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Join { thread, target } => match whom(s, a, Some(thread)) {
            Some(t) => join_spec(s, core, t, target),
            None => result_spec(s, core, NO_CAPABILITY),
        },
        Request::Open { slot, badge } => open_spec(s, core, slot, badge),
        Request::Close { slot } => close_spec(s, core, slot),
        Request::Revoke { slot, force } => revoke_spec(s, core, slot, force, luck),
        Request::Unknown => result_spec(s, core, BAD_CALL),
    }
}

/// The current thread goes to the back of the ready queue for its priority.
pub open spec fn preempt_spec(s: Abs, core: int) -> Abs {
    let a = s.current[core].unwrap();
    Abs {
        states: s.states.update(a as int, State::Ready),
        ready: enqueue(s, a),
        credits: s.credits.update(a as int, CREDIT),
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
        stopping: s.stopping.update(t as int, false),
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
pub open spec fn handle_spec(s: Abs, core: int, regs: Regs, event: Event, luck: Luck) -> Abs {
    schedule_spec(event_spec(s, core, regs, event, luck), core)
}

/// The first half: everything but scheduling.
pub open spec fn event_spec(s: Abs, core: int, regs: Regs, event: Event, luck: Luck) -> Abs {
    if s.current[core] is None {
        match event {
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int, DEVICE_BIT),
            _ => s,
        }
    } else {
        let s = user_ran(s, core, regs);
        match event {
            Event::Interrupt { endpoint } => signal_spec(s, endpoint as int, DEVICE_BIT),
            _ if s.stopping[s.current[core].unwrap() as int] =>
                end_spec(s, core, State::Inactive),
            Event::SystemCall => syscall_spec(s, core, luck),
            Event::Fault => end_spec(s, core, State::Faulted),
            Event::TimeUp => preempt_spec(s, core),
            Event::Nothing => s,
        }
    }
}

/// Does this event make the kernel carry out a system call?
pub open spec fn is_call(s: Abs, core: int, event: Event) -> bool {
    event is SystemCall && s.current[core] is Some
        && !s.stopping[s.current[core].unwrap() as int]
}

/// One kernel entry: which core, the registers it brought, and why.
pub ghost struct Entry {
    pub core: int,
    pub regs: Regs,
    pub event: Event,
    pub luck: Luck,
}

/// The state after a sequence of kernel entries, starting from `boot`.
pub open spec fn replay(boot: Abs, entries: Seq<Entry>) -> Abs
    decreases entries.len(),
{
    if entries.len() == 0 { boot } else {
        let e = entries.last();
        handle_spec(replay(boot, entries.drop_last()), e.core, e.regs, e.event, e.luck)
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
            && ts[q[i] as int].prev == (if i > 0 { Some(q[i - 1]) } else { None })
    }
}

impl Kernel {
    pub open spec fn view(self) -> Abs {
        Abs {
            states: self.threads@.map_values(|t: Thread| t.state),
            regs: self.threads@.map_values(|t: Thread| t.ctx@),
            spaces: self.threads@.map_values(|t: Thread| t.space),
            caps: self.table.caps(),
            segments: self.table.segs(),
            priorities: self.threads@.map_values(|t: Thread| t.priority),
            stopping: self.threads@.map_values(|t: Thread| t.stopping),
            credits: self.threads@.map_values(|t: Thread| t.credit),
            ready: self.ready@.map_values(|q: Queue| q.items@),
            endpoints: self.endpoints@.map_values(|e: Endpoint| e@),
            devices: self.devices@,
            current: self.current@,
            closing: self.closing@,
            maps: self.spaces.maps(),
            homes: self.spaces.homes(),
            fixed: Fixed {
                kernel_lo: self.spaces.kernel_lo as int,
                kernel_hi: self.spaces.kernel_hi as int,
            },
        }
    }

    pub open spec fn inv(self) -> bool {
        &&& forall|p: int| 0 <= p < LEVELS ==> (#[trigger] self.ready@[p]).wf(self.threads@)
        &&& forall|e: int| 0 <= e < endpoints() ==>
            (#[trigger] self.endpoints@[e]).waiting.wf(self.threads@)
        &&& self.spaces.inv()
        &&& self.table.inv()
        &&& guests_ok(self.guests@, self@.spaces)
        &&& self@.inv()
    }
}

impl Endpoint {
    pub open spec fn view(self) -> AbsEndpoint {
        AbsEndpoint {
            waiting: self.waiting.items@, receivers: self.receivers,
            pending: self.pending,
        }
    }
}

pub open spec fn caps_ok(caps: Seq<Option<Cap>>) -> bool {
    &&& caps.len() == slots()
    &&& forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some ==>
        cap_ok(caps[i].unwrap())
}

pub open spec fn cap_ok(c: Cap) -> bool {
    &&& c.object matches Object::Endpoint(e) ==> e < endpoints() && c.mapped is None
    &&& c.object matches Object::Range { of, first, count } ==>
            0 < count && first + count <= all_of(of) && c.mapped is None
            && c.own && !c.send && !c.receive && c.badge == 0
    &&& c.object is Memory ==> (c.send ==> c.receive) && (!c.own ==> c.receive)
    &&& c.object matches Object::Memory { frame, pages, .. } ==>
            frame % 4096 == 0 && 0 < pages && frame + pages * 4096 <= 0x1_0000_0000_0000
    &&& c.mapped matches Some(At::Window { page, code }) ==>
            page + size(c.object) <= WINDOW_PAGES && c.receive
            && (code ==> !c.send && !c.object->Memory_live)
            && is_one_kind(c.object->Memory_frame as int, size(c.object))
            && (is_registers(c.object->Memory_frame as int) ==> c.object->Memory_live)
    &&& c.mapped matches Some(At::Tables { space }) ==> space < threads() && c.object is Memory
            && !c.object->Memory_live && c.own && c.send && c.receive
            && !is_registers(c.object->Memory_frame as int)
    &&& c.badge != NEWS_BADGE
}

/// Do these capabilities allow sending to `e` with this badge?
pub open spec fn may_send(caps: Seq<Option<Cap>>, e: usize, badge: u64) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().send
        && caps[i].unwrap().badge == badge
}

pub open spec fn may_receive(caps: Seq<Option<Cap>>, e: usize) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().receive
}

/// Is the size of this object possible?
pub open spec fn object_ok(o: Object) -> bool {
    &&& o matches Object::Memory { frame, pages, .. } ==> frame + pages * 4096 <= 0x1_0000_0000_0000
    &&& o matches Object::Range { of, first, count } ==> first + count <= all_of(of)
}

/// Do these capabilities allow controlling thread `t`?
pub open spec fn may_control(caps: Seq<Option<Cap>>, t: usize) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
        && has_thread(caps[i].unwrap().object, t) && caps[i].unwrap().own
}

/// What the numbers of slots give access to, the capabilities allow.
pub proof fn lemma_rights(caps: Seq<Option<Cap>>, slot: u64)
    requires caps_ok(caps),
    ensures
        send_right(caps, slot) matches Some((e, badge)) ==>
            e < endpoints() && may_send(caps, e, badge),
        receive_right(caps, slot) matches Some(e) ==> e < endpoints() && may_receive(caps, e),
        thread_right(caps, slot) matches Some(t) ==> t < threads() && may_control(caps, t),
{
    let (place, index) = pick(slot);
    if place < slots() { assert(caps[place as int] == cap_at(caps, place)); }
    if slot < slots() { assert(caps[slot as int] == cap_at(caps, slot)); }
}

/// What this capability is worth in the long run: an owner can always get back
/// full access, and where it is mapped does not matter.
pub open spec fn full(c: Cap) -> Cap { Cap { mapped: None, ..if c.own { restored(c) } else { c } } }

/// Can `c` come from passing on `d`? It has at most the same rights. Owning a
/// page can be passed on, but only by moving it. The badge stays the same, except that the
/// owner of an endpoint can choose it.
pub open spec fn weaker(c: Cap, d: Cap) -> bool {
    &&& c.object == d.object
    &&& c.badge == d.badge || d.object is Endpoint && may_choose_badge(d, c.badge)
    &&& c.send ==> d.send
    &&& c.receive ==> d.receive
    &&& c.grant ==> d.grant
    &&& c.own ==> d.own && !(d.object is Endpoint)
    &&& c.mapped is None
}

/// The part of `c` that is about one page. For other objects, all of it.
pub open spec fn unit_at(c: Cap, frame: u64) -> Cap {
    match c.object {
        Object::Memory { live, .. } =>
            Cap { object: Object::Memory { frame, pages: 1, live }, ..full(c) },
        _ => full(c),
    }
}

/// Is `u` such a part? A capability is worth exactly as much as all of these. So
/// splitting and merging memory makes no difference.
pub open spec fn unit_of(u: Cap, c: Cap) -> bool {
    match c.object {
        Object::Memory { .. } => u.object is Memory && covers(c.object, u.object->Memory_frame)
            && u == unit_at(c, u.object->Memory_frame),
        Object::Range { of, first, count } => u.object is Range
            && first <= u.object->Range_first < first + count
            && u == range_unit(c, u.object->Range_first),
        _ => u == full(c),
    }
}

/// Just this one of the things in a range.
pub open spec fn range_unit(c: Cap, n: usize) -> Cap {
    Cap { object: Object::Range { of: c.object->Range_of, first: n, count: 1 }, ..full(c) }
}

pub open spec fn has_unit(caps: Seq<Option<Cap>>, u: Cap) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some && unit_of(u, caps[i].unwrap())
}

/// Do these capabilities allow passing on `u`, which is about one page if it is
/// about memory?
pub open spec fn may_give(caps: Seq<Option<Cap>>, u: Cap) -> bool {
    exists|i: int, d: Cap| 0 <= i < slots() && (#[trigger] caps[i]) is Some
        && caps[i].unwrap().grant && #[trigger] unit_of(d, caps[i].unwrap()) && weaker(u, d)
}

pub open spec fn slot_ok(seg: Segment, into: Option<usize>) -> bool {
    into is Some ==> into.unwrap() < seg.count && into.unwrap() < slots()
}

/// THE STATE OF MEMORY. Every two capabilities obey the sharing rule. And in
/// every window, there is exactly what current capabilities say: when one goes
/// away, so does the page.
pub open spec fn memory_ok(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, IMap<int, Mapping>>) -> bool {
    all_compatible(caps, spaces) && all_shown(caps, spaces, maps) && all_backed(caps, spaces, maps)
}

/// Can these two be in different slots, of threads in these address spaces?
pub open spec fn coexist(c: Option<Cap>, x: usize, d: Option<Cap>, y: usize) -> bool {
    c is Some && d is Some ==> compatible(c.unwrap(), d.unwrap())
        && (x == y ==> places_apart(c.unwrap(), d.unwrap()))
}

/// Do these not claim the same place in a window?
pub open spec fn places_apart(c: Cap, d: Cap) -> bool {
    match (place(c), place(d)) {
        (Some(k), Some(l)) => k + size(c.object) <= l || l + size(d.object) <= k,
        _ => true,
    }
}

#[verifier::opaque]
pub open spec fn all_compatible(caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>) -> bool {
    forall|t: int, i: int, u: int, j: int|
        0 <= t < threads() && 0 <= i < slots() && 0 <= u < threads() && 0 <= j < slots()
            && !(t == u && i == j) ==>
            coexist(#[trigger] caps[t][i], spaces[t], #[trigger] caps[u][j], spaces[u])
}

/// Everything that is mapped, according to capabilities, really is.
#[verifier::opaque]
pub open spec fn all_shown(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, IMap<int, Mapping>>) -> bool {
    forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
        && (#[trigger] caps[t][i]) is Some && place(caps[t][i].unwrap()) is Some ==>
            shown(caps[t][i].unwrap(), maps[spaces[t] as int])
}

/// Nothing else is.
#[verifier::opaque]
pub open spec fn all_backed(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, maps: Map<int, IMap<int, Mapping>>) -> bool {
    forall|x: int, k: int| 0 <= x < threads() && 0 <= k < WINDOW_PAGES
        && #[trigger] maps[x].contains_key(window_page(k)) ==>
            is_backed(caps, spaces, x as usize, k)
}

/// Does some thread in this address space have a capability mapped there?
pub closed spec fn is_backed(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, space: usize, k: int) -> bool {
    exists|u: int, i: int| #[trigger] backs(caps, spaces, space, k, u, i)
}

pub open spec fn backs(
    caps: Seq<Seq<Option<Cap>>>, spaces: Seq<usize>, space: usize, k: int, u: int, i: int) -> bool {
    0 <= u < threads() && 0 <= i < slots() && spaces[u] == space && caps[u][i] is Some
        && is_at(caps[u][i].unwrap(), k)
}

/// Is `c` mapped in such a way that it includes place `k`?
pub open spec fn is_at(c: Cap, k: int) -> bool {
    place(c) matches Some(m) && m <= k < m + size(c.object)
}

/// WHERE PAGE TABLES ARE. Either in the kernel's own memory, or in memory whose
/// owner has let the kernel use it for that. So no user program can access them.
#[verifier::opaque]
pub open spec fn homes_ok(
    caps: Seq<Seq<Option<Cap>>>, homes: Seq<Option<Home>>, fixed: Fixed) -> bool {
    forall|x: int| 0 <= x < threads() && (#[trigger] homes[x]) is Some ==>
        in_kernel_home(homes[x].unwrap(), fixed) || is_provided(caps, x, homes[x].unwrap())
}

pub open spec fn in_kernel_home(h: Home, fixed: Fixed) -> bool {
    fixed.kernel_lo <= h.frame && h.frame + h.pages * 4096 <= fixed.kernel_hi
}

pub closed spec fn is_provided(caps: Seq<Seq<Option<Cap>>>, x: int, h: Home) -> bool {
    exists|t: int, i: int| #[trigger] provides(caps, t, i, x, h)
}

pub open spec fn provides(caps: Seq<Seq<Option<Cap>>>, t: int, i: int, x: int, h: Home) -> bool {
    0 <= t < threads() && 0 <= i < slots() && caps[t][i] is Some
        && caps[t][i].unwrap().mapped == Some(At::Tables { space: x as usize })
        && home_in(caps[t][i].unwrap()) == h
}

/// The capability for the memory where address space `x` has its tables.
pub proof fn find_home(s: Abs, x: int) -> (r: (int, int))
    requires
        s.inv(), 0 <= x < threads(), s.homes[x] is Some,
        !in_kernel_home(s.homes[x].unwrap(), s.fixed),
    ensures provides(s.caps, r.0, r.1, x, s.homes[x].unwrap()),
{
    reveal(homes_ok);
    choose|t: int, i: int| #[trigger] provides(s.caps, t, i, x, s.homes[x].unwrap())
}

pub open spec fn is_tables(c: Option<Cap>) -> bool {
    c matches Some(c) && c.mapped is Some && c.mapped.unwrap() is Tables
}

/// Everything that is used for page tables still is.
pub open spec fn tables_kept(a: Seq<Seq<Option<Cap>>>, b: Seq<Seq<Option<Cap>>>) -> bool {
    forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && is_tables(a[t][i]) ==>
        #[trigger] b[t][i] == a[t][i]
}

proof fn lemma_homes_kept(
    a: Seq<Seq<Option<Cap>>>, b: Seq<Seq<Option<Cap>>>, homes: Seq<Option<Home>>, fixed: Fixed)
    requires homes_ok(a, homes, fixed), tables_kept(a, b),
    ensures homes_ok(b, homes, fixed),
{
    reveal(homes_ok);
    assert forall|x: int| 0 <= x < threads() && (#[trigger] homes[x]) is Some implies
        in_kernel_home(homes[x].unwrap(), fixed) || is_provided(b, x, homes[x].unwrap()) by {
        if !in_kernel_home(homes[x].unwrap(), fixed) {
            let (t, i) = choose|t: int, i: int| #[trigger] provides(a, t, i, x, homes[x].unwrap());
            assert(b[t][i] == a[t][i]);
            assert(provides(b, t, i, x, homes[x].unwrap()));
        }
    }
}

/// WHAT CAN BE MAPPED. Nothing, without page tables. Never the kernel's memory,
/// for user programs. And threads that were not there at boot have only what is in
/// their windows.
#[verifier::opaque]
pub open spec fn maps_ok(
    maps: Map<int, IMap<int, Mapping>>, homes: Seq<Option<Home>>, fixed: Fixed) -> bool {
    forall|x: int, n: int| 0 <= x < threads() && #[trigger] maps[x].contains_key(n) ==>
        page_fits(homes[x], fixed, n, maps[x][n])
}

/// At boot, nothing is mapped at run time yet, and all page tables are the kernel's.
pub open spec fn starts_empty(spaces: Spaces) -> bool {
    forall|x: int| 0 <= x < threads() ==> window_is_empty(#[trigger] spaces.maps()[x])
        && (spaces.homes()[x] matches Some(h) ==> in_kernel_home(h, fixed_of(spaces)))
}

pub open spec fn page_fits(home: Option<Home>, fixed: Fixed, n: int, page: Mapping) -> bool {
    &&& home is Some
    &&& in_kernel_home(home.unwrap(), fixed) || WINDOW <= n < WINDOW + WINDOW_PAGES
    &&& page.perms.user ==>
            page.frame + 4096 <= fixed.kernel_lo || fixed.kernel_hi <= page.frame
}

/// Only a system call that stops a running thread can leave one with orders to stop.
proof fn lemma_halt_in_call(s: Abs, core: int, luck: Luck, t: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        syscall_spec(s, core, luck).stopping[t], !s.stopping[t],
    ensures
        s.states[t] is Running, halt_spec(s, core) == Some(s.states[t]->Running_0),
        syscall_spec(s, core, luck).states == s.states,
        syscall_spec(s, core, luck).ready == s.ready,
        syscall_spec(s, core, luck).current == s.current,
        syscall_spec(s, core, luck).priorities == s.priorities,
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(s.caps[a][slot as int] == Some(c));
            lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order));
        }
    }
}

/// Does `tables` say which address space got other page tables, and where they are?
#[verifier::opaque]
pub open spec fn tables_said(
    before: Abs, after: Abs, tables: Option<(usize, Option<u64>)>) -> bool {
    forall|x: int| 0 <= x < threads() && #[trigger] after.homes[x] != before.homes[x] ==>
        tables is Some && is_home_of(tables.unwrap(), x, after.homes[x])
}

/// Address space `x`, and where it has its page tables.
pub open spec fn is_home_of(said: (usize, Option<u64>), x: int, home: Option<Home>) -> bool {
    said.0 == x && match home {
        Some(h) => said.1 is Some && said.1.unwrap() == h.frame,
        None => said.1 is None,
    }
}

pub proof fn lemma_moved_in_call(s: Abs, core: int, luck: Luck, x: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= x < threads(),
        syscall_spec(s, core, luck).homes[x] != s.homes[x],
    ensures moved_spec(s, core) == Some(x as usize),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(s.caps[a][slot as int] == Some(c));
            lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order));
        }
    }
}

proof fn lemma_tables_said(
    s: Abs, core: int, regs: Regs, event: Event, luck: Luck,
    tables: Option<(usize, Option<u64>)>)
    requires
        s.inv(), 0 <= core < cores(), event_ok(s, core, regs, event),
        ({
            let after = handle_spec(s, core, regs, event, luck);
            let moved = if is_call(s, core, event) {
                moved_spec(user_ran(s, core, regs), core)
            } else { None };
            moved matches Some(x) ==> x < threads() && tables is Some
                && is_home_of(tables.unwrap(), x as int, after.homes[x as int])
        }),
    ensures tables_said(s, handle_spec(s, core, regs, event, luck), tables),
{
    reveal(tables_said);
    let after = event_spec(s, core, regs, event, luck);
    assert(schedule_spec(after, core).homes == after.homes);
    if is_call(s, core, event) {
        let ran = user_ran(s, core, regs);
        theorem_user_code_is_harmless(s, core, regs);
        assert forall|x: int| 0 <= x < threads() && #[trigger] after.homes[x] != s.homes[x]
            implies moved_spec(ran, core) == Some(x as usize) by {
            lemma_moved_in_call(ran, core, luck, x);
        }
    }
}

/// When a running thread gets orders to stop, `halt_spec` says which core has to hear
/// of it.
proof fn lemma_halt(s: Abs, core: int, regs: Regs, event: Event, luck: Luck, t: int)
    requires
        s.inv(), 0 <= core < cores(), event_ok(s, core, regs, event),
        must_halt(s, handle_spec(s, core, regs, event, luck), t),
    ensures
        is_call(s, core, event),
        halt_spec(user_ran(s, core, regs), core)
            == Some(handle_spec(s, core, regs, event, luck).states[t]->Running_0),
{
    reveal(must_halt);
    let after = event_spec(s, core, regs, event, luck);
    assert(schedule_spec(after, core).stopping == after.stopping);
    if is_call(s, core, event) {
        let ran = user_ran(s, core, regs);
        theorem_user_code_is_harmless(s, core, regs);
        lemma_halt_in_call(ran, core, luck, t);
        assert(after.states == s.states && after.ready == s.ready && after.current == s.current);
        // Whoever the scheduler picks was not running.
        lemma_top(s.ready, LEVELS as int);
        if let Some(p) = top(s.ready, LEVELS as int) {
            let next = s.ready[p][0];
            assert(s.ready[p].contains(next));
            let a = s.current[core].unwrap();
            if s.priorities[a as int] < p {
                assert(s.states[next as int] == State::Ready);
                assert(schedule_spec(after, core)
                    == dispatch_spec(preempt_spec(after, core), core, p));
            }
        }
    }
}

/// The same for system calls alone.
proof fn lemma_others_keep_tables_in_call(s: Abs, core: int, luck: Luck, c: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= c < cores(), c != core, s.current[core] is Some,
        s.current[c] is Some, s.homes[s.spaces[s.current[c].unwrap() as int] as int] is Some,
        s.states[s.current[c].unwrap() as int] is Running,
    ensures ({
        let after = syscall_spec(s, core, luck);
        let x = s.spaces[s.current[c].unwrap() as int] as int;
        after.current[c] == s.current[c] && after.homes[x] == s.homes[x]
    }),
{
    hide(syscall_spec);
    let t = s.current[c].unwrap() as int;
    let x = s.spaces[t] as int;
    lemma_others_continue(s, core, luck, c);
    if syscall_spec(s, core, luck).homes[x] != s.homes[x] {
        // Then somebody took them away. But that takes that thread `x` is not running, and
        // that there are no guests.
        lemma_moved_in_call(s, core, luck, x);
        lemma_strip_needs(s, core, luck, x);
    }
}

proof fn lemma_strip_needs(s: Abs, core: int, luck: Luck, x: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= x < threads(),
        s.homes[x] is Some, syscall_spec(s, core, luck).homes[x] != s.homes[x],
        moved_spec(s, core) == Some(x as usize),
    ensures is_off(s.states[x]), has_no_guests(s.spaces, x),
{
}

proof fn lemma_others_continue(s: Abs, core: int, luck: Luck, c: int)
    requires s.inv(), 0 <= core < cores(), 0 <= c < cores(), c != core, s.current[core] is Some,
    ensures syscall_spec(s, core, luck).current[c] == s.current[c],
{
    hide(syscall_spec);
    if request(s.regs[s.current[core].unwrap() as int]) is Revoke {
        lemma_others_continue_after_revoke(s, core, luck, c);
    } else {
        lemma_others_continue_without_revoke(s, core, luck, c);
    }
}

proof fn lemma_others_continue_after_revoke(s: Abs, core: int, luck: Luck, c: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= c < cores(), c != core, s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures syscall_spec(s, core, luck).current[c] == s.current[c],
{
    let a = s.current[core].unwrap() as int;
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(caps_ok(s.caps[a]) && s.caps[a][slot as int] == Some(c));
            lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order));
        }
    }
}

proof fn lemma_others_continue_without_revoke(s: Abs, core: int, luck: Luck, c: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= c < cores(), c != core, s.current[core] is Some,
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
    ensures syscall_spec(s, core, luck).current[c] == s.current[c],
{
}

/// While a thread runs on some core, what the others do does not take away its
/// page tables: that core's MMU is using them.
pub proof fn lemma_others_keep_tables(
    s: Abs, core: int, regs: Regs, event: Event, luck: Luck, c: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= c < cores(), c != core,
        event matches Event::Interrupt { endpoint } ==> endpoint < endpoints(),
        s.current[core] is Some ==> user_mode(regs),
        s.current[c] is Some, s.homes[s.spaces[s.current[c].unwrap() as int] as int] is Some,
    ensures ({
        let after = handle_spec(s, core, regs, event, luck);
        let x = s.spaces[s.current[c].unwrap() as int] as int;
        after.current[c] == s.current[c] && after.homes[x] == s.homes[x]
            && after.spaces[s.current[c].unwrap() as int] == x
    }),
{
    let t = s.current[c].unwrap() as int;
    assert(s.states[t] == State::Running(c as usize));
    if s.current[core] is Some {
        let ran = user_ran(s, core, regs);
        assert(ran.homes == s.homes && ran.current == s.current && ran.states == s.states
            && ran.spaces == s.spaces);
        lemma_others_keep_tables_in_call(ran, core, luck, c);
        if is_call(s, core, event) { lemma_who_moves(ran, core, luck, t); }
    }
}

/// The slot that explains why something is mapped at place `k`.
pub proof fn find_backing(s: Abs, x: int, k: int) -> (r: (int, int))
    requires
        s.inv(), 0 <= x < threads(), 0 <= k < WINDOW_PAGES,
        s.maps[x].contains_key(window_page(k)),
    ensures
        backs(s.caps, s.spaces, x as usize, k, r.0, r.1),
        shown(s.caps[r.0][r.1].unwrap(), s.maps[x]),
{
    reveal(all_backed);
    reveal(all_shown);
    assert(is_backed(s.caps, s.spaces, x as usize, k));
    let (u, i) = choose|u: int, i: int|
        #[trigger] backs(s.caps, s.spaces, x as usize, k, u, i);
    assert(s.caps[u][i] is Some);
    (u, i)
}

/// The mappings after a change are backed, if every slot that backed one still
/// does, or its page is gone.
proof fn lemma_backed(s: Abs, s2: Abs)
    requires
        s.inv(), s2.spaces == s.spaces,
        forall|x: int, k: int| 0 <= x < threads() && 0 <= k < WINDOW_PAGES
            && #[trigger] s2.maps[x].contains_key(window_page(k)) ==>
                s.maps[x].contains_key(window_page(k))
                || is_backed(s2.caps, s2.spaces, x as usize, k),
        forall|x: int, k: int, u: int, i: int| 0 <= x < threads() && 0 <= k < WINDOW_PAGES
            && #[trigger] s2.maps[x].contains_key(window_page(k))
            && #[trigger] backs(s.caps, s.spaces, x as usize, k, u, i) ==>
                backs(s2.caps, s2.spaces, x as usize, k, u, i),
    ensures all_backed(s2.caps, s2.spaces, s2.maps),
{
    reveal(all_backed);
    assert forall|x: int, k: int| 0 <= x < threads() && 0 <= k < WINDOW_PAGES
        && #[trigger] s2.maps[x].contains_key(window_page(k)) implies
            is_backed(s2.caps, s2.spaces, x as usize, k) by {
        if !is_backed(s2.caps, s2.spaces, x as usize, k) {
            let (u, i) = find_backing(s, x, k);
            assert(backs(s2.caps, s2.spaces, x as usize, k, u, i));
        }
    }
}

pub open spec fn window_page(k: int) -> int { WINDOW + k }

/// Is the memory that `c` says is mapped really there, with the same rights?
pub open spec fn shown(c: Cap, space: IMap<int, Mapping>) -> bool {
    c.object is Memory && forall|k: int| is_at(c, k) ==>
        #[trigger] space.contains_key(window_page(k)) && page_ok(c, k, space[window_page(k)])
}

/// Is this the right page for place `k`?
pub open spec fn page_ok(c: Cap, k: int, page: Mapping) -> bool {
    page == mapping_in(range_of(c), window_page(k))
}

/// The page of `c` that is at place `k`.
pub open spec fn frame_at(c: Cap, k: int) -> u64 {
    (c.object->Memory_frame + (k - place(c).unwrap()) * 4096) as u64
}

/// It really is one of its pages.
pub proof fn lemma_frame_at(c: Cap, k: int)
    requires cap_ok(c), is_at(c, k), c.object is Memory,
    ensures
        covers(c.object, frame_at(c, k)),
        mapping_in(range_of(c), window_page(k)).frame == frame_at(c, k),
{
    let (f, m) = (c.object->Memory_frame, place(c).unwrap());
    let q = c.object->Memory_pages;
    assert(f + (k - m) * 4096 + 4096 <= f + q * 4096);
    assert((f + (k - m) * 4096 - f) % 4096 == 0);
}

/// Two objects with a page in common are not apart.
pub proof fn lemma_common_page(o: Object, p: Object, frame: u64)
    requires covers(o, frame), covers(p, frame),
    ensures same_object(o, p), same_object(p, o),
{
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
        &&& self.states.len() == threads() && self.regs.len() == threads()
        &&& self.spaces.len() == threads() && self.caps.len() == threads()
        &&& self.current.len() == cores() && self.endpoints.len() == endpoints()
        &&& self.priorities.len() == threads() && self.ready.len() == LEVELS
        &&& self.stopping.len() == threads() && self.credits.len() == threads() && self.segments.len() == threads()
        &&& forall|t: int| 0 <= t < threads() ==> (#[trigger] self.segments[t]).count <= slots()
        &&& forall|t: int| 0 <= t < threads() ==> #[trigger] self.priorities[t] < LEVELS
        // No thread can ever be resumed with the kernel's privileges.
        &&& forall|t: int| 0 <= t < threads() ==> user_mode(#[trigger] self.regs[t])
        &&& forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] self.caps[t])
        &&& forall|t: int| 0 <= t < threads() ==>
                self.maps.contains_key(#[trigger] self.spaces[t] as int)
        &&& memory_ok(self.caps, self.spaces, self.maps)
        // Address space `x` was made for thread `x`. But threads can also be guests in
        // that of another: see `join_spec`.
        &&& forall|t: int| 0 <= t < threads() ==> #[trigger] self.spaces[t] < threads()
        &&& forall|x: int| 0 <= x < threads() ==> #[trigger] self.maps.contains_key(x)
        &&& self.homes.len() == threads()
        &&& homes_ok(self.caps, self.homes, self.fixed)
        &&& maps_ok(self.maps, self.homes, self.fixed)
        // A thread is in a queue exactly when its state says so.
        &&& forall|p: int, t: usize| 0 <= p < LEVELS ==>
                (#[trigger] self.ready[p].contains(t) <==> t < threads()
                    && self.states[t as int] == State::Ready && self.priorities[t as int] == p)
        &&& forall|e: int, t: usize| 0 <= e < endpoints() ==>
                (#[trigger] self.endpoints[e].waiting.contains(t)
                    <==> t < threads() && waits_on(self.states[t as int], e))
        &&& forall|p: int| 0 <= p < LEVELS ==> (#[trigger] self.ready[p]).no_duplicates()
        &&& forall|e: int| 0 <= e < endpoints() ==>
                (#[trigger] self.endpoints[e]).waiting.no_duplicates()
        // Nobody waits for something that has already arrived.
        &&& forall|e: int| 0 <= e < endpoints() && (#[trigger] self.endpoints[e]).pending != 0 ==>
                self.endpoints[e].waiting.len() == 0 || !self.endpoints[e].receivers
        // Whoever waits is allowed to, and waits in the endpoint's direction.
        &&& forall|t: int| 0 <= t < threads() ==> match #[trigger] self.states[t] {
                State::BlockedSending { endpoint, badge, reply, into, .. } =>
                    endpoint < endpoints() && slot_ok(self.segments[t], into)
                    && (reply is Some ==> reply.unwrap() < endpoints())
                    && !self.endpoints[endpoint as int].receivers
                    && may_send(self.caps[t], endpoint, badge),
                State::BlockedReceiving { endpoint, into } =>
                    endpoint < endpoints() && slot_ok(self.segments[t], into)
                    && self.endpoints[endpoint as int].receivers
                    && may_receive(self.caps[t], endpoint),
                _ => true,
            }
        // Cores and running threads match one to one.
        &&& forall|c: int| 0 <= c < cores() && (#[trigger] self.current[c]) is Some ==>
            self.current[c].unwrap() < threads()
            && self.states[self.current[c].unwrap() as int] == State::Running(c as usize)
        &&& forall|t: int| 0 <= t < threads() && (#[trigger] self.states[t]) is Running ==>
            self.states[t]->Running_0 < cores()
            && self.current[self.states[t]->Running_0 as int] == Some(t as usize)
    }
}

// ------------------------------------------------------------ 4. Theorems

/// Running user code cannot break the kernel, whatever that code does.
pub proof fn theorem_user_code_is_harmless(s: Abs, core: int, regs: Regs)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, user_mode(regs),
    ensures user_ran(s, core, regs).inv(),
{
    let s2 = user_ran(s, core, regs);
    assert forall|t: int| 0 <= t < threads() implies user_mode(#[trigger] s2.regs[t]) by {
        assert(user_mode(s.regs[t]));
    }
}

/// After scheduling, no ready thread has a higher priority than the running
/// one, and a core is idle only if nobody is ready.
pub proof fn theorem_highest_priority_runs(s: Abs, core: int, u: int)
    requires s.inv(), 0 <= core < cores(), 0 <= u < threads(),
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
        s.inv(), 0 <= core < cores(), 0 <= u < threads(), s.states[u] == State::Ready,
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
        s.inv(), 0 <= core < cores(), 0 <= p < LEVELS, 0 <= i < s.ready[p].len(),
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
/// (Or if `a` takes back what it owns: `theorem_revoke` is about that. Or if `a`
/// controls `t`: then it can do anything to it.)
pub proof fn theorem_isolation(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        0 <= t < threads(), t != s.current[core].unwrap(),
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
        !may_control(s.caps[s.current[core].unwrap() as int], t as usize),
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = syscall_spec(s, core, luck);
        let untouched = after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
            && after.caps[t] == s.caps[t];
        match s.states[t] {
            // It was waiting to receive: only a permitted sender can wake it.
            // The badge, and the capability that comes with the message if `t`
            // has agreed to accept one, are the sender's to give.
            State::BlockedReceiving { endpoint, into } => untouched
                || after.states[t] == State::Ready && exists|badge: u64|
                    #[trigger] may_send(s.caps[a], endpoint, badge)
                    && if request(s.regs[a]) is Signal || request(s.regs[a]) is Exit {
                        after.caps[t] == s.caps[t] && after.regs[t]
                            == with_message(s.regs[t], bit_of(badge), NEWS_BADGE, false)
                    } else {
                        let m = moved(s, a, pass(s.regs[a]), t, into);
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
                    transfer_spec(s, t, a, moved(s, t, pass, a, slot))).caps[t])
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
        Request::Exit => { lemma_isolation_send(s, core, LAST_WORDS as u64); }
        r if is_quiet(r) => { lemma_quiet_isolation(s, core, t, luck); }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(s.segments[a], into)) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 {
                    let b = ep.waiting[0] as int;
                    assert(ep.waiting.contains(ep.waiting[0]));
                    if ep.pending == 0 && !ep.receivers && b == t {
                        let m = moved(s, b, s.states[b]->BlockedSending_pass, a, into);
                        assert(syscall_spec(s, core, luck).caps[t] == transfer_spec(s, t, a, m).caps[t]);
                    }
                }
            }
        }
        _ => {}
    }
}

pub proof fn lemma_whom(s: Abs, a: int, target: Option<u64>)
    requires s.inv(), 0 <= a < threads(),
    ensures whom(s, a, target) matches Some(t) ==> t < threads() && if target is None {
        t == a
    } else {
        may_control(s.caps[a], t) && is_off(s.states[t as int])
    },
{
    assert(caps_ok(s.caps[a]));
    if let Some(slot) = target { lemma_rights(s.caps[a], slot); }
}

/// The first half of a send or a call: whom it can wake.
proof fn lemma_isolation_send(s: Abs, core: int, slot: u64)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures ({
        let caps = s.caps[s.current[core].unwrap() as int];
        match send_right(caps, slot) {
            Some((e, badge)) => {
                let ep = s.endpoints[e as int];
                &&& may_send(caps, e, badge)
                &&& ep.waiting.len() > 0 && ep.receivers ==> ep.waiting[0] < threads()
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

/// Can capabilities go from thread `x` to `y`? It may be allowed to send to it,
/// or one of them may control the other.
pub open spec fn can_pass(s: Abs, x: int, y: int) -> bool {
    ||| exists|e: usize, b: u64| #[trigger] may_send(s.caps[x], e, b) && may_receive(s.caps[y], e)
    ||| may_control(s.caps[x], y as usize)
    ||| may_control(s.caps[y], x as usize)
}

/// Could thread `t` be given capability `c` now? Some thread `x` must have it,
/// be allowed to pass it on, and be able to pass it to `t`.
pub open spec fn may_be_given(s: Abs, t: int, c: Cap) -> bool {
    exists|x: int| 0 <= x < threads() && #[trigger] can_pass(s, x, t) && may_give(s.caps[x], c)
}

/// Whoever has `d` can turn it into `u`.
pub open spec fn converts(d: Cap, u: Cap) -> bool {
    ||| is_spare(d.object) && u.badge != NEWS_BADGE && u == opened(d, u.badge)
    ||| d.object is Endpoint && d.own && u == closed(d)
}

pub open spec fn may_be_made(caps: Seq<Option<Cap>>, u: Cap) -> bool {
    exists|d: Cap| #[trigger] has_unit(caps, d) && converts(d, u)
}

/// The calls that send nothing, and take nothing back.
pub open spec fn is_quiet(r: Request) -> bool {
    match r {
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
        | Request::Give { .. } | Request::Take { .. } | Request::Start { .. }
        | Request::Stop { .. } | Request::Split { .. } | Request::Merge { .. }
        | Request::Furnish { .. } | Request::Strip { .. }
        | Request::Open { .. } | Request::Close { .. }
        | Request::Equip { .. } | Request::Unequip { .. } => true,
        _ => false,
    }
}

/// They touch only the caller, and threads that it controls.
proof fn lemma_page_isolation(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        0 <= t < threads(), t != s.current[core].unwrap(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
        !may_control(s.caps[s.current[core].unwrap() as int], t as usize),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.states[t] == s.states[t] && after.regs[t] == s.regs[t] && after.caps[t] == s.caps[t]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

proof fn lemma_slot_isolation(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        0 <= t < threads(), t != s.current[core].unwrap(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Equip { .. } | Request::Unequip { .. } | Request::Furnish { .. }
            | Request::Strip { .. } | Request::Split { .. } | Request::Merge { .. } => true,
            _ => false,
        },
        !may_control(s.caps[s.current[core].unwrap() as int], t as usize),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.states[t] == s.states[t] && after.regs[t] == s.regs[t] && after.caps[t] == s.caps[t]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Equip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Furnish { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Strip { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Unequip { thread } => { lemma_whom(s, a, Some(thread)); }
        _ => {}
    }
}

proof fn lemma_quiet_isolation(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        0 <= t < threads(), t != s.current[core].unwrap(),
        is_quiet(request(s.regs[s.current[core].unwrap() as int])),
        !may_control(s.caps[s.current[core].unwrap() as int], t as usize),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.states[t] == s.states[t] && after.regs[t] == s.regs[t] && after.caps[t] == s.caps[t]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => {
            lemma_page_isolation(s, core, t, luck);
        }
        Request::Equip { .. } | Request::Unequip { .. } | Request::Furnish { .. }
        | Request::Strip { .. } | Request::Split { .. } | Request::Merge { .. } => {
            lemma_slot_isolation(s, core, t, luck);
        }
        Request::Give { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Take { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Start { thread, .. } => { lemma_whom(s, a, Some(thread)); }
        Request::Open { .. } | Request::Close { .. } => { lemma_convert_isolation(s, core, t, luck); }
        Request::Stop { thread } => { lemma_rights(s.caps[a], thread); }
        _ => {}
    }
}

/// May thread `a` move thread `t` to address space `x`? It has to control `t`, which must be
/// off, and have nothing mapped. And `x` has to be the address space of `a`, or of another
/// thread that it controls, or the one that was made for `t`.
pub open spec fn may_move(s: Abs, a: int, t: int, x: usize) -> bool {
    &&& may_control(s.caps[a], t as usize) && is_off(s.states[t]) && has_nothing_mapped(s.caps[t])
    &&& x == t || exists|u: int| 0 <= u < threads() && (u == a || may_control(s.caps[a], u as usize))
            && x == #[trigger] s.spaces[u]
}

/// NOBODY IS MOVED WITHOUT PERMISSION, and the memory in address spaces stays.
pub proof fn lemma_who_moves(s: Abs, core: int, luck: Luck, t: int)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.spaces[t] != s.spaces[t] ==> after.maps == s.maps && after.caps == s.caps
            && may_move(s, s.current[core].unwrap() as int, t, after.spaces[t])
    }),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    if request(s.regs[a]) is Join {
        lemma_who_moves_in_join(s, core, luck, t);
    } else {
        lemma_spaces_stay(s, core, luck);
    }
}

proof fn lemma_who_moves_in_join(s: Abs, core: int, luck: Luck, t: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        request(s.regs[s.current[core].unwrap() as int]) is Join,
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.maps == s.maps && after.caps == s.caps
            && (after.spaces[t] != s.spaces[t] ==>
                may_move(s, s.current[core].unwrap() as int, t, after.spaces[t]))
    }),
{
    let a = s.current[core].unwrap() as int;
    if let Request::Join { thread, target } = request(s.regs[a]) {
        lemma_whom(s, a, Some(thread));
        lemma_thread_right(s, a, thread);
        if let Some(who) = target { lemma_thread_right(s, a, who); }
        assert(s.spaces[a] < threads());
    }
}

/// Only JOIN moves threads.
pub proof fn lemma_spaces_stay(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !(request(s.regs[s.current[core].unwrap() as int]) is Join),
    ensures syscall_spec(s, core, luck).spaces == s.spaces,
{
    hide(syscall_spec);
    if request(s.regs[s.current[core].unwrap() as int]) is Revoke {
        lemma_spaces_stay_after_revoke(s, core, luck);
    } else {
        lemma_spaces_stay_otherwise(s, core, luck);
    }
}

proof fn lemma_spaces_stay_after_revoke(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
    ensures syscall_spec(s, core, luck).spaces == s.spaces,
{
    let a = s.current[core].unwrap() as int;
    if let Request::Revoke { slot, force } = request(s.regs[a]) {
        if let Some(c) = cap_at(s.caps[a], slot) {
            assert(caps_ok(s.caps[a]) && s.caps[a][slot as int] == Some(c));
            lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order));
        }
    }
}

proof fn lemma_spaces_stay_otherwise(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !(request(s.regs[s.current[core].unwrap() as int]) is Join),
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
    ensures syscall_spec(s, core, luck).spaces == s.spaces,
{
}

/// Is this slot no better than before?
pub open spec fn no_gain(before: Option<Cap>, now: Option<Cap>) -> bool {
    now is Some ==> before is Some && full(now.unwrap()) == full(before.unwrap())
}

/// AUTHORITY SPREADS ONLY WITH PERMISSION. Whatever a thread has after a system
/// call (`u`: any page, or anything else), it had before, or somebody was allowed
/// to pass that on. Threads change to another address space only as `may_move` says.
/// Priorities change only for threads that the caller controls, and never exceed its own.
pub proof fn theorem_authority_needs_permission(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& after.spaces[t] == s.spaces[t]
            || may_move(s, s.current[core].unwrap() as int, t, after.spaces[t])
        &&& after.priorities[t] == s.priorities[t] || {
                let a = s.current[core].unwrap() as int;
                may_control(s.caps[a], t as usize) && after.priorities[t] <= s.priorities[a]
            }
        &&& after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
                has_unit(s.caps[t], u) || may_be_given(s, t, u)
                    || may_be_made(s.caps[t], u)
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_who_moves(s, core, luck, t);
    lemma_same_unit(s.caps[t], i, after.caps[t][i], u);
    match request(s.regs[a]) {
        Request::Send { slot, pass, .. } => {
            lemma_isolation_send(s, core, slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                let b = s.endpoints[e as int].waiting[0] as int;
                if after.caps != s.caps {
                    assert(may_receive(s.caps[b], e));
                    assert(can_pass(s, a, b));
                    lemma_gift(s, a, pass, b, s.states[b]->BlockedReceiving_into, t, i, u);
                }
            }
        }
        Request::Call { slot, pass, .. } => {
            lemma_isolation_send(s, core, slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                let b = s.endpoints[e as int].waiting[0] as int;
                if after.caps != s.caps {
                    assert(may_receive(s.caps[b], e));
                    assert(can_pass(s, a, b));
                    lemma_gift(s, a, pass, b, s.states[b]->BlockedReceiving_into, t, i, u);
                }
            }
        }
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(s.segments[a], into)) {
                let ep = s.endpoints[e as int];
                let b = ep.waiting[0] as int;
                if after.caps != s.caps {
                    assert(ep.waiting.contains(ep.waiting[0]));
                    assert(s.states[b] is BlockedSending);
                    let badge = s.states[b]->BlockedSending_badge;
                    assert(may_send(s.caps[b], e, badge) && may_receive(s.caps[a], e));
                    assert(can_pass(s, b, a));
                    lemma_gift(s, b, s.states[b]->BlockedSending_pass, a, into, t, i, u);
                }
            }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                let _ = lemma_revoke(s, core, slot, c, luck);
            }
        }
        r if is_quiet(r) => {
            lemma_quiet_priorities(s, core, t, luck);
            lemma_quiet_authority(s, core, t, i, u, luck);
        }
        Request::Exit => { lemma_rights(s.caps[a], LAST_WORDS as u64); }
        _ => {}
    }
}

proof fn lemma_quiet_priorities(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& after.spaces == s.spaces
        &&& after.priorities[t] == s.priorities[t] || {
                let a = s.current[core].unwrap() as int;
                may_control(s.caps[a], t as usize) && after.priorities[t] <= s.priorities[a]
            }
    }),
{
    hide(syscall_spec);
    let a = s.current[core].unwrap() as int;
    if request(s.regs[a]) is Start {
        lemma_start_priorities(s, core, t, luck);
    } else {
        lemma_priorities_stay(s, core, luck);
    }
}

proof fn lemma_start_priorities(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        request(s.regs[s.current[core].unwrap() as int]) is Start,
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& after.spaces == s.spaces
        &&& after.priorities[t] == s.priorities[t] || {
                let a = s.current[core].unwrap() as int;
                may_control(s.caps[a], t as usize) && after.priorities[t] <= s.priorities[a]
            }
    }),
{
    let a = s.current[core].unwrap() as int;
    if let Request::Start { thread, .. } = request(s.regs[a]) { lemma_whom(s, a, Some(thread)); }
}

pub proof fn lemma_priorities_stay(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        is_quiet(request(s.regs[s.current[core].unwrap() as int])),
        !(request(s.regs[s.current[core].unwrap() as int]) is Start),
    ensures
        syscall_spec(s, core, luck).spaces == s.spaces,
        syscall_spec(s, core, luck).priorities == s.priorities,
{
}

proof fn lemma_page_authority(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
                has_unit(s.caps[t], u) || may_be_given(s, t, u)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_same_unit(s.caps[t], i, syscall_spec(s, core, luck).caps[t][i], u);
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

proof fn lemma_convert_authority(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
                has_unit(s.caps[t], u) || may_be_made(s.caps[t], u)
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_same_unit(s.caps[t], i, after.caps[t][i], u);
    let slot = match request(s.regs[a]) {
        Request::Open { slot, .. } => slot,
        Request::Close { slot } => slot,
        _ => 0,
    };
    if t == a && i == slot && after.caps[t][i] != s.caps[t][i] {
        let c = s.caps[a][slot as int].unwrap();
        assert(cap_at(s.caps[a], slot) == Some(c) && cap_ok(c));
        if after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) {
            assert(unit_of(full(c), c));
            assert(has_unit(s.caps[t], full(c)) && converts(full(c), u));
        }
    }
}

proof fn lemma_convert_isolation(s: Abs, core: int, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), t != s.current[core].unwrap(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.states[t] == s.states[t] && after.regs[t] == s.regs[t] && after.caps[t] == s.caps[t]
    }),
{
}

proof fn lemma_quiet_authority(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        is_quiet(request(s.regs[s.current[core].unwrap() as int])),
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
                has_unit(s.caps[t], u) || may_be_given(s, t, u)
                    || may_be_made(s.caps[t], u)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Give { .. } | Request::Take { .. } => {
            lemma_hand_over_authority(s, core, t, i, u, luck);
        }
        Request::Split { .. } | Request::Merge { .. } => { lemma_cut_authority(s, core, t, i, u, luck); }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => {
            lemma_page_authority(s, core, t, i, u, luck);
        }
        Request::Open { .. } | Request::Close { .. } => {
            lemma_convert_authority(s, core, t, i, u, luck);
        }
        _ => {
            lemma_same_unit(s.caps[t], i, syscall_spec(s, core, luck).caps[t][i], u);
        }
    }
}

/// Handing over something between a thread and whoever controls it.
proof fn lemma_hand_over_authority(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Give { .. } | Request::Take { .. } => true,
            _ => false,
        },
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
            has_unit(s.caps[t], u) || may_be_given(s, t, u)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_same_unit(s.caps[t], i, syscall_spec(s, core, luck).caps[t][i], u);
    match request(s.regs[a]) {
        Request::Give { thread, pass, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(w), Some(into)) = (whom(s, a, Some(thread)), into_of(s, whom(s, a, Some(thread)), into)) {
                assert(can_pass(s, a, w as int));
                lemma_gift(s, a, pass, w as int, into, t, i, u);
            }
        }
        Request::Take { thread, slot, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(w), Some(into)) = (whom(s, a, Some(thread)), into_spec(s.segments[a], into)) {
                assert(can_pass(s, w as int, a));
                lemma_gift(s, w as int, whole(slot), a, into, t, i, u);
            }
        }
        _ => {}
    }
}

/// Dividing memory differently creates no authority.
proof fn lemma_cut_authority(s: Abs, core: int, t: int, i: int, u: Cap, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(), 0 <= i < slots(),
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Split { .. } | Request::Merge { .. } => true,
            _ => false,
        },
    ensures ({
        let after = syscall_spec(s, core, luck);
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
            has_unit(s.caps[t], u)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    lemma_same_unit(s.caps[t], i, syscall_spec(s, core, luck).caps[t][i], u);
    match request(s.regs[a]) {
        Request::Split { slot, at, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                assert(s.caps[a][slot as int] == Some(c));
                if 0 < at < size(c.object) { lemma_parts(c, at, u); }
            }
        }
        Request::Merge { slot, other } => {
            if let (Some(c), Some(d)) = (cap_at(s.caps[a], slot), cap_at(s.caps[a], other)) {
                assert(s.caps[a][slot as int] == Some(c) && s.caps[a][other as int] == Some(d));
                if let Some(e) = joined(c, d) { lemma_parts(e, size(c.object) as u64, u); }
            }
        }
        _ => {}
    }
}

/// A slot that has not gained anything.
pub proof fn lemma_same_unit(caps: Seq<Option<Cap>>, i: int, now: Option<Cap>, u: Cap)
    requires 0 <= i < slots(),
    ensures now is Some && no_gain(caps[i], now) && unit_of(u, now.unwrap()) ==>
        has_unit(caps, u),
{
    if now is Some && no_gain(caps[i], now) && unit_of(u, now.unwrap()) {
        let (c, d) = (caps[i].unwrap(), now.unwrap());
        assert(full(c).object == c.object && full(d).object == d.object);
        assert(unit_of(u, c));
    }
}

/// Every page of `c` is in exactly one of its parts.
proof fn lemma_parts(c: Cap, at: u64, u: Cap)
    requires object_ok(c.object), 0 < at < size(c.object),
    ensures
        unit_of(u, parts(c, at).0) || unit_of(u, parts(c, at).1) <==> unit_of(u, c),
        cap_ok(c) && c.mapped is None ==> cap_ok(parts(c, at).0) && cap_ok(parts(c, at).1),
{
}

/// What a transfer from `x` to `y` does to any slot.
proof fn lemma_gift(
    s: Abs, x: int, pass: Option<Pass>, y: int, into: Option<usize>, t: int, i: int,
    u: Cap)
    requires
        s.inv(), 0 <= x < threads(), 0 <= y < threads(), x != y, slot_ok(s.segments[y], into),
        can_pass(s, x, y),
        0 <= t < threads(), 0 <= i < slots(),
    ensures ({
        let after = transfer_spec(s, x, y, moved(s, x, pass, y, into));
        after.caps[t][i] is Some && unit_of(u, after.caps[t][i].unwrap()) ==>
            has_unit(s.caps[t], u) || may_be_given(s, t, u)
    }),
{
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
    lemma_same_unit(s.caps[t], i,
        transfer_spec(s, x, y, moved(s, x, pass, y, into)).caps[t][i], u);
    if let Some(m) = moved(s, x, pass, y, into) {
        let c = s.caps[x][m.from as int].unwrap();
        lemma_share(c, pass.unwrap());
        if t == y && i == m.to && unit_of(u, m.new) {
            let d = match u.object {
                Object::Memory { frame, .. } => unit_at(c, frame),
                Object::Range { first, .. } => range_unit(c, first),
                _ => full(c),
            };
            assert(unit_of(d, c) && weaker(u, d));
            assert(may_give(s.caps[x], u));
            assert(may_be_given(s, y, u));
        }
    }
}

/// Passing something on never creates rights.
proof fn lemma_share(c: Cap, p: Pass)
    requires cap_ok(c),
    ensures share(c, p) matches Some((left, new)) ==> {
        &&& c.grant && cap_ok(new) && new.mapped is None && weaker(full(new), full(c))
        &&& compatible(new, c) || !(c.object is Endpoint)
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
/// space was there before. Or it is in that of the caller, or of a thread that it
/// controls, and that thread has a capability for exactly this use of it.
pub proof fn theorem_memory_needs_capabilities(s: Abs, core: int, r: int, n: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let (before, after) = (s.maps[r], syscall_spec(s, core, luck).maps[r]);
        &&& syscall_spec(s, core, luck).maps.dom() =~= s.maps.dom()
        &&& after.contains_key(n) ==> {
            ||| before.contains_key(n) && after[n] == before[n]
            ||| new_page_ok(s, a, r, after[n])
        }
    }),
{
    hide(syscall_spec);
    match request(s.regs[s.current[core].unwrap() as int]) {
        Request::Map { .. } => { lemma_map_needs_capability(s, core, r, n, luck); }
        Request::Unmap { .. } | Request::Drop { .. } | Request::Revoke { .. } => {
            lemma_memory_only_goes(s, core, r, n, luck);
        }
        _ => { lemma_memory_stays(s, core, luck); }
    }
}

proof fn lemma_map_only_adds(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Map,
    ensures grew(s.maps, syscall_spec(s, core, luck).maps),
{
}

/// Which address space UNMAP or DROP is about.
pub open spec fn unmap_target(s: Abs, core: int) -> Option<usize> {
    let a = s.current[core].unwrap() as int;
    match request(s.regs[a]) {
        Request::Unmap { target, .. } | Request::Drop { target, .. } => match whom(s, a, target) {
            Some(t) => Some(s.spaces[t as int]),
            None => None,
        },
        _ => None,
    }
}

/// Have all address spaces but this one kept what they had?
pub open spec fn only_changed(
    who: Option<usize>, a: Map<int, IMap<int, Mapping>>, b: Map<int, IMap<int, Mapping>>) -> bool {
    &&& a.dom() =~= b.dom()
    &&& forall|r: int| !(who is Some && who.unwrap() == r) ==> #[trigger] b[r] == a[r]
}

proof fn lemma_unmap_elsewhere(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        ({
            let request = request(s.regs[s.current[core].unwrap() as int]);
            request is Unmap || request is Drop
        }),
    ensures only_changed(unmap_target(s, core), s.maps, syscall_spec(s, core, luck).maps),
{
    let a = s.current[core].unwrap() as int;
    let request = request(s.regs[a]);
    let target = if request is Unmap { request->Unmap_target } else { request->Drop_target };
    lemma_memory_only_goes(s, core, 0, 0, luck);
    lemma_whom(s, a, target);
    if let Some(t) = whom(s, a, target) { assert(s.spaces[t as int] < threads()); }
}

/// All other calls leave address spaces alone.
proof fn lemma_memory_stays(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        !(request(s.regs[s.current[core].unwrap() as int]) is Map),
        !(request(s.regs[s.current[core].unwrap() as int]) is Unmap),
        !(request(s.regs[s.current[core].unwrap() as int]) is Drop),
        !(request(s.regs[s.current[core].unwrap() as int]) is Revoke),
    ensures syscall_spec(s, core, luck).maps == s.maps,
{
}

/// These calls only take memory out of address spaces.
proof fn lemma_memory_only_goes(s: Abs, core: int, r: int, n: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        ({
            let request = request(s.regs[s.current[core].unwrap() as int]);
            request is Unmap || request is Drop || request is Revoke
        }),
    ensures ({
        let (before, after) = (s.maps[r], syscall_spec(s, core, luck).maps[r]);
        &&& syscall_spec(s, core, luck).maps.dom() =~= s.maps.dom()
        &&& after.contains_key(n) ==> before.contains_key(n) && after[n] == before[n]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    assert(s.maps.contains_key(s.spaces[a] as int));
    match request(s.regs[a]) {
        Request::Unmap { target, slot } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) {
                assert(s.maps.contains_key(s.spaces[t as int] as int));
                assert(caps_ok(s.caps[t as int]));
                if cap_at(s.caps[t as int], slot) is Some {
                    lemma_removed(s, t as int, slot as int);
                }
            }
        }
        Request::Drop { target, slot } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) {
                assert(s.maps.contains_key(s.spaces[t as int] as int));
                assert(caps_ok(s.caps[t as int]));
                if cap_at(s.caps[t as int], slot) is Some {
                    lemma_removed(s, t as int, slot as int);
                }
            }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c, luck); }
        }
        _ => {}
    }
}

proof fn lemma_map_needs_capability(s: Abs, core: int, r: int, n: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Map,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let (before, after) = (s.maps[r], syscall_spec(s, core, luck).maps[r]);
        &&& syscall_spec(s, core, luck).maps.dom() =~= s.maps.dom()
        &&& after.contains_key(n) ==> {
            ||| before.contains_key(n) && after[n] == before[n]
            ||| new_page_ok(s, a, r, after[n])
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    assert(s.maps.contains_key(s.spaces[a] as int));
    match request(s.regs[a]) {
        Request::Map { target, slot, .. } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) {
                assert(s.maps.contains_key(s.spaces[t as int] as int));
                assert(caps_ok(s.caps[t as int]));
                if let Some(c) = cap_at(s.caps[t as int], slot) {
                    assert(s.caps[t as int][slot as int] == Some(c));
                    if syscall_spec(s, core, luck).maps != s.maps {
                        let k = request(s.regs[a])->Map_address as int / 4096 - WINDOW;
                        let exec = request(s.regs[a])->Map_exec;
                        lemma_placed(s, t as int, slot as int, c, k, exec);
                        let c2 = Cap { mapped: Some(At::Window { page: k as u64, code: exec }), ..c };
                        assert(n == window_page(n - WINDOW));
                        if is_at(c2, n - WINDOW) { lemma_frame_at(c2, n - WINDOW); }
                    }
                }
                if syscall_spec(s, core, luck).maps != s.maps && r == s.spaces[t as int] {
                    let page = syscall_spec(s, core, luck).maps[r][n];
                    if !(s.maps[r].contains_key(n) && page == s.maps[r][n])
                        && syscall_spec(s, core, luck).maps[r].contains_key(n) {
                        assert(may_access(s.caps[t as int], page.frame, page.perms.write));
                        assert(new_page_ok(s, a, r, page));
                    }
                }
            }
        }
        _ => {}
    }
}

pub open spec fn new_page_ok(s: Abs, a: int, r: int, page: Mapping) -> bool {
    &&& exists|x: int| 0 <= x < threads() && (x == a || may_control(s.caps[a], x as usize))
            && r == #[trigger] s.spaces[x]
            && may_access(s.caps[x], page.frame, page.perms.write)
    &&& page.perms.user && page.perms.device == is_registers(page.frame as int)
    &&& page.frame + 4096 <= s.fixed.kernel_lo || s.fixed.kernel_hi <= page.frame
}

/// Do these capabilities allow using this page, also for writing if `write`?
pub open spec fn may_access(caps: Seq<Option<Cap>>, frame: u64, write: bool) -> bool {
    exists|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
        && covers(caps[i].unwrap().object, frame) && caps[i].unwrap().receive
        && (write ==> caps[i].unwrap().send)
}

/// ONE WRITER. If the same page of memory is in the windows of two address
/// spaces (or twice in one), then at most one of them can write to it. And if
/// one can, then the page is live, and both sides know that.
pub proof fn theorem_one_writer(s: Abs, t: int, k: int, u: int, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= u < threads(), 0 <= k < WINDOW_PAGES, 0 <= j < WINDOW_PAGES,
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
    let (x, i) = find_backing(s, s.spaces[t] as int, k);
    let (y, l) = find_backing(s, s.spaces[u] as int, j);
    let (c, d) = (s.caps[x][i].unwrap(), s.caps[y][l].unwrap());
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
    lemma_frame_at(c, k);
    lemma_frame_at(d, j);
    lemma_common_page(c.object, d.object, frame_at(c, k));
    if x != y || i != l {
        assert(coexist(s.caps[x][i], s.spaces[x], s.caps[y][l], s.spaces[y])) by {
            reveal(all_compatible);
        }
    } else {
        // The same page cannot be twice in one piece of memory.
        assert(k == j);
    }
}

/// CODE IS CONSTANT. While a page in a window can be executed, nobody can write
/// to it, neither there nor in any other window.
pub proof fn theorem_code_is_constant(s: Abs, t: int, k: int, u: int, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= u < threads(), 0 <= k < WINDOW_PAGES, 0 <= j < WINDOW_PAGES,
        s.maps[s.spaces[t] as int].contains_key(window_page(k)),
        s.maps[s.spaces[u] as int].contains_key(window_page(j)),
        s.maps[s.spaces[t] as int][window_page(k)].frame
            == s.maps[s.spaces[u] as int][window_page(j)].frame,
        s.maps[s.spaces[t] as int][window_page(k)].perms.exec,
    ensures !s.maps[s.spaces[u] as int][window_page(j)].perms.write,
{
    let (x, i) = find_backing(s, s.spaces[t] as int, k);
    let (y, l) = find_backing(s, s.spaces[u] as int, j);
    let (c, d) = (s.caps[x][i].unwrap(), s.caps[y][l].unwrap());
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
    lemma_frame_at(c, k);
    lemma_frame_at(d, j);
    lemma_common_page(c.object, d.object, frame_at(c, k));
    if x != y || i != l {
        assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
        assert(coexist(s.caps[x][i], s.spaces[x], s.caps[y][l], s.spaces[y])) by {
            reveal(all_compatible);
        }
    }
}

/// Is this a live page?
pub open spec fn is_live(s: Abs, frame: u64) -> bool {
    exists|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && (#[trigger] s.caps[t][i]) is Some
        && covers(s.caps[t][i].unwrap().object, frame) && s.caps[t][i].unwrap().object->Memory_live
}

/// Does thread `t` have anything to do with `o`?
pub open spec fn uses(s: Abs, t: int, o: Object) -> bool {
    exists|u: int, i: int| 0 <= u < threads() && 0 <= i < slots()
        && (#[trigger] s.caps[u][i]) is Some && same_object(s.caps[u][i].unwrap().object, o)
        && (u == t || s.spaces[u] == s.spaces[t] && o is Memory)
}

/// Does the current thread take back copies of `o`, or some of them?
pub open spec fn takes_back(s: Abs, core: int, o: Object) -> bool {
    let a = s.current[core].unwrap() as int;
    request(s.regs[a]) matches Request::Revoke { slot, .. }
        && (cap_at(s.caps[a], slot) matches Some(c) && c.object == o && !is_refused(s, core, c))
}

/// NOTHING STAYS BEHIND. If an owner takes back something, then no copy is left
/// anywhere, and nobody waits for it. If it is a page, then no other address
/// space has it in its window, and the owner can read and write it.
pub proof fn theorem_revoke(s: Abs, core: int, o: Object, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, takes_back(s, core, o),
        // It is finished.
        result_of(syscall_spec(s, core, luck), core) == OK,
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = syscall_spec(s, core, luck);
        &&& forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
                !#[trigger] is_copy(after.caps, t, i, o)
        &&& o matches Object::Endpoint(e) ==> after.endpoints[e as int].waiting.len() == 0
        &&& o is Memory ==> {
            &&& forall|frame: u64| #[trigger] covers(o, frame) ==>
                    may_access(after.caps[a], frame, true)
            &&& forall|t: int, k: int| 0 <= t < threads() && 0 <= k < WINDOW_PAGES
                    && s.spaces[t] != s.spaces[a]
                    && #[trigger] after.maps[s.spaces[t] as int].contains_key(window_page(k)) ==>
                        !covers(o, after.maps[s.spaces[t] as int][window_page(k)].frame)
        }
    }),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]));
    let slot = request(s.regs[a])->Revoke_slot;
    let c = cap_at(s.caps[a], slot).unwrap();
    let _ = lemma_revoke(s, core, slot, c, luck);
    assert(after.caps[a][slot as int] == Some(restored(c)));
    if o is Memory {
        assert forall|frame: u64| #[trigger] covers(o, frame) implies
            may_access(after.caps[a], frame, true) by {
            assert(after.caps[a][slot as int] is Some);
        }
        assert forall|t: int, k: int| 0 <= t < threads() && 0 <= k < WINDOW_PAGES
            && s.spaces[t] != s.spaces[a]
            && #[trigger] after.maps[s.spaces[t] as int].contains_key(window_page(k)) implies
                !covers(o, after.maps[s.spaces[t] as int][window_page(k)].frame) by {
            let (u, i) = find_backing(after, after.spaces[t] as int, k);
            let d = after.caps[u][i].unwrap();
            assert(caps_ok(after.caps[u]));
            lemma_frame_at(d, k);
            if covers(o, frame_at(d, k)) { lemma_common_page(o, d.object, frame_at(d, k)); }
            assert(!is_copy(after.caps, u, i, o));
            reveal(all_compatible);
            assert(coexist(after.caps[u][i], after.spaces[u],
                after.caps[a][slot as int], after.spaces[a]));
            assert(compatible(d, after.caps[a][slot as int].unwrap()));
        }
    }
}

/// TAKING BACK COMES TO AN END, part 1. Every call takes at least one copy, if there are
/// any, and adds none. If some are left, then the object is marked.
pub proof fn theorem_revoke_makes_progress(s: Abs, core: int, o: Object, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, takes_back(s, core, o),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& forall|t: int, i: int| #[trigger] is_copy_at(after, t, i, o) ==> is_copy_at(s, t, i, o)
        &&& is_lent(s.caps, o) ==> exists|t: int, i: int|
                #[trigger] is_copy_at(s, t, i, o) && !is_copy_at(after, t, i, o)
        &&& is_lent(after.caps, o) ==> result_of(after, core) == UNFINISHED
        &&& is_lent(after.caps, o) && !(o is Range) ==> is_closing(after, o)
    }),
{
    let a = s.current[core].unwrap() as int;
    let slot = request(s.regs[a])->Revoke_slot;
    let c = cap_at(s.caps[a], slot).unwrap();
    let after = lemma_revoke(s, core, slot, c, luck);
    let order = some_copies(s, o, luck.order);
    let lost = lose_all_spec(s, o, order);
    assert(caps_ok(s.caps[a]) && s.caps[a][slot as int] == Some(c));
    lemma_lose_all(s, o, order);
    assert forall|t: int, i: int| #[trigger] is_copy_at(after, t, i, o) implies
        is_copy_at(s, t, i, o) by {
        assert(!is_copy(after.caps, a, slot as int, o));
    }
    if is_lent(s.caps, o) {
        let (t, i) = choose|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
            && #[trigger] is_copy(s.caps, t, i, o);
        assert(is_copy_at(s, (t, i).0, (t, i).1, o));
        let first = order[0];
        assert(is_copy_at(s, first.0, first.1, o));
        lemma_first_is_lost(s, o, order);
        assert(!is_copy_at(after, first.0, first.1, o));
    }
}

/// The first copy in the list is gone afterwards.
proof fn lemma_first_is_lost(s: Abs, o: Object, order: Seq<(int, int)>)
    requires s.inv(), order.len() > 0, is_copy_at(s, order[0].0, order[0].1, o),
    ensures !is_copy_at(lose_all_spec(s, o, order), order[0].0, order[0].1, o),
    decreases order.len(),
{
    let (t, i) = order[0];
    let rest = order.drop_last();
    lemma_lose_all(s, o, rest);
    let before = lose_all_spec(s, o, rest);
    if order.len() == 1 {
        assert(rest.len() == 0);
        assert(before == s);
    } else {
        assert(rest[0] == order[0]);
        lemma_first_is_lost(s, o, rest);
    }
    let (u, j) = order.last();
    if is_copy_at(before, u, j, o) {
        assert(caps_ok(before.caps[u]));
        lemma_lose(before, u, j);
    }
}

/// While something is marked, only the owner's capability itself can be passed on.
proof fn lemma_moved_closing(
    s: Abs, x: int, pass: Option<Pass>, y: int, into: Option<usize>, o: Object, v: int, k: int)
    requires
        s.inv(), 0 <= x < threads(), 0 <= y < threads(), is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
    ensures
        moved(s, x, pass, y, into) matches Some(m) ==> {
            &&& same_object(m.new.object, o) ==> m.new.own
            &&& m.left matches Some(l) ==> s.caps[x][m.from as int] is Some
                    && l.object == s.caps[x][m.from as int].unwrap().object
                    && l.own == s.caps[x][m.from as int].unwrap().own
        },
{
    if let Some(m) = moved(s, x, pass, y, into) {
        let c = s.caps[x][m.from as int].unwrap();
        assert(caps_ok(s.caps[x]) && caps_ok(s.caps[v]));
        assert(cap_at(s.caps[x], pass.unwrap().slot) == Some(c));
        if !(x == v && m.from == k) {
            assert(coexist(s.caps[x][m.from as int], s.spaces[x], s.caps[v][k], s.spaces[v])) by {
                reveal(all_compatible);
            }
        }
    }
}

/// So no transfer makes a copy.
proof fn lemma_transfer_closing(
    s: Abs, x: int, pass: Option<Pass>, y: int, into: Option<usize>, o: Object, v: int, k: int,
    t: int, i: int)
    requires
        s.inv(), 0 <= x < threads(), 0 <= y < threads(), is_closing(s, o), x != y,
        slot_ok(s.segments[y], into),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        0 <= t < threads(), 0 <= i < slots(),
        is_copy(transfer_spec(s, x, y, moved(s, x, pass, y, into)).caps, t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    lemma_moved_closing(s, x, pass, y, into, o, v, k);
    assert(caps_ok(s.caps[x]) && caps_ok(s.caps[y]));
}

proof fn lemma_closing_send(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Send { .. } | Request::Call { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Send { slot, pass, .. } | Request::Call { slot, pass, .. } => {
            lemma_rights(s.caps[a], slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 && ep.receivers {
                    let b = ep.waiting[0] as int;
                    assert(ep.waiting.contains(ep.waiting[0]));
                    let into = s.states[b]->BlockedReceiving_into;
                    if after.caps != s.caps {
                        assert(after.caps == transfer_spec(s, a, b, moved(s, a, pass, b, into)).caps);
                        lemma_transfer_closing(s, a, pass, b, into, o, v, k, t, i);
                    }
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_closing_receive(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Receive { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Receive { slot, into } => {
            lemma_rights(s.caps[a], slot);
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot),
                into_spec(s.segments[a], into)) {
                let ep = s.endpoints[e as int];
                if ep.waiting.len() > 0 && !ep.receivers && ep.pending == 0 {
                    let b = ep.waiting[0] as int;
                    assert(ep.waiting.contains(ep.waiting[0]));
                    let pass = s.states[b]->BlockedSending_pass;
                    if after.caps != s.caps {
                        assert(after.caps == transfer_spec(s, b, a, moved(s, b, pass, a, into)).caps);
                        lemma_transfer_closing(s, b, pass, a, into, o, v, k, t, i);
                    }
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_closing_hand_over(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Give { .. } | Request::Take { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Give { thread, pass, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(w), Some(into)) = (whom(s, a, Some(thread)),
                into_of(s, whom(s, a, Some(thread)), into)) {
                if after.caps != s.caps {
                    lemma_transfer_closing(s, a, pass, w as int, into, o, v, k, t, i);
                }
            }
        }
        Request::Take { thread, slot, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(w), Some(into)) = (whom(s, a, Some(thread)),
                into_spec(s.segments[a], into)) {
                if after.caps != s.caps {
                    lemma_transfer_closing(s, w as int, whole(slot), a, into, o, v, k, t, i);
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_closing_pages(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Map { target, .. } => { lemma_whom(s, a, target); }
        Request::Unmap { target, .. } => { lemma_whom(s, a, target); }
        Request::Drop { target, .. } => { lemma_whom(s, a, target); }
        _ => {}
    }
}

proof fn lemma_closing_owners(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Split { .. } | Request::Merge { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        _ => {}
    }
}

proof fn lemma_closing_tables(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Furnish { .. } | Request::Strip { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        _ => {}
    }
}

proof fn lemma_closing_convert(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        _ => {}
    }
}

proof fn lemma_closing_slot(
    s: Abs, core: int, o: Object, v: int, k: int, t: int, i: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
        is_copy_at(syscall_spec(s, core, luck), t, i, o),
    ensures is_copy(s.caps, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && caps_ok(s.caps[t]));
    match request(s.regs[a]) {
        Request::Send { .. } | Request::Call { .. } => {
            lemma_closing_send(s, core, o, v, k, t, i, luck);
        }
        Request::Receive { .. } => { lemma_closing_receive(s, core, o, v, k, t, i, luck); }
        Request::Give { .. } | Request::Take { .. } => {
            lemma_closing_hand_over(s, core, o, v, k, t, i, luck);
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c, luck); }
        }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. } => {
            lemma_closing_pages(s, core, o, v, k, t, i, luck);
        }
        Request::Split { .. } | Request::Merge { .. } => {
            lemma_closing_owners(s, core, o, v, k, t, i, luck);
        }
        Request::Furnish { .. } | Request::Strip { .. } => {
            lemma_closing_tables(s, core, o, v, k, t, i, luck);
        }
        Request::Open { .. } | Request::Close { .. } => {
            lemma_closing_convert(s, core, o, v, k, t, i, luck);
        }
        _ => {}
    }
}

/// TAKING BACK COMES TO AN END, part 2. While `o` is marked, nobody gets a copy of it,
/// whatever they do. So with part 1, the owner is done after a limited number of calls.
pub proof fn theorem_closing(s: Abs, core: int, o: Object, v: int, k: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_closing(s, o),
        // Somebody owns it.
        0 <= v < threads(), 0 <= k < slots(), s.caps[v][k] is Some,
        s.caps[v][k].unwrap().own, s.caps[v][k].unwrap().object == o,
    ensures
        forall|t: int, i: int| #[trigger] is_copy_at(syscall_spec(s, core, luck), t, i, o) ==>
            is_copy_at(s, t, i, o),
{
    let a = s.current[core].unwrap() as int;
    let after = syscall_spec(s, core, luck);
    assert forall|t: int, i: int| #[trigger] is_copy_at(after, t, i, o) implies
        is_copy_at(s, t, i, o) by {
        lemma_closing_slot(s, core, o, v, k, t, i, luck);
    }
}

/// And whoever has nothing to do with it does not notice.
pub proof fn theorem_revoke_is_fair(s: Abs, core: int, slot: u64, force: bool, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        t != s.current[core].unwrap(), s.spaces[t] != s.spaces[s.current[core].unwrap() as int],
        request(s.regs[s.current[core].unwrap() as int]) == (Request::Revoke { slot, force }),
        cap_at(s.caps[s.current[core].unwrap() as int], slot) matches Some(c)
            ==> c.own ==> !uses(s, t, c.object),
    ensures ({
        let after = syscall_spec(s, core, luck);
        &&& after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
        &&& after.caps[t] =~= s.caps[t]
        &&& after.maps[s.spaces[t] as int] == s.maps[s.spaces[t] as int]
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    if let Some(c) = cap_at(s.caps[a], slot) {
        let _ = lemma_revoke(s, core, slot, c, luck);
        if c.own {
            if let Object::Endpoint(e) = c.object { lemma_no_wait_without_cap(s, t, e); }
            lemma_revoke_state(s, core, slot, c, t, luck);
            assert forall|i: int| 0 <= i < slots() implies !#[trigger] is_copy(s.caps, t, i, c.object)
                by {
                if is_copy(s.caps, t, i, c.object) { assert(s.caps[t][i] is Some); }
            }
            assert forall|u: int, i: int| 0 <= u < threads() && 0 <= i < slots()
                && s.spaces[u] == s.spaces[t] && #[trigger] is_copy(s.caps, u, i, c.object)
                implies s.caps[u][i].unwrap().mapped is None by {
                assert(s.caps[u][i] is Some);
                assert(caps_ok(s.caps[u]));
            }
        }
    }
}

/// Whoever waits on an endpoint has a capability for it.
pub proof fn lemma_no_wait_without_cap(s: Abs, t: int, e: usize)
    requires s.inv(), 0 <= t < threads(), !uses(s, t, Object::Endpoint(e)),
    ensures !waits_on(s.states[t], e as int),
{
    if waits_on(s.states[t], e as int) {
        let caps = s.caps[t];
        let i = if s.states[t] is BlockedReceiving {
            choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
                && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().receive
        } else {
            choose|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some
                && caps[i].unwrap().object == Object::Endpoint(e) && caps[i].unwrap().send
                && caps[i].unwrap().badge == s.states[t]->BlockedSending_badge
        };
        assert(s.caps[t][i] is Some);
    }
}

/// Is some thread, whose message the caller may receive, making a call with
/// its reply expected on `e`?
pub open spec fn call_in_progress(s: Abs, a: int, e: usize) -> bool {
    exists|t: int| 0 <= t < threads() && (#[trigger] s.states[t]) is BlockedSending
        && s.states[t]->BlockedSending_reply == Some(e)
        && may_receive(s.caps[a], s.states[t]->BlockedSending_endpoint)
}

/// Is the current thread opening this endpoint, which nobody can use before?
pub open spec fn opens(s: Abs, core: int, e: usize) -> bool {
    let a = s.current[core].unwrap() as int;
    request(s.regs[a]) matches Request::Open { slot, .. }
        && (cap_at(s.caps[a], slot) matches Some(c) && has_endpoint(c.object, e))
}

/// ISOLATION, for endpoints: one for which the caller has no capability at all
/// is exactly as it was. (Unless the caller receives a message from a thread
/// making a call: that thread then starts to wait on its own reply endpoint.)
pub proof fn theorem_endpoints_need_capabilities(s: Abs, core: int, e: usize, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, e < endpoints(),
        !may_receive(s.caps[s.current[core].unwrap() as int], e),
        forall|b: u64| !may_send(s.caps[s.current[core].unwrap() as int], e, b),
        request(s.regs[s.current[core].unwrap() as int]) is Receive ==> !call_in_progress(s, s.current[core].unwrap() as int, e),
        !takes_back(s, core, Object::Endpoint(e)),
        !opens(s, core, e),
        // The caller controls nobody who waits there.
        forall|t: usize| t < threads() && #[trigger] may_control(
            s.caps[s.current[core].unwrap() as int], t) ==> !waits_on(s.states[t as int], e as int),
    ensures syscall_spec(s, core, luck).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    match request(s.regs[a]) {
        Request::Send { slot, .. } => { lemma_rights(s.caps[a], slot); }
        Request::Signal { slot } => { lemma_rights(s.caps[a], slot); }
        Request::Exit => { lemma_rights(s.caps[a], LAST_WORDS as u64); }
        r if is_quiet(r) && !(r is Stop) => { lemma_quiet_endpoints(s, core, e, luck); }
        Request::Stop { thread } => { lemma_rights(s.caps[a], thread); }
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
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c, luck); }
        }
        _ => {}
    }
}

proof fn lemma_quiet_endpoints(s: Abs, core: int, e: usize, luck: Luck)
    requires
        is_quiet(request(s.regs[s.current[core].unwrap() as int])), !(request(s.regs[s.current[core].unwrap() as int]) is Stop),
        s.inv(), 0 <= core < cores(), s.current[core] is Some, e < endpoints(),
        !may_receive(s.caps[s.current[core].unwrap() as int], e),
        forall|b: u64| !may_send(s.caps[s.current[core].unwrap() as int], e, b),
        !takes_back(s, core, Object::Endpoint(e)),
        !opens(s, core, e),
        // The caller controls nobody who waits there.
        forall|t: usize| t < threads() && #[trigger] may_control(
            s.caps[s.current[core].unwrap() as int], t) ==> !waits_on(s.states[t as int], e as int),
    ensures syscall_spec(s, core, luck).endpoints[e as int] == s.endpoints[e as int],
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
}

/// NO LOST SIGNALS. News, whether from a device or a thread, reaches a waiting
/// thread at once, or else the next thread that receives on that endpoint. It
/// may come together with earlier news, and that is not lost either.
pub proof fn theorem_signal_is_not_lost(
    s: Abs, e: usize, bits: u64, core: int, into: Option<usize>)
    requires s.inv(), e < endpoints(), bits != 0, 0 <= core < cores(), s.current[core] is Some,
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
    requires s.inv(), 0 <= t < threads(),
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
        s.inv(), 0 <= core < cores(), s.current[core] is Some, e < endpoints(), r < endpoints(),
        slot_ok(s.segments[s.current[core].unwrap() as int], into), e != r, s.endpoints[r as int].waiting.len() == 0, s.endpoints[r as int].pending == 0,
        s.endpoints[e as int].pending == 0,
        // The first thread in the server's queue is making a call.
        s.endpoints[e as int].waiting.len() > 0, !s.endpoints[e as int].receivers,
        s.states[s.endpoints[e as int].waiting[0] as int] is BlockedSending,
        s.states[s.endpoints[e as int].waiting[0] as int]->BlockedSending_reply == Some(r),
        // It still may receive there: nobody has revoked that.
        receive_right(s.caps[s.endpoints[e as int].waiting[0] as int],
            s.states[s.endpoints[e as int].waiting[0] as int]->BlockedSending_reply_slot) == Some(r),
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
    let m = moved(s, caller as int, from->BlockedSending_pass, a as int, into);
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
        && b[i].priority == a[i].priority
        && b[i].stopping == a[i].stopping && b[i].credit == a[i].credit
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
    pub fn push(&mut self, ts: &mut [Thread], t: usize)
        requires
            old(self).wf(old(ts)@),
            t < old(ts)@.len(),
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
        ts[t].prev = self.tail;
        match self.tail {
            None => { self.head = Some(t); }
            Some(last) => { ts[last].next = Some(t); }
        }
        self.tail = Some(t);
        self.items = Ghost(q.push(t));
        proof { lemma_others_kept(ts0, ts@, q.push(t)); }
    }

    /// Put this one in front of all others.
    pub fn push_front(&mut self, ts: &mut [Thread], t: usize)
        requires
            old(self).wf(old(ts)@),
            t < old(ts)@.len(),
            !old(self).items@.contains(t),
        ensures
            final(self).wf(final(ts)@),
            final(self).items@ == seq![t] + old(self).items@,
            forall|x: usize| #[trigger] final(self).items@.contains(x)
                <==> old(self).items@.contains(x) || x == t,
            only_links_changed(old(ts)@, final(ts)@),
            others_kept(old(ts)@, final(ts)@, final(self).items@),
    {
        let ghost q = self.items@;
        let ghost n = seq![t] + q;
        let ghost ts0 = ts@;
        proof {
            reveal(Queue::wf);
            lemma_push_front(q, t);
            if q.len() > 0 { assert(q.contains(q[0])); }
        }
        ts[t].prev = None;
        ts[t].next = self.head;
        match self.head {
            None => { self.tail = Some(t); }
            Some(first) => { ts[first].prev = Some(t); }
        }
        self.head = Some(t);
        self.items = Ghost(n);
        proof {
            assert forall|i: int| 0 <= i < n.len() implies
                ts@[(#[trigger] n[i]) as int].next == (if i + 1 < n.len() { Some(n[i + 1]) } else { None })
                && ts@[n[i] as int].prev == (if i > 0 { Some(n[i - 1]) } else { None }) by {
                if i > 0 { assert(n[i] == q[i - 1] && q.contains(q[i - 1])); }
                if i > 1 { assert(q[i - 1] != q[0]); }
                if i + 1 < n.len() { assert(n[i + 1] == q[i]); }
            }
            assert(n.last() == if q.len() > 0 { q.last() } else { t });
            assert forall|i: int| 0 <= i < ts0.len() && !n.contains(i as usize) implies #[trigger] ts@[i] == ts0[i] by {
                assert(n.contains(t));
            }
            lemma_others_kept(ts0, ts@, n);
        }
    }

    /// Remove the front thread, if there is one.
    pub fn pop(&mut self, ts: &mut [Thread]) -> (r: Option<usize>)
        requires old(self).wf(old(ts)@),
        ensures
            final(self).wf(final(ts)@),
            only_links_changed(old(ts)@, final(ts)@),
            others_kept(old(ts)@, final(ts)@, old(self).items@),
            match r {
                None => old(self).items@.len() == 0 && final(self).items@ == old(self).items@,
                Some(t) => {
                    &&& t < old(ts)@.len()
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
                match self.head {
                    None => { self.tail = None; }
                    Some(first) => { ts[first].prev = None; }
                }
                ts[t].next = None;
                self.items = Ghost(q.drop_first());
                proof { lemma_others_kept(ts0, ts@, q); }
                Some(t)
            }
        }
    }

    /// Remove `t`, wherever it is. The others stay in order. This takes the same
    /// time for queues of any length.
    pub fn remove(&mut self, ts: &mut [Thread], t: usize)
        requires old(self).wf(old(ts)@), old(self).items@.contains(t),
        ensures
            final(self).wf(final(ts)@),
            final(self).items@ == without(old(self).items@, t),
            only_links_changed(old(ts)@, final(ts)@),
            others_kept(old(ts)@, final(ts)@, old(self).items@),
    {
        let ghost q = self.items@;
        let ghost ts0 = ts@;
        let ghost i = q.index_of(t);
        proof {
            assert(q[i] == t);
            assert(ts0[t as int].prev == (if i > 0 { Some(q[i - 1]) } else { None })
                && ts0[t as int].next == (if i + 1 < q.len() { Some(q[i + 1]) } else { None })
                && q.no_duplicates() && t < old(ts)@.len() && (i > 0 ==> q[i - 1] < old(ts)@.len() && q[i - 1] != t)
                && (i + 1 < q.len() ==> q[i + 1] < old(ts)@.len() && q[i + 1] != t)
                && (0 < i && i + 1 < q.len() ==> q[i - 1] != q[i + 1])) by { reveal(Queue::wf); }
            if i > 0 { assert(q.contains(q[i - 1])); }
            if i + 1 < q.len() { assert(q.contains(q[i + 1])); }
        }
        let (prev, next) = (ts[t].prev, ts[t].next);
        match prev {
            None => { self.head = next; }
            Some(a) => { assert(q[i - 1] == a); ts[a].next = next; }
        }
        match next {
            None => { self.tail = prev; }
            Some(b) => { assert(q[i + 1] == b); ts[b].prev = prev; }
        }
        ts[t].next = None;
        ts[t].prev = None;
        self.items = Ghost(q.remove(i));
        proof {
            lemma_without_is_remove(q, i);
            assert(self.wf(ts@)) by { lemma_unlinked(*old(self), *self, ts0, ts@, i); }
            assert forall|x: int| 0 <= x < old(ts)@.len() && !q.contains(x as usize) implies
                #[trigger] ts@[x] == ts0[x] by {}
            lemma_others_kept(ts0, ts@, q);
        }
    }
}

/// `new` is `old` without its element `i`, and only the links around it changed.
spec fn unlinked(old: Queue, new: Queue, a: Seq<Thread>, b: Seq<Thread>, i: int) -> bool {
    let q = old.items@;
    let (first, last) = (i == 0, i + 1 == q.len());
    &&& old.wf(a) && a.len() == b.len() && 0 <= i < q.len()
    &&& new.items@ == q.remove(i)
    &&& new.head == (if first { a[q[i] as int].next } else { old.head })
    &&& new.tail == (if last { a[q[i] as int].prev } else { old.tail })
    &&& forall|x: int| 0 <= x < a.len() && x != q[i] ==>
            (#[trigger] b[x]).next == (
                if !first && x == q[i - 1] { a[q[i] as int].next } else { a[x].next })
            && b[x].prev == (
                if !last && x == q[i + 1] { a[q[i] as int].prev } else { a[x].prev })
}

proof fn lemma_unlinked(old: Queue, new: Queue, a: Seq<Thread>, b: Seq<Thread>, i: int)
    requires unlinked(old, new, a, b, i),
    ensures new.wf(b),
{
    assert forall|j: int| 0 <= j < new.items@.len() implies #[trigger] linked(new.items@, b, j) by {
        lemma_unlinked_member(old, new, a, b, i, j);
    }
    lemma_unlinked_ends(old, new, a, b, i);
    lemma_linked_is_wf(new, b);
}

/// Does member `j` of `q` have the right neighbours?
spec fn linked(q: Seq<usize>, ts: Seq<Thread>, j: int) -> bool {
    &&& q[j] < ts.len()
    &&& ts[q[j] as int].next == (if j + 1 < q.len() { Some(q[j + 1]) } else { None })
    &&& ts[q[j] as int].prev == (if j > 0 { Some(q[j - 1]) } else { None })
}

/// Has the queue the right ends?
spec fn ends_ok(o: Queue) -> bool {
    let q = o.items@;
    &&& o.head == (if q.len() > 0 { Some(q[0]) } else { None })
    &&& o.tail == (if q.len() > 0 { Some(q.last()) } else { None })
}

proof fn lemma_linked_is_wf(o: Queue, ts: Seq<Thread>)
    requires
        forall|j: int| 0 <= j < o.items@.len() ==> #[trigger] linked(o.items@, ts, j),
        ends_ok(o), o.items@.no_duplicates(),
    ensures o.wf(ts),
{
    reveal(Queue::wf);
    let q = o.items@;
    assert forall|j: int| 0 <= j < q.len() implies {
        &&& (#[trigger] q[j]) < ts.len()
        &&& ts[q[j] as int].next == (if j + 1 < q.len() { Some(q[j + 1]) } else { None })
        &&& ts[q[j] as int].prev == (if j > 0 { Some(q[j - 1]) } else { None })
    } by { assert(linked(q, ts, j)); }
}

proof fn lemma_unlinked_ends(old: Queue, new: Queue, a: Seq<Thread>, b: Seq<Thread>, i: int)
    requires unlinked(old, new, a, b, i),
    ensures ends_ok(new), new.items@.no_duplicates(),
{
    let (q, r) = (old.items@, new.items@);
    lemma_link(old, a, i);
    assert(q.no_duplicates() && old.head == Some(q[0]) && old.tail == Some(q.last())) by {
        reveal(Queue::wf);
    }
    assert forall|j: int, k: int| 0 <= j < k < r.len() implies r[j] != r[k] by {
        assert(r[j] == q[if j < i { j } else { j + 1 }]);
        assert(r[k] == q[if k < i { k } else { k + 1 }]);
    }
}

/// What `wf` says about member `k`.
proof fn lemma_link(o: Queue, a: Seq<Thread>, k: int)
    requires o.wf(a), 0 <= k < o.items@.len(),
    ensures ({
        let q = o.items@;
        &&& q[k] < a.len()
        &&& a[q[k] as int].next == (if k + 1 < q.len() { Some(q[k + 1]) } else { None })
        &&& a[q[k] as int].prev == (if k > 0 { Some(q[k - 1]) } else { None })
    }),
{
    reveal(Queue::wf);
}

proof fn lemma_unlinked_member(
    old: Queue, new: Queue, a: Seq<Thread>, b: Seq<Thread>, i: int, j: int)
    requires unlinked(old, new, a, b, i), 0 <= j < new.items@.len(),
    ensures ({
        let r = new.items@;
        &&& r[j] < b.len()
        &&& b[r[j] as int].next == (if j + 1 < r.len() { Some(r[j + 1]) } else { None })
        &&& b[r[j] as int].prev == (if j > 0 { Some(r[j - 1]) } else { None })
    }),
{
    let (q, r) = (old.items@, new.items@);
    let k = if j < i { j } else { j + 1 };
    assert(q.no_duplicates()) by { reveal(Queue::wf); }
    lemma_link(old, a, i);
    lemma_link(old, a, k);
    assert(r[j] == q[k] && q[k] != q[i]);
    if i > 0 { assert((q[k] == q[i - 1]) == (k == i - 1)); }
    if i + 1 < q.len() { assert((q[k] == q[i + 1]) == (k == i + 1)); }
    if j + 1 < r.len() { assert(r[j + 1] == q[if j + 1 < i { j + 1 } else { j + 2 }]); }
    if j > 0 { assert(r[j - 1] == q[if j - 1 < i { j - 1 } else { j }]); }
}

proof fn lemma_without_is_remove(q: Seq<usize>, i: int)
    requires q.no_duplicates(), 0 <= i < q.len(),
    ensures without(q, q[i]) == q.remove(i),
    decreases q.len(),
{
    reveal(Seq::filter);
    let rest = q.drop_last();
    if i == q.len() - 1 {
        assert(!rest.contains(q[i]));
        lemma_without_nothing(rest, q[i]);
        assert(q.remove(i) =~= rest);
    } else {
        assert(rest[i] == q[i]);
        lemma_without_is_remove(rest, i);
        assert(q.remove(i) =~= rest.remove(i).push(q.last()));
    }
}

proof fn lemma_without_nothing(q: Seq<usize>, t: usize)
    requires !q.contains(t),
    ensures without(q, t) == q,
    decreases q.len(),
{
    reveal(Seq::filter);
    if q.len() > 0 {
        let rest = q.drop_last();
        assert forall|x: usize| rest.contains(x) implies q.contains(x) by {
            assert(q[rest.index_of(x)] == x);
        }
        lemma_without_nothing(rest, t);
        assert(q.last() != t) by { assert(q[q.len() - 1] == q.last()); }
        assert(rest.push(q.last()) =~= q);
    }
    assert(without(q, t) =~= q);
}

/// What `without` means.
proof fn lemma_without(q: Seq<usize>, t: usize)
    requires q.no_duplicates(),
    ensures
        forall|x: usize| #[trigger] without(q, t).contains(x) <==> q.contains(x) && x != t,
        without(q, t).no_duplicates(),
    decreases q.len(),
{
    reveal(Seq::filter);
    if q.len() > 0 {
        let rest = q.drop_last();
        lemma_without(rest, t);
        lemma_push(without(rest, t), q.last());
        lemma_push(rest, q.last());
        assert(rest.push(q.last()) =~= q);
        assert(!rest.contains(q.last())) by {
            if rest.contains(q.last()) {
                let i = rest.index_of(q.last());
                assert(q[i] == q[q.len() - 1]);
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
    ts: &mut [Thread], t: usize, ctx: Context, space: usize, priority: usize)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx == ctx,
        final(ts)@[t as int].space == space,
        final(ts)@[t as int].priority == priority,
        !final(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
{
    ts[t].ctx = ctx;
    ts[t].space = space;
    ts[t].priority = priority;
    ts[t].stopping = false;
    proof { reveal(Queue::wf); }
}

pub fn set_stopping(ts: &mut [Thread], t: usize, stopping: bool)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int] == (Thread { stopping, ..old(ts)@[t as int] }),
{
    ts[t].stopping = stopping;
    proof { reveal(Queue::wf); }
}

pub fn set_credit(ts: &mut [Thread], t: usize, credit: usize)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int] == (Thread { credit, ..old(ts)@[t as int] }),
{
    ts[t].credit = credit;
    proof { reveal(Queue::wf); }
}

pub fn set_space(ts: &mut [Thread], t: usize, space: usize)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx == old(ts)@[t as int].ctx,
        final(ts)@[t as int].space == space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
        final(ts)@[t as int].stopping == old(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
{
    ts[t].space = space;
    proof { reveal(Queue::wf); }
}

pub fn set_state(ts: &mut [Thread], t: usize, state: State)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == state,
        final(ts)@[t as int].ctx == old(ts)@[t as int].ctx,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
        final(ts)@[t as int].stopping == old(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
{
    ts[t].state = state;
    proof { reveal(Queue::wf); }
}

pub fn set_context(ts: &mut [Thread], t: usize, ctx: Context)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].ctx == ctx,
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
        final(ts)@[t as int].stopping == old(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
{
    ts[t].ctx = ctx;
    proof { reveal(Queue::wf); }
}

pub fn set_message(ts: &mut [Thread], t: usize, m: u64, badge: u64, gift: bool)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx@ == with_message(old(ts)@[t as int].ctx@, m, badge, gift),
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
        final(ts)@[t as int].stopping == old(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
{
    ts[t].ctx.set_message(m, badge, gift);
    proof { reveal(Queue::wf); }
}

pub fn set_result(ts: &mut [Thread], t: usize, v: u64)
    requires t < old(ts)@.len(),
    ensures
        only_thread_changed(old(ts)@, final(ts)@, t as int),
        final(ts)@[t as int].state == old(ts)@[t as int].state,
        final(ts)@[t as int].ctx@ == with_result(old(ts)@[t as int].ctx@, v),
        final(ts)@[t as int].space == old(ts)@[t as int].space,
        final(ts)@[t as int].priority == old(ts)@[t as int].priority,
        final(ts)@[t as int].stopping == old(ts)@[t as int].stopping,
        final(ts)@[t as int].credit == old(ts)@[t as int].credit,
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

proof fn lemma_push_front(q: Seq<usize>, t: usize)
    ensures
        forall|x: usize| #[trigger] (seq![t] + q).contains(x) <==> q.contains(x) || x == t,
        q.no_duplicates() && !q.contains(t) ==> (seq![t] + q).no_duplicates(),
{
    let n = seq![t] + q;
    assert forall|x: usize| #[trigger] n.contains(x) <==> q.contains(x) || x == t by {
        if q.contains(x) { let i = q.index_of(x); assert(n[i + 1] == x); }
        if n.contains(x) && x != t { let i = n.index_of(x); assert(q[i - 1] == x); }
        assert(n[0] == t);
    }
    if q.no_duplicates() && !q.contains(t) {
        assert forall|i: int, j: int| 0 <= i < n.len() && 0 <= j < n.len() && i != j implies n[i] != n[j] by {
            if i == 0 { assert(q.contains(q[j - 1])); } else if j == 0 { assert(q.contains(q[i - 1])); }
        }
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
        a.len() == b.len(),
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

/// Do we know how many guests each address space has?
#[verifier::opaque]
pub open spec fn guests_ok(guests: Seq<usize>, spaces: Seq<usize>) -> bool {
    &&& guests.len() == threads() && spaces.len() == threads()
    &&& forall|x: int| 0 <= x < threads() ==> #[trigger] guests[x] == guests_in(spaces, x)
}

pub open spec fn is_unused(t: Thread, space: int) -> bool {
    &&& t.state == State::Inactive && user_mode(t.ctx@)
    &&& t.priority == 0 && t.space == space
}

pub open spec fn is_quiet_endpoint(e: Endpoint) -> bool {
    &&& e.waiting.items@.len() == 0 && e.pending == 0
    &&& forall|ts: Seq<Thread>| #[trigger] e.waiting.wf(ts)
}

pub open spec fn fixed_of(spaces: Spaces) -> Fixed {
    Fixed { kernel_lo: spaces.kernel_lo as int, kernel_hi: spaces.kernel_hi as int }
}

proof fn lemma_kernel_homes_ok(s: Abs)
    requires
        forall|x: int| 0 <= x < threads() && (#[trigger] s.homes[x]) is Some ==>
            in_kernel_home(s.homes[x].unwrap(), s.fixed),
    ensures homes_ok(s.caps, s.homes, s.fixed),
{
    reveal(homes_ok);
}

impl Kernel {
    /// Boot: every thread inactive, every core idle.
    /// `devices` lists the endpoints that receive a device's interrupts, and `spaces` says
    /// the address space that was made for each thread.
    ///
    /// The other tables may contain anything: this fills them. Their sizes decide how
    /// many threads and endpoints there are.
    pub fn new(devices: &'static [usize], spaces: Spaces, tables: Tables) -> (k: Kernel)
        requires
            tables.fit(),
            spaces.inv(),
            maps_ok(spaces.maps(), spaces.homes(), fixed_of(spaces)),
            starts_empty(spaces),
        ensures
            k.inv(),
            k.spaces == spaces,
            forall|t: int| 0 <= t < threads() ==> #[trigger] k@.spaces[t] == t,
            forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
                (#[trigger] k@.caps[t][i]) is None,
            forall|t: int| 0 <= t < threads() ==>
                #[trigger] k@.segments[t] == (Segment { first: 0, count: 0 }),
            k@.states =~= Seq::new(threads() as nat, |i: int| State::Inactive),
            k@.current =~= Seq::new(cores() as nat, |i: int| None::<usize>),
            forall|p: int| 0 <= p < LEVELS ==> (#[trigger] k@.ready[p]).len() == 0,
            top(k@.ready, LEVELS as int) is None,
            forall|e: int| 0 <= e < endpoints() ==> (#[trigger] k@.endpoints[e]).waiting.len() == 0
                && k@.endpoints[e].pending == 0,
            k@.devices == devices@,
            forall|e: usize| e < endpoints() ==> !#[trigger] is_closing(k@, Object::Endpoint(e)),
    {
        let Tables { threads: ts, endpoints: es, cells, holders, next, prev, segments, closing, current, guests,
        } = tables;
        Self::clear_threads(ts);
        Self::clear_endpoints(es);
        Self::clear_marks(closing);
        Self::clear_cores(current);
        Self::clear_guests(guests);
        let k = Kernel {
            threads: ts,
            ready: [Queue::empty(), Queue::empty(), Queue::empty(), Queue::empty()],
            endpoints: es,
            guests,
            current,
            devices,
            spaces,
            table: CapTable::new(cells, holders, segments, next, prev),
            closing,
        };
        proof {
            k.spaces.lemma_maps();
            assert(guests_ok(k.guests@, k@.spaces)) by {
                reveal(guests_ok);
                assert forall|x: int| 0 <= x < threads() implies
                    #[trigger] k.guests@[x] == guests_in(k@.spaces, x) by {
                    lemma_no_guests(k@.spaces, x);
                }
            }
            assert forall|x: int| 0 <= x < threads() && (#[trigger] k@.homes[x]) is Some implies
                in_kernel_home(k@.homes[x].unwrap(), k@.fixed) by {
                assert(window_is_empty(k@.maps[x]));
            }
            lemma_kernel_homes_ok(k@);
        }
        proof { lemma_nothing_yet(k@); }
        proof { lemma_top(k@.ready, LEVELS as int); }
        k
    }

    fn clear_threads(ts: &mut [Thread])
        ensures
            final(ts)@.len() == old(ts)@.len(),
            forall|t: int| 0 <= t < final(ts)@.len() ==> is_unused(#[trigger] final(ts)@[t], t),
    {
        let n = ts.len();
        let mut t: usize = 0;
        while t < n
            invariant
                t <= n, n == ts@.len(), n == old(ts)@.len(),
                forall|u: int| 0 <= u < t ==> is_unused(#[trigger] ts@[u], u),
            decreases n - t,
        {
            ts[t] = Self::unused(t);
            t += 1;
        }
    }

    fn clear_cores(current: &mut [Option<usize>])
        ensures
            final(current)@.len() == old(current)@.len(),
            forall|c: int| 0 <= c < final(current)@.len() ==> (#[trigger] final(current)@[c]) is None,
    {
        let n = current.len();
        let mut c: usize = 0;
        while c < n
            invariant
                c <= n, n == current@.len(), n == old(current)@.len(),
                forall|d: int| 0 <= d < c ==> (#[trigger] current@[d]) is None,
            decreases n - c,
        {
            current[c] = None;
            c += 1;
        }
    }

    fn clear_guests(guests: &mut [usize])
        ensures
            final(guests)@.len() == old(guests)@.len(),
            forall|x: int| 0 <= x < final(guests)@.len() ==> #[trigger] final(guests)@[x] == 0,
    {
        let n = guests.len();
        let mut x: usize = 0;
        while x < n
            invariant
                x <= n, n == guests@.len(), n == old(guests)@.len(),
                forall|y: int| 0 <= y < x ==> #[trigger] guests@[y] == 0,
            decreases n - x,
        {
            guests[x] = 0;
            x += 1;
        }
    }

    fn clear_marks(marks: &mut [bool])
        ensures
            final(marks)@.len() == old(marks)@.len(),
            forall|i: int| 0 <= i < final(marks)@.len() ==> !#[trigger] final(marks)@[i],
    {
        let n = marks.len();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n, n == marks@.len(), n == old(marks)@.len(),
                forall|j: int| 0 <= j < i ==> !#[trigger] marks@[j],
            decreases n - i,
        {
            marks[i] = false;
            i += 1;
        }
    }

    fn clear_endpoints(es: &mut [Endpoint])
        ensures
            final(es)@.len() == old(es)@.len(),
            forall|e: int| 0 <= e < final(es)@.len() ==> is_quiet_endpoint(#[trigger] final(es)@[e]),
    {
        let n = es.len();
        let mut e: usize = 0;
        while e < n
            invariant
                e <= n, n == es@.len(), n == old(es)@.len(),
                forall|f: int| 0 <= f < e ==> is_quiet_endpoint(#[trigger] es@[f]),
            decreases n - e,
        {
            es[e] = Self::quiet();
            e += 1;
        }
    }

    pub fn unused(space: usize) -> (t: Thread)
        ensures
            is_unused(t, space as int),
    {
        Thread {
            ctx: Context::starting_at(0), state: State::Inactive, space,
            priority: 0, stopping: false, credit: CREDIT, next: None, prev: None,
        }
    }

    pub fn quiet() -> (e: Endpoint)
        ensures
            is_quiet_endpoint(e),
    {
        Endpoint { waiting: Queue::empty(), receivers: false, pending: 0 }
    }

    /// The first half of `handle`: what the event does, before we choose who runs.
    fn event<M: Machine>(
        &mut self, machine: &M, core: usize, ctx: &Context, event: Event) -> (r: Option<Effects>)
        requires old(self).inv(), core < cores(),
        ensures
            final(self).inv(),
            match r {
                None => final(self)@ == old(self)@,
                Some(effects) => {
                    let after = final(self)@;
                    let before = old(self)@.current[core as int];
                    &&& after == event_spec(
                            old(self)@, core as int, ctx@, event, effects.luck@)
                    &&& match effects.mmu {
                        MmuChange::Nothing => after.maps == old(self)@.maps,
                        MmuChange::Added { .. } => grew(old(self)@.maps, after.maps),
                        MmuChange::Removed(lost) => lost.covers(old(self)@.maps, after.maps),
                    }
                    &&& event_ok(old(self)@, core as int, ctx@, event)
                    &&& is_call(old(self)@, core as int, event) ==>
                            effects.halt == halt_spec(user_ran(old(self)@, core as int, ctx@), core as int)
                    &&& effects.moved matches Some(t) ==> t < threads()
                    &&& effects.moved == if is_call(old(self)@, core as int, event) {
                            moved_spec(user_ran(old(self)@, core as int, ctx@), core as int)
                        } else { None }
                    &&& effects.rearm is Some ==> before is Some
                        && may_receive(
                            old(self)@.caps[before.unwrap() as int], effects.rearm.unwrap())
                },
            },
    {
        let before = self.current[core];
        let mut stopped = None;
        let mut rearm = None;
        let mut mmu = MmuChange::Nothing;
        let mut halt = None;
        let mut moved = None;
        let mut luck = no_luck();
        if let Event::Interrupt { endpoint } = event {
            if endpoint >= self.endpoints.len() { return None; }
        }
        match before {
            Some(t) => {
                if !ctx.is_user_mode() { return None; }
                self.save(core, *ctx);
                match event {
                    Event::Interrupt { endpoint } => self.signal(endpoint, DEVICE_BIT),
                    _ => {
                        if self.threads[t].stopping {
                            self.end(core, State::Inactive);
                        } else {
                            match event {
                                Event::SystemCall => {
                                    rearm = self.acknowledged(core);
                                    let takes_back = self.is_revoke(core);
                                    if !takes_back { mmu = self.mmu_change(core); }
                                    halt = self.core_to_stop(core);
                                    moved = self.space_to_move(core);
                                    let (l, lost) = self.syscall(machine, core);
                                    luck = l;
                                    if takes_back { mmu = lost.change(); }
                                    assert(mmu is Nothing ==> self@.maps =~= old(self)@.maps);
                                }
                                Event::Fault => {
                                    self.end(core, State::Faulted);
                                    stopped = Some(t);
                                }
                                Event::TimeUp => self.preempt(core),
                                _ => {}
                            }
                        }
                    }
                }
            }
            None => {
                if let Event::Interrupt { endpoint } = event {
                    self.signal(endpoint, DEVICE_BIT);
                }
            }
        }
        Some(Effects { stopped, rearm, mmu, halt, moved, luck })
    }

    /// Do everything that one kernel entry does. Returns `None`, having changed
    /// nothing, if the event makes no sense: that would be a bug in the
    /// unverified code that called us.
    pub fn handle<M: Machine>(
        &mut self, machine: &M, core: usize, ctx: &mut Context, event: Event) -> (r: Option<Next>)
        requires old(self).inv(), core < cores(),
        ensures
            final(self).inv(),
            match r {
                None => final(self)@ == old(self)@,
                Some(next) => {
                    let after = final(self)@;
                    &&& after == handle_spec(
                            old(self)@, core as int, old(ctx)@, event, next.luck@)
                    &&& match after.current[core as int] {
                        None => next.space is None,
                        Some(t) => next.space == Some(after.spaces[t as int])
                            && (match after.homes[after.spaces[t as int] as int] {
                                Some(h) => next.root is Some && next.root.unwrap() == h.frame,
                                None => next.root is None,
                            })
                            && final(ctx)@ == after.regs[t as int] && user_mode(final(ctx)@),
                    }
                    &&& !next.changed ==>
                            after.current[core as int] == old(self)@.current[core as int]
                    &&& next.interrupt is None ==>
                        forall|c: int| 0 <= c < cores() ==> !#[trigger] outranked(after, c)
                    // If an address space gets other page tables, we say so.
                    &&& tables_said(old(self)@, after, next.tables)
                    // If a running thread has to stop from now on, its core hears of it.
                    &&& forall|t: int| #[trigger] must_halt(old(self)@, after, t) ==>
                            next.halt == Some(after.states[t]->Running_0)
                    &&& match next.mmu {
                        MmuChange::Nothing => after.maps == old(self)@.maps,
                        MmuChange::Added { .. } => grew(old(self)@.maps, after.maps),
                        MmuChange::Removed(lost) => lost.covers(old(self)@.maps, after.maps),
                    }
                    &&& next.finished ==> {
                        &&& forall|c: int| 0 <= c < cores() ==> #[trigger] after.current[c] is None
                        &&& forall|i: int| 0 <= i < after.devices.len() ==>
                                !waits_for_device(after, #[trigger] after.devices[i])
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
        let Some(effects) = self.event(machine, core, ctx, event) else { return None; };
        let Effects { stopped, rearm, mmu, halt, moved, luck } = effects;
        self.schedule(core);
        // Perhaps there is work for several cores. It is enough to tell one: when it has
        // taken a thread, it comes back here, and tells the next.
        let interrupt = self.whom_to_interrupt();
        let tables = match moved {
            None => None,
            Some(x) => Some((x, match &self.spaces.list[x] {
                Some(s) => Some(s.base), None => None,
            })),
        };
        assert(moved matches Some(x) ==>
            self@.homes[x as int] == home_of(self.spaces.list@[x as int]));
        proof {
            lemma_tables_said(old(self)@, core as int, old(ctx)@, event, luck@, tables);
        }
        assert forall|t: int| #[trigger] must_halt(old(self)@, self@, t) implies
            halt == Some(self@.states[t]->Running_0) by {
            lemma_halt(old(self)@, core as int, old(ctx)@, event, luck@, t);
        }
        match self.current[core] {
            Some(t) => {
                assert(user_mode(self@.regs[t as int]));
                *ctx = self.threads[t].ctx;
                let changed = match before { Some(b) => b != t, None => true };
                let space = self.threads[t].space;
                assert(self@.spaces[t as int] == space && space < threads());
                let root = match &self.spaces.list[space] { Some(s) => Some(s.base), None => None };
                assert(self@.homes[space as int] == home_of(self.spaces.list@[space as int]));
                Some(Next {
                    space: Some(space), thread: Some(t), root, changed, interrupt, halt, stopped,
                    rearm, mmu, tables, luck, finished: false,
                })
            }
            None => {
                let finished = self.is_finished();
                Some(Next {
                    space: None, thread: None, root: None, changed: true, interrupt, halt, stopped, rearm, mmu,
                    tables, luck, finished,
                })
            }
        }
    }

    /// If the current thread wants to stop another that is running: where.
    fn core_to_stop(&self, core: usize) -> (c: Option<usize>)
        requires self.inv(), core < cores(), self@.current[core as int] is Some,
        ensures c == halt_spec(self@, core as int),
    {
        let a = self.current[core].unwrap();
        if let Request::Stop { thread } = self.threads[a].ctx.request() {
            if let Some(t) = self.thread_right(a, thread) {
                if let State::Running(c) = self.threads[t].state { return Some(c); }
            }
        }
        None
    }

    fn space_to_move(&self, core: usize) -> (x: Option<usize>)
        requires self.inv(), core < cores(), self@.current[core as int] is Some,
        ensures x == moved_spec(self@, core as int), x matches Some(t) ==> t < threads(),
    {
        let a = self.current[core].unwrap();
        match self.threads[a].ctx.request() {
            Request::Furnish { thread, .. } | Request::Strip { thread, .. } =>
                self.whom(a, Some(thread)),
            _ => None,
        }
    }

    fn is_revoke(&self, core: usize) -> (b: bool)
        requires self.inv(), core < cores(), self@.current[core as int] is Some,
        ensures
            b == (request(self@.regs[self@.current[core as int].unwrap() as int]) is Revoke),
    {
        matches!(self.threads[self.current[core].unwrap()].ctx.request(), Request::Revoke { .. })
    }

    /// What the current thread's system call will do to the page tables, unless it takes
    /// something back: `revoke` finds out what that does.
    fn mmu_change(&self, core: usize) -> (m: MmuChange)
        requires
            self.inv(), core < cores(), self@.current[core as int] is Some,
            !(request(self@.regs[self@.current[core as int].unwrap() as int]) is Revoke),
        ensures match m {
            MmuChange::Nothing => forall|luck: Luck|
                (#[trigger] syscall_spec(self@, core as int, luck)).maps == self@.maps,
            MmuChange::Added { .. } => forall|luck: Luck|
                grew(self@.maps, (#[trigger] syscall_spec(self@, core as int, luck)).maps),
            MmuChange::Removed(lost) => forall|luck: Luck| lost.covers(
                self@.maps, (#[trigger] syscall_spec(self@, core as int, luck)).maps),
        },
    {
        hide(syscall_spec);
        proof {
            let request = request(self@.regs[self@.current[core as int].unwrap() as int]);
            assert forall|luck: Luck| !(request is Map || request is Unmap || request is Drop
                || request is Revoke) implies
                (#[trigger] syscall_spec(self@, core as int, luck)).maps == self@.maps by {
                lemma_memory_stays(self@, core as int, luck);
            }
            assert forall|luck: Luck| request is Map implies
                grew(self@.maps, (#[trigger] syscall_spec(self@, core as int, luck)).maps) by {
                lemma_map_only_adds(self@, core as int, luck);
            }
            let a = self@.current[core as int].unwrap() as int;
            assert forall|luck: Luck| request is Unmap || request is Drop implies
                only_changed(unmap_target(self@, core as int), self@.maps,
                    (#[trigger] syscall_spec(self@, core as int, luck)).maps) by {
                lemma_unmap_elsewhere(self@, core as int, luck);
            }
        }
        let a = self.current[core].unwrap();
        match self.threads[a].ctx.request() {
            Request::Map { exec, .. } => MmuChange::Added { code: exec },
            Request::Unmap { target, .. } | Request::Drop { target, .. } =>
                match self.whom(a, target) {
                    Some(t) => {
                        assert(self@.spaces[t as int] < threads());
                        MmuChange::Removed(Lost::one(self.threads[t].space))
                    }
                    None => MmuChange::Nothing,
                },
            // MMUs may also remember where tables were.
            Request::Strip { thread, .. } => match self.whom(a, Some(thread)) {
                Some(t) => MmuChange::Removed(Lost::one(t)),
                None => MmuChange::Nothing,
            },
            _ => MmuChange::Nothing,
        }
    }

    /// The endpoint whose device the current thread is acknowledging, if it is
    /// allowed to.
    fn acknowledged(&self, core: usize) -> (r: Option<usize>)
        requires self.inv(), core < cores(), self@.current[core as int] is Some,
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
        requires old(self).inv(), e < endpoints(),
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
            old(self).inv(), e < endpoints(),
            pending != 0 ==> old(self)@.endpoints[e as int].waiting.len() == 0
                || !old(self)@.endpoints[e as int].receivers,
        ensures
            final(self).inv(),
            final(self)@ == pending_spec(old(self)@, e as int, pending),
    {
        self.endpoints[e].pending = pending;
        assert(self@ =~= pending_spec(old(self)@, e as int, pending));
        proof { lemma_pending_inv(old(self)@, e as int, pending); }
        assert forall|f: int| 0 <= f < endpoints() implies
            (#[trigger] self.endpoints@[f]).waiting.wf(self.threads@) by {
            assert(old(self).endpoints@[f].waiting.wf(old(self).threads@));
        }
    }

    /// The thread on `core` has been running, and left these registers.
    fn save(&mut self, core: usize, ctx: Context)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
            user_mode(ctx@),
        ensures
            final(self).inv(),
            final(self)@ == user_ran(old(self)@, core as int, ctx@),
    {
        let t = self.current[core].unwrap();
        set_context(self.threads, t, ctx);
        assert(self@ =~= user_ran(old(self)@, core as int, ctx@));
        proof { theorem_user_code_is_harmless(old(self)@, core as int, ctx@); }
    }

    /// A core whose thread is less important than a ready one, if any: the
    /// one doing the least important thing.
    fn whom_to_interrupt(&self) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r {
            None => forall|c: int| 0 <= c < cores() ==> !#[trigger] outranked(self@, c),
            Some(c) => c < cores() && outranked(self@, c as int),
        },
    {
        let Some(p) = self.top() else { return None; };
        let mut victim: Option<usize> = None;
        let mut lowest = p;  // the victim's priority; only lower ones qualify
        let mut c = 0;
        while c < self.current.len()
            invariant
                self.inv(), c <= cores(), lowest <= p < LEVELS,
                top(self@.ready, LEVELS as int) == Some(p as int),
                match victim {
                    None => lowest == p
                        && forall|d: int| 0 <= d < c ==> !#[trigger] outranked(self@, d),
                    Some(v) => v < cores() && outranked(self@, v as int),
                },
            decreases self.current.len() - c,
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
            &&& forall|c: int| 0 <= c < cores() ==> #[trigger] self@.current[c] is None
            &&& forall|i: int| 0 <= i < self@.devices.len() ==>
                    !waits_for_device(self@, #[trigger] self@.devices[i])
        },
    {
        let mut c = 0;
        while c < self.current.len()
            invariant
                self.inv(), c <= cores(),
                forall|d: int| 0 <= d < c ==> #[trigger] self@.current[d] is None,
            decreases self.current.len() - c,
        {
            if self.current[c].is_some() { return false; }
            c += 1;
        }
        let mut i = 0;
        while i < self.devices.len()
            invariant
                self.inv(), i <= self.devices.len(),
                forall|d: int| 0 <= d < cores() ==> #[trigger] self@.current[d] is None,
                forall|j: int| 0 <= j < i ==>
                    !waits_for_device(self@, #[trigger] self@.devices[j]),
            decreases self.devices.len() - i,
        {
            let e = self.devices[i];
            if e < self.endpoints.len() && self.endpoints[e].receivers && self.first_waiter(e).is_some() {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Make an inactive thread ready to run. Fails if its capabilities break the
    /// sharing rule, together with those of other threads.
    pub fn start(&mut self, t: usize, ctx: Context, space: usize, caps: Caps, priority: usize)
        -> (ok: bool)
        requires
            old(self).inv(), t < threads(), old(self)@.states[t as int] == State::Inactive,
            user_mode(ctx@), caps_ok(first_caps(caps@, BOOT_SLOTS as int)), priority < LEVELS,
            space == t, old(self)@.spaces[t as int] == t, BOOT_SLOTS <= old(self)@.segments[t as int].count,
            window_is_empty(old(self)@.maps[space as int]),
            forall|i: int| 0 <= i < slots() ==> (#[trigger] old(self)@.caps[t as int][i]) is None,
        ensures
            final(self).inv(),
            final(self).spaces == old(self).spaces,
            ok == fits(old(self)@.caps, t as int, first_caps(caps@, BOOT_SLOTS as int)),
            final(self)@ == (if ok {
                start_spec(old(self)@, t, ctx@, space, first_caps(caps@, BOOT_SLOTS as int), priority)
            } else {
                old(self)@
            }),
    {
        if !self.does_fit(t, &caps) { return false; }
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(t); }
        self.fill(t, &caps);
        set_program(self.threads, t, ctx, space, priority);
        set_state(self.threads, t, State::Ready);
        self.ready[priority].push(self.threads, t);
        assert(self@ =~= start_spec(old(self)@, t, ctx@, space, first_caps(caps@, BOOT_SLOTS as int), priority));
        assert(self@.spaces =~= old(self)@.spaces);
        proof {
            lemma_start_inv(old(self)@, t, ctx@, space, first_caps(caps@, BOOT_SLOTS as int), priority);
        }
        true
    }

    /// Put a program's first capabilities into the slots of thread `t`. This looks at
    /// every slot, but only happens at boot.
    fn fill(&mut self, t: usize, caps: &Caps)
        requires
            old(self).inv(), t < threads(), BOOT_SLOTS <= old(self)@.segments[t as int].count,
            forall|i: int| 0 <= i < slots() ==> (#[trigger] old(self)@.caps[t as int][i]) is None,
        ensures
            final(self).table.inv(), final(self).table.segs() == old(self).table.segs(),
            final(self).table.caps() == old(self)@.caps.update(
                t as int, first_caps(caps@, BOOT_SLOTS as int)),
            final(self).threads == old(self).threads, final(self).ready == old(self).ready,
            final(self).endpoints == old(self).endpoints,
            final(self).current == old(self).current, final(self).spaces == old(self).spaces,
            final(self).devices == old(self).devices, final(self).closing == old(self).closing,
            final(self).guests == old(self).guests,
    {
        let ghost all = self@.caps;
        let mut i: usize = 0;
        proof {
            assert(caps_ok(all[t as int]));
            assert(first_caps(caps@, 0) =~= all[t as int]);
            assert(all.update(t as int, first_caps(caps@, 0)) =~= all);
        }
        while i < BOOT_SLOTS
            invariant
                i <= BOOT_SLOTS, t < threads(), all == old(self)@.caps, all.len() == threads(),
                self.table.inv(), self.table.segs() == old(self).table.segs(),
                BOOT_SLOTS <= old(self)@.segments[t as int].count,
                self.table.caps() == all.update(t as int, first_caps(caps@, i as int)),
                self.threads == old(self).threads, self.ready == old(self).ready,
                self.endpoints == old(self).endpoints, self.current == old(self).current,
                self.spaces == old(self).spaces, self.devices == old(self).devices,
                self.closing == old(self).closing, self.guests == old(self).guests,
            decreases BOOT_SLOTS - i,
        {
            let ghost now = self.table.caps();
            proof {
                assert(first_caps(caps@, i as int).update(i as int, caps@[i as int])
                    =~= first_caps(caps@, i + 1));
                assert(with_cap(now, t as int, i as int, caps@[i as int])
                    =~= all.update(t as int, first_caps(caps@, i + 1)));
            }
            if let Some(c) = caps[i] {
                match self.table.find(c.object) {
                    Some((u, j)) => self.table.put_beside(t, i, u, j, c),
                    None => self.table.put_first(t, i, c),
                }
            } else {
                assert(first_caps(caps@, i as int) =~= first_caps(caps@, i + 1));
            }
            i += 1;
        }
    }

    /// Give a thread that has no slots these. That fails if somebody has some of them.
    pub fn give_slots(&mut self, t: usize, seg: Segment) -> (ok: bool)
        requires
            old(self).inv(), t < threads(), is_off(old(self)@.states[t as int]),
            seg.first + seg.count <= slots(), old(self)@.segments[t as int].count == 0,
        ensures
            final(self).inv(), final(self).spaces == old(self).spaces,
            ok == CapTable::is_free(old(self)@.segments, seg),
            final(self)@ == (if ok { with_segment(old(self)@, t as int, seg) } else { old(self)@ }),
    {
        self.grow(t, seg.first, seg.count)
    }

    fn grow(&mut self, t: usize, first: usize, n: usize) -> (ok: bool)
        requires
            old(self).inv(), t < threads(), is_off(old(self)@.states[t as int]),
            old(self)@.segments[t as int].count == 0 || old(self)@.segments[t as int].first == first,
            first + old(self)@.segments[t as int].count + n <= slots(),
        ensures
            final(self).inv(), final(self).spaces == old(self).spaces,
            ({
                let have = old(self)@.segments[t as int].count;
                let more = Segment { first: (first + have) as usize, count: n };
                let new = Segment { first, count: (have + n) as usize };
                &&& ok == CapTable::is_free(old(self)@.segments, more)
                &&& final(self)@ == (if ok { with_segment(old(self)@, t as int, new) }
                        else { old(self)@ })
            }),
    {
        let ghost have = self@.segments[t as int].count;
        let ghost new = Segment { first, count: (have + n) as usize };
        let ok = self.table.grow(t, first, n);
        assert(self@ =~= (if ok { with_segment(old(self)@, t as int, new) } else { old(self)@ }));
        proof { if ok { lemma_segment_inv(old(self)@, t as int, new); } }
        ok
    }

    /// Can thread `t` have these capabilities, given what the others have?
    #[allow(unused_variables)] // only the proof uses some of them
    fn does_fit(&self, t: usize, caps: &Caps) -> (ok: bool)
        requires
            self.inv(), t < threads(), caps_ok(first_caps(caps@, BOOT_SLOTS as int)),
            forall|i: int| 0 <= i < slots() ==> (#[trigger] self@.caps[t as int][i]) is None,
        ensures ok == fits(self@.caps, t as int, first_caps(caps@, BOOT_SLOTS as int)),
    {
        let ghost all = first_caps(caps@, BOOT_SLOTS as int);
        let mut i: usize = 0;
        while i < BOOT_SLOTS
            invariant
                self.inv(), t < threads(), i <= BOOT_SLOTS, caps_ok(all),
                all == first_caps(caps@, BOOT_SLOTS as int),
                forall|i: int| 0 <= i < slots() ==> (#[trigger] self@.caps[t as int][i]) is None,
                forall|l: int| 0 <= l < i ==> #[trigger] fits_one(self@.caps, t as int, all, l),
            decreases BOOT_SLOTS - i,
        {
            assert(all[i as int] == caps@[i as int]);
            if let Some(c) = caps[i] {
                if c.mapped.is_some() {
                    assert(!fits_one(self@.caps, t as int, all, i as int));
                    return false;
                }
                let mut j: usize = 0;
                while j < BOOT_SLOTS
                    invariant
                        self.inv(), t < threads(), i < BOOT_SLOTS, j <= BOOT_SLOTS, caps_ok(all),
                        all == first_caps(caps@, BOOT_SLOTS as int), all[i as int] == Some(c),
                        forall|l: int| 0 <= l < j ==> #[trigger] fits_two(
                            self@.caps, t as int, all, i as int, t as int, l),
                    decreases BOOT_SLOTS - j,
                {
                    assert(all[j as int] == caps@[j as int]);
                    if let Some(d) = caps[j] {
                        if i != j && !are_compatible(&c, &d) {
                            assert(!fits_two(
                                self@.caps, t as int, all, i as int, t as int, j as int));
                            assert(!fits_one(self@.caps, t as int, all, i as int));
                            return false;
                        }
                    }
                    assert(fits_two(self@.caps, t as int, all, i as int, t as int, j as int));
                    j += 1;
                }
                if let Some((u, j)) = self.find_conflict(&c) {
                    assert(!fits_two(self@.caps, t as int, all, i as int, u as int, j as int));
                    assert(!fits_one(self@.caps, t as int, all, i as int));
                    return false;
                }
                assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() implies
                    #[trigger] fits_two(self@.caps, t as int, all, i as int, u, j) by {
                    if u == t && j >= BOOT_SLOTS { assert(all[j] is None); }
                    if u != t { assert(self@.caps[u][j] is Some ==>
                        compatible(c, self@.caps[u][j].unwrap())); }
                }
            }
            assert(fits_one(self@.caps, t as int, all, i as int));
            i += 1;
        }
        assert forall|l: int| 0 <= l < slots() implies
            #[trigger] fits_one(self@.caps, t as int, all, l) by {
            if l >= BOOT_SLOTS { assert(all[l] is None); }
        }
        true
    }

    /// Does somebody have something that cannot exist next to `c`?
    fn find_conflict(&self, c: &Cap) -> (r: Option<(usize, usize)>)
        requires self.inv(), cap_ok(*c),
        ensures match r {
            Some((u, j)) => u < threads() && j < slots()
                && self@.caps[u as int][j as int] is Some
                && !compatible(*c, self@.caps[u as int][j as int].unwrap()),
            None => forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots()
                && (#[trigger] self@.caps[u][j]) is Some ==>
                    compatible(*c, self@.caps[u][j].unwrap()),
        },
    {
        let n = self.threads.len();
        let mut u: usize = 0;
        while u < n
            invariant
                self.inv(), cap_ok(*c), u <= n, n == threads(),
                forall|v: int, l: int| 0 <= v < u && 0 <= l < slots()
                    && (#[trigger] self@.caps[v][l]) is Some ==>
                        compatible(*c, self@.caps[v][l].unwrap()),
            decreases n - u,
        {
            let m = self.table.count(u);
            assert(caps_ok(self@.caps[u as int]));
            let mut j: usize = 0;
            while j < m
                invariant
                    self.inv(), cap_ok(*c), u < n, n == threads(), j <= m,
                    m == self@.segments[u as int].count, caps_ok(self@.caps[u as int]), m <= slots(),
                    forall|l: int| 0 <= l < j && (#[trigger] self@.caps[u as int][l]) is Some ==>
                        compatible(*c, self@.caps[u as int][l].unwrap()),
                decreases m - j,
            {
                if let Some(d) = self.table.get(u, j) {
                    if !are_compatible(c, &d) { return Some((u, j)); }
                }
                j += 1;
            }
            u += 1;
        }
        None
    }

    /// Decide who runs next on `core`.
    pub fn schedule(&mut self, core: usize)
        requires old(self).inv(), core < cores(),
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
            old(self).inv(), core < cores(), p < LEVELS, old(self)@.current[core as int] is None,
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
        let t = self.ready[p].pop(self.threads).unwrap();
        set_state(self.threads, t, State::Running(core));
        self.current[core] = Some(t);
        assert(self@ =~= dispatch_spec(old(self)@, core as int, p as int));
        proof { lemma_dispatch_inv(old(self)@, core as int, p as int); }
    }

    /// Carry out the system call the thread on `core` has just made.
    /// For REVOKE, the second result says which address spaces may have lost something.
    pub fn syscall<M: Machine>(&mut self, machine: &M, core: usize) -> (r: (Ghost<Luck>, Lost))
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(), final(self)@ == syscall_spec(old(self)@, core as int, r.0@),
            request(old(self)@.regs[old(self)@.current[core as int].unwrap() as int]) is Revoke ==>
                r.1.covers(old(self)@.maps, final(self)@.maps),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        assert(self@.states[a as int] is Running);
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
                match (self.receive_right(a, slot), self.my_slot(a, into)) {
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
                    self.my_slot(a, into)) {
                    (Some((e, badge)), Some(r), Some(into)) => {
                        let v = self.check_pass(a, pass);
                        if v == OK { self.call(core, e, badge, msg, pass, r, reply_slot, into) }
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
            Request::Map { target, slot, address, write, live, exec } =>
                match self.whom(a, target) {
                    Some(t) => return (
                        self.map(core, t, slot, address, write, live, exec), Lost::nothing()),
                    None => self.finish(core, NO_CAPABILITY),
                },
            Request::Unmap { target, slot } => match self.whom(a, target) {
                Some(t) => self.unmap(core, t, slot),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Drop { target, slot } => match self.whom(a, target) {
                Some(t) => self.drop_cap(core, t, slot),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Give { thread, pass, into } => {
                match (self.whom(a, Some(thread)), self.slot_of(self.whom(a, Some(thread)), into)) {
                    (Some(t), Some(into)) => self.hand_over(core, a, pass, t, into),
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
            Request::Take { thread, slot, into } => {
                match (self.whom(a, Some(thread)), self.my_slot(a, into)) {
                    (Some(t), Some(into)) => {
                        let pass = Pass {
                            slot, send: false, receive: false, grant: false, whole: true,
                            badge: None,
                        };
                        self.hand_over(core, t, Some(pass), a, into)
                    }
                    _ => self.finish(core, NO_CAPABILITY),
                }
            }
            Request::Start { thread, pc, argument, priority } =>
                match self.whom(a, Some(thread)) {
                    Some(t) => self.run(core, t, pc, argument, priority),
                    None => self.finish(core, NO_CAPABILITY),
                },
            Request::Stop { thread } => match self.thread_right(a, thread) {
                Some(t) => self.stop(core, t),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Exit => self.end(core, State::Inactive),
            Request::Split { slot, at, into } => match self.my_slot(a, into) {
                Some(into) => self.split(core, slot, at, into),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Merge { slot, other } => self.merge(core, slot, other),
            Request::Furnish { thread, slot } => match self.whom(a, Some(thread)) {
                Some(t) => self.furnish(machine, core, t, slot),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Strip { thread, slot } => match self.whom(a, Some(thread)) {
                Some(t) => self.strip(core, t, slot),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Equip { thread, slot } => match self.whom(a, Some(thread)) {
                Some(t) => self.equip(core, t, slot),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Unequip { thread } => match self.whom(a, Some(thread)) {
                Some(t) => self.unequip(core, t),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Join { thread, target } => match self.whom(a, Some(thread)) {
                Some(t) => self.join(core, t, target),
                None => self.finish(core, NO_CAPABILITY),
            },
            Request::Open { slot, badge } => self.open(core, slot, badge),
            Request::Close { slot } => self.close(core, slot),
            Request::Revoke { slot, force } => return self.revoke(core, slot, force),
            Request::Unknown => self.finish(core, BAD_CALL),
        }
        (no_luck(), Lost::nothing())
    }

    fn lookup(&self, t: usize, slot: u64) -> (c: Option<Cap>)
        requires self.inv(), t < threads(),
        ensures
            c == cap_at(self@.caps[t as int], slot),
            c is Some ==> slot < self@.segments[t as int].count,
    {
        if slot < self.table.count(t) as u64 { self.table.get(t, slot as usize) } else { None }
    }

    fn send_right(&self, t: usize, slot: u64) -> (r: Option<(usize, u64)>)
        requires self.inv(), t < threads(),
        ensures
            r == send_right(self@.caps[t as int], slot),
            r matches Some((e, badge)) ==>
                e < endpoints() && may_send(self@.caps[t as int], e, badge),
    {
        proof { lemma_rights(self@.caps[t as int], slot); }
        match self.lookup(t, slot) {
            Some(Cap { object: Object::Endpoint(e), send, badge, .. }) =>
                if send { Some((e, badge)) } else { None },
            _ => None,
        }
    }

    fn receive_right(&self, t: usize, slot: u64) -> (r: Option<usize>)
        requires self.inv(), t < threads(),
        ensures
            r == receive_right(self@.caps[t as int], slot),
            r matches Some(e) ==> e < endpoints() && may_receive(self@.caps[t as int], e),
    {
        proof { lemma_rights(self@.caps[t as int], slot); }
        match self.lookup(t, slot) {
            Some(Cap { object: Object::Endpoint(e), receive, .. }) =>
                if receive { Some(e) } else { None },
            _ => None,
        }
    }

    fn slot_of(&self, who: Option<usize>, into: Option<u64>) -> (r: Option<Option<usize>>)
        requires self.inv(), who matches Some(t) ==> t < threads(),
        ensures
            r == into_of(self@, who, into),
            r is Some ==> slot_ok(self@.segments[who.unwrap() as int], r.unwrap()),
    {
        match who { Some(t) => self.my_slot(t, into), None => None }
    }

    /// A slot of this thread, for a capability that it may get.
    fn my_slot(&self, t: usize, into: Option<u64>) -> (r: Option<Option<usize>>)
        requires self.inv(), t < threads(),
        ensures
            r == into_spec(self@.segments[t as int], into),
            r is Some ==> slot_ok(self@.segments[t as int], r.unwrap()),
    {
        match into {
            None => Some(None),
            Some(i) => if i < self.table.count(t) as u64 { Some(Some(i as usize)) } else { None },
        }
    }

    fn thread_right(&self, a: usize, who: u64) -> (r: Option<usize>)
        requires self.inv(), a < threads(),
        ensures
            r == thread_right(self@.caps[a as int], who),
            r matches Some(t) ==> t < threads() && may_control(self@.caps[a as int], t),
    {
        proof { lemma_rights(self@.caps[a as int], who); }
        let (slot, index) = (who % 0x1_0000_0000, who / 0x1_0000_0000);
        match self.lookup(a, slot) {
            Some(Cap { object: Object::Range { of: Kind::Threads, first, count }, own, .. }) =>
                if own && index < count as u64 { Some(first + index as usize) } else { None },
            _ => None,
        }
    }

    fn whom(&self, a: usize, target: Option<u64>) -> (r: Option<usize>)
        requires self.inv(), a < threads(),
        ensures
            r == whom(self@, a as int, target),
            r matches Some(t) ==> t < threads()
                && (if target is None { t == a } else { is_off(self@.states[t as int]) }),
    {
        let Some(slot) = target else { return Some(a); };
        let t = self.thread_right(a, slot)?;
        match self.threads[t].state {
            State::Inactive | State::Faulted => Some(t),
            _ => None,
        }
    }

    /// Pass on a capability from `x` to `y`. One of them is the caller, and the
    /// other is off.
    fn hand_over(&mut self, core: usize, x: usize, pass: Option<Pass>, y: usize,
        into: Option<usize>)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
            x < threads(), y < threads(), x != y, slot_ok(old(self)@.segments[y as int], into),
            !is_waiting(old(self)@.states[y as int]),
        ensures
            final(self).inv(),
            final(self)@ == hand_over_spec(
                old(self)@, core as int, x as int, pass, y as int, into),
    {
        let v = self.check_pass(x, pass);
        if v != OK { return self.finish(core, v); }
        let m = self.moved(x, pass, y, into);
        if m.is_none() { return self.finish(core, IN_USE); }
        self.finish(core, OK);
        self.transfer(x, y, m, Ghost(pass), Ghost(into));
    }

    /// Start thread `t`, which is off.
    fn run(&mut self, core: usize, t: usize, pc: u64, argument: u64, priority: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
            t < threads(), is_off(old(self)@.states[t as int]),
        ensures
            final(self).inv(),
            final(self)@ == run_spec(old(self)@, core as int, t, pc, argument, priority),
    {
        let a = self.current[core].unwrap();
        assert(self@.priorities[a as int] < LEVELS);
        if priority > self.threads[a].priority as u64 {
            return self.finish(core, NO_CAPABILITY);
        }
        let p = priority as usize;
        let mut ctx = Context::starting_at(pc);
        ctx.set_result(argument);
        let space = self.threads[t].space;
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(t); }
        set_program(self.threads, t, ctx, space, p);
        set_state(self.threads, t, State::Ready);
        self.ready[p].push(self.threads, t);
        assert(self@ =~= begin_spec(old(self)@, t, ctx@, p));
        proof { lemma_begin_inv(old(self)@, t, ctx@, p); }
        self.finish(core, OK);
    }

    fn stop(&mut self, core: usize, t: usize)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
        ensures final(self).inv(), final(self)@ == stop_spec(old(self)@, core as int, t),
    {
        if let State::Running(_) = self.threads[t].state {
            set_stopping(self.threads, t, true);
            let ghost s2 = Abs {
                stopping: old(self)@.stopping.update(t as int, true), ..old(self)@
            };
            assert(self@ =~= s2);
            assert(s2.inv());
            return self.finish(core, WOULD_BLOCK);
        }
        self.unqueue(t);
        self.finish(core, OK);
    }

    /// Thread `t` leaves whichever queue it is in, and is off.
    fn unqueue(&mut self, t: usize)
        requires old(self).inv(), t < threads(), !(old(self)@.states[t as int] is Running),
        ensures
            final(self).table == old(self).table, final(self).inv(), final(self)@ == unqueue_spec(old(self)@, t),
    {
        proof { self.lemma_queues_disjoint(); }
        assert(self@.priorities[t as int] < LEVELS);
        match self.threads[t].state {
            State::Ready => {
                let p = self.threads[t].priority;
                assert(self@.ready[p as int].contains(t));
                self.ready[p].remove(self.threads, t);
            }
            State::BlockedSending { endpoint, .. } => {
                self.endpoints[endpoint].waiting.remove(self.threads, t);
            }
            State::BlockedReceiving { endpoint, .. } => {
                self.endpoints[endpoint].waiting.remove(self.threads, t);
            }
            _ => {}
        }
        set_state(self.threads, t, State::Inactive);
        set_stopping(self.threads, t, false);
        assert(self@ =~= unqueue_spec(old(self)@, t));
        proof { lemma_unqueue_inv(old(self)@, t); }
    }

    /// The thread on `core` ends.
    fn end(&mut self, core: usize, state: State)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, is_off(state),
        ensures final(self).inv(), final(self)@ == end_spec(old(self)@, core as int, state),
    {
        let a = self.current[core].unwrap();
        let last_words = self.send_right(a, LAST_WORDS as u64);
        set_state(self.threads, a, state);
        set_stopping(self.threads, a, false);
        self.current[core] = None;
        assert(self@ =~= ended_spec(old(self)@, core as int, state));
        proof { lemma_ended_inv(old(self)@, core as int, state); }
        if let Some((e, badge)) = last_words { self.signal(e, 1u64 << (badge % 63)); }
    }

    /// Map a page in the address space of thread `t`.
    fn map(&mut self, core: usize, t: usize, slot: u64, address: u64, write: bool, live: bool,
        exec: bool) -> (luck: Ghost<Luck>)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
        ensures
            final(self).inv(),
            final(self)@ == map_spec(
                old(self)@, core as int, t as int, slot, address, write, live, exec, luck@),
    {
        let Some(c) = self.lookup(t, slot) else {
            self.finish(core, NO_CAPABILITY);
            return no_luck();
        };
        assert(caps_ok(self@.caps[t as int]) && self@.caps[t as int][slot as int] == Some(c));
        let (frame, pages, is_live) = match c.object {
            Object::Memory { frame, pages, live } => (frame, pages, live),
            _ => {
                self.finish(core, NO_CAPABILITY);
                return no_luck();
            }
        };
        if !c.receive || c.send != write || is_live != live || c.mapped.is_some()
            || exec && (write || live) {
            self.finish(core, IN_USE);
            return no_luck();
        }
        let n = address / 4096;
        let sensible = address % 4096 == 0 && WINDOW <= n && pages <= WINDOW_PAGES
            && n <= WINDOW + WINDOW_PAGES - pages && self.is_outside(frame, pages)
            && (!self.is_registers(frame) || live && frame + pages * 4096 <= self.spaces.ram)
            && (pages < 0x200 || n % 0x200 == frame / 4096 % 0x200)
            && (pages < 0x10_0000 || n % 0x4_0000 == frame / 4096 % 0x4_0000);
        if !sensible {
            self.finish(core, CANNOT_MAP);
            return no_luck();
        }
        let page = n - WINDOW;
        let range = Range {
            start: n, pages, frame,
            perms: Perms { user: true, write, exec, device: self.is_registers(frame) },
        };
        assert(range == range_for(c, page as int, exec));
        let space = self.threads[t].space;
        assert(self@.spaces[t as int] == space && space < threads());
        proof { self.spaces.lemma_maps(); }
        if !self.spaces.map_range(space, range) {
            assert(self@ =~= old(self)@);
            self.finish(core, CANNOT_MAP);
            return Ghost(Luck { room: false, order: Seq::empty() });
        }
        let at = At::Window { page, code: exec };
        self.table.set(t, slot as usize, Some(Cap { mapped: Some(at), ..c }));
        proof {
            let s2 = place_spec(old(self)@, t as int, slot as int, c, page as int, exec);
            assert(self@ =~= s2);
            lemma_place_inv(old(self)@, t as int, slot as int, c, page as int, exec);
        }
        self.finish(core, OK);
        no_luck()
    }

    fn is_registers(&self, frame: u64) -> (b: bool)
        requires self.inv(),
        ensures b == is_registers(frame as int),
    {
        frame < self.spaces.ram
    }

    fn is_outside(&self, frame: u64, pages: u64) -> (b: bool)
        requires frame + pages * 4096 <= 0x1_0000_0000_0000,
        ensures b == is_outside(self@, frame as int, pages as int),
    {
        frame + pages * 4096 <= self.spaces.kernel_lo || self.spaces.kernel_hi <= frame
    }

    fn furnish<M: Machine>(&mut self, machine: &M, core: usize, t: usize, slot: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
        ensures
            final(self).inv(), final(self)@ == furnish_spec(old(self)@, core as int, t, slot),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        assert(self@.caps[a as int][slot as int] == Some(c));
        let (frame, pages, live) = match c.object {
            Object::Memory { frame, pages, live } => (frame, pages, live),
            _ => return self.finish(core, IN_USE),
        };
        assert(self@.homes[t as int] == home_of(self.spaces.list@[t as int]));
        if !self.is_undivided(a, slot as usize, &c) || live || self.spaces.list[t].is_some()
            || !self.is_outside(frame, pages) || self.is_registers(frame) {
            return self.finish(core, IN_USE);
        }
        let space = Space::new(machine.table_memory(frame, pages), frame);
        proof { assert(space.map() =~= IMap::<int, Mapping>::empty()); }
        self.spaces.add_tables(t, space);
        let at = At::Tables { space: t };
        self.table.set(a, slot as usize, Some(Cap { mapped: Some(at), ..c }));
        assert(self@ =~= furnished_spec(old(self)@, a as int, slot as int, c, t));
        proof { lemma_furnished_inv(old(self)@, a as int, slot as int, c, t); }
        self.finish(core, OK);
    }

    fn join(&mut self, core: usize, t: usize, target: Option<u64>)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
            is_off(old(self)@.states[t as int]),
        ensures
            final(self).inv(), final(self)@ == join_spec(old(self)@, core as int, t, target),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        assert(self@.spaces[a as int] < threads() && self@.spaces[t as int] < threads());
        let x = match target {
            None => self.threads[a].space,
            Some(who) => match self.thread_right(a, who) {
                Some(u) => {
                    assert(self@.spaces[u as int] < threads());
                    if u == t { t } else { self.threads[u].space }
                }
                None => return self.finish(core, NO_CAPABILITY),
            },
        };
        if self.table.count(t) != 0 { return self.finish(core, IN_USE); }
        assert(has_nothing_mapped(self@.caps[t as int]));
        self.count_guest(t, x);
        set_space(self.threads, t, x);
        assert(self@ =~= moved_to(old(self)@, t as int, x));
        proof { lemma_moved_to_inv(old(self)@, t as int, x); }
        self.finish(core, OK);
    }

    /// Count thread `t` in address space `x` from now on. It has yet to move there.
    fn count_guest(&mut self, t: usize, x: usize)
        requires old(self).inv(), t < threads(), x < threads(),
        ensures
            final(self)@ == old(self)@, final(self).threads == old(self).threads,
            final(self).ready == old(self).ready, final(self).endpoints == old(self).endpoints,
            final(self).spaces == old(self).spaces, final(self).table == old(self).table,
            guests_ok(final(self).guests@, old(self)@.spaces.update(t as int, x)),
    {
        let ghost spaces = self@.spaces;
        assert(spaces[t as int] < threads());
        let from = self.threads[t].space;
        proof {
            reveal(guests_ok);
            assert forall|y: int| 0 <= y < threads() implies
                #[trigger] guests_in(spaces.update(t as int, x), y) == guests_in(spaces, y)
                    - (if spaces[t as int] == y && t != y { 1int } else { 0 })
                    + (if x == y && t != y { 1int } else { 0 })
                && 0 <= guests_in(spaces, y) <= threads()
                && 0 <= guests_in(spaces.update(t as int, x), y) <= threads() by {
                lemma_guest_moves(spaces, t as int, x, y);
                lemma_no_guests(spaces, y);
                lemma_no_guests(spaces.update(t as int, x), y);
            }
            assert(guests_in(spaces.update(t as int, x), from as int) >= 0);
            assert(guests_in(spaces.update(t as int, x), x as int) <= threads());
            assert(self.guests@[from as int] == guests_in(spaces, from as int));
            assert(self.guests@[x as int] == guests_in(spaces, x as int));
        }
        if from == x { 
            assert(spaces.update(t as int, x) =~= spaces);
            return;
        }
        if from != t { self.guests[from] = self.guests[from] - 1; }
        if x != t { self.guests[x] = self.guests[x] + 1; }
    }

    fn strip(&mut self, core: usize, t: usize, slot: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
        ensures
            final(self).inv(), final(self)@ == strip_spec(old(self)@, core as int, t, slot),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        assert(self@.caps[a as int][slot as int] == Some(c));
        let used_for = match c.mapped { Some(At::Tables { space }) => Some(space), _ => None };
        if used_for.is_none() || used_for.unwrap() != t { return self.finish(core, IN_USE); }
        let (frame, pages) = match c.object {
            Object::Memory { frame, pages, .. } => (frame, pages),
            _ => return self.finish(core, IN_USE),  // proved impossible
        };
        assert(self@.homes[t as int] == home_of(self.spaces.list@[t as int]));
        let same = match &self.spaces.list[t] {
            Some(space) => space.base == frame && space.pages.len() as u64 == pages,
            None => false,
        };
        proof {
            reveal(guests_ok);
            lemma_no_guests(self@.spaces, t as int);
        }
        if !same || !self.is_outside(frame, pages) || self.table.count(t) != 0
            || self.guests[t] != 0 {
            return self.finish(core, IN_USE);
        }
        proof {
            self.spaces.lemma_maps();
            lemma_empty_space(self@, t as int, a as int, slot as int, c);
        }
        self.spaces.remove_tables(t);
        self.table.set(a, slot as usize, Some(Cap { mapped: None, ..c }));
        assert(self@ =~= stripped_spec(old(self)@, a as int, slot as int, c, t));
        proof { lemma_stripped_inv(old(self)@, a as int, slot as int, c, t); }
        self.finish(core, OK);
    }

    /// Put `new` in a slot, and unmap the page that belonged to the old one.
    fn replace(&mut self, t: usize, i: usize, new: Option<Cap>)
        requires
            old(self).inv(), t < threads(), i < slots(), may_replace(old(self)@, t as int, i as int, new),
        ensures
            final(self).inv(),
            final(self)@ == replace_spec(old(self)@, t as int, i as int, new),
            new is None ==> ({
                let o = old(self)@.caps[t as int][i as int].unwrap().object;
                final(self).table.ring_len(o) + 1 == old(self).table.ring_len(o)
            }),
    {
        assert(caps_ok(self@.caps[t as int]));
        let c = self.table.get(t, i).unwrap();
        let space = self.threads[t].space;
        proof {
            assert(self.threads@[t as int].space == space);
            assert(self@.spaces[t as int] == space);
            assert(space < threads());
            self.spaces.lemma_maps();
        }
        if let (Some(At::Window { page, code }), Object::Memory { frame, pages, .. }) =
            (c.mapped, c.object) {
            let range = Range {
                start: WINDOW + page, pages, frame,
                perms: Perms {
                    user: true, write: c.send, exec: code, device: self.is_registers(frame),
                },
            };
            proof {
                assert(range == range_of(c));
                lemma_is_mapped(self@, t as int, i as int);
            }
            self.spaces.unmap_range(space, range);
        }
        if new.is_none() {
            self.table.take(t, i);
        } else {
            self.table.set(t, i, new);
        }
        assert(self@ =~= replace_spec(old(self)@, t as int, i as int, new));
        proof { lemma_replace_inv(old(self)@, t as int, i as int, new); }
    }

    fn unmap(&mut self, core: usize, t: usize, slot: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
            !is_waiting(old(self)@.states[t as int]),
        ensures
            final(self).inv(), final(self)@ == unmap_spec(old(self)@, core as int, t as int, slot),
    {
        let Some(c) = self.lookup(t, slot) else { return self.finish(core, NO_CAPABILITY); };
        let is_there = match c.mapped { Some(At::Window { .. }) => true, _ => false };
        if !is_there { return self.finish(core, CANNOT_MAP); }
        self.finish(core, OK);
        self.replace(t, slot as usize, Some(Cap { mapped: None, ..c }));
    }

    fn drop_cap(&mut self, core: usize, t: usize, slot: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
            !is_waiting(old(self)@.states[t as int]),
        ensures
            final(self).inv(), final(self)@ == drop_spec(old(self)@, core as int, t as int, slot),
    {
        let Some(c) = self.lookup(t, slot) else { return self.finish(core, NO_CAPABILITY); };
        if c.own { return self.finish(core, IN_USE); }
        self.finish(core, OK);
        self.replace(t, slot as usize, None);
    }

    /// Is this memory that its holder owns, and has neither lent nor mapped?
    fn is_undivided(&self, t: usize, i: usize, c: &Cap) -> (b: bool)
        requires
            self.inv(), t < threads(), i < slots(), self@.caps[t as int][i as int] == Some(*c),
        ensures b == is_undivided(self@, *c),
    {
        let can_be = match c.object {
            Object::Memory { .. } => c.send && c.receive,
            Object::Range { .. } => true,
            Object::Endpoint(_) => false,
        };
        c.own && can_be && c.mapped.is_none() && !self.is_lent(t, i)
            && !self.is_closing(c.object)
    }

    /// Give thread `t` some slots.
    fn equip(&mut self, core: usize, t: usize, slot: u64)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
            is_off(old(self)@.states[t as int]),
        ensures
            final(self).inv(), final(self)@ == equip_spec(old(self)@, core as int, t, slot),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        let Object::Range { of: Kind::Slots, first, count } = c.object else {
            return self.finish(core, IN_USE);
        };
        let have = self.table.segment(t);
        if have.count != 0 && have.first != first || have.count >= count {
            return self.finish(core, IN_USE);
        }
        let rest = count - have.count;
        let n = if rest <= SLOTS_AT_ONCE { rest } else { SLOTS_AT_ONCE };
        if !self.grow(t, first, n) { return self.finish(core, IN_USE); }
        self.finish(core, if have.count + n == count { OK } else { UNFINISHED });
    }

    fn unequip(&mut self, core: usize, t: usize)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, t < threads(),
            is_off(old(self)@.states[t as int]),
        ensures
            final(self).inv(), final(self)@ == unequip_spec(old(self)@, core as int, t),
    {
        let have = self.table.segment(t);
        let n = if have.count <= SLOTS_AT_ONCE { have.count } else { SLOTS_AT_ONCE };
        if !self.table.are_last_empty(t, n) { return self.finish(core, IN_USE); }
        self.table.shrink(t, n);
        let ghost new = Segment { count: (have.count - n) as usize, ..have };
        assert(self@ =~= with_segment(old(self)@, t as int, new));
        proof { lemma_segment_inv(old(self)@, t as int, new); }
        self.finish(core, if n == have.count { OK } else { UNFINISHED });
    }

    /// Make a spare endpoint usable.
    fn open(&mut self, core: usize, slot: u64, badge: u64)
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(), final(self)@ == open_spec(old(self)@, core as int, slot, badge),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        let e = match c.object {
            Object::Range { of: Kind::Endpoints, first, count } if count == 1 => first,
            _ => return self.finish(core, IN_USE),
        };
        if badge == NEWS_BADGE { return self.finish(core, IN_USE); }
        let new = Cap { object: Object::Endpoint(e), send: true, receive: true, badge, ..c };
        assert(new == opened(c, badge));
        self.set_pending(e, 0);
        self.mark(Object::Endpoint(e), false);
        proof { lemma_convert_inv(self@, a as int, slot as int, c, new); }
        self.convert(a, slot as usize, Ghost(c), new);
        self.finish(core, OK);
    }

    /// Undo that.
    fn close(&mut self, core: usize, slot: u64)
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == close_spec(old(self)@, core as int, slot),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { return self.finish(core, NO_CAPABILITY); };
        let Object::Endpoint(e) = c.object else { return self.finish(core, IN_USE); };
        if !c.own || self.is_lent(a, slot as usize) { return self.finish(core, IN_USE); }
        let object = Object::Range { of: Kind::Endpoints, first: e, count: 1 };
        let new = Cap { object, send: false, receive: false, badge: 0, ..c };
        assert(new == closed(c));
        proof { lemma_convert_inv(self@, a as int, slot as int, c, new); }
        self.convert(a, slot as usize, Ghost(c), new);
        self.finish(core, OK);
    }

    /// The only capability for something becomes one for something else.
    fn convert(&mut self, a: usize, i: usize, Ghost(c): Ghost<Cap>, new: Cap)
        requires
            old(self).inv(), a < threads(), i < slots(),
            old(self)@.caps[a as int][i as int] == Some(c), c.object != new.object,
            forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
                key_of(#[trigger] old(self)@.caps[u][j]) != Some(new.object),
            set_spec(old(self)@, a as int, i as int, Some(new)).inv(),
        ensures
            final(self).inv(),
            final(self)@ == set_spec(old(self)@, a as int, i as int, Some(new)),
    {
        proof { assert(caps_ok(self@.caps[a as int])); }
        self.table.take(a, i);
        self.table.put_first(a, i, new);
        proof { lemma_twice(old(self)@.caps, a as int, i as int, None, Some(new)); }
        assert(self@ =~= set_spec(old(self)@, a as int, i as int, Some(new)));
    }

    fn split(&mut self, core: usize, slot: u64, at: u64, into: Option<usize>)
        requires
            old(self).inv(), core < cores(), old(self)@.current[core as int] is Some, slot_ok(old(self)@.segments[old(self)@.current[core as int].unwrap() as int], into),
        ensures
            final(self).inv(), final(self)@ == split_spec(old(self)@, core as int, slot, at, into),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let (Some(c), Some(i)) = (self.lookup(a, slot), into) else {
            return self.finish(core, NO_CAPABILITY);
        };
        assert(self@.caps[a as int][slot as int] == Some(c));
        if !self.is_undivided(a, slot as usize, &c) || self.table.get(a, i).is_some() {
            return self.finish(core, IN_USE);
        }
        let (one, two) = match c.object {
            Object::Memory { frame, pages, live } if 0 < at && at < pages => (
                Object::Memory { frame, pages: at, live },
                Object::Memory { frame: frame + at * 4096, pages: pages - at, live },
            ),
            Object::Range { of, first, count } if 0 < at && at < count as u64 => (
                Object::Range { of, first, count: at as usize },
                Object::Range { of, first: first + at as usize, count: count - at as usize },
            ),
            _ => return self.finish(core, IN_USE),
        };
        let (first, rest) = (Cap { object: one, ..c }, Cap { object: two, ..c });
        assert((first, rest) == parts(c, at));
        proof {
            lemma_split_inv(self@, a as int, slot as int, c, at, i as int);
            lemma_no_overlap(self@, a as int, slot as int, c, first.object);
            lemma_no_overlap(self@, a as int, slot as int, c, rest.object);
        }
        self.table.take(a, slot as usize);
        self.table.put_first(a, slot as usize, first);
        proof { lemma_twice(old(self)@.caps, a as int, slot as int, None, Some(first)); }
        self.table.put_first(a, i, rest);
        assert(self@ =~= set_spec(set_spec(old(self)@, a as int, slot as int, Some(first)),
            a as int, i as int, Some(rest)));
        self.finish(core, OK);
    }

    fn merge(&mut self, core: usize, slot: u64, other: u64)
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(), final(self)@ == merge_spec(old(self)@, core as int, slot, other),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let (Some(c), Some(d)) = (self.lookup(a, slot), self.lookup(a, other)) else {
            return self.finish(core, NO_CAPABILITY);
        };
        assert(self@.caps[a as int][slot as int] == Some(c));
        assert(self@.caps[a as int][other as int] == Some(d));
        if slot == other || !self.is_undivided(a, slot as usize, &c)
            || !self.is_undivided(a, other as usize, &d) {
            return self.finish(core, IN_USE);
        }
        let e = join(&c, &d);
        if e.is_none() { return self.finish(core, IN_USE); }
        proof {
            lemma_merge_inv(self@, a as int, slot as int, c, other as int, d);
            lemma_no_overlap(self@, a as int, slot as int, c, e.unwrap().object);
        }
        self.table.take(a, other as usize);
        let ghost caps = self@.caps;
        self.table.take(a, slot as usize);
        self.table.put_first(a, slot as usize, e.unwrap());
        proof { lemma_twice(caps, a as int, slot as int, None, e); }
        assert(self@ =~= set_spec(set_spec(old(self)@, a as int, other as int, None),
            a as int, slot as int, e));
        self.finish(core, OK);
    }

    /// Take back what others have of this: a limited number of copies, so that this call
    /// does not take long.
    fn revoke(&mut self, core: usize, slot: u64, force: bool) -> (r: (Ghost<Luck>, Lost))
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            final(self)@ == revoke_spec(old(self)@, core as int, slot, force, r.0@),
            r.1.covers(old(self)@.maps, final(self)@.maps),
    {
        let a = self.current[core].unwrap();
        assert(caps_ok(self@.caps[a as int]));
        let Some(c) = self.lookup(a, slot) else { self.finish(core, NO_CAPABILITY); return (no_luck(), Lost::nothing()); };
        if !c.own { self.finish(core, NO_CAPABILITY); return (no_luck(), Lost::nothing()); }
        if c.mapped.is_some() && !c.send || !force && self.is_lent(a, slot as usize) {
            self.finish(core, IN_USE);
            return (no_luck(), Lost::nothing());
        }
        let ghost s = self@;
        let ghost o = c.object;
        proof { assert(cap_ok(c)); }
        let ghost mut order = Seq::<(int, int)>::empty();
        let mut work: usize = 0;
        let mut lost = Lost::nothing();
        while work < WORK_AT_ONCE
            invariant
                self.inv(), s.inv(), a < threads(), slot < slots(), core < cores(),
                s.current[core as int] == Some(a), self@.current == s.current, c.own, cap_ok(c), o == c.object, work <= 2 * WORK_AT_ONCE,
                s.caps[a as int][slot as int] == Some(c), self@ == lose_all_spec(s, o, order),
                self@.caps[a as int][slot as int] == Some(c),
                work > 0 ==> order.len() > 0, lost.covers(s.maps, self@.maps),
                order.len() > 0 ==> is_copy_at(s, order[0].0, order[0].1, o),
            ensures
                order.len() > 0 || !is_lent(self@.caps, o),
            decreases self.table.ring_len(o),
        {
            let Some((u, j)) = self.next_copy(a, slot as usize) else { break; };
            let is_mapped = self.table.get(u, j).unwrap().mapped.is_some();
            let ghost before = self@;
            self.lose(u, j);
            assert(before.spaces[u as int] < threads());
            if is_mapped { lost = lost.and(self.threads[u].space); }
            proof {
                lemma_lose(before, u as int, j as int);
                assert(self@.spaces[u as int] == before.spaces[u as int]);
                let next = order.push((u as int, j as int));
                assert(next.drop_last() =~= order);
                order = next;
                lemma_lose_all(s, o, order);
            }
            // Removing it from an address space takes longer.
            work = work + if is_mapped { 16 } else { 1 };
        }
        let ghost luck = Luck { room: true, order };
        let ghost taken = self@;
        proof {
            lemma_lose_all(s, o, order);
            assert(some_copies(s, o, order) == order) by {
                if order.len() == 0 { assert(taken == s); }
            }
        }
        if self.next_copy(a, slot as usize).is_some() {
            self.mark(c.object, true);
            self.finish(core, UNFINISHED);
            return (Ghost(luck), lost);
        }
        proof { lemma_restore_inv(self@, a as int, slot as int, c); }
        let new = if let Object::Memory { .. } = c.object {
            Cap { send: true, receive: true, ..c }
        } else { c };
        self.table.set(a, slot as usize, Some(new));
        assert(self@ =~= restore_spec(taken, a as int, slot as int, c));
        self.mark(c.object, false);
        self.finish(core, OK);
        (Ghost(luck), lost)
    }

    fn is_lent(&self, t: usize, i: usize) -> (b: bool)
        requires
            self.inv(), t < threads(), i < slots(), self@.caps[t as int][i as int] is Some,
            self@.caps[t as int][i as int].unwrap().own,
        ensures b == is_lent(self@.caps, self@.caps[t as int][i as int].unwrap().object),
    {
        self.next_copy(t, i).is_some()
    }

    /// Some copy of what this owner has, if there is one: the next in its ring.
    fn next_copy(&self, t: usize, i: usize) -> (r: Option<(usize, usize)>)
        requires
            self.inv(), t < threads(), i < slots(), self@.caps[t as int][i as int] is Some,
            self@.caps[t as int][i as int].unwrap().own,
        ensures
            ({
                let o = self@.caps[t as int][i as int].unwrap().object;
                match r {
                    None => !is_lent(self@.caps, o),
                    Some((u, j)) => u < threads() && j < slots()
                        && is_copy(self@.caps, u as int, j as int, o)
                        && self@.caps[u as int][j as int].unwrap().object == o,
                }
            }),
    {
        let ghost caps = self@.caps;
        let ghost c = caps[t as int][i as int].unwrap();
        let (u, j) = self.table.next(t, i);
        if u == t && j == i {
            proof {
                assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() implies
                    !#[trigger] is_copy(caps, u, j, c.object) by {
                    if is_copy(caps, u, j, c.object) {
                        lemma_copy_has_same_key(self@, t as int, i as int, u, j);
                    }
                }
            }
            None
        } else {
            proof { lemma_copy_has_same_key(self@, t as int, i as int, u as int, j as int); }
            Some((u, j))
        }
    }

    /// Is this object marked?
    fn is_closing(&self, o: Object) -> (b: bool)
        requires self.inv(), object_ok(o),
        ensures b == is_closing(self@, o),
    {
        match self.mark_of(o) {
            Some(i) => i >= self.closing.len() || self.closing[i],
            None => false,
        }
    }

    fn mark_of(&self, o: Object) -> (i: Option<usize>)
        requires self.inv(), object_ok(o),
        ensures match i {
            Some(i) => i == mark_of(o) && !(o is Range)
                || i >= self@.closing.len() && mark_of(o) >= self@.closing.len() && !(o is Range),
            None => o is Range,
        },
    {
        match o {
            Object::Endpoint(e) => Some(e),
            Object::Memory { frame, .. } => {
                let (n, page) = (self.closing.len() as u64, frame / 4096);
                let first = self.endpoints.len() as u64;
                if first + page < n { Some((first + page) as usize) } else { Some(self.closing.len()) }
            }
            Object::Range { .. } => None,
        }
    }

    fn mark(&mut self, o: Object, closing: bool)
        requires old(self).inv(), object_ok(o),
        ensures final(self).inv(), final(self)@ == marked(old(self)@, o, closing),
    {
        if let Some(i) = self.mark_of(o) {
            if i < self.closing.len() { self.closing[i] = closing; }
        }
        assert(self@ =~= marked(old(self)@, o, closing));
        proof { lemma_marked_inv(old(self)@, o, closing); }
    }

    /// Thread `t` waits somewhere. End that, with an error.
    fn interrupt(&mut self, t: usize)
        requires old(self).inv(), t < threads(), is_waiting(old(self)@.states[t as int]),
        ensures
            final(self).table == old(self).table, final(self).inv(), final(self)@ == interrupt_spec(old(self)@, t),
    {
        self.unqueue(t);
        let ghost out = self@;
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(t); }
        let p = self.threads[t].priority;
        assert(self@.priorities[t as int] < LEVELS);
        set_state(self.threads, t, State::Ready);
        set_result(self.threads, t, REVOKED);
        self.ready[p].push(self.threads, t);
        assert(self@ =~= interrupt_spec(old(self)@, t));
        proof { lemma_ready_again_inv(out, t); }
    }

    /// Thread `t` loses its copy in slot `i`.
    fn lose(&mut self, t: usize, i: usize)
        requires
            old(self).inv(), t < threads(), i < slots(), old(self)@.caps[t as int][i as int] is Some,
            !old(self)@.caps[t as int][i as int].unwrap().own,
        ensures
            final(self).inv(), final(self)@ == lose_spec(old(self)@, t as int, i as int),
            ({
                let o = old(self)@.caps[t as int][i as int].unwrap().object;
                final(self).table.ring_len(o) + 1 == old(self).table.ring_len(o)
            }),
    {
        assert(caps_ok(self@.caps[t as int]));
        let waits_at = match self.threads[t].state {
            State::BlockedSending { endpoint, .. } => Some(endpoint),
            State::BlockedReceiving { endpoint, .. } => Some(endpoint),
            _ => None,
        };
        if let (Some(e), Object::Endpoint(f)) = (waits_at, self.table.get(t, i).unwrap().object) {
            if e == f {
                self.interrupt(t);
                assert(self@.caps == old(self)@.caps);
            }
        }
        self.replace(t, i, None);
    }

    fn check_pass(&self, t: usize, pass: Option<Pass>) -> (v: u64)
        requires self.inv(), t < threads(),
        ensures v == check_pass(self@.caps[t as int], pass),
    {
        let Some(p) = pass else { return OK; };
        match self.lookup(t, p.slot) {
            Some(c) if c.grant => if do_share(c, p).is_some() { OK } else { IN_USE },
            _ => NO_CAPABILITY,
        }
    }

    fn is_serving(&self, b: usize) -> (r: bool)
        requires self.inv(), b < threads(),
        ensures r == is_serving(self@, b as int),
    {
        assert(user_mode(self@.regs[b as int]));
        match self.threads[b].state {
            State::Inactive | State::Faulted => false,
            _ => self.threads[b].ctx.is_receive(),
        }
    }

    /// What will move from `a` to `b`?
    fn moved(&self, a: usize, pass: Option<Pass>, b: usize, into: Option<usize>)
        -> (m: Option<Move>)
        requires self.inv(), a < threads(), b < threads(), slot_ok(self@.segments[b as int], into),
        ensures m == moved(self@, a as int, pass, b as int, into),
    {
        let (Some(p), Some(i)) = (pass, into) else { return None; };
        let c = self.lookup(a, p.slot)?;
        assert(caps_ok(self@.caps[a as int]));
        if self.is_closing(c.object) && !(p.whole && c.own) { return None; }
        let (left, new) = do_share(c, p)?;
        if let Some(old) = self.table.get(b, i) {
            match old.object {
                Object::Endpoint(_) => {}
                _ => return None,
            }
        }
        match new.object {
            Object::Endpoint(_) => {}
            _ => if self.is_serving(b) { return None; }
        }
        Some(Move { from: p.slot as usize, to: i, left, new })
    }

    fn transfer(&mut self, a: usize, b: usize, m: Option<Move>,
        Ghost(pass): Ghost<Option<Pass>>, Ghost(into): Ghost<Option<usize>>)
        requires
            old(self).inv(), a < threads(), b < threads(), m is Some ==> a != b,
            !is_waiting(old(self)@.states[b as int]), slot_ok(old(self)@.segments[b as int], into),
            m == moved(old(self)@, a as int, pass, b as int, into),
        ensures
            final(self).inv(),
            final(self)@ == transfer_spec(old(self)@, a as int, b as int, m),
    {
        let Some(x) = m else { return; };
        let ghost caps = self@.caps;
        proof { assert(caps_ok(caps[a as int]) && caps_ok(caps[b as int])); }
        if self.table.get(b, x.to).is_some() {
            self.table.take(b, x.to);
        } else {
            assert(caps[b as int].update(x.to as int, None) =~= caps[b as int]);
            assert(with_cap(caps, b as int, x.to as int, None) =~= caps);
        }
        self.table.put_beside(b, x.to, a, x.from, x.new);
        if x.left.is_none() {
            self.table.take(a, x.from);
        } else {
            self.table.set(a, x.from, x.left);
        }
        proof { lemma_moved_caps(caps, a as int, b as int, x); }
        assert(self@ =~= transfer_spec(old(self)@, a as int, b as int, m));
        proof { lemma_transfer_inv(old(self)@, a as int, pass, b as int, into); }
    }

    /// Send the thread on `core` to the back of the ready queue for its priority.
    pub fn preempt(&mut self, core: usize)
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == preempt_spec(old(self)@, core as int),
    {
        let a = self.current[core].unwrap();
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(a); }
        set_state(self.threads, a, State::Ready);
        let p = self.threads[a].priority;
        assert(old(self)@.priorities[a as int] < LEVELS);
        set_credit(self.threads, a, CREDIT);
        self.ready[p].push(self.threads, a);
        self.current[core] = None;
        assert(self@ =~= preempt_spec(old(self)@, core as int));
        proof { lemma_preempt_inv(old(self)@, core as int); }
    }

    fn finish(&mut self, core: usize, v: u64)
        requires old(self).inv(), core < cores(), old(self)@.current[core as int] is Some,
        ensures final(self).inv(), final(self)@ == result_spec(old(self)@, core as int, v),
    {
        let a = self.current[core].unwrap();
        set_result(self.threads, a, v);
        assert(self@ =~= result_spec(old(self)@, core as int, v));
    }

    fn deliver(&mut self, t: usize, msg: u64, badge: u64, gift: bool)
        requires old(self).inv(), t < threads(),
        ensures
            final(self).inv(), final(self)@ == message_spec(old(self)@, t, msg, badge, gift),
    {
        set_message(self.threads, t, msg, badge, gift);
        assert(self@ =~= message_spec(old(self)@, t, msg, badge, gift));
        proof { lemma_message_inv(old(self)@, t, msg, badge, gift); }
    }

    /// The first thread waiting to receive on `e` gets this from `a`.
    fn arrive(&mut self, e: usize, msg: u64, badge: u64, a: usize, pass: Option<Pass>)
        requires
            old(self).inv(), e < endpoints(), old(self)@.endpoints[e as int].waiting.len() > 0,
            old(self)@.endpoints[e as int].receivers, a < threads(),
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
            old(self).inv(), core < cores(), e < endpoints(),
            old(self)@.current[core as int] is Some,
            may_block(old(self)@, core as int, e as int, state),
        ensures
            final(self).inv(),
            final(self)@ == block_spec(old(self)@, core as int, e as int, state),
    {
        let a = self.current[core].unwrap();
        proof { self.lemma_queues_disjoint(); self.lemma_not_queued(a); }
        let receiving = matches!(state, State::BlockedReceiving { .. });
        set_state(self.threads, a, state);
        self.endpoints[e].waiting.push(self.threads, a);
        self.endpoints[e].receivers = receiving;
        self.current[core] = None;
        assert(self@ =~= block_spec(old(self)@, core as int, e as int, state));
        proof { lemma_block_inv(old(self)@, core as int, e as int, state); }
    }

    fn wake(&mut self, e: usize)
        requires
            old(self).inv(), e < endpoints(), old(self)@.endpoints[e as int].waiting.len() > 0,
        ensures final(self).inv(), final(self)@ == wake_spec(old(self)@, e as int),
    {
        proof { self.lemma_queues_disjoint(); }
        assert(self@.endpoints[e as int].waiting.no_duplicates()) by {
            reveal(Queue::wf);
            assert(self.endpoints@[e as int].waiting.wf(self.threads@));
        }
        let b = self.endpoints[e].waiting.pop(self.threads).unwrap();
        let p = self.threads[b].priority;
        assert(old(self)@.priorities[b as int] < LEVELS);
        set_state(self.threads, b, State::Ready);
        let credit = self.threads[b].credit;
        assert(credit == old(self)@.credits[b as int]);
        if credit > 0 {
            set_credit(self.threads, b, credit - 1);
            self.ready[p].push_front(self.threads, b);
        } else {
            set_credit(self.threads, b, CREDIT);
            self.ready[p].push(self.threads, b);
        }
        assert(self@ =~= wake_spec(old(self)@, e as int));
        proof { lemma_wake_inv(old(self)@, e as int); }
    }

    fn is_reply_busy(&self, r: usize) -> (b: bool)
        requires self.inv(), r < endpoints(),
        ensures b == reply_busy(self@, r as int),
    {
        let first = self.first_waiter(r);
        self.endpoints[r].pending != 0 || first.is_some() && !self.endpoints[r].receivers
    }

    /// The first sender waiting on `e` has had its message taken.
    fn release(&mut self, e: usize)
        requires
            old(self).inv(), e < endpoints(), old(self)@.endpoints[e as int].waiting.len() > 0,
            !old(self)@.endpoints[e as int].receivers,
        ensures final(self).inv(), final(self)@ == release_spec(old(self)@, e as int),
    {
        let b = self.first_waiter(e).unwrap();
        assert(self@.states[b as int] is BlockedSending);
        let (reply, into, reply_slot) = match self.threads[b].state {
            State::BlockedSending { reply, into, reply_slot, .. } => (reply, into, reply_slot),
            _ => (None, None, 0),  // proved impossible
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
        let allowed = match self.receive_right(b, reply_slot) {
            Some(f) => f == r,
            None => false,
        };
        let _ = self.endpoints[e].waiting.pop(self.threads);
        assert forall|f: int| 0 <= f < endpoints() implies
            (#[trigger] self.endpoints@[f]).waiting.wf(self.threads@) by {}
        let busy = self.endpoints[r].pending != 0 || !self.endpoints[r].receivers
            && !self.endpoints[r].waiting.is_empty(Ghost(self.threads@));
        if busy || !allowed {
            set_state(self.threads, b, State::Ready);
            set_result(self.threads, b, if allowed { REPLY_BUSY } else { REVOKED });
            let p = self.threads[b].priority;
            assert(old(self)@.priorities[b as int] < LEVELS);
            // As in `wake`.
            let credit = self.threads[b].credit;
            assert(credit == old(self)@.credits[b as int]);
            if credit > 0 {
                set_credit(self.threads, b, credit - 1);
                self.ready[p].push_front(self.threads, b);
            } else {
                set_credit(self.threads, b, CREDIT);
                self.ready[p].push(self.threads, b);
            }
        } else {
            set_state(self.threads, b, State::BlockedReceiving { endpoint: r, into });
            self.endpoints[r].waiting.push(self.threads, b);
            self.endpoints[r].receivers = true;
        }
        assert(self@ =~= release_spec(old(self)@, e as int));
        proof { lemma_release_inv(old(self)@, e as int); }
    }

    fn call(&mut self, core: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>,
        r: usize, reply_slot: u64, into: Option<usize>)
        requires
            old(self).inv(), core < cores(), e < endpoints(), r < endpoints(), slot_ok(old(self)@.segments[old(self)@.current[core as int].unwrap() as int], into),
            old(self)@.current[core as int] is Some,
            may_send(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], e, badge),
            may_receive(old(self)@.caps[old(self)@.current[core as int].unwrap() as int], r),
        ensures
            final(self).inv(),
            final(self)@ == call_spec(
                old(self)@, core as int, e, badge, msg, pass, r, reply_slot, into),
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
                endpoint: e, badge, pass, reply: Some(r), into, reply_slot,
            });
        }
    }

    fn first_waiter(&self, e: usize) -> (r: Option<usize>)
        requires self.inv(), e < endpoints(),
        ensures match r {
            None => self@.endpoints[e as int].waiting.len() == 0,
            Some(b) => self@.endpoints[e as int].waiting.len() > 0
                && b == self@.endpoints[e as int].waiting[0] && b < threads()
                && self@.endpoints[e as int].waiting.contains(b),
        },
    {
        proof { reveal(Queue::wf); }
        assert(self.endpoints@[e as int].waiting.wf(self.threads@));
        self.endpoints[e].waiting.head
    }

    fn send(&mut self, core: usize, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool)
        requires
            old(self).inv(), core < cores(), e < endpoints(),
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
                        endpoint: e, badge, pass, reply: None, into: None, reply_slot: 0,
                    });
                } else {
                    self.finish(core, WOULD_BLOCK);
                }
            }
        }
    }

    fn receive(&mut self, core: usize, e: usize, into: Option<usize>)
        requires
            old(self).inv(), core < cores(), e < endpoints(), slot_ok(old(self)@.segments[old(self)@.current[core as int].unwrap() as int], into),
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
            self.inv(), t < threads(),
            self@.states[t as int] is Running || is_off(self@.states[t as int]),
        ensures
            forall|p: int| 0 <= p < LEVELS ==> !(#[trigger] self.ready@[p]).items@.contains(t),
            forall|e: int| 0 <= e < endpoints() ==>
                !(#[trigger] old(self.endpoints)@[e]).waiting.items@.contains(t),
    {
        assert forall|p: int| 0 <= p < LEVELS implies
            !(#[trigger] self.ready@[p]).items@.contains(t) by {
            assert(!self@.ready[p].contains(t));
        }
        assert forall|e: int| 0 <= e < endpoints() implies
            !(#[trigger] self.endpoints@[e]).waiting.items@.contains(t) by {
            assert(!self@.endpoints[e].waiting.contains(t));
        }
    }

    /// Nobody is in two queues at once.
    proof fn lemma_queues_disjoint(self)
        requires self.inv(),
        ensures
            forall|p: int, e: int| 0 <= p < LEVELS && 0 <= e < endpoints() ==>
                disjoint((#[trigger] self.ready@[p]).items@,
                    (#[trigger] old(self.endpoints)@[e]).waiting.items@)
                && disjoint(old(self.endpoints)@[e].waiting.items@, self.ready@[p].items@),
            forall|p: int, q: int| 0 <= p < LEVELS && 0 <= q < LEVELS && p != q ==>
                disjoint((#[trigger] self.ready@[p]).items@, (#[trigger] self.ready@[q]).items@),
            forall|e: int, f: int| 0 <= e < endpoints() && 0 <= f < endpoints() && e != f ==>
                disjoint((#[trigger] old(self.endpoints)@[e]).waiting.items@,
                    (#[trigger] old(self.endpoints)@[f]).waiting.items@),
    {
        assert forall|e: int, t: usize| 0 <= e < endpoints()
            && #[trigger] self.endpoints@[e].waiting.items@.contains(t) implies
            t < threads() && waits_on(self@.states[t as int], e) by {
            assert(self@.endpoints[e].waiting.contains(t));
        }
        assert forall|p: int, t: usize| 0 <= p < LEVELS
            && #[trigger] self.ready@[p].items@.contains(t) implies
            t < threads() && self@.states[t as int] == State::Ready
                && self@.priorities[t as int] == p by {
            assert(self@.ready[p].contains(t));
        }
    }
}

fn are_apart(f: u64, p: u64, g: u64, q: u64) -> (r: bool)
    requires f + p * 4096 <= 0x1_0000_0000_0000, g + q * 4096 <= 0x1_0000_0000_0000,
    ensures r == apart(f, p, g, q),
{
    f + p * 4096 <= g || g + q * 4096 <= f
}

/// The capability for both, if the second follows the first.
fn join(c: &Cap, d: &Cap) -> (r: Option<Cap>)
    requires cap_ok(*c), cap_ok(*d),
    ensures c.mapped is None && d.mapped is None ==> r == joined(*c, *d),
{
    let alike = c.send == d.send && c.receive == d.receive && c.grant == d.grant
        && c.own == d.own && c.badge == d.badge && c.mapped.is_none() && d.mapped.is_none();
    match (c.object, d.object) {
        (Object::Memory { frame: f, pages: p, live },
            Object::Memory { frame: g, pages: q, live: l }) =>
            if alike && f + p * 4096 == g && live == l {
                Some(Cap { object: Object::Memory { frame: f, pages: p + q, live }, ..*c })
            } else { None },
        (Object::Range { of, first: f, count: p }, Object::Range { of: k, first: g, count: q }) =>
            if alike && is_same_kind(of, k) && f + p == g {
                Some(Cap { object: Object::Range { of, first: f, count: p + q }, ..*c })
            } else { None },
        _ => None,
    }
}

fn is_same_kind(a: Kind, b: Kind) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Kind::Threads, Kind::Threads) => true,
        (Kind::Endpoints, Kind::Endpoints) => true,
        (Kind::Slots, Kind::Slots) => true,
        _ => false,
    }
}

pub fn is_equal_object(a: Object, b: Object) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Object::Endpoint(e), Object::Endpoint(f)) => e == f,
        (Object::Memory { frame: f, pages: p, live: l }, Object::Memory { frame: g, pages: q, live: m })
            => f == g && p == q && l == m,
        (Object::Range { of: k, first: f, count: p }, Object::Range { of: l, first: g, count: q }) =>
            is_same_kind(k, l) && f == g && p == q,
        _ => false,
    }
}

fn are_compatible(c: &Cap, d: &Cap) -> (r: bool)
    requires cap_ok(*c), cap_ok(*d),
    ensures r == compatible(*c, *d),
{
    match (c.object, d.object) {
        (Object::Memory { frame: f, pages: p, live },
            Object::Memory { frame: g, pages: q, live: l }) => are_apart(f, p, g, q) || {
            f == g && p == q && live == l && !(c.own && d.own) && !(c.send && d.send)
                && (live || !(c.send && d.receive) && !(d.send && c.receive))
        },
        (Object::Range { of: k, first: f, count: p }, Object::Range { of: l, first: g, count: q }) =>
            !is_same_kind(k, l) || f as u64 + p as u64 <= g as u64 || g as u64 + q as u64 <= f as u64,
        (Object::Endpoint(e), Object::Range { of, first, count })
        | (Object::Range { of, first, count }, Object::Endpoint(e)) =>
            !(is_same_kind(of, Kind::Endpoints) && first <= e && ((e - first) as usize) < count),
        (Object::Endpoint(e), Object::Endpoint(f)) => e != f || !(c.own && d.own),
        _ => true,
    }
}

fn do_share(c: Cap, p: Pass) -> (r: Option<(Option<Cap>, Cap)>)
    ensures r == share(c, p),
{
    if !c.grant { return None; }
    let copy = Cap { grant: p.grant, own: false, mapped: None, ..c };
    match c.object {
        Object::Endpoint(_) => {
            if p.whole { return None; }
            let badge = match p.badge {
                Some(b) => {
                    if !c.own || b == NEWS_BADGE { return None; }
                    b
                }
                None => c.badge,
            };
            Some((Some(c), Cap {
                send: c.send && p.send, receive: c.receive && p.receive, badge, ..copy
            }))
        },
        Object::Range { .. } => if p.whole { Some((None, c)) } else { None },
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

// The specification by itself preserves the invariant.

/// Whether a thread is running or only ready to is up to the scheduler.
pub open spec fn can_run(state: State) -> bool {
    state is Running || state is Ready
}

pub open spec fn is_waiting(state: State) -> bool {
    state is BlockedSending || state is BlockedReceiving
}

/// A state without any threads, in which nothing has happened, is fine.
proof fn lemma_nothing_yet(s: Abs)
    requires
        s.states.len() == threads(), s.regs.len() == threads(), s.spaces.len() == threads(),
        s.caps.len() == threads(), s.priorities.len() == threads(), s.stopping.len() == threads(), s.credits.len() == threads(),
        s.current.len() == cores(), s.endpoints.len() == endpoints(), s.ready.len() == LEVELS,
        forall|t: int| 0 <= t < threads() ==> #[trigger] s.states[t] == State::Inactive,
        forall|t: int| 0 <= t < threads() ==> #[trigger] s.priorities[t] == 0,
        forall|t: int| 0 <= t < threads() ==> user_mode(#[trigger] s.regs[t]),
        forall|t: int| 0 <= t < threads() ==> (#[trigger] s.caps[t]).len() == slots(),
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
            (#[trigger] s.caps[t][i]) is None,
        forall|c: int| 0 <= c < cores() ==> (#[trigger] s.current[c]) is None,
        forall|p: int| 0 <= p < LEVELS ==> (#[trigger] s.ready[p]).len() == 0,
        forall|e: int| 0 <= e < endpoints() ==>
            (#[trigger] s.endpoints[e]).waiting.len() == 0 && s.endpoints[e].pending == 0,
        forall|t: int| 0 <= t < threads() ==> {
            &&& s.maps.contains_key(#[trigger] s.spaces[t] as int) && s.spaces[t] == t
            &&& window_is_empty(s.maps[s.spaces[t] as int])
        },
        s.segments.len() == threads(),
        forall|t: int| 0 <= t < threads() ==> (#[trigger] s.segments[t]).count == 0,
        s.homes.len() == threads(), homes_ok(s.caps, s.homes, s.fixed),
        maps_ok(s.maps, s.homes, s.fixed),
    ensures s.inv(),
{
    assert(memory_ok(s.caps, s.spaces, s.maps)) by {
        reveal(all_compatible);
        reveal(all_shown);
        reveal(all_backed);
        assert forall|x: int| 0 <= x < threads() implies
            window_is_empty(#[trigger] s.maps[x]) by { assert(s.spaces[x] == x); }
    }
    assert forall|x: int| 0 <= x < threads() implies #[trigger] s.maps.contains_key(x) by {
        assert(s.spaces[x] == x);
    }
}

/// Is there nothing in the window yet?
pub open spec fn window_is_empty(space: IMap<int, Mapping>) -> bool {
    forall|k: int| 0 <= k < WINDOW_PAGES ==> !space.contains_key(#[trigger] window_page(k))
}

/// Can thread `t` have these capabilities, given what the others have?
pub open spec fn fits(all: Seq<Seq<Option<Cap>>>, t: int, caps: Seq<Option<Cap>>) -> bool {
    forall|i: int| 0 <= i < slots() ==> #[trigger] fits_one(all, t, caps, i)
}

pub open spec fn fits_one(
    all: Seq<Seq<Option<Cap>>>, t: int, caps: Seq<Option<Cap>>, i: int) -> bool {
    caps[i] is Some ==> caps[i].unwrap().mapped is None
        && forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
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
        tables_kept(s.caps, s2.caps), maps_ok(s2.maps, s2.homes, s2.fixed),
        s.inv(), s2 == (Abs { caps: s2.caps, maps: s2.maps, ..s }), s2.caps.len() == threads(),
        forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] s2.caps[t]),
        s2.maps.dom() =~= s.maps.dom(),
        memory_ok(s2.caps, s2.spaces, s2.maps),
        forall|t: int| 0 <= t < threads() ==> match #[trigger] s.states[t] {
            State::BlockedSending { endpoint, badge, .. } => may_send(s2.caps[t], endpoint, badge),
            State::BlockedReceiving { endpoint, .. } => may_receive(s2.caps[t], endpoint),
            _ => true,
        },
    ensures s2.inv(),
{
    lemma_homes_kept(s.caps, s2.caps, s.homes, s.fixed);
    assert forall|t: int| 0 <= t < threads() implies
        s2.maps.contains_key(#[trigger] s2.spaces[t] as int) by {
        assert(s.maps.contains_key(s.spaces[t] as int));
    }
}

/// A thread's rights to endpoints stay the same if only slot `i` changes, and
/// that did not hold an endpoint, or still holds the same thing.
proof fn lemma_same_rights(caps: Seq<Option<Cap>>, i: int, new: Option<Cap>, e: usize)
    requires
        caps.len() == slots(), 0 <= i < slots(),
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
        let j = choose|j: int| 0 <= j < slots() && (#[trigger] caps[j]) is Some
            && caps[j].unwrap().object == Object::Endpoint(e) && caps[j].unwrap().receive;
        assert(caps2[j] == caps[j]);
    }
    if may_receive(caps2, e) {
        let j = choose|j: int| 0 <= j < slots() && (#[trigger] caps2[j]) is Some
            && caps2[j].unwrap().object == Object::Endpoint(e) && caps2[j].unwrap().receive;
        assert(caps2[j] == caps[j]);
    }
    assert forall|b: u64| #[trigger] may_send(caps2, e, b) == may_send(caps, e, b) by {
        if may_send(caps, e, b) {
            let j = choose|j: int| 0 <= j < slots() && (#[trigger] caps[j]) is Some
                && caps[j].unwrap().object == Object::Endpoint(e) && caps[j].unwrap().send
                && caps[j].unwrap().badge == b;
            assert(caps2[j] == caps[j]);
        }
        if may_send(caps2, e, b) {
            let j = choose|j: int| 0 <= j < slots() && (#[trigger] caps2[j]) is Some
                && caps2[j].unwrap().object == Object::Endpoint(e) && caps2[j].unwrap().send
                && caps2[j].unwrap().badge == b;
            assert(caps2[j] == caps[j]);
        }
    }
}

/// Passing something on does not change what the sender can do with endpoints.
proof fn lemma_transfer_keeps_endpoints(
    s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>)
    requires s.inv(), 0 <= a < threads(), 0 <= b < threads(), a != b, slot_ok(s.segments[b], into),
    ensures
        forall|e: usize| #[trigger] may_receive(
            transfer_spec(s, a, b, moved(s, a, pass, b, into)).caps[a], e)
                == may_receive(s.caps[a], e),
        forall|e: usize, g: u64| #[trigger] may_send(
            transfer_spec(s, a, b, moved(s, a, pass, b, into)).caps[a], e, g)
                == may_send(s.caps[a], e, g),
{
    assert(caps_ok(s.caps[a]));
    if let Some(m) = moved(s, a, pass, b, into) {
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
        s.inv(), 0 <= a < threads(), 0 <= b < threads(), slot_ok(s.segments[b], into), !is_waiting(s.states[b]),
        moved(s, a, pass, b, into) is Some ==> a != b,
    ensures transfer_spec(s, a, b, moved(s, a, pass, b, into)).inv(),
{
    if let Some(m) = moved(s, a, pass, b, into) {
        let s2 = transfer_spec(s, a, b, Some(m));
        assert(caps_ok(s.caps[a]) && caps_ok(s.caps[b]));
        lemma_share(s.caps[a][m.from as int].unwrap(), pass.unwrap());
        lemma_transfer_keeps_endpoints(s, a, pass, b, into);
        assert forall|t: int| 0 <= t < threads() implies caps_ok(#[trigger] s2.caps[t]) by {
            assert(caps_ok(s.caps[t]));
        }
        lemma_transfer_memory(s, a, pass, b, into, m);
        assert(tables_kept(s.caps, s2.caps)) by {
            assert(!is_tables(s.caps[a][m.from as int]) && !is_tables(s.caps[b][m.to as int]));
        }
        assert forall|t: int| 0 <= t < threads() && t != a && t != b implies
            #[trigger] s2.caps[t] == s.caps[t] by {}
        lemma_caps_inv(s, s2);
    }
}

proof fn lemma_transfer_memory(
    s: Abs, a: int, pass: Option<Pass>, b: int, into: Option<usize>, m: Move)
    requires
        s.inv(), 0 <= a < threads(), 0 <= b < threads(), slot_ok(s.segments[b], into), a != b,
        moved(s, a, pass, b, into) == Some(m),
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
    assert forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && !(t == a && i == x)
        && !(t == b && i == y) implies #[trigger] s2.caps[t][i] == s.caps[t][i] by {}
    assert(s2.caps[a][x] == m.left && s2.caps[b][y] == Some(m.new));
    // Slot `y` held no page, so no mapping depended on it.
    assert(s.caps[b][y] is Some ==> s.caps[b][y].unwrap().mapped is None);
    assert(all_compatible(s2.caps, s2.spaces)) by {
        assert forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() && !(t == a && i == x)
            implies coexist(s.caps[a][x], s.spaces[a], #[trigger] s.caps[t][i], s.spaces[t])
                && coexist(s.caps[t][i], s.spaces[t], s.caps[a][x], s.spaces[a])
                && (s.caps[t][i] is Some ==> cap_ok(s.caps[t][i].unwrap())) by {
            reveal(all_compatible);
            assert(caps_ok(s.caps[t]));
        }
        assert forall|t: int, i: int, u: int, j: int|
            0 <= t < threads() && 0 <= i < slots() && 0 <= u < threads() && 0 <= j < slots()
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
        s.inv(), s2.caps.len() == threads(), s2.spaces == s.spaces,
        0 <= a < threads(), 0 <= b < threads(), a != b, 0 <= x < slots(), 0 <= y < slots(),
        0 <= t < threads(), 0 <= i < slots(), 0 <= u < threads(), 0 <= j < slots(), !(t == u && i == j),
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
    &&& !is_tables(s.caps[t][i])
    &&& !is_wait_with(s, t, i)
}

proof fn lemma_replace_inv(s: Abs, t: int, i: int, new: Option<Cap>)
    requires s.inv(), 0 <= t < threads(), 0 <= i < slots(), may_replace(s, t, i, new),
    ensures replace_spec(s, t, i, new).inv(),
{
    let s2 = replace_spec(s, t, i, new);
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int| 0 <= u < threads() implies caps_ok(#[trigger] s2.caps[u]) by {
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
    lemma_removed(s, t, i);
    assert(s2.maps == replace_spec(s, t, i, None).maps);
    assert(maps_ok(s2.maps, s2.homes, s2.fixed)) by { reveal(maps_ok); }
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

proof fn lemma_replace_memory(s: Abs, t: int, i: int, new: Option<Cap>)
    requires s.inv(), 0 <= t < threads(), 0 <= i < slots(), may_replace(s, t, i, new),
    ensures ({
        let s2 = replace_spec(s, t, i, new);
        memory_ok(s2.caps, s2.spaces, s2.maps)
    }),
{
    let s2 = replace_spec(s, t, i, new);
    let c = s.caps[t][i].unwrap();
    lemma_removed(s, t, i);
    assert(s2.maps == replace_spec(s, t, i, None).maps);
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
    }
    assert(s2.caps[t][i] == new);
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by {
        reveal(all_shown);
        assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots()
            && (#[trigger] s2.caps[u][j]) is Some && place(s2.caps[u][j].unwrap()) is Some implies
                shown(s2.caps[u][j].unwrap(), s2.maps[s2.spaces[u] as int]) by {
            assert(!(u == t && j == i));
            let d = s.caps[u][j].unwrap();
            assert(shown(d, s.maps[s.spaces[u] as int]));
            assert(s2.caps[u][j] == s.caps[u][j]);
            if s.spaces[u] == s.spaces[t] {
                assert(places_apart(c, d));
                assert forall|l: int| is_at(d, l) implies !is_at(c, l) by {}
            }
            lemma_still_shown(d, s.maps[s.spaces[u] as int], s2.maps[s.spaces[u] as int]);
        }
    }
    lemma_backed(s, s2);
}

/// `c` still shows what it should if its pages have not changed.
proof fn lemma_still_shown(c: Cap, before: IMap<int, Mapping>, after: IMap<int, Mapping>)
    requires
        shown(c, before),
        forall|l: int| is_at(c, l) && #[trigger] before.contains_key(window_page(l)) ==>
            after.contains_key(window_page(l))
                && after[window_page(l)] == before[window_page(l)],
    ensures shown(c, after),
{
    assert forall|l: int| is_at(c, l) implies
        #[trigger] after.contains_key(window_page(l)) && page_ok(c, l, after[window_page(l)]) by {
        assert(before.contains_key(window_page(l)));
    }
}

/// Changing one slot is fine if it stays compatible with the others.
proof fn lemma_one_changed(s: Abs, s2: Abs, t: int, i: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s2.spaces == s.spaces,
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i) ==>
            #[trigger] s2.caps[u][j] == s.caps[u][j],
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i) ==>
            coexist(s2.caps[t][i], s.spaces[t], #[trigger] s2.caps[u][j], s.spaces[u]),
    ensures all_compatible(s2.caps, s2.spaces),
{
    reveal(all_compatible);
    assert forall|v: int, l: int, u: int, j: int|
        0 <= v < threads() && 0 <= l < slots() && 0 <= u < threads() && 0 <= j < slots()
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

/// `s` after the memory of `c` was mapped at place `k`.
pub open spec fn place_spec(s: Abs, t: int, i: int, c: Cap, k: int, exec: bool) -> Abs {
    let space = s.spaces[t] as int;
    Abs {
        maps: s.maps.insert(space, with_range(s.maps[space], range_for(c, k, exec))),
        caps: s.caps.update(t, s.caps[t].update(i, Some(placed(c, k, exec)))),
        ..s
    }
}

pub open spec fn placed(c: Cap, k: int, exec: bool) -> Cap {
    Cap { mapped: Some(At::Window { page: k as u64, code: exec }), ..c }
}

/// What is in the address space then.
proof fn lemma_placed(s: Abs, t: int, i: int, c: Cap, k: int, exec: bool)
    requires
        s.inv(), 0 <= t < threads(), c.object is Memory, 0 <= k,
        k + size(c.object) <= WINDOW_PAGES,
        is_free(s.maps[s.spaces[t] as int], range_for(c, k, exec)), cap_ok(c),
    ensures ({
        let space = s.maps[s.spaces[t] as int];
        let after = place_spec(s, t, i, c, k, exec).maps[s.spaces[t] as int];
        let c2 = placed(c, k, exec);
        &&& forall|l: int| #[trigger] after.contains_key(window_page(l))
                <==> space.contains_key(window_page(l)) || is_at(c2, l)
        &&& forall|l: int| is_at(c2, l) ==> !space.contains_key(window_page(l))
                && #[trigger] after[window_page(l)] == mapping_in(range_of(c2), window_page(l))
        &&& forall|l: int| space.contains_key(window_page(l)) ==>
                #[trigger] after[window_page(l)] == space[window_page(l)]
        &&& forall|p: int| !(WINDOW <= p < WINDOW + WINDOW_PAGES) ==>
                #[trigger] after.contains_key(p) == space.contains_key(p)
        &&& forall|p: int| space.contains_key(p) ==> #[trigger] after[p] == space[p]
    }),
{
    let space = s.maps[s.spaces[t] as int];
    let c2 = placed(c, k, exec);
    assert forall|l: int| #[trigger] is_at(c2, l) implies
        !space.contains_key(window_page(l)) by {
        assert(in_range(range_for(c, k, exec), window_page(l)));
    }
}

/// What is in the address space after a slot has been replaced.
proof fn lemma_removed(s: Abs, t: int, i: int)
    requires s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] is Some,
    ensures ({
        let space = s.maps[s.spaces[t] as int];
        let c = s.caps[t][i].unwrap();
        let after = replace_spec(s, t, i, None).maps[s.spaces[t] as int];
        &&& forall|l: int| #[trigger] after.contains_key(window_page(l))
                <==> space.contains_key(window_page(l)) && !is_at(c, l)
        &&& forall|p: int| #[trigger] after.contains_key(p) ==>
                space.contains_key(p) && after[p] == space[p]
        &&& forall|new: Option<Cap>|
                (#[trigger] replace_spec(s, t, i, new)).maps == replace_spec(s, t, i, None).maps
    }),
{
    let space = s.maps[s.spaces[t] as int];
    let c = s.caps[t][i].unwrap();
    assert(caps_ok(s.caps[t]));
}

proof fn lemma_place_inv(s: Abs, t: int, i: int, c: Cap, k: int, exec: bool)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] == Some(c), c.receive,
        c.object is Memory, c.mapped is None, 0 <= k, k + size(c.object) <= WINDOW_PAGES,
        exec ==> !c.send && !c.object->Memory_live, s.homes[s.spaces[t] as int] is Some,
        is_outside(s, c.object->Memory_frame as int, size(c.object)),
        is_free(s.maps[s.spaces[t] as int], range_for(c, k, exec)), cap_ok(c),
        is_one_kind(c.object->Memory_frame as int, size(c.object)),
        is_registers(c.object->Memory_frame as int) ==> c.object->Memory_live,
    ensures place_spec(s, t, i, c, k, exec).inv(),
{
    let s2 = place_spec(s, t, i, c, k, exec);
    let c2 = placed(c, k, exec);
    let new = Some(c2);
    lemma_placed(s, t, i, c, k, exec);
    assert(caps_ok(s.caps[t]));
    assert(s.maps.contains_key(s.spaces[t] as int));
    assert forall|u: int| 0 <= u < threads() implies caps_ok(#[trigger] s2.caps[u]) by {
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
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(new, s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        lemma_place_free(s, t, i, c, k, exec, u, j);
    }
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by {
        reveal(all_shown);
        assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots()
            && (#[trigger] s2.caps[u][j]) is Some && place(s2.caps[u][j].unwrap()) is Some implies
                shown(s2.caps[u][j].unwrap(), s2.maps[s2.spaces[u] as int]) by {
            let after = s2.maps[s.spaces[u] as int];
            if u == t && j == i {
                assert forall|l: int| is_at(c2, l) implies
                    #[trigger] after.contains_key(window_page(l))
                        && page_ok(c2, l, after[window_page(l)]) by {
                    assert(after[window_page(l)] == mapping_in(range_of(c2), window_page(l)));
                }
            } else {
                assert(s2.caps[u][j] == s.caps[u][j]);
                lemma_still_shown(s.caps[u][j].unwrap(), s.maps[s.spaces[u] as int], after);
            }
        }
    }
    assert forall|u: int, l: int| 0 <= u < threads() && 0 <= l < WINDOW_PAGES
        && #[trigger] s2.maps[s.spaces[u] as int].contains_key(window_page(l)) implies
            s.maps[s.spaces[u] as int].contains_key(window_page(l))
            || is_backed(s2.caps, s2.spaces, s.spaces[u], l) by {
        if !s.maps[s.spaces[u] as int].contains_key(window_page(l)) {
            assert(backs(s2.caps, s2.spaces, s.spaces[u], l, t, i));
        }
    }
    lemma_backed(s, s2);
    assert(maps_ok(s2.maps, s2.homes, s2.fixed)) by {
        reveal(maps_ok);
        assert forall|x: int, n: int| 0 <= x < threads() && #[trigger] s2.maps[x].contains_key(n)
            implies page_fits(s2.homes[x], s2.fixed, n, s2.maps[x][n]) by {
            let r = range_for(c, k, exec);
            if x == s.spaces[t] && in_range(r, n) {
                assert(s2.maps[x][n] == mapping_in(r, n));
            } else {
                assert(s.maps[x].contains_key(n) && s2.maps[x][n] == s.maps[x][n]);
            }
        }
    }
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

/// If the pages at a place are free, then no other capability is mapped there.
proof fn lemma_place_free(
    s: Abs, t: int, i: int, c: Cap, k: int, exec: bool, u: int, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] == Some(c), c.mapped is None,
        c.object is Memory, 0 <= k, k + size(c.object) <= WINDOW_PAGES,
        is_free(s.maps[s.spaces[t] as int], range_for(c, k, exec)), cap_ok(c),
        0 <= u < threads(), 0 <= j < slots(), !(u == t && j == i),
    ensures coexist(Some(placed(c, k, exec)), s.spaces[t],
        s.caps[u][j], s.spaces[u]),
{
    assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u])) by {
        reveal(all_compatible);
    }
    if s.caps[u][j] is Some && s.spaces[u] == s.spaces[t] {
        let d = s.caps[u][j].unwrap();
        assert(caps_ok(s.caps[u]) && caps_ok(s.caps[t]));
        if let Some(l) = place(d) {
            assert(shown(d, s.maps[s.spaces[u] as int])) by { reveal(all_shown); }
            if !(k + size(c.object) <= l || l + size(d.object) <= k) {
                let p = if k < l { l as int } else { k };
                assert(is_at(d, p));
                assert(s.maps[s.spaces[u] as int].contains_key(window_page(p)));
                assert(in_range(range_for(c, k, exec), window_page(p)));
            }
        }
    }
}

/// Changing one slot that has nothing to do with endpoints or mappings.
proof fn lemma_set_inv(s: Abs, t: int, i: int, new: Option<Cap>)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(),
        s.caps[t][i] is Some ==> s.caps[t][i].unwrap().mapped is None,
        new is Some ==> new.unwrap().mapped is None && cap_ok(new.unwrap()),
        !is_waiting(s.states[t]) || {
            &&& s.caps[t][i] is Some ==> !(s.caps[t][i].unwrap().object is Endpoint)
            &&& new is Some ==> !(new.unwrap().object is Endpoint)
        },
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i) ==>
            coexist(new, s.spaces[t], #[trigger] s.caps[u][j], s.spaces[u]),
    ensures set_spec(s, t, i, new).inv(),
{
    let s2 = set_spec(s, t, i, new);
    assert(caps_ok(s.caps[t]));
    assert forall|u: int| 0 <= u < threads() implies caps_ok(#[trigger] s2.caps[u]) by {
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
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j] by {}
    assert(s2.caps[t][i] == new);
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

/// What a capability says is mapped can be unmapped.
proof fn lemma_is_mapped(s: Abs, t: int, i: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] is Some,
        place(s.caps[t][i].unwrap()) is Some,
    ensures
        is_mapped(s.maps[s.spaces[t] as int], range_of(s.caps[t][i].unwrap())),
        range_ok(range_of(s.caps[t][i].unwrap())), 0 < range_of(s.caps[t][i].unwrap()).pages,
{
    let c = s.caps[t][i].unwrap();
    assert(caps_ok(s.caps[t]));
    assert(shown(c, s.maps[s.spaces[t] as int])) by { reveal(all_shown); }
    let r = range_of(c);
    assert forall|n: int| in_range(r, n) implies
        #[trigger] s.maps[s.spaces[t] as int].contains_key(n)
            && s.maps[s.spaces[t] as int][n] == mapping_in(r, n) by {
        assert(is_at(c, n - WINDOW));
        assert(window_page(n - WINDOW) == n);
        assert(s.maps[s.spaces[t] as int].contains_key(window_page(n - WINDOW)));
    }
}

/// A thread whose page tables we provide, and which has nothing mapped, has an
/// empty address space.
proof fn lemma_empty_space(s: Abs, t: int, a: int, i: int, c: Cap)
    requires
        s.inv(), 0 <= t < threads(), 0 <= a < threads(), 0 <= i < slots(), s.caps[a][i] == Some(c),
        s.homes[t] == Some(home_in(c)), c.object is Memory,
        is_outside(s, c.object->Memory_frame as int, size(c.object)),
        has_nothing_mapped(s.caps[t]), has_no_guests(s.spaces, t),
    ensures s.maps[t] =~= IMap::<int, Mapping>::empty(),
{
    assert(caps_ok(s.caps[a]));
    assert forall|n: int| !#[trigger] s.maps[t].contains_key(n) by {
        if s.maps[t].contains_key(n) {
            assert(page_fits(s.homes[t], s.fixed, n, s.maps[t][n])) by { reveal(maps_ok); }
            assert(n == window_page(n - WINDOW));
            let (u, j) = find_backing(s, t, n - WINDOW);
            assert(s.spaces[u] == t && u == t);
            assert(s.caps[t][j] is Some);
        }
    }
}

/// Using undivided memory for page tables, or no longer using it for that.
proof fn lemma_use_inv(s: Abs, a: int, i: int, c: Cap, new: Cap)
    requires
        s.inv(), 0 <= a < threads(), 0 <= i < slots(), s.caps[a][i] == Some(c), c.object is Memory,
        place(c) is None, new == (Cap { mapped: new.mapped, ..c }), place(new) is None,
        cap_ok(new),
    ensures ({
        let s2 = set_spec(s, a, i, Some(new));
        &&& memory_ok(s2.caps, s2.spaces, s2.maps)
        &&& forall|t: int| 0 <= t < threads() ==> caps_ok(#[trigger] s2.caps[t])
        &&& forall|t: int| 0 <= t < threads() ==> match #[trigger] s.states[t] {
            State::BlockedSending { endpoint, badge, .. } => may_send(s2.caps[t], endpoint, badge),
            State::BlockedReceiving { endpoint, .. } => may_receive(s2.caps[t], endpoint),
            _ => true,
        }
        &&& forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == a && j == i) ==>
                #[trigger] s2.caps[u][j] == s.caps[u][j]
        &&& s2.caps[a][i] == Some(new)
    }),
{
    let s2 = set_spec(s, a, i, Some(new));
    assert(caps_ok(s.caps[a]));
    assert forall|t: int| 0 <= t < threads() implies caps_ok(#[trigger] s2.caps[t]) by {
        assert(caps_ok(s.caps[t]));
    }
    match s.states[a] {
        State::BlockedSending { endpoint, .. } => {
            lemma_same_rights(s.caps[a], i, Some(new), endpoint);
        }
        State::BlockedReceiving { endpoint, .. } => {
            lemma_same_rights(s.caps[a], i, Some(new), endpoint);
        }
        _ => {}
    }
    assert(s2.caps[a][i] == Some(new));
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == a && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(Some(new), s.spaces[a], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
        assert(coexist(s.caps[a][i], s.spaces[a], s.caps[u][j], s.spaces[u]));
    }
    lemma_one_changed(s, s2, a, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
    assert forall|t: int| 0 <= t < threads() && t != a implies
        #[trigger] s2.caps[t] == s.caps[t] by {}
}

proof fn lemma_furnished_inv(s: Abs, a: int, i: int, c: Cap, t: usize)
    requires
        s.inv(), 0 <= a < threads(), 0 <= i < slots(), s.caps[a][i] == Some(c), is_undivided(s, c), c.object is Memory,
        !c.object->Memory_live, s.homes[t as int] is None, t < threads(),
        is_outside(s, c.object->Memory_frame as int, size(c.object)),
        !is_registers(c.object->Memory_frame as int),
    ensures furnished_spec(s, a, i, c, t).inv(),
{
    let new = Cap { mapped: Some(At::Tables { space: t }), ..c };
    let s2 = furnished_spec(s, a, i, c, t);
    assert(caps_ok(s.caps[a]));
    lemma_use_inv(s, a, i, c, new);
    assert(homes_ok(s2.caps, s2.homes, s2.fixed)) by {
        assert(tables_kept(s.caps, s2.caps));
        lemma_homes_kept(s.caps, s2.caps, s.homes, s.fixed);
        reveal(homes_ok);
        assert(provides(s2.caps, a, i, t as int, home_in(c)));
        assert forall|x: int| 0 <= x < threads() && (#[trigger] s2.homes[x]) is Some implies
            in_kernel_home(s2.homes[x].unwrap(), s2.fixed)
                || is_provided(s2.caps, x, s2.homes[x].unwrap()) by {
            if x != t { assert(s2.homes[x] == s.homes[x]); }
        }
    }
    assert(maps_ok(s2.maps, s2.homes, s2.fixed)) by {
        reveal(maps_ok);
        assert forall|x: int, n: int| 0 <= x < threads() && #[trigger] s2.maps[x].contains_key(n)
            implies page_fits(s2.homes[x], s2.fixed, n, s2.maps[x][n]) by {
            assert(page_fits(s.homes[x], s.fixed, n, s.maps[x][n]));
        }
    }
    assert forall|x: int| 0 <= x < threads() implies
        s2.maps.contains_key(#[trigger] s2.spaces[x] as int) by {
        assert(s.maps.contains_key(s.spaces[x] as int));
    }
}

proof fn lemma_stripped_inv(s: Abs, a: int, i: int, c: Cap, t: usize)
    requires
        s.inv(), 0 <= a < threads(), 0 <= i < slots(), s.caps[a][i] == Some(c), t < threads(),
        c.mapped == Some(At::Tables { space: t }), s.homes[t as int] == Some(home_in(c)),
        is_outside(s, c.object->Memory_frame as int, size(c.object)),
        has_nothing_mapped(s.caps[t as int]), has_no_guests(s.spaces, t as int),
    ensures stripped_spec(s, a, i, c, t).inv(),
{
    let new = Cap { mapped: None, ..c };
    let s2 = stripped_spec(s, a, i, c, t);
    assert(caps_ok(s.caps[a]));
    lemma_use_inv(s, a, i, c, new);
    lemma_empty_space(s, t as int, a, i, c);
    assert(homes_ok(s2.caps, s2.homes, s2.fixed)) by {
        reveal(homes_ok);
        assert forall|x: int| 0 <= x < threads() && (#[trigger] s2.homes[x]) is Some implies
            in_kernel_home(s2.homes[x].unwrap(), s2.fixed)
                || is_provided(s2.caps, x, s2.homes[x].unwrap()) by {
            assert(x != t && s2.homes[x] == s.homes[x]);
            if !in_kernel_home(s.homes[x].unwrap(), s.fixed) {
                let (u, j) = find_home(s, x);
                // Not this slot: it is for `t`.
                assert(s2.caps[u][j] == s.caps[u][j]);
                assert(provides(s2.caps, u, j, x, s.homes[x].unwrap()));
            }
        }
    }
    assert(maps_ok(s2.maps, s2.homes, s2.fixed)) by {
        reveal(maps_ok);
        assert forall|x: int, n: int| 0 <= x < threads() && #[trigger] s2.maps[x].contains_key(n)
            implies page_fits(s2.homes[x], s2.fixed, n, s2.maps[x][n]) by {
            assert(page_fits(s.homes[x], s.fixed, n, s.maps[x][n]));
            assert(x != t);
        }
    }
    assert forall|x: int| 0 <= x < threads() implies
        s2.maps.contains_key(#[trigger] s2.spaces[x] as int) by {
        assert(s.maps.contains_key(s.spaces[x] as int));
    }
}

/// Whoever has undivided memory has it alone.
proof fn lemma_alone(s: Abs, t: int, i: int, c: Cap, u: int, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] == Some(c), is_undivided(s, c),
        0 <= u < threads(), 0 <= j < slots(), !(u == t && j == i), s.caps[u][j] is Some,
    ensures
        !same_object(s.caps[u][j].unwrap().object, c.object),
        compatible(c, s.caps[u][j].unwrap()),
        cap_ok(s.caps[u][j].unwrap()), cap_ok(c),
{
    assert(caps_ok(s.caps[u]) && caps_ok(s.caps[t]));
    assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u])) by {
        reveal(all_compatible);
    }
    assert(!is_copy(s.caps, u, j, c.object));
}

/// A running thread turns a spare endpoint that it has into a real one, or the reverse.
proof fn lemma_convert_inv(s: Abs, a: int, i: int, c: Cap, new: Cap)
    requires
        s.inv(), 0 <= a < threads(), 0 <= i < slots(), s.caps[a][i] == Some(c),
        !is_waiting(s.states[a]),
        is_spare(c.object) && new.badge != NEWS_BADGE && new == opened(c, new.badge)
            || c.own && c.object is Endpoint && !is_lent(s.caps, c.object) && new == closed(c),
    ensures
        set_spec(s, a, i, Some(new)).inv(), c.object != new.object,
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
            key_of(#[trigger] s.caps[u][j]) != Some(new.object),
{
    assert(caps_ok(s.caps[a]) && cap_ok(c));
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == a && j == i)
        implies coexist(Some(new), s.spaces[a], #[trigger] s.caps[u][j], s.spaces[u])
            && key_of(s.caps[u][j]) != Some(new.object) by {
        assert(caps_ok(s.caps[u]));
        assert(coexist(s.caps[a][i], s.spaces[a], s.caps[u][j], s.spaces[u])
            && coexist(s.caps[u][j], s.spaces[u], s.caps[a][i], s.spaces[a])) by {
            reveal(all_compatible);
        }
        if c.object is Endpoint { assert(!is_copy(s.caps, u, j, c.object)); }
    }
    lemma_set_inv(s, a, i, Some(new));
}

proof fn lemma_split_inv(s: Abs, t: int, i: int, c: Cap, at: u64, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), 0 <= j < slots(), i != j,
        s.caps[t][i] == Some(c), s.caps[t][j] is None,
        is_undivided(s, c), 0 < at < size(c.object),
    ensures
        set_spec(set_spec(s, t, i, Some(parts(c, at).0)), t, j, Some(parts(c, at).1)).inv(),
{
    let (first, rest) = parts(c, at);
    assert(caps_ok(s.caps[t]));
    lemma_parts(c, at, first);
    assert forall|u: int, l: int| 0 <= u < threads() && 0 <= l < slots() && !(u == t && l == i)
        implies coexist(Some(first), s.spaces[t], #[trigger] s.caps[u][l], s.spaces[u]) by {
        if s.caps[u][l] is Some { lemma_alone(s, t, i, c, u, l); }
    }
    lemma_set_inv(s, t, i, Some(first));
    let s1 = set_spec(s, t, i, Some(first));
    assert forall|u: int, l: int| 0 <= u < threads() && 0 <= l < slots() && !(u == t && l == j)
        implies coexist(Some(rest), s1.spaces[t], #[trigger] s1.caps[u][l], s1.spaces[u]) by {
        if !(u == t && l == i) {
            assert(s1.caps[u][l] == s.caps[u][l]);
            if s.caps[u][l] is Some { lemma_alone(s, t, i, c, u, l); }
        }
    }
    lemma_set_inv(s1, t, j, Some(rest));
}

proof fn lemma_merge_inv(s: Abs, t: int, i: int, c: Cap, j: int, d: Cap)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), 0 <= j < slots(), i != j,
        s.caps[t][i] == Some(c), s.caps[t][j] == Some(d),
        is_undivided(s, c), is_undivided(s, d), joined(c, d) is Some,
    ensures set_spec(set_spec(s, t, j, None), t, i, joined(c, d)).inv(),
{
    let e = joined(c, d).unwrap();
    assert(caps_ok(s.caps[t]) && cap_ok(c) && cap_ok(d));
    lemma_set_inv(s, t, j, None);
    let s1 = set_spec(s, t, j, None);
    assert forall|u: int, l: int| 0 <= u < threads() && 0 <= l < slots() && !(u == t && l == i)
        implies coexist(Some(e), s1.spaces[t], #[trigger] s1.caps[u][l], s1.spaces[u]) by {
        if !(u == t && l == j) {
            assert(s1.caps[u][l] == s.caps[u][l]);
            if s.caps[u][l] is Some {
                lemma_alone(s, t, i, c, u, l);
                lemma_alone(s, t, j, d, u, l);
            }
        }
    }
    lemma_set_inv(s1, t, i, Some(e));
}

pub open spec fn restore_spec(s: Abs, t: int, i: int, c: Cap) -> Abs {
    Abs { caps: s.caps.update(t, s.caps[t].update(i, Some(restored(c)))), ..s }
}

/// Once there are no copies, the owner can have full access.
proof fn lemma_restore_inv(s: Abs, t: int, i: int, c: Cap)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] == Some(c), c.own,
        c.mapped is Some ==> c.send,
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
            !#[trigger] is_copy(s.caps, u, j, c.object),
    ensures restore_spec(s, t, i, c).inv(),
{
    let s2 = restore_spec(s, t, i, c);
    let new = restored(c);
    assert(caps_ok(s.caps[t]));
    assert forall|u: int| 0 <= u < threads() implies caps_ok(#[trigger] s2.caps[u]) by {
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
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() && !(u == t && j == i)
        implies #[trigger] s2.caps[u][j] == s.caps[u][j]
            && coexist(Some(new), s.spaces[t], s.caps[u][j], s.spaces[u]) by {
        reveal(all_compatible);
        assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u]));
        assert(!is_copy(s.caps, u, j, c.object));
    }
    lemma_one_changed(s, s2, t, i);
    assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
    lemma_backed(s, s2);
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] by {}
    lemma_caps_inv(s, s2);
}

pub open spec fn nobody_waits_for(s: Abs, o: Object) -> bool {
    o matches Object::Endpoint(e) ==>
        forall|t: int| 0 <= t < threads() ==> !waits_on(#[trigger] s.states[t], e as int)
}

/// The first `n` capabilities, and then empty slots.
pub open spec fn first_caps(caps: Seq<Option<Cap>>, n: int) -> Seq<Option<Cap>> {
    Seq::new(slots() as nat, |j: int| if j < n { caps[j] } else { None })
}

/// Changing the same slot twice.
proof fn lemma_twice(
    caps: Seq<Seq<Option<Cap>>>, t: int, i: int, a: Option<Cap>, b: Option<Cap>)
    requires 0 <= t < caps.len(), 0 <= i < caps[t].len(),
    ensures with_cap(with_cap(caps, t, i, a), t, i, b) == with_cap(caps, t, i, b),
{
    assert(caps[t].update(i, a).update(i, b) =~= caps[t].update(i, b));
    assert(with_cap(with_cap(caps, t, i, a), t, i, b) =~= with_cap(caps, t, i, b));
}

/// What `transfer` does to the slots, one after the other.
proof fn lemma_moved_caps(caps: Seq<Seq<Option<Cap>>>, a: int, b: int, x: Move)
    requires
        0 <= a < caps.len(), 0 <= b < caps.len(), a != b,
        x.from < caps[a].len(), x.to < caps[b].len(),
    ensures
        with_cap(with_cap(with_cap(caps, b, x.to as int, None), b, x.to as int, Some(x.new)),
            a, x.from as int, x.left)
        == caps.update(a, caps[a].update(x.from as int, x.left))
            .update(b, caps[b].update(x.to as int, Some(x.new))),
{
    lemma_twice(caps, b, x.to as int, None, Some(x.new));
    assert(with_cap(with_cap(caps, b, x.to as int, Some(x.new)), a, x.from as int, x.left)
        =~= caps.update(a, caps[a].update(x.from as int, x.left))
            .update(b, caps[b].update(x.to as int, Some(x.new))));
}

/// This thread has these slots now.
pub open spec fn with_segment(s: Abs, t: int, seg: Segment) -> Abs {
    Abs { segments: s.segments.update(t, seg), ..s }
}

proof fn lemma_segment_inv(s: Abs, t: int, seg: Segment)
    requires s.inv(), 0 <= t < threads(), seg.count <= slots(), !is_waiting(s.states[t]),
    ensures with_segment(s, t, seg).inv(),
{
}

/// Everybody else in the ring of an owner has a copy, and all copies are there.
proof fn lemma_copy_has_same_key(s: Abs, t: int, i: int, u: int, j: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), 0 <= u < threads(), 0 <= j < slots(),
        !(t == u && i == j), s.caps[t][i] is Some, s.caps[t][i].unwrap().own,
    ensures
        is_copy(s.caps, u, j, s.caps[t][i].unwrap().object)
            <==> key_of(s.caps[u][j]) == key_of(s.caps[t][i]),
{
    assert(caps_ok(s.caps[t]) && caps_ok(s.caps[u]));
    assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u])) by {
        reveal(all_compatible);
    }
}

/// Nobody has a capability for an object that partly overlaps this one.
proof fn lemma_no_overlap(s: Abs, t: int, i: int, c: Cap, o: Object)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] == Some(c), !(c.object is Endpoint),
        same_object(c.object, o), o != c.object, size(o) != size(c.object),
    ensures
        forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() ==>
            key_of(#[trigger] s.caps[u][j]) != Some(o),
{
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() implies
        key_of(#[trigger] s.caps[u][j]) != Some(o) by {
        if !(u == t && i == j) {
            assert(coexist(s.caps[t][i], s.spaces[t], s.caps[u][j], s.spaces[u])) by {
                reveal(all_compatible);
            }
        }
    }
}

/// Is thread `t` waiting with the capability in this slot?
pub open spec fn is_wait_with(s: Abs, t: int, i: int) -> bool {
    s.caps[t][i].unwrap().object matches Object::Endpoint(e) && waits_on(s.states[t], e as int)
}

proof fn lemma_marked_inv(s: Abs, o: Object, closing: bool)
    requires s.inv(),
    ensures marked(s, o, closing).inv(),
{
}

proof fn lemma_ready_again_inv(s: Abs, t: usize)
    requires s.inv(), t < threads(), s.states[t as int] is Inactive,
    ensures
        (Abs {
            states: s.states.update(t as int, State::Ready), ready: enqueue(s, t),
            regs: s.regs.update(t as int, with_result(s.regs[t as int], REVOKED)), ..s
        }).inv(),
{
    assert(s.priorities[t as int] < LEVELS);
    lemma_push(s.ready[s.priorities[t as int] as int], t);
    assert(user_mode(s.regs[t as int]));
    let s2 = Abs {
        states: s.states.update(t as int, State::Ready), ready: enqueue(s, t),
        regs: s.regs.update(t as int, with_result(s.regs[t as int], REVOKED)), ..s
    };
    assert forall|i: int| 0 <= i < threads() && i != t implies
        #[trigger] s2.states[i] == s.states[i] && s2.regs[i] == s.regs[i] by {}
}

proof fn lemma_interrupt_inv(s: Abs, t: usize)
    requires s.inv(), t < threads(), is_waiting(s.states[t as int]),
    ensures interrupt_spec(s, t).inv(),
{
    lemma_unqueue_inv(s, t);
    lemma_ready_again_inv(unqueue_spec(s, t), t);
}

/// What changes when a thread loses a copy, and what does not.
proof fn lemma_lose(s: Abs, t: int, i: int)
    requires
        s.inv(), 0 <= t < threads(), 0 <= i < slots(), s.caps[t][i] is Some,
        !s.caps[t][i].unwrap().own,
    ensures ({
        let after = lose_spec(s, t, i);
        let c = s.caps[t][i].unwrap();
        &&& after.inv()
        &&& after == (Abs {
                caps: after.caps, maps: after.maps, states: after.states, regs: after.regs,
                stopping: after.stopping, ready: after.ready, endpoints: after.endpoints, ..s
            })
        &&& forall|u: int| 0 <= u < threads() && #[trigger] after.stopping[u] ==> s.stopping[u]
        &&& after.maps.dom() =~= s.maps.dom()
        &&& forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
                s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p]
        &&& after.caps == with_cap(s.caps, t, i, None)
        &&& forall|r: int| (r != s.spaces[t] || c.mapped is None) ==>
                #[trigger] after.maps[r] == s.maps[r]
        &&& forall|u: int| 0 <= u < threads() && !(u == t && is_wait_with(s, t, i)) ==>
                #[trigger] after.states[u] == s.states[u] && after.regs[u] == s.regs[u]
        &&& forall|f: int| 0 <= f < endpoints() && c.object != Object::Endpoint(f as usize) ==>
                #[trigger] after.endpoints[f] == s.endpoints[f]
    }),
{
    let waits = is_wait_with(s, t, i);
    let s1 = if waits { interrupt_spec(s, t as usize) } else { s };
    if waits { lemma_interrupt_inv(s, t as usize); }
    assert(caps_ok(s.caps[t]));
    assert(s1.caps == s.caps && s1.maps == s.maps);
    assert(may_replace(s1, t, i, None));
    lemma_replace_inv(s1, t, i, None);
    lemma_removed(s1, t, i);
    assert(s.maps.contains_key(s.spaces[t] as int));
}

pub proof fn lemma_lose_all(s: Abs, o: Object, order: Seq<(int, int)>)
    requires s.inv(),
    ensures ({
        let after = lose_all_spec(s, o, order);
        &&& after.inv()
        &&& after == (Abs {
                caps: after.caps, maps: after.maps, states: after.states, regs: after.regs,
                stopping: after.stopping, ready: after.ready, endpoints: after.endpoints, ..s
            })
        &&& forall|u: int| 0 <= u < threads() && #[trigger] after.stopping[u] ==> s.stopping[u]
        &&& after.maps.dom() =~= s.maps.dom()
        &&& forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
                s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p]
        &&& forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
                #[trigger] after.caps[t][i] == s.caps[t][i]
                    || after.caps[t][i] is None && is_copy(s.caps, t, i, o)
        // An address space changes only if one of its threads had a copy mapped.
        &&& forall|r: int| nothing_mapped(s, r, o) ==> #[trigger] after.maps[r] == s.maps[r]
        &&& forall|t: int| 0 <= t < threads()
                && !(o matches Object::Endpoint(e) && waits_on(s.states[t], e as int)) ==>
                #[trigger] after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
        &&& forall|f: int| 0 <= f < endpoints() && o != Object::Endpoint(f as usize) ==>
                #[trigger] after.endpoints[f] == s.endpoints[f]
    }),
{
    lemma_only_lost(s, o, order);
    reveal(only_lost);
}

/// What is different when some copies of `o` are gone, and what is not.
#[verifier::opaque]
spec fn only_lost(s: Abs, after: Abs, o: Object) -> bool {
    &&& memory_lost(s, after, o)
    &&& threads_lost(s, after, o)
}

spec fn memory_lost(s: Abs, after: Abs, o: Object) -> bool {
    &&& after.maps.dom() =~= s.maps.dom()
    &&& forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
            s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p]
    &&& forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
            #[trigger] after.caps[t][i] == s.caps[t][i]
                || after.caps[t][i] is None && is_copy(s.caps, t, i, o)
    &&& forall|r: int| nothing_mapped(s, r, o) ==> #[trigger] after.maps[r] == s.maps[r]
}

spec fn threads_lost(s: Abs, after: Abs, o: Object) -> bool {
    &&& after == (Abs {
            caps: after.caps, maps: after.maps, states: after.states, regs: after.regs,
            stopping: after.stopping, ready: after.ready, endpoints: after.endpoints, ..s
        })
    &&& forall|u: int| 0 <= u < threads() && #[trigger] after.stopping[u] ==> s.stopping[u]
    &&& forall|t: int| 0 <= t < threads()
            && !(o matches Object::Endpoint(e) && waits_on(s.states[t], e as int)) ==>
            #[trigger] after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
    &&& forall|f: int| 0 <= f < endpoints() && o != Object::Endpoint(f as usize) ==>
            #[trigger] after.endpoints[f] == s.endpoints[f]
}

proof fn lemma_only_lost(s: Abs, o: Object, order: Seq<(int, int)>)
    requires s.inv(),
    ensures
        lose_all_spec(s, o, order).inv(),
        only_lost(s, lose_all_spec(s, o, order), o),
    decreases order.len(),
{
    if order.len() == 0 {
        reveal(only_lost);
    } else {
        let before = lose_all_spec(s, o, order.drop_last());
        lemma_only_lost(s, o, order.drop_last());
        let (t, i) = order.last();
        if is_copy_at(before, t, i, o) { lemma_lose_one_more(s, before, o, t, i); }
    }
}

proof fn lemma_lose_one_more(s: Abs, before: Abs, o: Object, t: int, i: int)
    requires s.inv(), before.inv(), only_lost(s, before, o), is_copy_at(before, t, i, o),
    ensures lose_spec(before, t, i).inv(), only_lost(s, lose_spec(before, t, i), o),
{
    reveal(only_lost);
    assert(before.caps[t][i] == s.caps[t][i] && is_copy(s.caps, t, i, o));
    assert(caps_ok(s.caps[t]) && caps_ok(before.caps[t]));
    assert forall|u: int| 0 <= u < threads() implies
        (#[trigger] before.caps[u]).len() == slots() by { assert(caps_ok(before.caps[u])); }
    lemma_lose(before, t, i);
    let after = lose_spec(before, t, i);
    lemma_lose_memory(s, before, after, o, t, i);
    lemma_lose_threads(s, before, after, o, t, i);
}

proof fn lemma_lose_threads(s: Abs, before: Abs, after: Abs, o: Object, t: int, i: int)
    requires
        0 <= t < threads(), 0 <= i < slots(), is_copy(s.caps, t, i, o), threads_lost(s, before, o),
        before.caps[t][i] == s.caps[t][i],
        after == (Abs {
            caps: after.caps, maps: after.maps, states: after.states, regs: after.regs,
            stopping: after.stopping, ready: after.ready, endpoints: after.endpoints, ..before
        }),
        forall|u: int| 0 <= u < threads() && #[trigger] after.stopping[u] ==> before.stopping[u],
        forall|u: int| 0 <= u < threads() && !(u == t && is_wait_with(before, t, i)) ==>
            #[trigger] after.states[u] == before.states[u] && after.regs[u] == before.regs[u],
        forall|f: int| 0 <= f < endpoints()
            && s.caps[t][i].unwrap().object != Object::Endpoint(f as usize) ==>
                #[trigger] after.endpoints[f] == before.endpoints[f],
    ensures threads_lost(s, after, o),
{
    assert forall|u: int| 0 <= u < threads()
        && !(o matches Object::Endpoint(e) && waits_on(s.states[u], e as int)) implies
        #[trigger] after.states[u] == s.states[u] && after.regs[u] == s.regs[u] by {
        assert(before.states[u] == s.states[u] && before.regs[u] == s.regs[u]);
    }
    assert forall|f: int| 0 <= f < endpoints() && o != Object::Endpoint(f as usize) implies
        #[trigger] after.endpoints[f] == s.endpoints[f] by {
        assert(before.endpoints[f] == s.endpoints[f]);
    }
}

proof fn lemma_lose_memory(s: Abs, before: Abs, after: Abs, o: Object, t: int, i: int)
    requires
        0 <= t < threads(), 0 <= i < slots(), is_copy(s.caps, t, i, o), before.spaces == s.spaces,
        before.caps[t][i] == s.caps[t][i], after.caps == with_cap(before.caps, t, i, None),
        before.caps.len() == threads(),
        forall|u: int| 0 <= u < threads() ==> (#[trigger] before.caps[u]).len() == slots(),
        memory_lost(s, before, o), after.maps.dom() =~= before.maps.dom(),
        forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
            before.maps[r].contains_key(p) && after.maps[r][p] == before.maps[r][p],
        forall|r: int| (r != s.spaces[t] || s.caps[t][i].unwrap().mapped is None) ==>
            #[trigger] after.maps[r] == before.maps[r],
    ensures memory_lost(s, after, o),
{
    assert forall|u: int, j: int| 0 <= u < threads() && 0 <= j < slots() implies
        #[trigger] after.caps[u][j] == s.caps[u][j]
            || after.caps[u][j] is None && is_copy(s.caps, u, j, o) by {
        assert(before.caps[u][j] == s.caps[u][j]
            || before.caps[u][j] is None && is_copy(s.caps, u, j, o));
    }
    assert forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) implies
        s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p] by {
        assert(before.maps[r].contains_key(p));
    }
    assert forall|r: int| nothing_mapped(s, r, o) implies #[trigger] after.maps[r] == s.maps[r] by {
        assert(before.maps[r] == s.maps[r]);
    }
}

/// Has nobody in address space `r` a copy of this mapped?
pub open spec fn nothing_mapped(s: Abs, r: int, o: Object) -> bool {
    forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
        && s.spaces[t] == r && #[trigger] is_copy(s.caps, t, i, o) ==>
            s.caps[t][i].unwrap().mapped is None
}

/// When there are no copies left, nobody waits there.
proof fn lemma_nobody_left(s: Abs, e: usize, a: int, i: int)
    requires
        s.inv(), 0 <= a < threads(), 0 <= i < slots(), e < endpoints(),
        s.caps[a][i] is Some, s.caps[a][i].unwrap().own,
        s.caps[a][i].unwrap().object == Object::Endpoint(e), !is_waiting(s.states[a]),
        !is_lent(s.caps, Object::Endpoint(e)),
    ensures s.endpoints[e as int].waiting.len() == 0,
{
    let o = Object::Endpoint(e);
    if s.endpoints[e as int].waiting.len() > 0 {
        let b = s.endpoints[e as int].waiting[0];
        assert(s.endpoints[e as int].waiting.contains(b));
        let t = b as int;
        let caps = s.caps[t];
        assert(exists|j: int| 0 <= j < slots() && (#[trigger] caps[j]) is Some
            && caps[j].unwrap().object == o);
        let j = choose|j: int| 0 <= j < slots() && (#[trigger] caps[j]) is Some
            && caps[j].unwrap().object == o;
        assert(!is_copy(s.caps, t, j, o));
        assert(coexist(s.caps[t][j], s.spaces[t], s.caps[a][i], s.spaces[a])) by {
            reveal(all_compatible);
        }
        assert(false);
    }
}

/// Will the caller's request to take back `c` be refused?
pub open spec fn is_refused(s: Abs, core: int, c: Cap) -> bool {
    let force = request(s.regs[s.current[core].unwrap() as int])->Revoke_force;
    !c.own || c.mapped is Some && !c.send || !force && is_lent(s.caps, c.object)
}

/// Taking back `c` disturbs only those who wait for it.
pub proof fn lemma_revoke_state(s: Abs, core: int, slot: u64, c: Cap, t: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
        request(s.regs[s.current[core].unwrap() as int])->Revoke_slot == slot,
        cap_at(s.caps[s.current[core].unwrap() as int], slot) == Some(c),
        0 <= t < threads(), t != s.current[core].unwrap(),
        c.own && c.object is Endpoint ==> !waits_on(s.states[t], c.object->Endpoint_0 as int),
    ensures
        syscall_spec(s, core, luck).states[t] == s.states[t],
        syscall_spec(s, core, luck).regs[t] == s.regs[t],
{
    let a = s.current[core].unwrap() as int;
    let force = request(s.regs[a])->Revoke_force;
    let after = syscall_spec(s, core, luck);
    assert(caps_ok(s.caps[a]) && s.caps[a][slot as int] == Some(c));
    assert(after == revoke_spec(s, core, slot, force, luck));
    if !is_refused(s, core, c) {
        let lost = lose_all_spec(s, c.object, some_copies(s, c.object, luck.order));
        lemma_lose_all(s, c.object, some_copies(s, c.object, luck.order));
        assert(lost.states[t] == s.states[t]);
        assert(lost.regs[t] == s.regs[t]);
        assert(after.regs == result_spec(lost, core, OK).regs
            || after.regs == result_spec(lost, core, UNFINISHED).regs);
    }
}

/// What the current thread sees as the result of its system call.
pub open spec fn result_of(s: Abs, core: int) -> u64 {
    s.regs[s.current[core].unwrap() as int].x[0]
}

/// Everything about taking back `c`, in one place.
pub proof fn lemma_revoke(s: Abs, core: int, slot: u64, c: Cap, luck: Luck) -> (after: Abs)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Revoke,
        request(s.regs[s.current[core].unwrap() as int])->Revoke_slot == slot,
        cap_at(s.caps[s.current[core].unwrap() as int], slot) == Some(c),
    ensures
        after.inv() && after == syscall_spec(s, core, luck),
        after.spaces == s.spaces && after.priorities == s.priorities,
        after.current == s.current && after.fixed == s.fixed && after.homes == s.homes,
        after.maps.dom() =~= s.maps.dom(),
        is_refused(s, core, c) ==> after == result_spec(s, core, NO_CAPABILITY)
                || after == result_spec(s, core, IN_USE),
        forall|r: int, p: int| #[trigger] after.maps[r].contains_key(p) ==>
                s.maps[r].contains_key(p) && after.maps[r][p] == s.maps[r][p],
        forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
                no_gain(s.caps[t][i], #[trigger] after.caps[t][i]),
        !is_refused(s, core, c) ==> {
            let a = s.current[core].unwrap() as int;
            &&& after.caps[a][slot as int] == Some(restored(c)) || after.caps[a][slot as int] == Some(c)
            &&& forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
                    && !(t == a && i == slot) ==>
                        #[trigger] after.caps[t][i] == s.caps[t][i]
                            || after.caps[t][i] is None && is_copy(s.caps, t, i, c.object)
            &&& forall|r: int| (forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots()
                    && s.spaces[t] == r && #[trigger] is_copy(s.caps, t, i, c.object) ==>
                        s.caps[t][i].unwrap().mapped is None) ==>
                    #[trigger] after.maps[r] == s.maps[r]
            &&& result_of(after, core) == OK || result_of(after, core) == UNFINISHED
            &&& result_of(after, core) == OK ==> {
                &&& after.caps[a][slot as int] == Some(restored(c))
                &&& forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() ==>
                        !#[trigger] is_copy(after.caps, t, i, c.object)
                &&& c.object matches Object::Endpoint(e) ==>
                        after.endpoints[e as int].waiting.len() == 0
            }
        },
        forall|f: int| 0 <= f < endpoints() && (is_refused(s, core, c) || c.object != Object::Endpoint(f as usize))
                ==> #[trigger] after.endpoints[f] == s.endpoints[f],
{
    let a = s.current[core].unwrap() as int;
    let o = c.object;
    let force = request(s.regs[a])->Revoke_force;
    let after = revoke_spec(s, core, slot, force, luck);
    assert(caps_ok(s.caps[a]));
    assert(s.caps[a][slot as int] == Some(c));
    assert(s.states[a] == State::Running(core as usize));
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    assert(request(s.regs[a]) == (Request::Revoke { slot, force }));
    if is_refused(s, core, c) {
        assert(after.maps == s.maps && after.caps == s.caps && after.endpoints == s.endpoints);
    } else {
        let order = some_copies(s, o, luck.order);
        let lost = lose_all_spec(s, o, order);
        lemma_lose_all(s, o, order);
        assert(!is_copy(s.caps, a, slot as int, o));
        assert(lost.caps[a][slot as int] == Some(c));
        assert(lost.states[a] == s.states[a]);
        if is_lent(lost.caps, o) {
            lemma_marked_inv(lost, o, true);
            lemma_result_inv(marked(lost, o, true), core, UNFINISHED);
            assert(after.caps == lost.caps && after.maps == lost.maps);
            assert(after.endpoints == lost.endpoints);
        } else {
            assert forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() implies
                !#[trigger] is_copy(lost.caps, t, i, o) by {}
            lemma_restore_inv(lost, a, slot as int, c);
            let whole = restore_spec(lost, a, slot as int, c);
            lemma_marked_inv(whole, o, false);
            lemma_result_inv(marked(whole, o, false), core, OK);
            assert forall|t: int, i: int| 0 <= t < threads() && 0 <= i < slots() implies
                !#[trigger] is_copy(after.caps, t, i, o) by {
                assert(!is_copy(lost.caps, t, i, o));
                assert(after.caps[t][i] == lost.caps[t][i] || (t == a && i == slot));
            }
            if let Object::Endpoint(e) = o { lemma_nobody_left(lost, e, a, slot as int); }
            assert(after.maps == lost.maps && after.endpoints == lost.endpoints);
        }
    }
    after
}

proof fn lemma_arrive_inv(s: Abs, e: int, msg: u64, badge: u64, a: int, pass: Option<Pass>)
    requires
        s.inv(), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0, s.endpoints[e].receivers,
        0 <= a < threads(), pass is Some ==> !waits_on(s.states[a], e),
    ensures
        arrive_spec(s, e, msg, badge, a, pass).inv(),
        arrive_spec(s, e, msg, badge, a, pass).current == s.current,
{
    let b = s.endpoints[e].waiting[0];
    assert(s.endpoints[e].waiting.contains(b));
    assert(s.states[b as int] is BlockedReceiving);
    let into = s.states[b as int]->BlockedReceiving_into;
    let m = moved(s, a, pass, b as int, into);
    lemma_message_inv(s, b, msg, badge, m is Some);
    let s1 = message_spec(s, b, msg, badge, m is Some);
    lemma_wake_inv(s1, e);
    lemma_transfer_inv(wake_spec(s1, e), a, pass, b as int, into);
}

/// Sending does not change what the sender can do with endpoints.
proof fn lemma_sender_keeps_endpoints(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>)
    requires
        s.inv(), 0 <= core < cores(), e < endpoints(), s.current[core] is Some,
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
        == transfer_spec(s, a, b as int, moved(s, a, pass, b as int, into)).caps);
}

/// May the current thread go to sleep on endpoint `e` in this state?
pub open spec fn may_block(s: Abs, core: int, e: int, state: State) -> bool {
    let caps = s.caps[s.current[core].unwrap() as int];
    &&& s.endpoints[e].waiting.len() == 0
            || s.endpoints[e].receivers == (state is BlockedReceiving)
    &&& state is BlockedReceiving ==> s.endpoints[e].pending == 0
    &&& match state {
        State::BlockedSending { endpoint, badge, reply, into, .. } =>
            endpoint == e && may_send(caps, endpoint, badge) && slot_ok(s.segments[s.current[core].unwrap() as int], into)
                && (reply is Some ==> reply.unwrap() < endpoints()),
        State::BlockedReceiving { endpoint, into } =>
            endpoint == e && may_receive(caps, endpoint) && slot_ok(s.segments[s.current[core].unwrap() as int], into),
        _ => false,
    }
}

pub proof fn lemma_reachable_start(boot: Abs)
    ensures reachable(boot, boot),
{
    assert(replay(boot, Seq::empty()) == boot);
}

pub proof fn lemma_reachable_step(boot: Abs, s: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires reachable(boot, s),
    ensures reachable(boot, handle_spec(s, core, regs, event, luck)),
{
    let before = choose|entries: Seq<Entry>| s == #[trigger] replay(boot, entries);
    let after = before.push(Entry { core, regs, event, luck });
    assert(after.drop_last() =~= before);
    assert(replay(boot, after) == handle_spec(s, core, regs, event, luck));
}

/// May this event happen on this core?
pub open spec fn event_ok(s: Abs, core: int, regs: Regs, event: Event) -> bool {
    &&& s.current[core] is Some ==> user_mode(regs)
    &&& event matches Event::Interrupt { endpoint } ==> endpoint < endpoints()
}

/// Every kernel entry keeps the invariant, whatever the user program did.
pub proof fn theorem_entries_keep_invariant(s: Abs, core: int, regs: Regs, event: Event, luck: Luck)
    requires s.inv(), 0 <= core < cores(), event_ok(s, core, regs, event),
    ensures
        event_spec(s, core, regs, event, luck).inv(),
        handle_spec(s, core, regs, event, luck).inv(),
{
    if s.current[core] is Some {
        theorem_user_code_is_harmless(s, core, regs);
        let ran = user_ran(s, core, regs);
        match event {
            Event::Interrupt { endpoint } => { lemma_signal_inv(ran, endpoint as int, DEVICE_BIT); }
            _ if ran.stopping[ran.current[core].unwrap() as int] => {
                lemma_end_inv(ran, core, State::Inactive);
            }
            Event::SystemCall => { lemma_syscall_inv(ran, core, luck); }
            Event::Fault => { lemma_end_inv(ran, core, State::Faulted); }
            Event::TimeUp => { lemma_preempt_inv(ran, core); }
            Event::Nothing => {}
        }
    } else if let Event::Interrupt { endpoint } = event {
        lemma_signal_inv(s, endpoint as int, DEVICE_BIT);
    }
    lemma_schedule_inv(event_spec(s, core, regs, event, luck), core);
}

/// Scheduling gives ready threads a core, and does nothing else to anyone but
/// the current thread.
pub proof fn lemma_schedule_integrity(s: Abs, core: int, v: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= v < threads(), s.current[core] != Some(v as usize),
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

pub proof fn lemma_schedule_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < cores(),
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

/// The current thread is gone, but nobody has been told.
pub open spec fn ended_spec(s: Abs, core: int, state: State) -> Abs {
    let a = s.current[core].unwrap() as int;
    Abs {
        states: s.states.update(a, state),
        current: s.current.update(core, None),
        stopping: s.stopping.update(a, false),
        ..s
    }
}

proof fn lemma_ended_inv(s: Abs, core: int, state: State)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, is_off(state),
    ensures ended_spec(s, core, state).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = ended_spec(s, core, state);
    assert forall|i: int| 0 <= i < threads() && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

pub proof fn lemma_end_inv(s: Abs, core: int, state: State)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, is_off(state),
    ensures end_spec(s, core, state).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_rights(s.caps[a], LAST_WORDS as u64);
    lemma_ended_inv(s, core, state);
    if let Some((e, badge)) = send_right(s.caps[a], LAST_WORDS as u64) {
        lemma_signal_inv(ended_spec(s, core, state), e as int, bit_of(badge));
    }
}

/// Ending can only wake somebody whom the thread may send to.
pub proof fn lemma_end_isolation(s: Abs, core: int, state: State, t: int)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, is_off(state),
        0 <= t < threads(), t != s.current[core].unwrap(),
    ensures ({
        let a = s.current[core].unwrap() as int;
        let after = end_spec(s, core, state);
        &&& after.caps == s.caps && after.maps == s.maps
        &&& after.states[t] == s.states[t] && after.regs[t] == s.regs[t]
                || s.states[t] is BlockedReceiving && exists|b: u64|
                    #[trigger] may_send(s.caps[a], s.states[t]->BlockedReceiving_endpoint, b)
    }),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]));
    lemma_rights(s.caps[a], LAST_WORDS as u64);
    if let Some((e, badge)) = send_right(s.caps[a], LAST_WORDS as u64) {
        let ep = s.endpoints[e as int];
        if ep.waiting.len() > 0 {
            assert(ep.waiting.contains(ep.waiting[0]));
        }
        assert(may_send(s.caps[a], e, badge));
    }
}

proof fn lemma_begin_inv(s: Abs, t: usize, regs: Regs, priority: usize)
    requires
        s.inv(), t < threads(), is_off(s.states[t as int]), user_mode(regs), priority < LEVELS,
    ensures begin_spec(s, t, regs, priority).inv(),
{
    let s2 = begin_spec(s, t, regs, priority);
    lemma_push(s.ready[priority as int], t);
    assert forall|p: int| 0 <= p < LEVELS implies !(#[trigger] s.ready[p]).contains(t) by {}
    assert forall|i: int| 0 <= i < threads() && i != t implies #[trigger] s2.states[i] == s.states[i]
        && s2.regs[i] == s.regs[i] && s2.priorities[i] == s.priorities[i] by {}
}

proof fn lemma_unqueue_inv(s: Abs, t: usize)
    requires s.inv(), t < threads(), !(s.states[t as int] is Running),
    ensures unqueue_spec(s, t).inv(),
{
    let s2 = unqueue_spec(s, t);
    let p = s.priorities[t as int] as int;
    lemma_without(s.ready[p], t);
    match s.states[t as int] {
        State::BlockedSending { endpoint, .. } => {
            lemma_without(s.endpoints[endpoint as int].waiting, t);
            assert(s.endpoints[endpoint as int].waiting.contains(t));
        }
        State::BlockedReceiving { endpoint, .. } => {
            lemma_without(s.endpoints[endpoint as int].waiting, t);
            assert(s.endpoints[endpoint as int].waiting.contains(t));
        }
        _ => {}
    }
    assert forall|i: int| 0 <= i < threads() && i != t implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

pub open spec fn pending_spec(s: Abs, e: int, pending: u64) -> Abs {
    Abs { endpoints: s.endpoints.update(e, AbsEndpoint { pending, ..s.endpoints[e] }), ..s }
}

proof fn lemma_pending_inv(s: Abs, e: int, pending: u64)
    requires
        s.inv(), 0 <= e < endpoints(),
        pending != 0 ==> s.endpoints[e].waiting.len() == 0 || !s.endpoints[e].receivers,
    ensures pending_spec(s, e, pending).inv(),
{
    let s2 = pending_spec(s, e, pending);
    assert forall|f: int| 0 <= f < endpoints() implies
        (#[trigger] s2.endpoints[f]).waiting == s.endpoints[f].waiting
            && s2.endpoints[f].receivers == s.endpoints[f].receivers by {}
}

pub proof fn lemma_signal_inv(s: Abs, e: int, bits: u64)
    requires s.inv(), 0 <= e < endpoints(),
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
    requires s.inv(), 0 <= t < threads(), user_mode(regs),
    ensures (Abs { regs: s.regs.update(t, regs), ..s }).inv(),
{
    let s2 = Abs { regs: s.regs.update(t, regs), ..s };
    assert forall|i: int| 0 <= i < threads() implies user_mode(#[trigger] s2.regs[i]) by {
        assert(user_mode(s.regs[i]));
    }
}

proof fn lemma_result_inv(s: Abs, core: int, v: u64)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures result_spec(s, core, v).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(user_mode(s.regs[a]));
    lemma_regs_inv(s, a, with_result(s.regs[a], v));
}

proof fn lemma_message_inv(s: Abs, t: usize, msg: u64, badge: u64, gift: bool)
    requires s.inv(), t < threads(),
    ensures message_spec(s, t, msg, badge, gift).inv(),
{
    assert(user_mode(s.regs[t as int]));
    lemma_regs_inv(s, t as int, with_message(s.regs[t as int], msg, badge, gift));
}

proof fn lemma_send_inv(
    s: Abs, core: int, e: usize, badge: u64, msg: u64, pass: Option<Pass>, wait: bool)
    requires
        s.inv(), 0 <= core < cores(), e < endpoints(), s.current[core] is Some,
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
            endpoint: e, badge, pass, reply: None, into: None, reply_slot: 0,
        });
    }
}

proof fn lemma_receive_inv(s: Abs, core: int, e: usize, into: Option<usize>)
    requires
        s.inv(), 0 <= core < cores(), e < endpoints(), s.current[core] is Some, slot_ok(s.segments[s.current[core].unwrap() as int], into),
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
        let m = moved(s, b, from->BlockedSending_pass, a as int, into);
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
    reply_slot: u64, into: Option<usize>)
    requires
        s.inv(), 0 <= core < cores(), e < endpoints(), r < endpoints(), s.current[core] is Some,
        slot_ok(s.segments[s.current[core].unwrap() as int], into),
        may_send(s.caps[s.current[core].unwrap() as int], e, badge),
        may_receive(s.caps[s.current[core].unwrap() as int], r),
    ensures call_spec(s, core, e, badge, msg, pass, r, reply_slot, into).inv(),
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
            endpoint: e, badge, pass, reply: Some(r), into, reply_slot,
        });
    }
}

proof fn lemma_map_inv(s: Abs, core: int, t: int, slot: u64, address: u64, write: bool,
    live: bool, exec: bool, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
    ensures map_spec(s, core, t, slot, address, write, live, exec, luck).inv(),
{
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    lemma_result_inv(s, core, CANNOT_MAP);
    if let Some(c) = cap_at(s.caps[t], slot) {
        let s2 = map_spec(s, core, t, slot, address, write, live, exec, luck);
        assert(caps_ok(s.caps[t]) && s.caps[t][slot as int] == Some(c));
        if s2 != result_spec(s, core, NO_CAPABILITY) && s2 != result_spec(s, core, IN_USE)
            && s2 != result_spec(s, core, CANNOT_MAP) {
            let k = address as int / 4096 - WINDOW;
            lemma_place_inv(s, t, slot as int, c, k, exec);
            lemma_result_inv(place_spec(s, t, slot as int, c, k, exec), core, OK);
        }
    }
}

/// Unmapping, or giving up something.
proof fn lemma_remove_inv(s: Abs, core: int, t: int, slot: u64)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some, 0 <= t < threads(),
        !is_waiting(s.states[t]),
    ensures unmap_spec(s, core, t, slot).inv(), drop_spec(s, core, t, slot).inv(),
{
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    lemma_result_inv(s, core, CANNOT_MAP);
    if let Some(c) = cap_at(s.caps[t], slot) {
        let s1 = result_spec(s, core, OK);
        assert(caps_ok(s.caps[t]) && s.caps[t][slot as int] == Some(c));
        if place(c) is Some {
            lemma_replace_inv(s1, t, slot as int, Some(Cap { mapped: None, ..c }));
        }
        if !c.own { lemma_replace_inv(s1, t, slot as int, None); }
    }
}

/// The calls that change capabilities or memory without sending anything.
proof fn lemma_memory_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
            | Request::Revoke { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(s.states[a] is Running);
    lemma_result_inv(s, core, NO_CAPABILITY);
    match request(s.regs[a]) {
        Request::Map { target, slot, address, write, live, exec } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) {
                lemma_map_inv(s, core, t as int, slot, address, write, live, exec, luck);
            }
        }
        Request::Unmap { target, slot } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) { lemma_remove_inv(s, core, t as int, slot); }
        }
        Request::Drop { target, slot } => {
            lemma_whom(s, a, target);
            if let Some(t) = whom(s, a, target) { lemma_remove_inv(s, core, t as int, slot); }
        }
        Request::Revoke { slot, .. } => {
            if let Some(c) = cap_at(s.caps[a], slot) { let _ = lemma_revoke(s, core, slot, c, luck); }
        }
        _ => {}
    }
}

/// A thread without anything mapped can be anywhere.
proof fn lemma_moved_to_inv(s: Abs, t: int, x: usize)
    requires s.inv(), 0 <= t < threads(), x < threads(), has_nothing_mapped(s.caps[t]),
    ensures moved_to(s, t, x).inv(),
{
    let s2 = moved_to(s, t, x);
    assert(memory_ok(s2.caps, s2.spaces, s2.maps)) by {
        assert(all_compatible(s2.caps, s2.spaces)) by {
            reveal(all_compatible);
            assert forall|v: int, i: int, u: int, j: int|
                0 <= v < threads() && 0 <= i < slots() && 0 <= u < threads() && 0 <= j < slots()
                    && !(v == u && i == j) implies
                    coexist(#[trigger] s2.caps[v][i], s2.spaces[v], #[trigger] s2.caps[u][j], s2.spaces[u])
                by {
                assert(coexist(s.caps[v][i], s.spaces[v], s.caps[u][j], s.spaces[u]));
            }
        }
        assert(all_shown(s2.caps, s2.spaces, s2.maps)) by { reveal(all_shown); }
        assert(all_backed(s2.caps, s2.spaces, s2.maps)) by {
            reveal(all_backed);
            assert forall|y: int, k: int| 0 <= y < threads() && 0 <= k < WINDOW_PAGES
                && #[trigger] s2.maps[y].contains_key(window_page(k)) implies
                    is_backed(s2.caps, s2.spaces, y as usize, k) by {
                let (u, i) = find_backing(s, y, k);
                assert(s.caps[u][i] is Some && u != t);
                assert(backs(s2.caps, s2.spaces, y as usize, k, u, i));
            }
        }
    }
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.spaces[u] == s.spaces[u] by {}
}

proof fn lemma_join_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        request(s.regs[s.current[core].unwrap() as int]) is Join,
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && s.states[a] is Running && s.spaces[a] < threads());
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    if let Request::Join { thread, target } = request(s.regs[a]) {
        lemma_whom(s, a, Some(thread));
        if let Some(t) = whom(s, a, Some(thread)) {
            if let Some(who) = target { lemma_thread_right(s, a, who); }
            if let Some(x) = space_to_join(s, a, t, target) {
                if has_nothing_mapped(s.caps[t as int]) {
                    lemma_moved_to_inv(s, t as int, x);
                    lemma_result_inv(moved_to(s, t as int, x), core, OK);
                }
            }
        }
    }
}

/// Whoever we have the right to control is a thread.
pub proof fn lemma_thread_right(s: Abs, a: int, who: u64)
    requires s.inv(), 0 <= a < threads(),
    ensures thread_right(s.caps[a], who) matches Some(u) ==>
        u < threads() && s.spaces[u as int] < threads() && may_control(s.caps[a], u),
{
    assert(caps_ok(s.caps[a]));
    let (slot, _) = pick(who);
    if let Some(c) = cap_at(s.caps[a], slot) { assert(s.caps[a][slot as int] == Some(c)); }
}

proof fn lemma_equip_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Equip { .. } | Request::Unequip { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && s.states[a] is Running);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    match request(s.regs[a]) {
        Request::Equip { thread, slot } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(t), Some(c)) = (whom(s, a, Some(thread)), cap_at(s.caps[a], slot)) {
                assert(s.caps[a][slot as int] == Some(c));
                if let Object::Range { of: Kind::Slots, first, count } = c.object {
                    let have = s.segments[t as int].count;
                    let n = at_most(count - have, SLOTS_AT_ONCE);
                    if have < count {
                        let seg = Segment { first, count: (have + n) as usize };
                        lemma_segment_inv(s, t as int, seg);
                        lemma_result_inv(with_segment(s, t as int, seg), core, OK);
                        lemma_result_inv(with_segment(s, t as int, seg), core, UNFINISHED);
                    }
                }
            }
        }
        Request::Unequip { thread } => {
            lemma_whom(s, a, Some(thread));
            if let Some(t) = whom(s, a, Some(thread)) {
                let have = s.segments[t as int];
                let n = at_most(have.count as int, SLOTS_AT_ONCE);
                let seg = Segment { count: (have.count - n) as usize, ..have };
                lemma_segment_inv(s, t as int, seg);
                lemma_result_inv(with_segment(s, t as int, seg), core, OK);
                lemma_result_inv(with_segment(s, t as int, seg), core, UNFINISHED);
            }
        }
        _ => {}
    }
}

proof fn lemma_convert_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Open { .. } | Request::Close { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && s.states[a] is Running);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    match request(s.regs[a]) {
        Request::Open { slot, badge } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                assert(s.caps[a][slot as int] == Some(c));
                if is_spare(c.object) && badge != NEWS_BADGE {
                    let e = c.object->Range_first;
                    let s1 = renewed(s, e);
                    lemma_pending_inv(s, e as int, 0);
                    lemma_marked_inv(pending_spec(s, e as int, 0), Object::Endpoint(e), false);
                    lemma_convert_inv(s1, a, slot as int, c, opened(c, badge));
                    lemma_result_inv(set_spec(s1, a, slot as int, Some(opened(c, badge))), core, OK);
                }
            }
        }
        Request::Close { slot } => {
            if let Some(c) = cap_at(s.caps[a], slot) {
                assert(s.caps[a][slot as int] == Some(c));
                if c.own && c.object is Endpoint && !is_lent(s.caps, c.object) {
                    lemma_convert_inv(s, a, slot as int, c, closed(c));
                    lemma_result_inv(set_spec(s, a, slot as int, Some(closed(c))), core, OK);
                }
            }
        }
        _ => {}
    }
}

/// The calls about other threads.
proof fn lemma_thread_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Give { .. } | Request::Take { .. } | Request::Start { .. }
            | Request::Stop { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && s.states[a] is Running);
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    match request(s.regs[a]) {
        Request::Give { thread, pass, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(t), Some(into)) = (whom(s, a, Some(thread)), into_of(s, whom(s, a, Some(thread)), into)) {
                lemma_transfer_inv(result_spec(s, core, OK), a, pass, t as int, into);
            }
        }
        Request::Take { thread, slot, into } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(t), Some(into)) = (whom(s, a, Some(thread)), into_spec(s.segments[a], into)) {
                lemma_transfer_inv(result_spec(s, core, OK), t as int, whole(slot), a, into);
            }
        }
        Request::Start { thread, pc, argument, priority } => {
            lemma_whom(s, a, Some(thread));
            assert(s.priorities[a] < LEVELS);
            if let Some(t) = whom(s, a, Some(thread)) {
                if priority <= s.priorities[a] {
                    let regs = with_result(fresh(pc), argument);
                    lemma_fresh(pc);
                    lemma_begin_inv(s, t, regs, priority as usize);
                    lemma_result_inv(begin_spec(s, t, regs, priority as usize), core, OK);
                }
            }
        }
        Request::Stop { thread } => {
            lemma_rights(s.caps[a], thread);
            if let Some(t) = thread_right(s.caps[a], thread) {
                if s.states[t as int] is Running {
                    let s2 = Abs { stopping: s.stopping.update(t as int, true), ..s };
                    assert(s2.inv());
                    lemma_result_inv(s2, core, WOULD_BLOCK);
                } else {
                    lemma_unqueue_inv(s, t);
                    lemma_result_inv(unqueue_spec(s, t), core, OK);
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_range_call_inv(s: Abs, core: int, luck: Luck)
    requires
        s.inv(), 0 <= core < cores(), s.current[core] is Some,
        match request(s.regs[s.current[core].unwrap() as int]) {
            Request::Split { .. } | Request::Merge { .. } | Request::Furnish { .. }
            | Request::Strip { .. } => true,
            _ => false,
        },
    ensures syscall_spec(s, core, luck).inv(),
{
    let a = s.current[core].unwrap() as int;
    assert(caps_ok(s.caps[a]) && s.states[a] is Running);
    lemma_result_inv(s, core, OK);
    lemma_result_inv(s, core, NO_CAPABILITY);
    lemma_result_inv(s, core, IN_USE);
    match request(s.regs[a]) {
        Request::Split { slot, at, into } => {
            if let (Some(c), Some(Some(i))) = (cap_at(s.caps[a], slot), into_spec(s.segments[a], into)) {
                assert(s.caps[a][slot as int] == Some(c));
                if is_undivided(s, c) && 0 < at < size(c.object) && s.caps[a][i as int] is None {
                    lemma_split_inv(s, a, slot as int, c, at, i as int);
                    lemma_result_inv(set_spec(set_spec(s, a, slot as int, Some(parts(c, at).0)),
                        a, i as int, Some(parts(c, at).1)), core, OK);
                }
            }
        }
        Request::Merge { slot, other } => {
            if let (Some(c), Some(d)) = (cap_at(s.caps[a], slot), cap_at(s.caps[a], other)) {
                assert(s.caps[a][slot as int] == Some(c) && s.caps[a][other as int] == Some(d));
                if slot != other && is_undivided(s, c) && is_undivided(s, d)
                    && joined(c, d) is Some {
                    lemma_merge_inv(s, a, slot as int, c, other as int, d);
                    lemma_result_inv(set_spec(set_spec(s, a, other as int, None),
                        a, slot as int, joined(c, d)), core, OK);
                }
            }
        }
        Request::Furnish { thread, slot } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(t), Some(c)) = (whom(s, a, Some(thread)), cap_at(s.caps[a], slot)) {
                assert(s.caps[a][slot as int] == Some(c));
                if furnish_spec(s, core, t, slot) != result_spec(s, core, IN_USE) {
                    lemma_furnished_inv(s, a, slot as int, c, t);
                    lemma_result_inv(furnished_spec(s, a, slot as int, c, t), core, OK);
                }
            }
        }
        Request::Strip { thread, slot } => {
            lemma_whom(s, a, Some(thread));
            if let (Some(t), Some(c)) = (whom(s, a, Some(thread)), cap_at(s.caps[a], slot)) {
                assert(s.caps[a][slot as int] == Some(c));
                if strip_spec(s, core, t, slot) != result_spec(s, core, IN_USE) {
                    lemma_stripped_inv(s, a, slot as int, c, t);
                    lemma_result_inv(stripped_spec(s, a, slot as int, c, t), core, OK);
                }
            }
        }
        _ => {}
    }
}

pub proof fn lemma_syscall_inv(s: Abs, core: int, luck: Luck)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures syscall_spec(s, core, luck).inv(),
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
            if let (Some(e), Some(into)) = (receive_right(s.caps[a], slot), into_spec(s.segments[a], into)) {
                lemma_receive_inv(s, core, e, into);
            }
        }
        Request::Call { slot, msg, reply_slot, pass, into } => {
            lemma_rights(s.caps[a], slot);
            lemma_rights(s.caps[a], reply_slot);
            lemma_result_inv(s, core, IN_USE);
            if let (Some((e, badge)), Some(r), Some(into)) =
                (send_right(s.caps[a], slot), receive_right(s.caps[a], reply_slot),
                    into_spec(s.segments[a], into)) {
                lemma_call_inv(s, core, e, badge, msg, pass, r, reply_slot, into);
            }
        }
        Request::Signal { slot } => {
            lemma_rights(s.caps[a], slot);
            if let Some((e, badge)) = send_right(s.caps[a], slot) {
                lemma_signal_inv(result_spec(s, core, OK), e as int, bit_of(badge));
            }
        }
        Request::Map { .. } | Request::Unmap { .. } | Request::Drop { .. }
        | Request::Revoke { .. } => { lemma_memory_call_inv(s, core, luck); }
        Request::Split { .. } | Request::Merge { .. } | Request::Furnish { .. }
        | Request::Strip { .. } => {
            lemma_range_call_inv(s, core, luck);
        }
        Request::Give { .. } | Request::Take { .. } | Request::Start { .. }
        | Request::Stop { .. } => {
            lemma_thread_call_inv(s, core, luck);
        }
        Request::Open { .. } | Request::Close { .. } => {
            lemma_convert_call_inv(s, core, luck);
        }
        Request::Join { .. } => { lemma_join_call_inv(s, core, luck); }
        Request::Equip { .. } | Request::Unequip { .. } => {
            lemma_equip_call_inv(s, core, luck);
        }
        Request::Exit => { lemma_end_inv(s, core, State::Inactive); }
        Request::Yield => { lemma_preempt_inv(result_spec(s, core, OK), core); }
        Request::Acknowledge { .. } => {}
        Request::Unknown => {}
    }
}

proof fn lemma_start_inv(
    s: Abs, t: usize, regs: Regs, space: usize, caps: Seq<Option<Cap>>, priority: usize)
    requires
        s.inv(), t < threads(), s.states[t as int] == State::Inactive,
        user_mode(regs), caps_ok(caps), priority < LEVELS, s.maps.contains_key(space as int),
        window_is_empty(s.maps[space as int]), fits(s.caps, t as int, caps), space == t,
        forall|i: int| 0 <= i < slots() ==> (#[trigger] s.caps[t as int][i]) is None,
    ensures start_spec(s, t, regs, space, caps, priority).inv(),
{
    let s2 = start_spec(s, t, regs, space, caps, priority);
    lemma_start_memory(s, t, regs, space, caps, priority);
    lemma_homes_kept(s.caps, s2.caps, s.homes, s.fixed);
    lemma_push(s.ready[priority as int], t);
    assert forall|p: int| 0 <= p < LEVELS implies !(#[trigger] s.ready[p]).contains(t) by {}
    assert forall|i: int| 0 <= i < threads() && i != t implies #[trigger] s2.states[i] == s.states[i]
        && s2.caps[i] == s.caps[i] && s2.regs[i] == s.regs[i]
        && s2.priorities[i] == s.priorities[i] && s2.spaces[i] == s.spaces[i] by {}
}

proof fn lemma_start_memory(
    s: Abs, t: usize, regs: Regs, space: usize, caps: Seq<Option<Cap>>, priority: usize)
    requires
        s.inv(), t < threads(), caps_ok(caps),
        window_is_empty(s.maps[space as int]), fits(s.caps, t as int, caps),
        forall|i: int| 0 <= i < slots() ==> (#[trigger] s.caps[t as int][i]) is None,
    ensures ({
        let s2 = start_spec(s, t, regs, space, caps, priority);
        memory_ok(s2.caps, s2.spaces, s2.maps)
    }),
{
    let s2 = start_spec(s, t, regs, space, caps, priority);
    assert forall|u: int| 0 <= u < threads() && u != t implies
        #[trigger] s2.caps[u] == s.caps[u] && s2.spaces[u] == s.spaces[u] by {}
    assert(s2.caps[t as int] == caps && s2.spaces[t as int] == space);
    assert forall|v: int, i: int, u: int, j: int|
        0 <= v < threads() && 0 <= i < slots() && 0 <= u < threads() && 0 <= j < slots()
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
        assert forall|i: int| 0 <= i < slots() && (#[trigger] caps[i]) is Some implies
            caps[i].unwrap().mapped is None by { assert(fits_one(s.caps, t as int, caps, i)); }
    }
    assert forall|x: int, k: int| 0 <= x < threads() && 0 <= k < WINDOW_PAGES
        && #[trigger] s2.maps[x].contains_key(window_page(k)) implies
            is_backed(s2.caps, s2.spaces, x as usize, k) by {
        let (v, j) = find_backing(s, x, k);
        assert(s.caps[v][j] is Some);
        assert(v != t);
        assert(backs(s2.caps, s2.spaces, x as usize, k, v, j));
    }
    assert(all_backed(s2.caps, s2.spaces, s2.maps)) by { reveal(all_backed); }
}

pub proof fn lemma_preempt_inv(s: Abs, core: int)
    requires s.inv(), 0 <= core < cores(), s.current[core] is Some,
    ensures preempt_spec(s, core).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = preempt_spec(s, core);
    assert(s.priorities[a as int] < LEVELS);
    lemma_push(s.ready[s.priorities[a as int] as int], a);
    assert forall|i: int| 0 <= i < threads() && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

proof fn lemma_dispatch_inv(s: Abs, core: int, p: int)
    requires
        s.inv(), 0 <= core < cores(), 0 <= p < LEVELS, s.current[core] is None,
        s.ready[p].len() > 0,
    ensures dispatch_spec(s, core, p).inv(),
{
    let t = s.ready[p][0];
    let s2 = dispatch_spec(s, core, p);
    assert(s.ready[p].contains(t));
    lemma_drop_first(s.ready[p]);
    assert forall|i: int| 0 <= i < threads() && i != t implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

/// What `top` means: that level has someone, and the ones above have nobody.
pub proof fn lemma_top(ready: Seq<Seq<usize>>, n: int)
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
    requires s.inv(), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0,
    ensures wake_spec(s, e).inv(),
{
    let b = s.endpoints[e].waiting[0];
    let s2 = wake_spec(s, e);
    assert(s.endpoints[e].waiting.contains(b));
    assert(s.priorities[b as int] < LEVELS);
    lemma_push(s.ready[s.priorities[b as int] as int], b);
    lemma_push_front(s.ready[s.priorities[b as int] as int], b);
    lemma_drop_first(s.endpoints[e].waiting);
    assert forall|i: int| 0 <= i < threads() && i != b implies
        #[trigger] s2.states[i] == s.states[i] by {}
}

proof fn lemma_release_inv(s: Abs, e: int)
    requires
        s.inv(), 0 <= e < endpoints(), s.endpoints[e].waiting.len() > 0,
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
        assert forall|i: int| 0 <= i < threads() && i != b implies
            #[trigger] s2.states[i] == s.states[i] by {}
        if r == e && rest.len() == 0 {
            assert forall|i: int| 0 <= i < threads() && i != b implies
                !waits_on(#[trigger] s.states[i], e) by {
                assert(!rest.contains(i as usize));
            }
        }
    }
}

proof fn lemma_block_inv(s: Abs, core: int, e: int, state: State)
    requires
        s.inv(), 0 <= core < cores(), 0 <= e < endpoints(), s.current[core] is Some,
        may_block(s, core, e, state),
    ensures block_spec(s, core, e, state).inv(),
{
    let a = s.current[core].unwrap();
    let s2 = block_spec(s, core, e, state);
    lemma_push(s.endpoints[e].waiting, a);
    lemma_nobody_waiting(s, e);
    assert forall|i: int| 0 <= i < threads() && i != a implies
        #[trigger] s2.states[i] == s.states[i] by {}
    assert forall|f: int| 0 <= f < endpoints() && f != e implies
        #[trigger] s2.endpoints[f] == s.endpoints[f] by {}
}

/// If an endpoint's queue is empty, nobody's state says they are in it.
pub proof fn lemma_nobody_waiting(s: Abs, e: int)
    requires s.inv(), 0 <= e < endpoints(),
    ensures s.endpoints[e].waiting.len() == 0 ==> forall|t: int| 0 <= t < threads() ==>
        !waits_on(#[trigger] s.states[t], e),
{
    assert forall|t: int| 0 <= t < threads() && s.endpoints[e].waiting.len() == 0 implies
        !waits_on(#[trigger] s.states[t], e) by {
        assert(!s.endpoints[e].waiting.contains(t as usize));
    }
}

// --------------------------------------------------------- 7. Walkthrough

/// The first half of `walkthrough`: both threads start, and B waits for a message.
fn receiver_waits(spaces: Spaces, tables: Tables,
    sender: Cap, receiver: Cap) -> (k: Kernel)
    requires
        tables.fit(),
        spaces.inv(), maps_ok(spaces.maps(), spaces.homes(), fixed_of(spaces)),
        starts_empty(spaces),
        sender == (Cap {
            object: Object::Endpoint(2), send: true, receive: false, grant: true, own: false,
            badge: 7, mapped: None,
        }),
        receiver == (Cap {
            object: Object::Endpoint(2), send: false, receive: true, grant: false, own: false,
            badge: 0, mapped: None,
        }),
    ensures
        !is_closing(k@, Object::Endpoint(2)),
        k.inv(),
        k@.caps[0][0] == Some(sender), k@.caps[1][3] is None,
        k@.states[1] == (State::BlockedReceiving { endpoint: 2, into: Some(3) }),
        k@.endpoints[2].waiting == seq![1usize], k@.endpoints[2].receivers,
        k@.ready[1] == seq![0usize],
        forall|p: int| 0 <= p < k@.ready.len() && p != 1 ==> (#[trigger] k@.ready[p]).len() == 0,
        forall|c: int| 0 <= c < cores() ==> (#[trigger] k@.current[c]) is None,
{
    let (a, b) = (0, 1);
    let mut k = Kernel::new(&[], spaces, tables);
    assert(!is_closing(k@, Object::Endpoint(2usize)));
    let ghost marks = k@.closing;
    proof { reveal_with_fuel(top, 5); }
    let _ = k.give_slots(b, Segment { first: 0, count: BOOT_SLOTS });
    let _ = k.give_slots(a, Segment { first: BOOT_SLOTS, count: BOOT_SLOTS });
    let mut caps = [None; BOOT_SLOTS];
    caps[0] = Some(receiver);
    let _ = k.start(b, Context::starting_at(0), b, caps, 1);
    caps[0] = Some(sender);
    let _ = k.start(a, Context::starting_at(0), a, caps, 1);
    let ghost caps = k@.caps;
    assert(caps[a as int][0] == Some(sender) && caps[b as int][0] == Some(receiver));
    assert(may_send(caps[a as int], 2, 7) && may_receive(caps[b as int], 2));
    assert(k@.ready[1] =~= seq![b, a]);
    k.schedule(0);
    assert(k@.current[0] == Some(b) && k@.caps == caps);
    k.receive(0, 2, Some(3));
    assert(k@.endpoints[2].waiting =~= seq![b] && k@.caps == caps);
    assert(k@.ready[1] =~= seq![a]);
    assert(k@.closing == marks);
    k
}

/// B waits, A sends 42 using a capability with badge 7, and passes on a copy
/// of that capability, but not the right to grant it. Never run: it checks that
/// the contracts above are strong enough to predict what happens.
pub fn walkthrough(spaces: Spaces, tables: Tables)
    -> (r: (u64, u64, Option<Cap>))
    requires
        tables.fit(),
        spaces.inv(), maps_ok(spaces.maps(), spaces.homes(), fixed_of(spaces)),
        starts_empty(spaces),
    ensures
        r == (42u64, 7u64,
            Some(Cap {
                object: Object::Endpoint(2), send: true, receive: false, grant: false, own: false,
                badge: 7, mapped: None,
            })),
{
    let ghost a = 0usize;
    let b: usize = 1;
    let object = Object::Endpoint(2);
    let sender = Cap {
        object, send: true, receive: false, grant: true, own: false, badge: 7, mapped: None,
    };
    let receiver = Cap {
        object, send: false, receive: true, grant: false, own: false, badge: 0, mapped: None,
    };
    let mut k = receiver_waits(spaces, tables, sender, receiver);
    proof { reveal_with_fuel(top, 5); }
    let ghost caps = k@.caps;
    k.schedule(0);
    assert(k@.current[0] == Some(a) && k@.caps == caps);
    let pass = Pass { slot: 0, send: true, receive: true, grant: false, whole: false, badge: None };
    assert(k@.states[b as int] == State::BlockedReceiving { endpoint: 2, into: Some(3) });
    assert(k@.caps[b as int][3] is None);
    assert(share(sender, pass) is Some);
    k.send(0, 2, 7, 42, Some(pass), true);
    assert(message(k@.regs[b as int]) == 42 && badge(k@.regs[b as int]) == 7);
    assert(k@.caps[b as int][3] == Some(Cap { grant: false, ..sender }));
    (k.threads[b].ctx.message(), k.threads[b].ctx.badge(), k.table.get(b, 3))
}

} // verus!
