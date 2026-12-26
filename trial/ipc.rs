//! Verus trial: threads, one endpoint, a ready queue, `send` and `receive`.
//!
//! Read it in this order:
//!   1. Data       what the kernel stores
//!   2. Spec       what each operation is supposed to do
//!   3. Invariant  what is always true between operations
//!   4. Queue      a linked list threaded through the thread table
//!   5. Kernel     the operations, proved to match the spec

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- 1. Data

pub const THREADS: usize = 4;
pub const CORES: usize = 2;

#[derive(Clone, Copy)]
pub enum State {
    Inactive,
    Ready,
    Running(usize),  // the core it runs on
    BlockedSending,
    BlockedReceiving,
}

#[derive(Clone, Copy)]
pub struct Thread {
    pub state: State,
    pub msg: u64,             // stands in for the message registers
    pub next: Option<usize>,  // next thread in whichever queue holds this one
}

pub struct Queue {
    pub head: Option<usize>,
    pub tail: Option<usize>,
    pub items: Ghost<Seq<usize>>,  // proof-only: the queue as a plain sequence
}

pub struct Kernel {
    pub threads: [Thread; THREADS],
    pub ready: Queue,
    pub endpoint: Queue,
    pub ep_receivers: bool,  // are the endpoint's waiters receivers, or senders?
    pub current: [Option<usize>; CORES],
}

#[derive(Clone, Copy)]
pub enum Outcome {
    Done,
    Blocked,
    WouldBlock,
}

// ---------------------------------------------------------------- 2. Spec

/// The kernel as a specification sees it: no links, only sequences.
#[verifier::ext_equal]
pub struct Abs {
    pub states: Seq<State>,
    pub msgs: Seq<u64>,
    pub ready: Seq<usize>,
    pub endpoint: Seq<usize>,
    pub ep_receivers: bool,
    pub current: Seq<Option<usize>>,
}

pub open spec fn send_spec(s: Abs, core: int, msg: u64, wait: bool) -> (Abs, Outcome) {
    let a = s.current[core].unwrap();
    if s.endpoint.len() > 0 && s.ep_receivers {
        let b = s.endpoint[0];
        (Abs {
            msgs: s.msgs.update(b as int, msg),
            states: s.states.update(b as int, State::Ready),
            endpoint: s.endpoint.drop_first(),
            ready: s.ready.push(b),
            ..s
        }, Outcome::Done)
    } else if wait {
        (Abs {
            msgs: s.msgs.update(a as int, msg),
            states: s.states.update(a as int, State::BlockedSending),
            endpoint: s.endpoint.push(a),
            ep_receivers: false,
            current: s.current.update(core, None),
            ..s
        }, Outcome::Blocked)
    } else {
        (s, Outcome::WouldBlock)
    }
}

pub open spec fn receive_spec(s: Abs, core: int) -> (Abs, Outcome) {
    let a = s.current[core].unwrap();
    if s.endpoint.len() > 0 && !s.ep_receivers {
        let b = s.endpoint[0];
        (Abs {
            msgs: s.msgs.update(a as int, s.msgs[b as int]),
            states: s.states.update(b as int, State::Ready),
            endpoint: s.endpoint.drop_first(),
            ready: s.ready.push(b),
            ..s
        }, Outcome::Done)
    } else {
        (Abs {
            states: s.states.update(a as int, State::BlockedReceiving),
            endpoint: s.endpoint.push(a),
            ep_receivers: true,
            current: s.current.update(core, None),
            ..s
        }, Outcome::Blocked)
    }
}

pub open spec fn start_spec(s: Abs, t: usize) -> Abs {
    Abs { states: s.states.update(t as int, State::Ready), ready: s.ready.push(t), ..s }
}

pub open spec fn schedule_spec(s: Abs, core: int) -> Abs {
    if s.ready.len() > 0 {
        let t = s.ready[0];
        Abs {
            states: s.states.update(t as int, State::Running(core as usize)),
            ready: s.ready.drop_first(),
            current: s.current.update(core, Some(t)),
            ..s
        }
    } else {
        s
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
            msgs: self.threads@.map_values(|t: Thread| t.msg),
            ready: self.ready.items@,
            endpoint: self.endpoint.items@,
            ep_receivers: self.ep_receivers,
            current: self.current@,
        }
    }

    pub open spec fn inv(self) -> bool {
        let ts = self.threads@;
        &&& self.ready.wf(ts)
        &&& self.endpoint.wf(ts)
        // A thread is in a queue exactly when its state says so.
        &&& forall|t: usize| #[trigger] self.ready.items@.contains(t)
                <==> t < THREADS && ts[t as int].state == State::Ready
        &&& forall|t: usize| #[trigger] self.endpoint.items@.contains(t)
                <==> t < THREADS && ts[t as int].state == (
                if self.ep_receivers { State::BlockedReceiving } else { State::BlockedSending })
        // Nobody is blocked in the direction the endpoint is not serving.
        &&& forall|t: int| 0 <= t < THREADS ==> (#[trigger] ts[t]).state != (
                if self.ep_receivers { State::BlockedSending } else { State::BlockedReceiving })
        // Cores and running threads match one to one.
        &&& forall|c: int| 0 <= c < CORES && (#[trigger] self.current@[c]) is Some ==>
            self.current@[c].unwrap() < THREADS
            && ts[self.current@[c].unwrap() as int].state == State::Running(c as usize)
        &&& forall|t: int| 0 <= t < THREADS && (#[trigger] ts[t]).state is Running ==>
            ts[t].state->Running_0 < CORES
            && self.current@[ts[t].state->Running_0 as int] == Some(t as usize)
    }
}

// --------------------------------------------------------------- 4. Queue

pub open spec fn disjoint(a: Seq<usize>, b: Seq<usize>) -> bool {
    forall|x: usize| !(#[trigger] a.contains(x) && b.contains(x))
}

/// States and messages are the same in both tables; only links may differ.
pub open spec fn only_links_changed(a: Seq<Thread>, b: Seq<Thread>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==>
        (#[trigger] b[i]).state == a[i].state && b[i].msg == a[i].msg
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

    pub fn is_empty(&self, ts: Ghost<Seq<Thread>>) -> (r: bool)
        requires self.wf(ts@),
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

/// Change a thread's state and message. No queue can notice.
pub fn set_thread(ts: &mut [Thread; THREADS], t: usize, state: State, msg: u64)
    requires t < THREADS,
    ensures
        final(ts)@ == old(ts)@.update(t as int, Thread { state, msg, next: old(ts)@[t as int].next }),
        forall|o: Queue| o.wf(old(ts)@) ==> #[trigger] o.wf(final(ts)@),
{
    let next = ts[t].next;
    ts[t] = Thread { state, msg, next };
    proof { reveal(Queue::wf); }
}

proof fn lemma_push(q: Seq<usize>, t: usize)
    ensures forall|x: usize| #[trigger] q.push(t).contains(x) <==> q.contains(x) || x == t,
{
    assert forall|x: usize| #[trigger] q.push(t).contains(x) <==> q.contains(x) || x == t by {
        if q.contains(x) { let i = q.index_of(x); assert(q.push(t)[i] == x); }
        assert(q.push(t)[q.len() as int] == t);
    }
}

proof fn lemma_drop_first(q: Seq<usize>)
    requires q.no_duplicates(), q.len() > 0,
    ensures forall|x: usize| #[trigger] q.drop_first().contains(x) <==> q.contains(x) && x != q[0],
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

// -------------------------------------------------------------- 5. Kernel

impl Kernel {
    /// If nobody is queued on the endpoint, nobody is blocked.
    proof fn lemma_empty_endpoint(self)
        requires self.inv(),
        ensures self.endpoint.items@.len() == 0 ==> forall|t: int| 0 <= t < THREADS ==>
            (#[trigger] self.threads@[t]).state != State::BlockedSending
            && self.threads@[t].state != State::BlockedReceiving,
    {
        assert forall|t: int| 0 <= t < THREADS && self.endpoint.items@.len() == 0 implies
            (#[trigger] self.threads@[t]).state != State::BlockedSending
            && self.threads@[t].state != State::BlockedReceiving by {
            assert(!self.endpoint.items@.contains(t as usize));
        }
    }

    /// Boot: every thread inactive, every core idle.
    pub fn new() -> (k: Kernel)
        ensures k.inv(),
    {
        let t = Thread { state: State::Inactive, msg: 0, next: None };
        Kernel {
            threads: [t; THREADS],
            ready: Queue::empty(),
            endpoint: Queue::empty(),
            ep_receivers: false,
            current: [None; CORES],
        }
    }

    /// Make an inactive thread ready to run.
    pub fn start(&mut self, t: usize)
        requires old(self).inv(), t < THREADS, old(self)@.states[t as int] == State::Inactive,
        ensures final(self).inv(), final(self)@ == start_spec(old(self)@, t),
    {
        let msg = self.threads[t].msg;
        set_thread(&mut self.threads, t, State::Ready, msg);
        self.ready.push(&mut self.threads, t);
        assert(self@ =~= start_spec(old(self)@, t));
    }

    /// If `core` is idle, give it the first ready thread.
    pub fn schedule(&mut self, core: usize)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is None,
        ensures final(self).inv(), final(self)@ == schedule_spec(old(self)@, core as int),
    {
        if let Some(t) = self.ready.pop(&mut self.threads) {
            let msg = self.threads[t].msg;
            set_thread(&mut self.threads, t, State::Running(core), msg);
            self.current[core] = Some(t);
        }
        assert(self@ =~= schedule_spec(old(self)@, core as int));
    }

    /// The thread running on `core` sends `msg`.
    pub fn send(&mut self, core: usize, msg: u64, wait: bool) -> (r: Outcome)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            (final(self)@, r) == send_spec(old(self)@, core as int, msg, wait),
    {
        let a = self.current[core].unwrap();
        if self.ep_receivers && !self.endpoint.is_empty(Ghost(self.threads@)) {
            let b = self.endpoint.pop(&mut self.threads).unwrap();
            set_thread(&mut self.threads, b, State::Ready, msg);
            self.ready.push(&mut self.threads, b);
            assert(self@ =~= send_spec(old(self)@, core as int, msg, wait).0);
            Outcome::Done
        } else if wait {
            proof { self.lemma_empty_endpoint(); }
            set_thread(&mut self.threads, a, State::BlockedSending, msg);
            self.endpoint.push(&mut self.threads, a);
            self.ep_receivers = false;
            self.current[core] = None;
            assert(self@ =~= send_spec(old(self)@, core as int, msg, wait).0);
            Outcome::Blocked
        } else {
            Outcome::WouldBlock
        }
    }

    /// The thread running on `core` asks for a message.
    pub fn receive(&mut self, core: usize) -> (r: Outcome)
        requires old(self).inv(), core < CORES, old(self)@.current[core as int] is Some,
        ensures
            final(self).inv(),
            (final(self)@, r) == receive_spec(old(self)@, core as int),
    {
        let a = self.current[core].unwrap();
        if !self.ep_receivers && !self.endpoint.is_empty(Ghost(self.threads@)) {
            let b = self.endpoint.pop(&mut self.threads).unwrap();
            let msg = self.threads[b].msg;
            set_thread(&mut self.threads, b, State::Ready, msg);
            set_thread(&mut self.threads, a, State::Running(core), msg);
            self.ready.push(&mut self.threads, b);
            assert(self@ =~= receive_spec(old(self)@, core as int).0);
            Outcome::Done
        } else {
            proof { self.lemma_empty_endpoint(); }
            let msg = self.threads[a].msg;
            set_thread(&mut self.threads, a, State::BlockedReceiving, msg);
            self.endpoint.push(&mut self.threads, a);
            self.ep_receivers = true;
            self.current[core] = None;
            assert(self@ =~= receive_spec(old(self)@, core as int).0);
            Outcome::Blocked
        }
    }
}

} // verus!

// Ordinary, unverified Rust: run the walkthrough's example.
fn main() {
    let mut k = Kernel::new();
    k.start(1); // thread B
    k.start(0); // thread A
    k.schedule(0);
    k.receive(0); // B waits for a message, leaving core 0 idle
    k.schedule(0); // A runs
    k.send(0, 42, true);
    println!("B's message register: {}", k.threads[1].msg);
    println!("A still running on core 0: {}", k.current[0] == Some(0));
    println!("B is first in the ready queue: {}", k.ready.head == Some(1));
}
