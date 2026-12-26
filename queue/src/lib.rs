//! A queue from one program to another, through memory that they share: single
//! producer, single consumer. Adding or removing an item needs no system call,
//! unless the other side is asleep.
//!
//! Each side has a page that only it can write, and the other can read. The
//! kernel guarantees that. The producer's page has the items.
//!
//! Neither side trusts the other. Whatever it reads from the other's page may be
//! nonsense, and it can change at any time. Then we may get nonsense items, or
//! find out that the queue is broken, but nothing worse.
//!
//! Read it in this order:
//!   1. Layout    what is in the pages
//!   2. Producer  what it does, one action at a time, as spec and as code
//!   3. Consumer  the same
//!   4. World     both sides together, taking turns in any order
//!   5. Theorems  what is always true if both sides use this library
//!   6. Proofs
#![no_std]

use vstd::prelude::*;

verus! {

// -------------------------------------------------------------- 1. Layout

/// A page, as 64-bit words.
pub const WORDS: usize = 512;

/// How many items its owner has ever added, or removed.
pub const COUNT: usize = 0;
/// Not 0 if its owner is asleep, or about to be, and needs a signal. This is
/// far enough from the count to be in another cache line. So reading it is cheap
/// even while the count keeps changing.
pub const ASLEEP: usize = 32;
/// In the producer's page, the items start here.
pub const ITEMS: usize = 256;
pub const CAPACITY: u64 = 256;

/// How often to look before going to sleep. Sleeping costs two system calls, one
/// on each side, so it pays to wait a little.
pub const PATIENCE: u32 = 200;

/// Where the item goes that is added when the count is `count`.
pub open spec fn slot(count: u64) -> usize { (ITEMS + count % CAPACITY) as usize }

/// All that a side can do to the world.
pub enum Action {
    Load(usize),        // read a word of the other side's page
    Store(usize, u64),  // write a word of our own
    Signal,             // tell the other side that something happened
    Wait,               // sleep until the other side has signalled
}

/// Something a side has done. For a load, `seen` is what it found.
pub ghost struct Done {
    pub action: Action,
    pub seen: u64,
}

/// How a side reaches the world. Loads can return anything at all.
///
/// Every load and store must be a single one, and all of them, on both sides,
/// must take effect in one order that agrees with each side's own. That is what
/// `Ordering::SeqCst` means.
pub trait Link {
    /// Proof-only: everything done so far.
    spec fn log(&self) -> Seq<Done>;

    fn load(&mut self, i: usize) -> (v: u64)
        requires i < WORDS,
        ensures final(self).log() == old(self).log().push(Done { action: Action::Load(i), seen: v });

    fn store(&mut self, i: usize, v: u64)
        requires i < WORDS,
        ensures
            final(self).log()
                == old(self).log().push(Done { action: Action::Store(i, v), seen: 0 });

    fn signal(&mut self)
        ensures final(self).log() == old(self).log().push(Done { action: Action::Signal, seen: 0 });

    fn wait(&mut self)
        ensures final(self).log() == old(self).log().push(Done { action: Action::Wait, seen: 0 });
}

// ------------------------------------------------------------ 2. Producer

/// What the producer is about to do.
#[derive(Clone, Copy)]
pub enum Sending {
    Ready,                    // nothing, until there is another item
    Look { item: u64 },       // see whether there is room
    Announce { item: u64 },   // there was none: say that we are going to sleep
    Sleep { item: u64 },      // there still was none
    Write { item: u64 },
    Publish { item: u64 },    // raise the count, so that the consumer can see it
    Check,                    // see whether the consumer is asleep
    Wake,                     // it was
    Clear,                    // say that we are awake
    Broken,                   // the consumer's count makes no sense
}

#[derive(Clone, Copy)]
pub struct Producer {
    pub count: u64,
    pub known: u64,  // the other side's count, the last time we looked
    pub announced: bool,
    pub tries: u32,  // how often we have looked in vain
    pub state: Sending,
}

impl Producer {
    pub open spec fn action(self) -> Option<Action> {
        match self.state {
            Sending::Look { .. } => Some(Action::Load(COUNT)),
            Sending::Announce { .. } => Some(Action::Store(ASLEEP, 1)),
            Sending::Sleep { .. } => Some(Action::Wait),
            Sending::Write { item } => Some(Action::Store(slot(self.count), item)),
            Sending::Publish { .. } => Some(Action::Store(COUNT, (self.count + 1) as u64)),
            Sending::Check => Some(Action::Load(ASLEEP)),
            Sending::Wake => Some(Action::Signal),
            Sending::Clear => Some(Action::Store(ASLEEP, 0)),
            Sending::Ready | Sending::Broken => None,
        }
    }

    /// Our state after that action. `removed` or `asleep` is what a load found.
    pub open spec fn after(self, seen: u64) -> Producer {
        let finished = if self.announced { Sending::Clear } else { Sending::Ready };
        match self.state {
            Sending::Look { item } => Producer {
                state: if seen > self.count || self.count - seen > CAPACITY
                    || self.count == u64::MAX { Sending::Broken }
                    else if self.count - seen < CAPACITY { Sending::Write { item } }
                    else if self.announced { Sending::Sleep { item } }
                    else if self.tries < PATIENCE { Sending::Look { item } }
                    else { Sending::Announce { item } },
                tries: if self.tries < PATIENCE { (self.tries + 1) as u32 } else { 0 },
                known: if seen > self.count || self.count - seen > CAPACITY { self.known }
                    else { seen },
                ..self
            },
            Sending::Announce { item } =>
                Producer { announced: true, state: Sending::Look { item }, ..self },
            Sending::Sleep { item } => Producer { state: Sending::Look { item }, ..self },
            Sending::Write { item } => Producer { state: Sending::Publish { item }, ..self },
            Sending::Publish { .. } =>
                Producer { count: (self.count + 1) as u64, state: Sending::Check, ..self },
            Sending::Check =>
                Producer { state: if seen == 0 { finished } else { Sending::Wake }, ..self },
            Sending::Wake => Producer { state: finished, ..self },
            Sending::Clear => Producer { announced: false, state: Sending::Ready, ..self },
            Sending::Ready | Sending::Broken => self,
        }
    }

    pub open spec fn wf(self) -> bool {
        &&& self.state is Write || self.state is Publish ==>
                self.count < u64::MAX && self.count - self.known < CAPACITY
        &&& self.known <= self.count <= self.known + CAPACITY
    }

    /// Start with a new item. If we know that there is room, we need not look.
    pub open spec fn begin(self, item: u64) -> Producer {
        Producer {
            tries: 0,
            state: if self.count - self.known < CAPACITY && self.count < u64::MAX {
                Sending::Write { item }
            } else {
                Sending::Look { item }
            },
            ..self
        }
    }

    pub fn new() -> (p: Producer)
        ensures p == (Producer { count: 0, known: 0, announced: false, tries: 0, state: Sending::Ready }),
    {
        Producer { count: 0, known: 0, announced: false, tries: 0, state: Sending::Ready }
    }

    /// Do one thing: exactly what the specification says, whatever a load finds.
    #[inline(always)]
    pub fn step<L: Link>(&mut self, link: &mut L) -> (seen: Ghost<u64>)
        requires old(self).wf(), old(self).action() is Some,
        ensures
            final(self).wf(),
            *final(self) == old(self).after(seen@),
            final(link).log()
                == old(link).log().push(Done { action: old(self).action().unwrap(), seen: seen@ }),
    {
        let finished = if self.announced { Sending::Clear } else { Sending::Ready };
        let ghost mut found = 0u64;
        match self.state {
            Sending::Look { item } => {
                let removed = link.load(COUNT);
                proof { found = removed; }
                if removed <= self.count && self.count - removed <= CAPACITY {
                    self.known = removed;
                }
                self.state = if removed > self.count || self.count - removed > CAPACITY
                    || self.count == u64::MAX { Sending::Broken }
                    else if self.count - removed < CAPACITY { Sending::Write { item } }
                    else if self.announced { Sending::Sleep { item } }
                    else if self.tries < PATIENCE { Sending::Look { item } }
                    else { Sending::Announce { item } };
                self.tries = if self.tries < PATIENCE { self.tries + 1 } else { 0 };
            }
            Sending::Announce { item } => {
                link.store(ASLEEP, 1);
                self.announced = true;
                self.state = Sending::Look { item };
            }
            Sending::Sleep { item } => {
                link.wait();
                self.state = Sending::Look { item };
            }
            Sending::Write { item } => {
                link.store(ITEMS + (self.count % CAPACITY) as usize, item);
                self.state = Sending::Publish { item };
            }
            Sending::Publish { .. } => {
                self.count += 1;
                link.store(COUNT, self.count);
                self.state = Sending::Check;
            }
            Sending::Check => {
                let asleep = link.load(ASLEEP);
                proof { found = asleep; }
                self.state = if asleep == 0 { finished } else { Sending::Wake };
            }
            Sending::Wake => {
                link.signal();
                self.state = finished;
            }
            Sending::Clear => {
                link.store(ASLEEP, 0);
                self.announced = false;
                self.state = Sending::Ready;
            }
            Sending::Ready | Sending::Broken => {}
        }
        Ghost(found)
    }

    /// Add an item, and wait first if there is no room. Returns whether that
    /// worked: once the queue is broken, nothing does.
    #[verifier::exec_allows_no_decreases_clause]
    #[inline(always)]
    pub fn send<L: Link>(&mut self, link: &mut L, item: u64) -> (ok: bool)
        requires old(self).wf(), old(self).state is Ready || old(self).state is Broken,
        ensures
            final(self).wf(), final(self).state is Ready || final(self).state is Broken,
            ok == (final(self).state is Ready),
    {
        if let Sending::Ready = self.state {
            let room = self.count - self.known < CAPACITY && self.count < u64::MAX;
            self.state = if room { Sending::Write { item } } else { Sending::Look { item } };
            self.tries = 0;
            assert(*self == old(self).begin(item));
        }
        loop
            invariant self.wf(),
        {
            match self.state {
                Sending::Ready => return true,
                Sending::Broken => return false,
                _ => { let _ = self.step(link); }
            }
        }
    }
}

// ------------------------------------------------------------ 3. Consumer

/// What the consumer is about to do. From `Publish` on, it has an item.
#[derive(Clone, Copy)]
pub enum Receiving {
    Ready,
    Look,
    Announce,
    Sleep,
    Read,
    Publish { item: u64 },
    Check { item: u64 },
    Wake { item: u64 },
    Clear { item: u64 },
    Got { item: u64 },
    Broken,
}

#[derive(Clone, Copy)]
pub struct Consumer {
    pub count: u64,
    pub known: u64,
    pub announced: bool,
    pub tries: u32,
    pub state: Receiving,
}

impl Consumer {
    pub open spec fn action(self) -> Option<Action> {
        match self.state {
            Receiving::Look => Some(Action::Load(COUNT)),
            Receiving::Announce => Some(Action::Store(ASLEEP, 1)),
            Receiving::Sleep => Some(Action::Wait),
            Receiving::Read => Some(Action::Load(slot(self.count))),
            Receiving::Publish { .. } => Some(Action::Store(COUNT, (self.count + 1) as u64)),
            Receiving::Check { .. } => Some(Action::Load(ASLEEP)),
            Receiving::Wake { .. } => Some(Action::Signal),
            Receiving::Clear { .. } => Some(Action::Store(ASLEEP, 0)),
            Receiving::Ready | Receiving::Got { .. } | Receiving::Broken => None,
        }
    }

    pub open spec fn finished(self, item: u64) -> Receiving {
        if self.announced { Receiving::Clear { item } } else { Receiving::Got { item } }
    }

    pub open spec fn after(self, seen: u64) -> Consumer {
        match self.state {
            Receiving::Look => Consumer {
                state: if seen < self.count || seen - self.count > CAPACITY { Receiving::Broken }
                    else if seen > self.count { Receiving::Read }
                    else if self.announced { Receiving::Sleep }
                    else if self.tries < PATIENCE { Receiving::Look }
                    else { Receiving::Announce },
                tries: if self.tries < PATIENCE { (self.tries + 1) as u32 } else { 0 },
                known: if seen < self.count || seen - self.count > CAPACITY { self.known }
                    else { seen },
                ..self
            },
            Receiving::Announce => Consumer { announced: true, state: Receiving::Look, ..self },
            Receiving::Sleep => Consumer { state: Receiving::Look, ..self },
            Receiving::Read => Consumer { state: Receiving::Publish { item: seen }, ..self },
            Receiving::Publish { item } => Consumer {
                count: (self.count + 1) as u64, state: Receiving::Check { item }, ..self
            },
            Receiving::Check { item } => Consumer {
                state: if seen == 0 { self.finished(item) } else { Receiving::Wake { item } },
                ..self
            },
            Receiving::Wake { item } => Consumer { state: self.finished(item), ..self },
            Receiving::Clear { item } =>
                Consumer { announced: false, state: Receiving::Got { item }, ..self },
            Receiving::Ready | Receiving::Got { .. } | Receiving::Broken => self,
        }
    }

    pub open spec fn wf(self) -> bool {
        &&& self.state is Read || self.state is Publish ==> self.count < self.known
        &&& self.count <= self.known <= self.count + CAPACITY
    }

    pub open spec fn begin(self) -> Consumer {
        Consumer {
            tries: 0,
            state: if self.count < self.known { Receiving::Read } else { Receiving::Look },
            ..self
        }
    }

    pub fn new() -> (c: Consumer)
        ensures c == (Consumer { count: 0, known: 0, announced: false, tries: 0, state: Receiving::Ready }),
    {
        Consumer { count: 0, known: 0, announced: false, tries: 0, state: Receiving::Ready }
    }

    #[inline(always)]
    pub fn step<L: Link>(&mut self, link: &mut L) -> (seen: Ghost<u64>)
        requires old(self).wf(), old(self).action() is Some,
        ensures
            final(self).wf(),
            *final(self) == old(self).after(seen@),
            final(link).log()
                == old(link).log().push(Done { action: old(self).action().unwrap(), seen: seen@ }),
    {
        let ghost mut found = 0u64;
        match self.state {
            Receiving::Look => {
                let added = link.load(COUNT);
                proof { found = added; }
                if added >= self.count && added - self.count <= CAPACITY {
                    self.known = added;
                }
                self.state = if added < self.count || added - self.count > CAPACITY {
                        Receiving::Broken
                    } else if added > self.count { Receiving::Read }
                    else if self.announced { Receiving::Sleep }
                    else if self.tries < PATIENCE { Receiving::Look }
                    else { Receiving::Announce };
                self.tries = if self.tries < PATIENCE { self.tries + 1 } else { 0 };
            }
            Receiving::Announce => {
                link.store(ASLEEP, 1);
                self.announced = true;
                self.state = Receiving::Look;
            }
            Receiving::Sleep => {
                link.wait();
                self.state = Receiving::Look;
            }
            Receiving::Read => {
                let item = link.load(ITEMS + (self.count % CAPACITY) as usize);
                proof { found = item; }
                self.state = Receiving::Publish { item };
            }
            Receiving::Publish { item } => {
                self.count += 1;
                link.store(COUNT, self.count);
                self.state = Receiving::Check { item };
            }
            Receiving::Check { item } => {
                let asleep = link.load(ASLEEP);
                proof { found = asleep; }
                self.state = if asleep != 0 { Receiving::Wake { item } }
                    else if self.announced { Receiving::Clear { item } }
                    else { Receiving::Got { item } };
            }
            Receiving::Wake { item } => {
                link.signal();
                self.state = if self.announced { Receiving::Clear { item } }
                    else { Receiving::Got { item } };
            }
            Receiving::Clear { item } => {
                link.store(ASLEEP, 0);
                self.announced = false;
                self.state = Receiving::Got { item };
            }
            Receiving::Ready | Receiving::Got { .. } | Receiving::Broken => {}
        }
        Ghost(found)
    }

    /// Take the oldest item, and wait first if there is none. Returns `None` if
    /// the queue is broken.
    #[verifier::exec_allows_no_decreases_clause]
    #[inline(always)]
    pub fn receive<L: Link>(&mut self, link: &mut L) -> (r: Option<u64>)
        requires old(self).wf(), old(self).state is Ready || old(self).state is Broken,
        ensures
            final(self).wf(), final(self).state is Ready || final(self).state is Broken,
            r is Some == (final(self).state is Ready),
    {
        if let Receiving::Ready = self.state {
            self.state =
                if self.count < self.known { Receiving::Read } else { Receiving::Look };
            self.tries = 0;
            assert(*self == old(self).begin());
        }
        loop
            invariant self.wf(), !(self.state is Ready),
        {
            match self.state {
                Receiving::Got { item } => {
                    self.state = Receiving::Ready;
                    return Some(item);
                }
                Receiving::Broken => return None,
                _ => { let _ = self.step(link); }
            }
        }
    }
}

// --------------------------------------------------------------- 4. World

/// Two programs that both use this library, and what they share.
pub ghost struct World {
    pub producer: Producer,
    pub consumer: Consumer,
    pub producer_page: Seq<u64>,
    pub consumer_page: Seq<u64>,
    /// Is there a signal that it has not received yet? The kernel remembers it.
    pub news_for_producer: bool,
    pub news_for_consumer: bool,
    /// Everything ever added, and removed.
    pub sent: Seq<u64>,
    pub received: Seq<u64>,
}

pub ghost enum Step {
    Producer,                // the next action
    Consumer,
    ProducerBegins { item: u64 },
    ConsumerBegins,
}

/// Can the producer take its next action now? Sleeping ends with a signal. (Or
/// without one: other news may arrive on the same endpoint.)
pub open spec fn next(w: World, w2: World, step: Step) -> bool {
    match step {
        Step::Producer => w.producer.action() is Some && w2 == producer_acts(w),
        Step::Consumer => w.consumer.action() is Some && w2 == consumer_acts(w),
        Step::ProducerBegins { item } => w.producer.state is Ready && w2 == (World {
            producer: w.producer.begin(item), ..w
        }),
        Step::ConsumerBegins => (w.consumer.state is Ready || w.consumer.state is Got)
            && w2 == (World {
                consumer: w.consumer.begin(), ..w
            }),
    }
}

pub open spec fn producer_acts(w: World) -> World {
    let p = w.producer;
    match p.action().unwrap() {
        Action::Load(i) => World { producer: p.after(w.consumer_page[i as int]), ..w },
        Action::Store(i, v) => World {
            producer: p.after(0),
            producer_page: w.producer_page.update(i as int, v),
            sent: if p.state is Publish { w.sent.push(p.state->Publish_item) } else { w.sent },
            ..w
        },
        Action::Signal => World { producer: p.after(0), news_for_consumer: true, ..w },
        Action::Wait => World { producer: p.after(0), news_for_producer: false, ..w },
    }
}

pub open spec fn consumer_acts(w: World) -> World {
    let c = w.consumer;
    match c.action().unwrap() {
        Action::Load(i) => World { consumer: c.after(w.producer_page[i as int]), ..w },
        Action::Store(i, v) => World {
            consumer: c.after(0),
            consumer_page: w.consumer_page.update(i as int, v),
            received: if c.state is Publish { w.received.push(c.state->Publish_item) }
                else { w.received },
            ..w
        },
        Action::Signal => World { consumer: c.after(0), news_for_producer: true, ..w },
        Action::Wait => World { consumer: c.after(0), news_for_consumer: false, ..w },
    }
}

/// Both pages are full of zeros, and nothing has happened.
pub open spec fn is_new(w: World) -> bool {
    &&& w.producer == (Producer { count: 0, known: 0, announced: false, tries: 0, state: Sending::Ready })
    &&& w.consumer == (Consumer { count: 0, known: 0, announced: false, tries: 0, state: Receiving::Ready })
    &&& w.producer_page == Seq::new(WORDS as nat, |i: int| 0u64)
    &&& w.consumer_page == Seq::new(WORDS as nat, |i: int| 0u64)
    &&& w.sent.len() == 0 && w.received.len() == 0
}

/// Both sides take turns, in any order, for any length.
pub open spec fn is_run(worlds: Seq<World>, steps: Seq<Step>) -> bool {
    &&& worlds.len() == steps.len() + 1
    &&& is_new(worlds[0])
    &&& forall|i: int| 0 <= i < steps.len() ==>
            next(worlds[i], worlds[i + 1], #[trigger] steps[i])
}

// ------------------------------------------------------------ 5. Theorems

/// FIRST IN, FIRST OUT. The consumer has received exactly the first items that
/// were sent: none is lost, repeated, changed or out of order.
pub proof fn theorem_order(worlds: Seq<World>, steps: Seq<Step>, i: int)
    requires is_run(worlds, steps), 0 <= i < worlds.len(),
    ensures
        worlds[i].received.len() <= worlds[i].sent.len(),
        worlds[i].received =~= worlds[i].sent.take(worlds[i].received.len() as int),
{
    lemma_run(worlds, steps, i);
}

/// NOT BROKEN. Neither side ever finds nonsense. (The producer also stops after
/// 2^64 - 1 items. That takes centuries.)
pub proof fn theorem_not_broken(worlds: Seq<World>, steps: Seq<Step>, i: int)
    requires is_run(worlds, steps), 0 <= i < worlds.len(),
    ensures
        !(worlds[i].consumer.state is Broken),
        worlds[i].producer.state is Broken ==> worlds[i].producer.count == u64::MAX,
{
    lemma_run(worlds, steps, i);
}

/// NOBODY OVERSLEEPS. If the consumer is asleep, and no signal is on its way,
/// then there is nothing to receive, or the producer is just about to notice.
/// The same for the producer, if there is no room.
pub proof fn theorem_nobody_oversleeps(worlds: Seq<World>, steps: Seq<Step>, i: int)
    requires is_run(worlds, steps), 0 <= i < worlds.len(),
    ensures ({
        let w = worlds[i];
        &&& w.consumer.state is Sleep && !w.news_for_consumer ==>
                w.sent.len() == w.received.len()
                || w.producer.state is Check || w.producer.state is Wake
        &&& w.producer.state is Sleep && !w.news_for_producer ==>
                w.sent.len() == w.received.len() + CAPACITY
                || w.consumer.state is Check || w.consumer.state is Wake
    }),
{
    lemma_run(worlds, steps, i);
}

/// So they can never both sleep forever.
pub proof fn theorem_no_deadlock(worlds: Seq<World>, steps: Seq<Step>, i: int)
    requires is_run(worlds, steps), 0 <= i < worlds.len(),
    ensures
        worlds[i].producer.state is Sleep && worlds[i].consumer.state is Sleep ==>
            worlds[i].news_for_producer || worlds[i].news_for_consumer,
{
    theorem_nobody_oversleeps(worlds, steps, i);
}

// -------------------------------------------------------------- 6. Proofs

spec fn inv(w: World) -> bool {
    let (p, c) = (w.producer, w.consumer);
    &&& p.wf() && c.wf()
    &&& w.producer_page.len() == WORDS && w.consumer_page.len() == WORDS
    // The pages say what the sides think.
    &&& w.producer_page[COUNT as int] == p.count && w.consumer_page[COUNT as int] == c.count
    &&& w.producer_page[ASLEEP as int] == (if p.announced { 1u64 } else { 0 })
    &&& w.consumer_page[ASLEEP as int] == (if c.announced { 1u64 } else { 0 })
    // So do the histories.
    &&& w.sent.len() == p.count && w.received.len() == c.count
    &&& c.count <= p.count <= c.count + CAPACITY
    &&& forall|k: int| 0 <= k < c.count ==> #[trigger] w.received[k] == w.sent[k]
    &&& forall|k: u64| c.count <= k < p.count ==>
            w.producer_page[#[trigger] slot(k) as int] == w.sent[k as int]
    // The other side can only have done more since we looked.
    &&& p.known <= c.count && c.known <= p.count
    // Whoever is about to do something may do it.
    &&& p.state is Write || p.state is Publish ==> p.count < c.count + CAPACITY
    &&& p.state matches Sending::Publish { item } ==>
            w.producer_page[slot(p.count) as int] == item
    &&& c.state is Read || c.state is Publish ==> c.count < p.count
    &&& c.state matches Receiving::Publish { item } ==> item == w.sent[c.count as int]
    &&& !(c.state is Broken) && (p.state is Broken ==> p.count == u64::MAX)
    // Whoever sleeps has said so, and has a reason, or will be told.
    &&& p.state is Sleep || p.state is Clear ==> p.announced
    &&& c.state is Sleep || c.state is Clear ==> c.announced
    &&& c.state is Sleep && !w.news_for_consumer ==>
            c.count == p.count || p.state is Check || p.state is Wake
    &&& p.state is Sleep && !w.news_for_producer ==>
            p.count == c.count + CAPACITY || c.state is Check || c.state is Wake
}

proof fn lemma_run(worlds: Seq<World>, steps: Seq<Step>, i: int)
    requires is_run(worlds, steps), 0 <= i < worlds.len(),
    ensures inv(worlds[i]),
    decreases i,
{
    if i > 0 {
        lemma_run(worlds, steps, i - 1);
        lemma_step(worlds[i - 1], worlds[i], steps[i - 1]);
    }
}

proof fn lemma_step(w: World, w2: World, step: Step)
    requires inv(w), next(w, w2, step),
    ensures inv(w2),
{
    // Items that are in the queue together are in different places.
    assert forall|j: u64, k: u64| j < k && k - j < CAPACITY implies
        #[trigger] slot(j) != #[trigger] slot(k) by {}
    assert forall|k: u64| ITEMS <= #[trigger] slot(k) < WORDS by {}
}

} // verus!
