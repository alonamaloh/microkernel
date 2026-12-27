//! The kernel lock. All kernel state sits behind it, and `enter` is the only
//! way in: one kernel entry is one step of the specification, whatever the
//! other cores are doing.
//!
//! Cores that want the lock form a queue, like customers in a shop who draw numbers. So
//! nobody can overtake, and nobody waits forever while others get the lock again and
//! again. Each waits at a place of its own in memory: when the lock passes on, only the
//! next one notices, however many are waiting.

use crate::context::*;
use crate::ipc::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
#[allow(unused_imports)] // only proofs use it
use vstd::modes::*;
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use vstd::resource::Loc;

verus! {

/// How many places there are to wait. If more cores than this wait, then some share a
/// place. That is only slower.
const PLACES: usize = 32;

/// What we know about the last number that was called at a place.
pub tracked enum Called {
    /// Whoever has this number can take the lock: here is the permission.
    Free(PointsTo<Kernel>),
    /// They have done that, and left their ticket.
    Taken(GhostPointsTo<u64, ()>),
    /// No number yet.
    Nobody,
}

pub ghost struct Constants {
    pub state: PCell<Kernel>,
    pub boot: Abs,
    pub tickets: Loc,
}

pub struct CalledOk;

impl AtomicInvariantPredicate<Constants, u64, Called> for CalledOk {
    open spec fn atomic_inv(k: Constants, number: u64, called: Called) -> bool {
        match called {
            // The kernel's state is always one that the specified steps, taken one at a
            // time, lead to from boot. `system.rs` says what that implies.
            Called::Free(p) => p.id() == k.state.id() && p.value().inv()
                && reachable(k.boot, p.value()@),
            Called::Taken(ticket) => ticket.id() == k.tickets && ticket.key() == number,
            Called::Nobody => number == u64::MAX,
        }
    }
}

pub struct TicketsOk;

impl AtomicInvariantPredicate<Loc, u64, GhostMapAuth<u64, ()>> for TicketsOk {
    /// Every ticket exists only once, and nobody has one from `next` on.
    open spec fn atomic_inv(id: Loc, next: u64, drawn: GhostMapAuth<u64, ()>) -> bool {
        drawn.id() == id && forall|n: u64| #[trigger] drawn@.contains_key(n) ==> n < next
    }
}

/// Large enough that no two places are in the same line of the caches.
pub struct Place {
    called: AtomicU64<Constants, Called, CalledOk>,
    padding: [u64; 15],
}

/// `state` can be touched only with its permission, of which there is just one. While
/// nobody holds the lock, the permission is stored at the place where the next number has
/// been called.
pub struct Lock {
    places: [Place; PLACES],
    next: AtomicU64<Loc, GhostMapAuth<u64, ()>, TicketsOk>,
    padding: [u64; 15],
    state: PCell<Kernel>,
    boot: Ghost<Abs>,  // proof-only: the state at boot
}

impl Lock {
    spec fn constants(&self) -> Constants {
        Constants { state: self.state, boot: self.boot@, tickets: self.next.constant() }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.next.well_formed()
        &&& forall|i: int| 0 <= i < PLACES ==> (#[trigger] self.places@[i]).called.well_formed()
        &&& forall|i: int| 0 <= i < PLACES ==>
                (#[trigger] self.places@[i]).called.constant() == self.constants()
    }

    fn place(k: Ghost<Constants>) -> (p: Place)
        ensures p.called.well_formed(), p.called.constant() == k@,
    {
        Place { called: AtomicU64::new(k, u64::MAX, Tracked(Called::Nobody)), padding: [0; 15] }
    }

    pub fn new(state: Kernel) -> (lock: Lock)
        requires state.inv(),
        ensures lock.wf(), lock.boot() == state@,
    {
        let boot = Ghost(state@);
        proof { lemma_reachable_start(state@); }
        let (state, Tracked(permission)) = PCell::new(state);
        let tracked (drawn, _) = GhostMapAuth::new(Map::<u64, ()>::empty());
        let k = Ghost(Constants { state, boot: boot@, tickets: drawn.id() });
        let next = AtomicU64::new(Ghost(drawn.id()), 0, Tracked(drawn));
        // Number 0 has been called already.
        let first = Place {
            called: AtomicU64::new(k, 0, Tracked(Called::Free(permission))), padding: [0; 15],
        };
        let places = [
            first, Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
            Self::place(k), Self::place(k), Self::place(k), Self::place(k),
        ];
        Lock { places, next, padding: [0; 15], state, boot }
    }

    pub closed spec fn boot(&self) -> Abs { self.boot@ }

    /// Draw the next number.
    #[verifier::exec_allows_no_decreases_clause]
    fn draw(&self) -> (r: (u64, Tracked<GhostPointsTo<u64, ()>>))
        requires self.wf(),
        ensures r.0 < u64::MAX, r.1@.id() == self.next.constant(), r.1@.key() == r.0,
    {
        loop
            invariant self.wf(),
        {
            let n = atomic_with_ghost!(&self.next => load(); ghost drawn => {});
            // At a billion a second, the numbers would run out after 584 years. Then
            // everybody would have to wait here, but nothing worse would happen.
            if n < u64::MAX {
                let tracked mut ticket: Option<GhostPointsTo<u64, ()>> = None;
                let result = atomic_with_ghost!(
                    &self.next => compare_exchange(n, (n + 1) as u64);
                    returning result;
                    ghost drawn => {
                        if result is Ok { ticket = Some(drawn.insert(n, ())); }
                    }
                );
                if result.is_ok() {
                    return (n, Tracked(ticket.tracked_unwrap()));
                }
            }
        }
    }

    /// Wait for our turn, and take the lock. Returns our number, for `release`.
    #[verifier::exec_allows_no_decreases_clause]
    fn acquire(&self) -> (r: (u64, Tracked<PointsTo<Kernel>>))
        requires self.wf(),
        ensures
            r.0 < u64::MAX, r.1@.id() == self.state.id(), r.1@.value().inv(),
            reachable(self.boot(), r.1@.value()@),
    {
        let (n, Tracked(ticket)) = self.draw();
        let tracked mut ticket = Some(ticket);
        let place = &self.places[n as usize % PLACES];
        assert(place.called.well_formed() && place.called.constant() == self.constants());
        loop
            invariant
                self.wf(), n < u64::MAX,
                place.called.well_formed(), place.called.constant() == self.constants(),
                ticket is Some, ticket.unwrap().id() == self.next.constant(),
                ticket.unwrap().key() == n,
        {
            let tracked mut permission: Option<PointsTo<Kernel>> = None;
            let number = atomic_with_ghost!(
                &place.called => load();
                returning number;
                ghost called => {
                    if number == n {
                        let tracked mut mine = ticket.tracked_take();
                        // Nobody else can have taken the lock with our number.
                        if let Called::Taken(theirs) = &called { mine.disjoint(theirs); }
                        let tracked mut before = Called::Taken(mine);
                        tracked_swap(&mut called, &mut before);
                        match before {
                            Called::Free(p) => { permission = Some(p); }
                            _ => { proof_from_false() }
                        }
                    }
                }
            );
            if number == n {
                return (n, Tracked(permission.tracked_unwrap()));
            }
        }
    }

    /// Give the lock back, with the kernel's invariant restored: call the next number.
    fn release(&self, n: u64, permission: Tracked<PointsTo<Kernel>>)
        requires
            self.wf(), n < u64::MAX,
            permission@.id() == self.state.id(), permission@.value().inv(),
            reachable(self.boot(), permission@.value()@),
    {
        let Tracked(permission) = permission;
        let place = &self.places[(n + 1) as usize % PLACES];
        assert(place.called.well_formed() && place.called.constant() == self.constants());
        atomic_with_ghost!(
            &place.called => store((n + 1) as u64);
            ghost called => {
                called = Called::Free(permission);
            }
        );
    }

    /// Handle one event on `core`, whose user registers were `ctx`. Afterwards
    /// `ctx` holds the registers of the thread to continue. See
    /// `Kernel::handle` for exactly what this does.
    ///
    /// The call ANSWER stands for two others, and we just do both. For the specification,
    /// these are two entries: the program changes its registers in between, as it could
    /// have done itself. So everything that we know about any program still holds. The gain
    /// is that nobody else runs in between, and that no other core has to wake up for the
    /// client: once the server waits, this core can run it.
    pub fn enter<M: Machine>(
        &self, machine: &M, core: usize, ctx: &mut Context, event: Event) -> (r: Option<Next>)
        requires self.wf(), core < cores(),
        ensures r is Some && r.unwrap().space is Some ==> user_mode(final(ctx)@),
    {
        let (number, Tracked(mut permission)) = self.acquire();
        let k = self.state.borrow_mut(Tracked(&mut permission));
        let two = matches!(event, Event::SystemCall) && ctx.is_user_mode() && ctx.is_answer();
        if two { ctx.set_first_call(); }
        let mut r = self.step(k, machine, core, ctx, event);
        if two {
            if let Some(next) = &r {
                // Only if the same thread continues. Which core to interrupt is decided
                // anew at the end of the second step.
                if next.space.is_some() && !next.changed {
                    ctx.set_second_call();
                    r = self.step(k, machine, core, ctx, event);
                }
            }
        }
        self.release(number, Tracked(permission));
        r
    }

    /// One step of the specification.
    ///
    /// The machine makes all cores' MMUs notice changes to the page tables.
    /// We still hold the lock then, so nobody can act on the new state before.
    fn step<M: Machine>(&self, k: &mut Kernel, machine: &M, core: usize, ctx: &mut Context,
        event: Event) -> (r: Option<Next>)
        requires core < cores(), old(k).inv(), reachable(self.boot(), old(k)@),
        ensures
            final(k).inv(), reachable(self.boot(), final(k)@),
            match r {
                None => final(k)@ == old(k)@,
                Some(next) => {
                    &&& next.space is Some ==> user_mode(final(ctx)@)
                    &&& final(k)@ == handle_spec(
                            old(k)@, core as int, old(ctx)@, event, next.luck@)
                    &&& !next.changed ==>
                            final(k)@.current[core as int] == old(k)@.current[core as int]
                },
            },
    {
        let r = k.handle(machine, core, ctx, event);
        if let Some(next) = &r {
            if let Some((space, root)) = next.tables { machine.load_tables(space, root); }
            machine.update_mmu(next.mmu);
        }
        proof {
            if r is Some {
                lemma_reachable_step(self.boot(), old(k)@, core as int, old(ctx)@, event,
                    r.unwrap().luck@);
            }
        }
        r
    }
}

} // verus!
