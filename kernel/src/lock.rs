//! The kernel lock. All kernel state sits behind it, and `enter` is the only
//! way in: one kernel entry is one step of the specification, whatever the
//! other cores are doing.

use crate::context::*;
use crate::ipc::*;
#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
#[allow(unused_imports)] // only proofs use it
use vstd::modes::*;
use vstd::prelude::*;

verus! {

struct_with_invariants! {
    /// `state` can be touched only with its permission, of which there is just
    /// one. While nobody holds the lock, the permission is stored in `held`.
    pub struct Lock {
        state: PCell<Kernel>,
        held: AtomicBool<_, Option<PointsTo<Kernel>>, _>,
        boot: Ghost<Abs>,  // proof-only: the state at boot
    }

    pub closed spec fn wf(&self) -> bool {
        invariant on held with (state, boot) is (held: bool, permission: Option<PointsTo<Kernel>>) {
            match permission {
                None => held,
                // The kernel's state is always one that the specified steps, taken
                // one at a time, lead to from boot. `system.rs` says what that
                // implies.
                Some(p) => !held && p.id() == state.id() && p.value().inv()
                    && reachable(boot@, p.value()@),
            }
        }
    }
}

impl Lock {
    pub fn new(k: Kernel) -> (lock: Lock)
        requires k.inv(),
        ensures lock.wf(), lock.boot() == k@,
    {
        let boot = Ghost(k@);
        proof { lemma_reachable_start(k@); }
        let (state, Tracked(permission)) = PCell::new(k);
        let held = AtomicBool::new(Ghost((state, boot)), false, Tracked(Some(permission)));
        Lock { state, held, boot }
    }

    pub closed spec fn boot(&self) -> Abs { self.boot@ }

    /// Wait until nobody holds the lock, and take it.
    #[verifier::exec_allows_no_decreases_clause]
    fn acquire(&self) -> (permission: Tracked<PointsTo<Kernel>>)
        requires self.wf(),
        ensures
            permission@.id() == self.state.id(), permission@.value().inv(),
            reachable(self.boot(), permission@.value()@),
    {
        loop
            invariant self.wf(),
        {
            let tracked mut taken: Option<PointsTo<Kernel>> = None;
            let result = atomic_with_ghost!(
                &self.held => compare_exchange(false, true);
                returning result;
                ghost permission => {
                    if result is Ok {
                        tracked_swap(&mut permission, &mut taken);
                    }
                }
            );
            if result.is_ok() {
                return Tracked(taken.tracked_unwrap());
            }
        }
    }

    /// Give the lock back, with the kernel's invariant restored.
    fn release(&self, permission: Tracked<PointsTo<Kernel>>)
        requires
            self.wf(),
            permission@.id() == self.state.id(), permission@.value().inv(),
            reachable(self.boot(), permission@.value()@),
    {
        let Tracked(permission) = permission;
        atomic_with_ghost!(
            &self.held => store(false);
            ghost stored => {
                stored = Some(permission);
            }
        );
    }

    /// Handle one event on `core`, whose user registers were `ctx`. Afterwards
    /// `ctx` holds the registers of the thread to continue. See
    /// `Kernel::handle` for exactly what this does.
    ///
    /// The machine makes all cores' MMUs notice changes to the page tables.
    /// We still hold the lock then, so nobody can act on the new state before.
    pub fn enter<M: Machine>(
        &self, machine: &M, core: usize, ctx: &mut Context, event: Event) -> (r: Option<Next>)
        requires self.wf(), core < cores(),
        ensures r is Some && r.unwrap().space is Some ==> user_mode(final(ctx)@),
    {
        let Tracked(mut permission) = self.acquire();
        let k = self.state.borrow_mut(Tracked(&mut permission));
        let ghost (before, regs) = (k@, ctx@);
        let r = k.handle(machine, core, ctx, event);
        if let Some(next) = &r { machine.update_mmu(next.mmu); }
        proof {
            if r is Some {
                lemma_reachable_step(
                    self.boot(), before, core as int, regs, event, r.unwrap().luck@);
            }
        }
        self.release(Tracked(permission));
        r
    }
}

} // verus!
