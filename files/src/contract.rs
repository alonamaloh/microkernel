//! What the kernel promises to a server about badges. This file is part of two libraries: the kernel
//! proves that every run of the machine keeps this contract (`theorem_contract` in
//! kernel/src/promises.rs), and the file server relies on it (see `together.rs` here).

use vstd::prelude::*;

verus! {

/// Signals from the kernel have this one. Nobody can have it.
pub const FROM_KERNEL: u64 = u64::MAX;

/// One step of the machine, as far as it is about the server's endpoint. Threads are numbers.
pub ghost struct Moment {
    /// Who could send with which badge, before this step? (Threads other than the server.)
    pub has: spec_fn(int, u64) -> bool,
    /// The badge of the message that the server gets now.
    pub heard: Option<u64>,
    /// The badge that the server gives out now.
    pub given: Option<u64>,
    /// Does the first thread pass on this badge to the second?
    pub passes: spec_fn(int, int, u64) -> bool,
}

/// Whoever has this badge after moment `m` had it before, or the server gave it out, or somebody who
/// had it passed it on.
pub open spec fn has_reason(m: Moment, t: int, badge: u64) -> bool {
    (m.has)(t, badge) || m.given == Some(badge) || exists|x: int| #[trigger] (m.passes)(x, t, badge) && (m.has)(x, badge)
}

/// THE CONTRACT.
pub open spec fn is_kept(all: Seq<Moment>) -> bool {
    // 1. Somebody who has the badge has sent the message.
    &&& forall|i: int| 0 <= i < all.len() ==>
            ((#[trigger] all[i]).heard matches Some(b) ==> b == FROM_KERNEL || exists|from: int| #[trigger] (all[i].has)(from, b))
    // 2. Nobody gets a badge out of nothing.
    &&& forall|i: int, t: int, b: u64| 0 <= i && i + 1 < all.len() && #[trigger] (all[i + 1].has)(t, b) ==> has_reason(all[i], t, b)
}

} // verus!
