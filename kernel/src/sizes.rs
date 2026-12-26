//! How large the kernel's tables are. The machine's memory decides that at boot, so
//! the proofs must hold for every size.

use vstd::prelude::*;

verus! {

pub ghost struct Sizes { pub threads: int, pub endpoints: int }

/// The upper limit only makes sure that slot numbers fit in 32 bits. (The lower one is
/// for the examples that show that our theorems are about something.)
pub open spec fn size_ok(n: int) -> bool { 3 <= n <= 0x800_0000 }

/// The sizes on this machine: some that are allowed. No proof can find out which, so
/// what we prove holds for all of them. Whoever calls `Kernel::new` provides tables of
/// this size, which just gives the number a name.
closed spec fn sizes() -> Sizes {
    choose|s: Sizes| size_ok(#[trigger] s.threads) && size_ok(s.endpoints)
}

pub closed spec fn threads() -> int { sizes().threads }

pub closed spec fn endpoints() -> int { sizes().endpoints }

pub broadcast proof fn lemma_threads()
    ensures size_ok(#[trigger] threads()),
{
    let s = Sizes { threads: 3, endpoints: 3 };
    assert(size_ok(s.threads) && size_ok(s.endpoints));
}

pub broadcast proof fn lemma_endpoints()
    ensures size_ok(#[trigger] endpoints()),
{
    let s = Sizes { threads: 3, endpoints: 3 };
    assert(size_ok(s.threads) && size_ok(s.endpoints));
}

pub broadcast group group_sizes { lemma_threads, lemma_endpoints }

} // verus!
