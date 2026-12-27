//! How large the kernel's tables are. The machine's memory decides that at boot, so
//! the proofs must hold for every size.

use vstd::prelude::*;

verus! {

pub ghost struct Sizes { pub threads: int, pub endpoints: int, pub slots: int, pub cores: int,
    pub ram: int }

/// The upper limit only makes sure that slot numbers fit in 32 bits. (The lower one is
/// for the examples that show that our theorems are about something.)
pub open spec fn size_ok(n: int) -> bool { 3 <= n <= 0x800_0000 }

/// Every program that is there at boot gets 16 slots at least, and our examples have a few.
pub open spec fn slots_ok(n: int) -> bool { 64 <= n <= 0x8000_0000 }

/// Cores are numbered from 0. The upper limit is only a sanity check.
pub open spec fn cores_ok(n: int) -> bool { 1 <= n <= 0x1_0000 }

/// Where RAM begins, as a physical address.
pub open spec fn ram_ok(n: int) -> bool { 0 <= n <= 0x1_0000_0000_0000 && n % 4096 == 0 }

/// The sizes on this machine: some that are allowed. No proof can find out which, so
/// what we prove holds for all of them. Whoever calls `Kernel::new` provides tables of
/// this size, which just gives the number a name.
closed spec fn sizes() -> Sizes {
    choose|s: Sizes| size_ok(#[trigger] s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram)
}

pub closed spec fn threads() -> int { sizes().threads }

pub closed spec fn endpoints() -> int { sizes().endpoints }

pub broadcast proof fn lemma_threads()
    ensures size_ok(#[trigger] threads()),
{
    let s = Sizes { threads: 3, endpoints: 3, slots: 64, cores: 1, ram: 0 };
    assert(size_ok(s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram));
}

pub broadcast proof fn lemma_endpoints()
    ensures size_ok(#[trigger] endpoints()),
{
    let s = Sizes { threads: 3, endpoints: 3, slots: 64, cores: 1, ram: 0 };
    assert(size_ok(s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram));
}

/// How many slots for capabilities there are, for all threads together. In the
/// specification, every single thread has that many, but most of them are always empty:
/// see `Segment` for which ones really exist.
pub closed spec fn slots() -> int { sizes().slots }

pub broadcast proof fn lemma_slots()
    ensures slots_ok(#[trigger] slots()),
{
    let s = Sizes { threads: 3, endpoints: 3, slots: 64, cores: 1, ram: 0 };
    assert(size_ok(s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram));
}

/// How many cores the machine has, or rather, how many of them we use.
pub closed spec fn cores() -> int { sizes().cores }

pub broadcast proof fn lemma_cores()
    ensures cores_ok(#[trigger] cores()),
{
    let s = Sizes { threads: 3, endpoints: 3, slots: 64, cores: 1, ram: 0 };
    assert(size_ok(s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram));
}

/// Physical addresses below this belong to devices, not to memory. (Machines whose devices
/// are elsewhere too would need a list here.)
pub closed spec fn ram() -> int { sizes().ram }

pub broadcast proof fn lemma_ram()
    ensures ram_ok(#[trigger] ram()),
{
    let s = Sizes { threads: 3, endpoints: 3, slots: 64, cores: 1, ram: 0 };
    assert(size_ok(s.threads) && size_ok(s.endpoints) && slots_ok(s.slots)
        && cores_ok(s.cores) && ram_ok(s.ram));
}

pub broadcast group group_sizes {
    lemma_threads, lemma_endpoints, lemma_slots, lemma_cores, lemma_ram,
}

} // verus!
