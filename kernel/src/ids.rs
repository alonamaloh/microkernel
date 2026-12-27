//! What the MMUs of the cores may remember. Each keeps translations that it has used, and marks them with a
//! number, the ID of the address space. There are only so many IDs, so all address spaces from a certain
//! number on share the last one. What is proved: a core never uses a translation of another address space,
//! nor one of a page that is no longer mapped. mmu.rs and machine.rs have the instructions for this.
//!
//! That the real MMUs are like `Hardware` says is what we rely on.

#[allow(unused_imports)]
use crate::ipc::*;
#[allow(unused_imports)]
use crate::sizes::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------- 1. The model

/// A translation that an MMU can remember: with which ID, from the page tables of which address space, and
/// whether it is no longer in there.
pub ghost struct Known {
    pub id: int,
    pub space: int,
    pub is_old: bool,
}

/// The MMU of one core.
pub ghost struct Mmu {
    /// The page tables that it uses now, and their ID. While the kernel works, there are none.
    pub loaded: Option<(int, int)>,
    /// All that it may remember.
    pub known: ISet<Known>,
}

/// It can remember anything from the tables that it uses, at any time.
pub open spec fn learned(m: Mmu) -> Mmu {
    match m.loaded {
        Some((id, space)) => Mmu { known: m.known.insert(Known { id, space, is_old: false }), ..m },
        None => m,
    }
}

/// It has forgotten everything with this ID. What it uses, it can learn again at once.
pub open spec fn without_id(m: Mmu, id: int) -> Mmu { learned(Mmu { known: ISet::new(|k: Known| m.known.contains(k) && k.id != id), ..m }) }

pub open spec fn without_all(m: Mmu) -> Mmu { learned(Mmu { known: ISet::empty(), ..m }) }

/// Pages of these address spaces are no longer mapped. Whatever comes from their tables may be old.
pub open spec fn aged(m: Mmu, lost: Lost) -> Mmu {
    Mmu { known: ISet::new(|k: Known| m.known.contains(k) || lost.has(k.space) && m.known.contains(Known { is_old: false, ..k })), ..m }
}

/// The MMUs of all cores.
pub trait Hardware: Sized {
    // (These have a meaning only so that machine.rs, which is not verified, can leave them out.)
    closed spec fn mmus(&self) -> Seq<Mmu> { arbitrary() }

    /// How many IDs there are. 0 is for when no program's tables are in use.
    closed spec fn ids(&self) -> int { arbitrary() }

    fn count_ids(&self) -> (n: usize)
        ensures n == self.ids(), 2 <= n <= 0x1_0000;

    /// Make the MMU of this core forget all with this ID.
    fn forget_here(&mut self, core: usize, id: u64)
        requires core < old(self).mmus().len(),
        ensures final(self).ids() == old(self).ids(), final(self).mmus() == old(self).mmus().update(core as int, without_id(old(self).mmus()[core as int], id as int));

    /// The same for all cores, and wait until none uses them any more.
    fn forget_everywhere(&mut self, id: u64)
        ensures final(self).ids() == old(self).ids(), final(self).mmus() == old(self).mmus().map_values(|m: Mmu| without_id(m, id as int));

    /// All cores forget everything.
    fn forget_all(&mut self)
        ensures final(self).ids() == old(self).ids(), final(self).mmus() == old(self).mmus().map_values(|m: Mmu| without_all(m));

    /// From now on, this core uses these page tables, with this ID.
    fn load(&mut self, core: usize, id: u64, space: usize, root: u64)
        requires core < old(self).mmus().len(),
        ensures final(self).ids() == old(self).ids(),
            final(self).mmus() == old(self).mmus().update(core as int, learned(Mmu { loaded: Some((id as int, space as int)), ..old(self).mmus()[core as int] }));
}

// ------------------------------------------------------------ 2. The rules

pub open spec fn id_of(space: int, ids: int) -> int { if space + 1 < ids - 1 { space + 1 } else { ids - 1 } }

/// The ID of an address space. The last one is for all that are left.
pub fn id_for(space: usize, ids: usize) -> (id: u64)
    requires 2 <= ids <= 0x1_0000,
    ensures id == id_of(space as int, ids as int),
{
    if space < ids - 2 { space as u64 + 1 } else { ids as u64 - 1 }
}

/// THIS CORE CANNOT MIX UP ANYTHING: whatever it may remember has the right ID; and with the one that it uses
/// now, there is only what belongs to its own address space. `except`: from these, it may know old things.
pub open spec fn is_right(m: Mmu, ids: int, except: spec_fn(int) -> bool) -> bool {
    &&& forall|k: Known| #[trigger] m.known.contains(k) ==> 0 <= k.space && k.id == id_of(k.space, ids) && (k.is_old ==> except(k.space))
    &&& m.loaded matches Some((id, space)) ==> 0 <= space && id == id_of(space, ids) && forall|k: Known| #[trigger] m.known.contains(k) && k.id == id ==> k.space == space
}

pub open spec fn all_right<H: Hardware>(h: H, except: spec_fn(int) -> bool) -> bool {
    2 <= h.ids() && forall|c: int| 0 <= c < h.mmus().len() ==> is_right(#[trigger] h.mmus()[c], h.ids(), except)
}

/// What a core can use now: never something of another address space, and nothing old.
pub proof fn theorem_uses_only_its_own(m: Mmu, ids: int, k: Known)
    requires is_right(m, ids, |r: int| false), m.loaded is Some, m.known.contains(k), k.id == (m.loaded->0).0,
    ensures k.space == (m.loaded->0).1, !k.is_old,
{
}

/// This core continues with a program in this address space. It uses no program's tables just now.
pub fn use_space<H: Hardware>(hardware: &mut H, core: usize, space: usize, root: u64)
    requires all_right(*old(hardware), |r: int| false), core < old(hardware).mmus().len(), old(hardware).mmus()[core as int].loaded is None,
    ensures
        all_right(*final(hardware), |r: int| false), final(hardware).mmus()[core as int].loaded matches Some((_, s)) && s == space,
        final(hardware).mmus().len() == old(hardware).mmus().len(),
        forall|c: int| 0 <= c < old(hardware).mmus().len() && c != core ==> final(hardware).mmus()[c] == old(hardware).mmus()[c],
{
    let ids = hardware.count_ids();
    let id = id_for(space, ids);
    // Whoever used this ID before may have been another one. That makes switching to these address
    // spaces slower, but not wrong.
    if id == ids as u64 - 1 { hardware.forget_here(core, id); }
    hardware.load(core, id, space, root);
}

/// Pages of these address spaces are no longer mapped. Make sure that no core uses them any more.
pub fn forget_lost<H: Hardware>(hardware: &mut H, lost: Lost)
    requires all_right(*old(hardware), |r: int| lost.has(r)),
    ensures all_right(*final(hardware), |r: int| false), final(hardware).mmus().len() == old(hardware).mmus().len(),
{
    if lost.from < lost.to && lost.to - lost.from == 1 {
        let ids = hardware.count_ids();
        hardware.forget_everywhere(id_for(lost.from, ids));
    } else {
        hardware.forget_all();
    }
}

/// If pages go away, then everything is still right, except that some of it may be old.
pub proof fn theorem_aged(m: Mmu, ids: int, lost: Lost)
    requires is_right(m, ids, |r: int| false),
    ensures is_right(aged(m, lost), ids, |r: int| lost.has(r)),
{
    assert forall|k: Known| #[trigger] aged(m, lost).known.contains(k) implies 0 <= k.space && k.id == id_of(k.space, ids) && (k.is_old ==> lost.has(k.space)) by {
        if !m.known.contains(k) { assert(m.known.contains(Known { is_old: false, ..k })); }
    }
    if let Some((id, space)) = m.loaded {
        assert forall|k: Known| #[trigger] aged(m, lost).known.contains(k) && k.id == id implies k.space == space by {
            if !m.known.contains(k) { assert(m.known.contains(Known { is_old: false, ..k })); }
        }
    }
}

} // verus!
