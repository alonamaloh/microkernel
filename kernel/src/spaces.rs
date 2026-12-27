//! The address spaces of all threads. Portable: everything about Arm's page
//! tables is in space.rs.

#[allow(unused_imports)] // only proofs use it
use crate::sizes::*;
use crate::space::*;
use vstd::prelude::*;
#[allow(unused_imports)] // only proofs use it
use vstd::set_lib::*;

verus! {

broadcast use group_sizes;

/// Where an address space has its page tables.
#[verifier::ext_equal]
pub ghost struct Home {
    pub frame: int,  // physical address
    pub pages: int,
}

pub struct Spaces {
    /// Some have no page tables: nothing can be mapped there.
    pub list: &'static mut [Option<Space>],  // one for each thread
    pub kernel_lo: u64,  // the kernel's own memory, which users never see
    pub kernel_hi: u64,
    pub ram: u64,  // where memory begins: before are the registers of devices
}

pub open spec fn map_of(s: Option<Space>) -> IMap<int, Mapping> {
    match s { Some(s) => s.map(), None => IMap::empty() }
}

pub open spec fn home_of(s: Option<Space>) -> Option<Home> {
    match s {
        Some(s) => Some(Home { frame: s.base as int, pages: s.pages@.len() as int }),
        None => None,
    }
}

/// An address space after this range was mapped.
pub open spec fn with_range(m: IMap<int, Mapping>, r: Range) -> IMap<int, Mapping> {
    IMap::new(
        |n: int| m.contains_key(n) || in_range(r, n),
        |n: int| if in_range(r, n) { mapping_in(r, n) } else { m[n] },
    )
}

/// An address space without the pages of this range.
pub open spec fn without_range(m: IMap<int, Mapping>, r: Range) -> IMap<int, Mapping> {
    IMap::new(|n: int| m.contains_key(n) && !in_range(r, n), |n: int| m[n])
}

/// Is none of these pages in use?
pub open spec fn is_free(m: IMap<int, Mapping>, r: Range) -> bool {
    forall|n: int| in_range(r, n) ==> !#[trigger] m.contains_key(n)
}

/// Is this range mapped, exactly like that?
pub open spec fn is_mapped(m: IMap<int, Mapping>, r: Range) -> bool {
    forall|n: int| in_range(r, n) ==> #[trigger] m.contains_key(n) && m[n] == mapping_in(r, n)
}

/// Everything that was mapped still is, in the same way.
pub open spec fn grew(a: Map<int, IMap<int, Mapping>>, b: Map<int, IMap<int, Mapping>>) -> bool {
    forall|r: int, n: int| a.contains_key(r) && #[trigger] a[r].contains_key(n) ==>
        b.contains_key(r) && b[r].contains_key(n) && b[r][n] == a[r][n]
}

/// How many threads are in address space `x`, not counting thread `x`, which it was made
/// for: its guests. `spaces` says for every thread where it is.
pub open spec fn guests_in(spaces: Seq<usize>, x: int) -> int
    decreases spaces.len(),
{
    if spaces.len() == 0 { 0 } else {
        guests_in(spaces.drop_last(), x)
            + if spaces.last() == x && spaces.len() - 1 != x { 1int } else { 0 }
    }
}

/// If there are none, then nobody is there.
pub proof fn lemma_no_guests(spaces: Seq<usize>, x: int)
    ensures
        0 <= guests_in(spaces, x) <= spaces.len(),
        guests_in(spaces, x) == 0 <==>
            forall|u: int| 0 <= u < spaces.len() && u != x ==> #[trigger] spaces[u] != x,
    decreases spaces.len(),
{
    if spaces.len() > 0 {
        let rest = spaces.drop_last();
        lemma_no_guests(rest, x);
        assert forall|u: int| 0 <= u < rest.len() implies #[trigger] rest[u] == spaces[u] by {}
        if guests_in(spaces, x) != 0 && guests_in(rest, x) != 0 {
            let u = choose|u: int| 0 <= u < rest.len() && u != x && #[trigger] rest[u] == x;
            assert(spaces[u] == x);
        }
        if guests_in(spaces, x) == 0 {
            assert forall|u: int| 0 <= u < spaces.len() && u != x implies #[trigger] spaces[u] != x by {
                if u < rest.len() { assert(rest[u] != x); }
            }
        }
    }
}

/// When thread `t` moves, one count goes down and another up.
pub proof fn lemma_guest_moves(spaces: Seq<usize>, t: int, to: usize, x: int)
    requires 0 <= t < spaces.len(),
    ensures
        guests_in(spaces.update(t, to), x) == guests_in(spaces, x)
            - (if spaces[t] == x && t != x { 1int } else { 0 })
            + (if to == x && t != x { 1int } else { 0 }),
    decreases spaces.len(),
{
    let after = spaces.update(t, to);
    if t == spaces.len() - 1 {
        assert(after.drop_last() =~= spaces.drop_last());
    } else {
        assert(after.drop_last() =~= spaces.drop_last().update(t, to));
        lemma_guest_moves(spaces.drop_last(), t, to, x);
    }
}

impl Spaces {
    pub open spec fn maps(self) -> Map<int, IMap<int, Mapping>> {
        Map::new(set_int_range(0, threads()), |x: int| map_of(self.list@[x]))
    }

    pub open spec fn homes(self) -> Seq<Option<Home>> {
        self.list@.map_values(|s: Option<Space>| home_of(s))
    }

    pub open spec fn inv(self) -> bool {
        &&& self.list@.len() == threads() && self.ram == ram()
        &&& forall|x: int| 0 <= x < threads() && (#[trigger] self.list@[x]) is Some ==>
                self.list@[x].unwrap().inv()
    }

    pub open spec fn same_config(self, o: Spaces) -> bool {
        self.kernel_lo == o.kernel_lo && self.kernel_hi == o.kernel_hi && self.ram == o.ram
    }

    pub proof fn lemma_maps(self)
        ensures
            forall|x: int| #[trigger] self.maps().contains_key(x) <==> 0 <= x < threads(),
            forall|x: int| 0 <= x < threads() ==> #[trigger] self.maps()[x] == map_of(old(self.list)@[x]),
    {
        lemma_int_range(0, threads());
    }

    /// Space `x` changed, and the others did not.
    proof fn lemma_one_changed(self, o: Spaces, x: int)
        requires
            0 <= x < threads(), self.list@.len() == threads(), o.list@.len() == threads(),
            forall|y: int| 0 <= y < threads() && y != x ==> #[trigger] self.list@[y] == o.list@[y],
        ensures
            self.maps() =~= o.maps().insert(x, map_of(old(self.list)@[x])),
            home_of(old(self.list)@[x]) == home_of(old(o.list)@[x]) ==> self.homes() =~= o.homes(),
    {
        self.lemma_maps();
        o.lemma_maps();
    }

    /// Map a range. Fails if something is there, or the page tables are full.
    pub fn map_range(&mut self, x: usize, r: Range) -> (ok: bool)
        requires old(self).inv(), x < threads(), range_ok(r),
        ensures
            final(self).inv(), final(self).same_config(*old(self)),
            final(self).homes() == old(self).homes(),
            ok ==> is_free(old(self).maps()[x as int], r) && old(self).homes()[x as int] is Some,
            final(self).maps() == (if ok {
                old(self).maps().insert(x as int, with_range(old(self).maps()[x as int], r))
            } else {
                old(self).maps()
            }),
    {
        proof { self.lemma_maps(); }
        let mut space = None;
        core::mem::swap(&mut space, &mut self.list[x]);
        let Some(mut s) = space else {
            proof { self.lemma_one_changed(*old(self), x as int); }
            assert(self.maps() =~= old(self).maps());
            return false;
        };
        let ghost before = s;
        let ok = s.map_range(r);
        self.list[x] = Some(s);
        proof {
            assert(s.map() =~= (if ok { with_range(before.map(), r) } else { before.map() }));
            self.lemma_one_changed(*old(self), x as int);
            assert(self.maps() =~= (if ok {
                old(self).maps().insert(x as int, with_range(old(self).maps()[x as int], r))
            } else {
                old(self).maps()
            }));
            if ok {
                assert forall|n: int| in_range(r, n) implies
                    !#[trigger] old(self).maps()[x as int].contains_key(n) by {
                    assert(before.at(n) is None);
                }
            }
        }
        ok
    }

    /// Undo that.
    pub fn unmap_range(&mut self, x: usize, r: Range)
        requires
            old(self).inv(), x < threads(), range_ok(r), 0 < r.pages,
            is_mapped(old(self).maps()[x as int], r),
        ensures
            final(self).inv(), final(self).same_config(*old(self)),
            final(self).homes() == old(self).homes(),
            final(self).maps() == old(self).maps().insert(
                x as int, without_range(old(self).maps()[x as int], r)),
    {
        proof {
            self.lemma_maps();
            assert(in_range(r, r.start as int));
            assert(self.maps()[x as int].contains_key(r.start as int));
        }
        let mut space = None;
        core::mem::swap(&mut space, &mut self.list[x]);
        let mut s = space.unwrap();
        let ghost before = s;
        proof {
            assert forall|m: int| in_range(r, m) implies
                #[trigger] s.at(m) == Some(mapping_in(r, m)) by {
                assert(before.map().contains_key(m));
            }
        }
        s.unmap_range(r);
        self.list[x] = Some(s);
        proof {
            assert(s.map() =~= without_range(before.map(), r));
            self.lemma_one_changed(*old(self), x as int);
        }
    }

    /// Give an address space that has no page tables some new ones.
    pub fn add_tables(&mut self, x: usize, s: Space)
        requires
            old(self).inv(), x < threads(), old(self).homes()[x as int] is None, s.inv(),
            s.map() =~= IMap::<int, Mapping>::empty(),
        ensures
            final(self).inv(), final(self).same_config(*old(self)),
            final(self).maps() == old(self).maps(),
            final(self).homes() == old(self).homes().update(x as int, home_of(Some(s))),
    {
        self.list[x] = Some(s);
        proof {
            self.lemma_one_changed(*old(self), x as int);
            self.lemma_maps();
            old(self).lemma_maps();
            assert(old(self).list@[x as int] is None);
            assert(self.maps() =~= old(self).maps());
            assert(self.homes() =~= old(self).homes().update(x as int, home_of(Some(s))));
        }
    }

    /// Take them away. Nothing may be mapped.
    pub fn remove_tables(&mut self, x: usize)
        requires
            old(self).inv(), x < threads(),
            old(self).maps()[x as int] =~= IMap::<int, Mapping>::empty(),
        ensures
            final(self).inv(), final(self).same_config(*old(self)),
            final(self).maps() == old(self).maps(),
            final(self).homes() == old(self).homes().update(x as int, None),
    {
        self.list[x] = None;
        proof {
            self.lemma_one_changed(*old(self), x as int);
            self.lemma_maps();
            old(self).lemma_maps();
            assert(self.maps() =~= old(self).maps());
            assert(self.homes() =~= old(self).homes().update(x as int, None));
        }
    }
}

} // verus!
