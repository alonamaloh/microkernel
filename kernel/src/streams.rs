//! Which device may use which page tables: what we tell the IOMMU, and when. It is Arm's SMMUv3. Each
//! device has a number, its *stream*. In memory there is an entry for each stream, and a context, which
//! says where its page tables are.
//!
//! The difficulty is that the IOMMU remembers what it has read. So after a change, it can use the old
//! configuration, the new one, or anything that was there in between, until we tell it to forget. `Seen`
//! is our model of that. What is proved: at no moment can a device use anything but the page tables that
//! the kernel wants for it, and once we return, it uses nothing old any more.
//!
//! That the real IOMMU is like `Hardware` says is what we rely on. (iommu.rs has the registers.)

#[allow(unused_imports)]
use crate::ipc::*;
use vstd::prelude::*;

verus! {

pub const STREAMS: usize = 256;

// ------------------------------------------------------------- 1. The model

/// What an entry and its context mean.
pub ghost enum Meaning {
    /// The device can access nothing.
    Blocked,
    /// It can access what these page tables say.
    Tables(u64),
    /// Anything can happen.
    Nonsense,
}

/// The first word of an entry if the device can access nothing.
pub const BLOCKED: u64 = 1;
/// The second word: read the context through the caches (1, 1, 3), and leave the kind of access as it is.
pub const ENTRY_FORMAT: u64 = 0x1000_0000_00d4;
/// The two kinds of memory, like MAIR in boot.s.
pub const KINDS: u64 = 0x04ff;
/// Like TCR in boot.s: 48-bit addresses, pages of 4 KB, and tables read through the shared caches (16, bits 8, 10,
/// 12 and 13). There is no upper half (30). It is valid (31), with 48-bit physical addresses (32 and 34),
/// in the 64-bit format (41). It refuses what is not allowed (45 and 46), and shares nothing with the
/// cores (47).
pub const CONTEXT_FORMAT: u64 = 0xe205_c000_3510;

/// Each stream has a number of its own for its translations: the upper 16 bits.
pub open spec fn format_of(stream: int) -> int { CONTEXT_FORMAT + (stream + 1) * 0x1_0000_0000_0000 }

/// The words that we use. (All others are always 0.)
#[derive(Clone, Copy)]
pub enum Word {
    /// The first two of the entry.
    First,
    Second,
    /// Numbers 0, 1 and 3 of the context.
    Format,
    Root,
    Kinds,
}

pub ghost struct Entry {
    pub first: u64,
    pub second: u64,
    pub format: u64,
    pub root: u64,
    pub kinds: u64,
}

pub open spec fn with_word(e: Entry, which: Word, word: u64) -> Entry {
    match which {
        Word::First => Entry { first: word, ..e },
        Word::Second => Entry { second: word, ..e },
        Word::Format => Entry { format: word, ..e },
        Word::Root => Entry { root: word, ..e },
        Word::Kinds => Entry { kinds: word, ..e },
    }
}

/// One stream: what is in memory, and what the IOMMU can know about that.
pub ghost struct Stream {
    pub entry: Entry,
    /// Where its context is.
    pub context_at: u64,
    /// All that it may use as the configuration: what is there now, and what it can remember.
    pub configured: ISet<Meaning>,
    /// All page tables from which it may remember translations.
    pub translated: ISet<Meaning>,
    /// Can it remember translations that are no longer in the tables?
    pub is_old: bool,
}

/// What the entry of stream `n` says.
pub open spec fn meaning(s: Stream, n: int) -> Meaning {
    let e = s.entry;
    if e.first == BLOCKED { Meaning::Blocked }
    // Bit 0: valid. Bits 1 to 3: translate, with the context at this address.
    else if e.first == s.context_at + 11 && e.second == ENTRY_FORMAT && e.format == format_of(n) && e.kinds == KINDS { Meaning::Tables(e.root) }
    else { Meaning::Nonsense }
}

/// We change a word. From now on, the IOMMU may use what this means, or still what it knew before.
pub open spec fn changed(s: Stream, n: int, which: Word, word: u64) -> Stream {
    let after = Stream { entry: with_word(s.entry, which, word), ..s };
    let m = meaning(after, n);
    Stream { configured: s.configured.insert(m), translated: s.translated.insert(m), ..after }
}

/// It has forgotten all configurations, and then all translations.
pub open spec fn forgotten(s: Stream, n: int) -> Stream {
    let only = ISet::empty().insert(meaning(s, n));
    Stream { configured: only, translated: only, is_old: false, ..s }
}

/// It has only forgotten the translations. It can make new ones with any configuration that it remembers.
pub open spec fn refreshed(s: Stream) -> Stream { Stream { translated: s.configured, is_old: false, ..s } }

/// Is this what the device may do, or nothing?
pub open spec fn is_harmless(m: Meaning, root: Option<u64>) -> bool {
    m == Meaning::Blocked || (root matches Some(r) && m == Meaning::Tables(r))
}

pub trait Hardware: Sized {
    // (These have a meaning only so that iommu.rs, which is not verified, can leave them out.)
    closed spec fn ok(&self) -> bool { arbitrary() }

    closed spec fn streams(&self) -> Seq<Stream> { arbitrary() }

    fn context_address(&self, n: usize) -> (a: u64)
        requires self.ok(), n < STREAMS,
        ensures a == self.streams()[n as int].context_at, a % 64 == 0, a < 0x1_0000_0000_0000;

    /// Change this word. The IOMMU can look at any time, so what is there then has to be harmless, after every
    /// single change.
    fn set(&mut self, n: usize, which: Word, word: u64, Ghost(root): Ghost<Option<u64>>)
        requires
            old(self).ok(), n < STREAMS,
            is_harmless(meaning(changed(old(self).streams()[n as int], n as int, which, word), n as int), root),
        ensures final(self).ok(), final(self).streams() == old(self).streams().update(n as int, changed(old(self).streams()[n as int], n as int, which, word));

    /// Forget all configurations and all translations, and wait until no device uses them any more.
    fn forget_all(&mut self)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).streams() == old(self).streams().map(|n: int, s: Stream| forgotten(s, n));

    /// Only the translations.
    fn forget_translations(&mut self)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).streams() == old(self).streams().map(|n: int, s: Stream| refreshed(s));
}

// ------------------------------------------------------------ 2. The rules

/// Which device belongs to which address space.
pub struct Streams {
    /// 0 for none, or 1 + the number of the address space.
    pub spaces: [usize; STREAMS],
    /// All streams from here on have none.
    pub end: usize,
    /// The page tables that each may use, if any.
    pub roots: Ghost<Seq<Option<u64>>>,
}

pub open spec fn wanted(root: Option<u64>) -> Meaning { match root { Some(r) => Meaning::Tables(r), None => Meaning::Blocked } }

/// The IOMMU can use exactly this for stream `n`, and remembers nothing else.
pub open spec fn is_exactly(s: Stream, n: int, root: Option<u64>) -> bool {
    &&& meaning(s, n) == wanted(root) && (root is None ==> s.entry.first == BLOCKED)
    &&& s.configured == ISet::empty().insert(wanted(root)) && s.translated == ISet::empty().insert(wanted(root))
}

impl Streams {
    pub open spec fn belongs(self, n: int, space: int) -> bool { self.spaces@[n] == space + 1 }

    pub open spec fn shape(self) -> bool {
        &&& self.end <= STREAMS && self.roots@.len() == STREAMS
        &&& forall|n: int| self.end <= n < STREAMS ==> #[trigger] self.spaces@[n] == 0
        &&& forall|n: int| 0 <= n < STREAMS && #[trigger] self.spaces@[n] == 0 ==> self.roots@[n] is None
    }

    /// EVERY DEVICE CAN ONLY USE THE PAGE TABLES THAT THE KERNEL WANTS. `except`: for these address
    /// spaces, it may remember translations of pages that are no longer mapped.
    pub open spec fn ok<H: Hardware>(self, h: H, except: spec_fn(int) -> bool) -> bool {
        &&& h.ok() && h.streams().len() == STREAMS && self.shape()
        &&& forall|n: int| 0 <= n < STREAMS ==> is_exactly(#[trigger] h.streams()[n], n, self.roots@[n])
        &&& forall|n: int| 0 <= n < STREAMS && (#[trigger] h.streams()[n]).is_old ==> self.roots@[n] is Some && except(self.spaces@[n] - 1)
    }

    /// Block everything. This is for the time before the IOMMU is switched on.
    pub fn start<H: Hardware>(hardware: &mut H) -> (s: Streams)
        requires old(hardware).ok(), old(hardware).streams().len() == STREAMS,
        ensures s.ok(*final(hardware), |r: int| false), forall|n: int| 0 <= n < STREAMS ==> #[trigger] s.spaces@[n] == 0,
    {
        let mut n = 0;
        while n < STREAMS
            invariant
                n <= STREAMS, hardware.ok(), hardware.streams().len() == STREAMS,
                forall|i: int| 0 <= i < n ==> (#[trigger] hardware.streams()[i]).entry.first == BLOCKED,
            decreases STREAMS - n,
        {
            hardware.set(n, Word::First, BLOCKED, Ghost(None));
            n += 1;
        }
        hardware.forget_all();
        Streams { spaces: [0; STREAMS], end: 0, roots: Ghost(Seq::new(STREAMS as nat, |n: int| None)) }
    }

    /// From now on, this device uses this address space, which has no page tables yet.
    pub fn connect<H: Hardware>(&mut self, Ghost(hardware): Ghost<H>, n: usize, space: usize)
        requires old(self).ok(hardware, |r: int| false), n < STREAMS, space < usize::MAX, old(self).spaces@[n as int] == 0,
        ensures
            final(self).ok(hardware, |r: int| false), final(self).belongs(n as int, space as int), final(self).roots@ == old(self).roots@,
            forall|i: int| 0 <= i < STREAMS && i != n ==> final(self).spaces@[i] == old(self).spaces@[i],
    {
        self.spaces[n] = space + 1;
        if n >= self.end { self.end = n + 1; }
    }

    /// This address space has its page tables here now, or none any more. Afterwards, no device uses the old ones.
    pub fn load<H: Hardware>(&mut self, hardware: &mut H, space: usize, root: Option<u64>)
        requires old(self).ok(*old(hardware), |r: int| r == space), space < usize::MAX,
        ensures
            final(self).ok(*final(hardware), |r: int| false), final(self).spaces == old(self).spaces,
            forall|n: int| 0 <= n < STREAMS ==> #[trigger] final(self).roots@[n] == if old(self).belongs(n, space as int) { root } else { old(self).roots@[n] },
    {
        let mut n = 0;
        while n < self.end
            invariant
                n <= self.end, space < usize::MAX, self.spaces == old(self).spaces, self.end == old(self).end,
                self.ok(*hardware, |r: int| r == space),
                forall|i: int| 0 <= i < n && self.belongs(i, space as int) ==> !(#[trigger] hardware.streams()[i]).is_old,
                forall|i: int| 0 <= i < STREAMS ==> #[trigger] self.roots@[i] == if i < n && old(self).belongs(i, space as int) { root } else { old(self).roots@[i] },
            decreases self.end - n,
        {
            if self.spaces[n] == space + 1 { self.load_one(hardware, n, root, Ghost(|r: int| r == space)); }
            n += 1;
        }
    }

    fn load_one<H: Hardware>(&mut self, hardware: &mut H, n: usize, root: Option<u64>, Ghost(except): Ghost<spec_fn(int) -> bool>)
        requires old(self).ok(*old(hardware), except), n < STREAMS, old(self).spaces@[n as int] != 0,
        ensures
            final(self).ok(*final(hardware), except), final(self).spaces == old(self).spaces, final(self).end == old(self).end,
            final(self).roots@ == old(self).roots@.update(n as int, root),
            forall|i: int| 0 <= i < STREAMS && (i == n || !old(hardware).streams()[i].is_old) ==> !(#[trigger] final(hardware).streams()[i]).is_old,
    {
        // First block the device, so that it never sees a half of something. Only after it has forgotten
        // everything else, we can change the rest.
        hardware.set(n, Word::First, BLOCKED, Ghost(None));
        hardware.forget_all();
        proof { self.roots@ = self.roots@.update(n as int, None); }
        assert(self.ok(*hardware, except));
        if let Some(r) = root {
            let at = hardware.context_address(n);
            hardware.set(n, Word::Root, r, Ghost(None));
            hardware.set(n, Word::Kinds, KINDS, Ghost(None));
            hardware.set(n, Word::Format, CONTEXT_FORMAT + (n as u64 + 1) * 0x1_0000_0000_0000, Ghost(None));
            hardware.set(n, Word::Second, ENTRY_FORMAT, Ghost(None));
            hardware.set(n, Word::First, at + 11, Ghost(root));
            hardware.forget_all();
            proof { self.roots@ = self.roots@.update(n as int, root); }
        }
        assert(self.roots@ =~= old(self).roots@.update(n as int, root));
    }

    /// Pages of these address spaces are no longer mapped. Make sure that no device uses them any more.
    pub fn forget<H: Hardware>(&self, hardware: &mut H, lost: Lost)
        requires self.ok(*old(hardware), |r: int| lost.has(r)),
        ensures self.ok(*final(hardware), |r: int| false),
    {
        // Usually no device uses any of them. Talking to the IOMMU is slow, so avoid it.
        let mut n = 0;
        while n < self.end
            invariant
                self.ok(*hardware, |r: int| lost.has(r)),
                forall|i: int| 0 <= i < n ==> !(#[trigger] hardware.streams()[i]).is_old,
            decreases self.end - n,
        {
            let user = self.spaces[n];
            if user != 0 && lost.from < user && user <= lost.to { return hardware.forget_translations(); }
            n += 1;
        }
        assert forall|i: int| 0 <= i < STREAMS implies !(#[trigger] hardware.streams()[i]).is_old by {
            if i >= self.end { assert(self.spaces@[i] == 0); }
        }
    }
}

} // verus!
