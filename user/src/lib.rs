//! What all user programs share: how they start, system calls, and printing.
//! Nobody needs to trust this. A program that gets it wrong only hurts itself.
#![no_std]

use core::arch::{asm, global_asm};
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

const _: (&[u8], &[u8]) = // rebuild when they change
    (include_bytes!("../user.ld"), include_bytes!("../child.ld"));

// The image starts with a header that tells the kernel where each part ends
// (see user.ld, and kernel/src/image.rs, which reads it). We start without a
// stack, so setting one up comes first.
global_asm!(
    ".section .header, \"ax\"",
    ".quad _start, __text_end, __rodata_end, __data_end, __stack_bottom, __stack_top, __file_end",
    // Without something here, the linker would leave the stack out of the image.
    ".section .stack_end, \"aw\"",
    ".quad 0",
    ".text",
    ".global _start",
    "_start:",
    "adrp x9, __stack_top", // x0 and x1 are arguments from whoever started us
    "add  x9, x9, :lo12:__stack_top",
    "mov  sp, x9",
    "bl   main",
    "brk  #0",
);

// --------------------------------------------------------------- System calls
// The numbers here must match kernel/src/context.rs.

/// A capability to send to some endpoint, by its slot number. The kernel checks
/// that we really have it: this type only prevents mix-ups.
#[derive(Clone, Copy)]
pub struct Sender(pub u64);

/// A capability to receive from some endpoint.
#[derive(Clone, Copy)]
pub struct Receiver(pub u64);

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Error {
    WouldBlock,
    BadCall,
    NoCapability,
    ReplyBusy,
    CannotMap,
    InUse,
    Revoked,
    /// There is more to do: make the same call again.
    Unfinished,
}

fn check(result: u64) -> Result<(), Error> {
    match result {
        0 => Ok(()),
        1 => Err(Error::WouldBlock),
        3 => Err(Error::NoCapability),
        4 => Err(Error::ReplyBusy),
        5 => Err(Error::CannotMap),
        6 => Err(Error::InUse),
        7 => Err(Error::Revoked),
        8 => Err(Error::Unfinished),
        _ => Err(Error::BadCall),
    }
}

pub const NEWS: u64 = u64::MAX;

#[derive(Clone, Copy, Debug)]
pub struct Message {
    pub value: u64,
    /// Identifies the sender. The kernel fills it in, so nobody can lie. Or it
    /// is `NEWS`: then `value` has one bit for each badge that has signalled.
    pub badge: u64,
    /// Did a capability come with it?
    pub gift: bool,
}

/// One of our capabilities, or a copy of it, to pass on. The kernel allows this
/// only for some of them. A copy never has more rights than ours.
#[derive(Clone, Copy)]
pub struct Gift {
    pub slot: u64,
    pub rights: u64,
}

pub const SEND: u64 = 1;
pub const RECEIVE: u64 = 2;
pub const GRANT: u64 = 4; // the right to pass it on again
pub const MOVE: u64 = 8; // not a copy, but the page itself

/// What goes into the registers for a system call. Not all calls use all.
#[derive(Default)]
struct Call {
    number: u64,
    slot: u64,
    message: u64,
    reply: u64,
    gift: Option<Gift>,
    /// The slot in which to put a capability that comes with a message.
    into: Option<u64>,
}

fn system_call(call: Call) -> Result<Message, Error> {
    // For these two, 0 means none, and slots count from 1.
    let (pass, rights) = call.gift.map_or((0, 0), |g| (g.slot + 1, g.rights));
    let into = call.into.map_or(0, |slot| slot + 1);
    let (result, value, badge, gift): (u64, u64, u64, u64);
    // The kernel preserves every register except x0, x1, x2 and x4.
    unsafe {
        asm!("svc #0", in("x7") call.number, in("x3") call.reply, in("x5") rights,
             in("x6") into, inout("x0") call.slot => result,
             inout("x1") call.message => value, out("x2") badge, inout("x4") pass => gift,
             options(nostack));
    }
    check(result).map(|_| Message { value, badge, gift: gift != 0 })
}

impl Sender {
    /// Send, waiting until somebody receives it.
    pub fn send(self, value: u64) -> Result<(), Error> {
        system_call(Call { number: 1, slot: self.0, message: value, ..Default::default() })
            .map(|_| ())
    }

    /// Send, and pass on a copy of a capability.
    pub fn send_with(self, value: u64, gift: Gift) -> Result<(), Error> {
        system_call(Call {
            number: 1, slot: self.0, message: value, gift: Some(gift), ..Default::default()
        })
        .map(|_| ())
    }

    /// Tell whoever receives there that something happened. This never waits, and
    /// is never lost: they find out the next time they receive.
    pub fn signal(self) -> Result<(), Error> {
        system_call(Call { number: 11, slot: self.0, ..Default::default() }).map(|_| ())
    }

    /// Send only if somebody is already waiting to receive.
    pub fn try_send(self, value: u64) -> Result<(), Error> {
        system_call(Call { number: 2, slot: self.0, message: value, ..Default::default() })
            .map(|_| ())
    }

    /// The same, and pass on a capability.
    pub fn try_send_with(self, value: u64, gift: Gift) -> Result<(), Error> {
        system_call(Call {
            number: 2, slot: self.0, message: value, gift: Some(gift), ..Default::default()
        })
        .map(|_| ())
    }

    /// Send, then wait for the answer on `reply`, in one step. The server gets
    /// a copy of `reply` that only allows sending, to answer with.
    pub fn call(self, value: u64, reply: Receiver) -> Result<u64, Error> {
        system_call(Call {
            number: 5, slot: self.0, message: value, reply: reply.0,
            gift: Some(Gift { slot: reply.0, rights: SEND }), into: None,
        })
        .map(|m| m.value)
    }

    /// The same, for an answer that brings a capability into slot `into`.
    pub fn call_into(self, value: u64, reply: Receiver, into: u64) -> Result<Message, Error> {
        system_call(Call {
            number: 5, slot: self.0, message: value, reply: reply.0,
            gift: Some(Gift { slot: reply.0, rights: SEND }), into: Some(into),
        })
    }
}

impl Receiver {
    /// Wait for a message.
    pub fn receive(self) -> Result<Message, Error> {
        system_call(Call { number: 3, slot: self.0, ..Default::default() })
    }

    /// Wait for a message. If a capability comes with it, put that in slot
    /// `into`, replacing what was there.
    pub fn receive_into(self, into: Sender) -> Result<Message, Error> {
        system_call(Call { number: 3, slot: self.0, into: Some(into.0), ..Default::default() })
    }

    /// Reply to a client, and wait for the next request, like `receive_into`. This is much
    /// faster than two calls. If the client is not waiting for the reply, it loses it: so no
    /// client can make us wait.
    pub fn answer(self, client: Sender, value: u64, into: Sender) -> Result<Message, Error> {
        let (done, result, received, badge, gift): (u64, u64, u64, u64, u64);
        unsafe {
            asm!("svc #0", inout("x7") 25u64 => done, inout("x0") client.0 => result,
                 inout("x1") value => received, out("x2") badge, in("x3") self.0,
                 inout("x4") 0u64 => gift, in("x5") 0u64, in("x6") into.0 + 1,
                 options(nostack));
        }
        if done != 3 {
            // Somebody more important ran after the reply, so the kernel stopped there.
            return self.receive_into(into);
        }
        check(result).map(|_| Message { value: received, badge, gift: gift != 0 })
    }

    /// We have served the device behind this endpoint: it may interrupt again.
    pub fn acknowledge(self) -> Result<(), Error> {
        system_call(Call { number: 6, slot: self.0, ..Default::default() }).map(|_| ())
    }

    /// Never continue. There is no way to exit yet.
    pub fn wait_forever(self) -> ! {
        while self.receive().is_ok() {}
        stop()
    }
}

/// A capability for some pages of memory. The kernel applies the rules that Rust
/// has for references: one can write, or any number can read. So the views below
/// are as safe as other references, even though the memory is shared.
#[derive(Clone, Copy, Debug)]
pub struct Memory {
    pub slot: u64,
    pub pages: usize,
    /// The number of the first page in physical memory, or 0 if we do not know. It
    /// only helps to see where large pages fit.
    pub first: usize,
}

pub const PAGE_SIZE: usize = 4096;
/// The kernel lets us map pages from here on, at `PLACES` consecutive places.
const WINDOW: usize = 0x4000_0000;
pub const PLACES: usize = (1 << 35) - WINDOW / PAGE_SIZE;
/// Large pages have this many ordinary ones. (There are even larger ones.) They
/// need fewer page tables, but only fit where addresses are aligned like the
/// memory is.
const LARGE: usize = 512;

/// Memory we can read, and nobody can change. Goes away with this value.
pub struct ReadView(Memory, usize);
/// Memory we can write, and nobody else can see. Goes away with this value.
pub struct WriteView(Memory, usize);

impl Memory {
    pub const fn page(slot: u64) -> Memory {
        Memory { slot, pages: 1, first: 0 }
    }

    /// Cut memory that we own in two. The first part has `at` pages, and keeps
    /// its slot. The rest goes to an empty slot.
    pub fn split(self, at: usize, into: u64) -> Result<(Memory, Memory), Error> {
        cut(self.slot, at, into)?;
        Ok((
            Memory { pages: at, ..self },
            Memory { slot: into, pages: self.pages - at, first: self.first + at },
        ))
    }

    /// Undo that. `next` has to come right after this. Its slot is empty then.
    pub fn merge(self, next: Memory) -> Result<Memory, Error> {
        page_call(18, self.slot, next.slot, 0)?;
        Ok(Memory { pages: self.pages + next.pages, ..self })
    }

    /// The first place from here on where large pages fit. For memory of 2 MB or more, the
    /// kernel refuses all others.
    pub fn good_place(self, place: usize) -> usize {
        let size = if self.pages < LARGE * LARGE * 4 { LARGE } else { LARGE * LARGE };
        place + self.first.wrapping_sub(place + WINDOW / PAGE_SIZE) % size
    }

    fn map(self, place: usize, expect: u64) -> Result<usize, Error> {
        assert!(place < PLACES);
        let address = WINDOW + place * PAGE_SIZE;
        page_call(7, self.slot, address as u64, expect)?;
        Ok(address)
    }

    /// Read the page, at one of the places in our address space.
    pub fn read(self, place: usize) -> Result<ReadView, Error> {
        // If we could also write to it, then we have to say so.
        self.map(place, 0)
            .or_else(|_| self.map(place, 1))
            .map(|address| ReadView(self, address))
    }

    pub fn write(self, place: usize) -> Result<WriteView, Error> {
        self.map(place, 1).map(|address| WriteView(self, address))
    }

    /// Lend the page. Until the borrower gives it up, or we take it back, we
    /// can only read it too.
    pub fn lend_to_read(self) -> Gift {
        Gift { slot: self.slot, rights: RECEIVE }
    }

    /// Lend the page. In the meantime, we cannot use it at all.
    pub fn lend_to_write(self) -> Gift {
        Gift { slot: self.slot, rights: SEND | RECEIVE }
    }

    /// Give the page away. If we own it, then the receiver will.
    pub fn move_away(self) -> Gift {
        Gift { slot: self.slot, rights: MOVE }
    }

    /// Return a page that we borrowed.
    pub fn give_up(self) -> Result<(), Error> {
        page_call(9, self.slot, 0, 0)
    }

    /// Take back a page that we own. If somebody still has it, then this fails,
    /// or with `force`, they lose it.
    pub fn take_back(self, force: bool) -> Result<(), Error> {
        until_finished(|| page_call(10, self.slot, 0, force as u64))
    }
}

/// A live page: it can change while we look at it, so all we get is atomics. If
/// we can only read it, then storing something is a fault.
pub struct LiveView(Memory, usize);

impl Memory {
    pub fn live(self, place: usize, write: bool) -> Result<LiveView, Error> {
        self.map(place, 2 | write as u64).map(|address| LiveView(self, address))
    }
}

impl core::ops::Deref for LiveView {
    type Target = [AtomicU64; PAGE_SIZE / 8];
    fn deref(&self) -> &Self::Target {
        unsafe { &*(self.1 as *const _) }
    }
}
impl Drop for LiveView {
    fn drop(&mut self) {
        let _ = page_call(8, self.0.slot, 0, 0);
    }
}

/// The registers of a device, for its driver. Offsets are in bytes.
pub struct Registers(Memory, usize);

macro_rules! register {
    ($read:ident, $write:ident, $type:ty, $load:literal, $store:literal) => {
        pub fn $read(&self, at: u64) -> $type {
            assert!(at as usize + size_of::<$type>() <= self.0.pages * PAGE_SIZE);
            let value: u32;
            unsafe { asm!($load, "dmb sy", out(reg) value, in(reg) self.1 as u64 + at) };
            value as $type
        }
        pub fn $write(&self, at: u64, value: $type) {
            assert!(at as usize + size_of::<$type>() <= self.0.pages * PAGE_SIZE);
            unsafe { asm!("dmb sy", $store, in(reg) value as u32, in(reg) self.1 as u64 + at) };
        }
    };
}

/// Plain loads and stores: the only kinds a virtual device can decode. The barriers keep
/// them in order with what we do to memory, which the device may look at.
impl Registers {
    register!(read8, write8, u8, "ldrb {:w}, [{}]", "strb {:w}, [{}]");
    register!(read16, write16, u16, "ldrh {:w}, [{}]", "strh {:w}, [{}]");
    register!(read32, write32, u32, "ldr {:w}, [{}]", "str {:w}, [{}]");

    /// In two halves.
    pub fn write64(&self, at: u64, value: u64) {
        self.write32(at, value as u32);
        self.write32(at + 4, (value >> 32) as u32);
    }
}

impl Memory {
    pub fn registers(self, place: usize) -> Result<Registers, Error> {
        self.map(place, 2 | 1).map(|address| Registers(self, address))
    }
}

impl Drop for Registers {
    fn drop(&mut self) {
        let _ = page_call(8, self.0.slot, 0, 0);
    }
}

/// These calls all use their registers in the same way.
fn page_call(number: u64, slot: u64, address: u64, options: u64) -> Result<(), Error> {
    page_call_for(0, number, slot, address, options)
}

/// The same, for a slot of another thread: 1 + the slot of our capability for it.
fn page_call_for(
    whom: u64, number: u64, slot: u64, address: u64, options: u64) -> Result<(), Error> {
    let result: u64;
    unsafe {
        asm!("svc #0", in("x7") number, in("x1") address, in("x5") options, in("x8") whom,
             inout("x0") slot => result, options(nostack));
    }
    check(result)
}

impl core::ops::Deref for ReadView {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.1 as *const u8, self.0.pages * PAGE_SIZE) }
    }
}
impl core::ops::Deref for WriteView {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.1 as *const u8, self.0.pages * PAGE_SIZE) }
    }
}
impl core::ops::DerefMut for WriteView {
    fn deref_mut(&mut self) -> &mut [u8] {
        unsafe { core::slice::from_raw_parts_mut(self.1 as *mut u8, self.0.pages * PAGE_SIZE) }
    }
}
impl Drop for ReadView {
    fn drop(&mut self) {
        let _ = page_call(8, self.0.slot, 0, 0);
    }
}
impl Drop for WriteView {
    fn drop(&mut self) {
        let _ = page_call(8, self.0.slot, 0, 0);
    }
}

/// The kernel does long work in pieces, so that it can do other things in between.
fn until_finished(mut piece: impl FnMut() -> Result<(), Error>) -> Result<(), Error> {
    loop {
        match piece() {
            Err(Error::Unfinished) => {}
            result => return result,
        }
    }
}

/// Take back all copies of what we own in this slot, also if somebody waits there.
pub fn revoke(slot: u64) -> Result<(), Error> {
    until_finished(|| revoke_some(slot))
}

/// Take back some of them. If the result is `Unfinished`, then there are more. Until they
/// are all gone, nobody can pass them on, and we cannot either.
pub fn revoke_some(slot: u64) -> Result<(), Error> {
    page_call(10, slot, 0, 1)
}

/// Split what is in this slot after its first `at` pages or threads. The rest goes to
/// slot `into`.
fn cut(slot: u64, at: usize, into: u64) -> Result<(), Error> {
    let result: u64;
    unsafe {
        asm!("svc #0", in("x7") 17u64, in("x1") at, in("x6") into + 1,
             inout("x0") slot => result, options(nostack));
    }
    check(result)
}

/// A capability to control so many threads. One slot is enough for all of them.
#[derive(Clone, Copy, Debug)]
pub struct Threads {
    pub slot: u64,
    pub count: usize,
}

impl Threads {
    pub fn get(self, index: usize) -> Thread {
        assert!(index < self.count);
        Thread(self.slot | (index as u64) << 32)
    }

    /// The first `at` threads, and the others, which go to slot `into`.
    pub fn split(self, at: usize, into: u64) -> Result<(Threads, Threads), Error> {
        cut(self.slot, at, into)?;
        Ok((Threads { count: at, ..self }, Threads { slot: into, count: self.count - at }))
    }

    /// Undo that.
    pub fn merge(self, next: Threads) -> Result<Threads, Error> {
        page_call(18, self.slot, next.slot, 0)?;
        Ok(Threads { count: self.count + next.count, ..self })
    }
}

/// A capability for so many endpoints that nobody uses yet.
#[derive(Clone, Copy, Debug)]
pub struct Endpoints {
    pub slot: u64,
    pub count: usize,
}

impl Endpoints {
    /// Make one of them usable, with a capability in slot `into` that allows everything.
    /// Whoever gets a copy from us sends with this badge. This always leaves one.
    pub fn open(&mut self, into: u64, badge: u64) -> Result<Receiver, Error> {
        cut(self.slot, self.count - 1, into)?;
        self.count -= 1;
        page_call(21, into, badge, 0)?;
        Ok(Receiver(into))
    }

    /// Return the one that we have opened last. Nobody may have a copy any more.
    pub fn close(&mut self, endpoint: Receiver) -> Result<(), Error> {
        page_call(22, endpoint.0, 0, 0)?;
        page_call(18, self.slot, endpoint.0, 0)?;
        self.count += 1;
        Ok(())
    }
}

/// A capability for so many slots, to give to threads.
#[derive(Clone, Copy, Debug)]
pub struct Slots {
    pub slot: u64,
    pub count: usize,
}

impl Slots {
    /// Put `n` of them in a capability of their own, in slot `into`, for `equip`. This has
    /// to leave some.
    pub fn take(&mut self, n: usize, into: u64) -> Result<Slots, Error> {
        cut(self.slot, self.count - n, into)?;
        self.count -= n;
        Ok(Slots { slot: into, count: n })
    }

    /// Return the ones that we have taken last.
    pub fn put_back(&mut self, piece: Slots) -> Result<(), Error> {
        page_call(18, self.slot, piece.slot, 0)?;
        self.count += piece.count;
        Ok(())
    }
}

/// Control over another thread: an empty shell with slots and an address space. Which
/// one: the slot of the capability, and in the upper half, which of its threads.
#[derive(Clone, Copy)]
pub struct Thread(u64);

/// So many slots are enough for the programs that `load` starts.
pub const SLOTS: u64 = 16;
/// If this slot allows sending somewhere, then the kernel signals there when the
/// thread ends, for whatever reason.
pub const LAST_WORDS: u64 = SLOTS - 1;

impl Thread {
    /// Give it slots for capabilities. It must not have any yet.
    pub fn equip(self, slots: Slots) -> Result<(), Error> {
        until_finished(|| self.equip_some(slots))
    }

    /// The same, but only some of them if the result is `Unfinished`.
    pub fn equip_some(self, slots: Slots) -> Result<(), Error> {
        page_call(23, self.0, slots.slot, 0)
    }

    /// Take them back. They have to be empty.
    pub fn unequip(self) -> Result<(), Error> {
        until_finished(|| self.unequip_some())
    }

    pub fn unequip_some(self) -> Result<(), Error> {
        page_call(24, self.0, 0, 0)
    }

    /// Put a capability in one of its slots.
    pub fn give(self, gift: Gift, slot: u64) -> Result<(), Error> {
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 12u64, in("x4") gift.slot + 1, in("x5") gift.rights,
                 in("x6") slot + 1, inout("x0") self.0 => result, options(nostack));
        }
        check(result)
    }

    /// Empty one of its slots. It may not own what is there.
    pub fn drop_slot(self, slot: u64) -> Result<(), Error> {
        page_call_for(self.0 + 1, 9, slot, 0, 0)
    }

    /// Move something that it owns to our slot `into`.
    pub fn take(self, slot: u64, into: u64) -> Result<(), Error> {
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 13u64, in("x1") slot, in("x6") into + 1,
                 inout("x0") self.0 => result, options(nostack));
        }
        check(result)
    }

    /// Map a page that is in its slot: 1 to write, 2 more if it is live, 4 to execute, or 0
    /// to read.
    pub fn map(self, slot: u64, address: u64, how: u64) -> Result<(), Error> {
        page_call_for(self.0 + 1, 7, slot, address, how)
    }

    pub fn start(self, pc: u64, argument: u64, priority: u64) -> Result<(), Error> {
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 14u64, in("x1") pc, in("x2") argument, in("x3") priority,
                 inout("x0") self.0 => result, options(nostack));
        }
        check(result)
    }

    /// Stop it, wherever it is. Afterwards it does nothing more. Returns how
    /// often we had to ask: another core may still be running it. That gets
    /// interrupted, so it should not take long.
    pub fn stop(self) -> Result<u64, Error> {
        let mut asked = 1;
        while let Err(e) = page_call(15, self.0, 0, 0) {
            if e != Error::WouldBlock {
                return Err(e);
            }
            asked += 1;
            yield_now();
        }
        Ok(asked)
    }

    /// Give it page tables, in memory that we own. We keep that, but cannot use
    /// it for anything else until `strip`.
    pub fn furnish(self, memory: Memory) -> Result<(), Error> {
        page_call(19, self.0, memory.slot, 0)
    }

    pub fn strip(self, memory: Memory) -> Result<(), Error> {
        page_call(20, self.0, memory.slot, 0)
    }

    /// Start a program in memory that we own, and lend it what it needs of that.
    /// It has no other capabilities than the ones it was given before.
    ///
    /// The image has to be made for this: see build.sh. We need up to 9 empty
    /// `slots`, and a free part of our address space from `place`.
    pub fn load(self, image: &[u8], memory: Memory, slots: &[u64], place: usize, argument: u64,
        priority: u64) -> Result<Loaded, Error> {
        let word = |i: usize| u64::from_le_bytes(image[8 * i..][..8].try_into().unwrap());
        let [entry, text_end, rodata_end, data_end, stack_bottom, stack_top, file_end] =
            [0, 1, 2, 3, 4, 5, 6].map(|i| word(i) as usize);
        let parts = [
            (WINDOW, text_end, 4), // code
            (text_end, rodata_end, 0),
            (rodata_end, data_end, 1),
            (stack_bottom, stack_top, 1),
        ];
        let mut loaded = Loaded { pieces: [None; 9], used: 0, rest: memory };
        let tables = loaded.cut(
            2 + parts.iter().map(|p| tables_for((p.1 - p.0) / PAGE_SIZE)).sum::<usize>(), slots)?;
        self.furnish(tables)?;
        for (i, (start, end, how)) in parts.into_iter().enumerate() {
            let pages = (end - start) / PAGE_SIZE;
            if pages == 0 {
                continue;
            }
            if pages >= LARGE {
                // Leave a gap, so that large pages fit.
                let gap = (start / PAGE_SIZE).wrapping_sub(loaded.rest.first) % LARGE;
                if gap != 0 {
                    loaded.cut(gap, slots)?;
                }
            }
            let part = loaded.cut(pages, slots)?;
            {
                let mut view = part.write(part.good_place(place))?;
                // The file may end before this part does, or before it begins.
                let from = (start - WINDOW).min(image.len());
                let to = (end.min(file_end) - WINDOW).clamp(from, image.len());
                view[..to - from].copy_from_slice(&image[from..to]);
                view[to - from..].fill(0);
                if how == 4 {
                    publish_code(&view);
                }
            }
            // Its slots are filled from the end, but not the very last one.
            let slot = LAST_WORDS - 1 - i as u64;
            self.give(if how == 1 { part.lend_to_write() } else { part.lend_to_read() }, slot)?;
            self.map(slot, start as u64, how)?;
        }
        self.start(entry as u64, argument, priority)?;
        Ok(loaded)
    }

    /// Stop it, and take back our memory and the slots that it had.
    pub fn clean_up(self, loaded: Loaded) -> Result<Memory, Error> {
        self.stop()?;
        let pieces = || loaded.pieces.iter().take(loaded.used).flatten();
        for piece in pieces().skip(1) {
            piece.take_back(true)?;
        }
        for slot in 0..SLOTS {
            match self.drop_slot(slot) {
                // It owned something: we have to `take` that first.
                Err(Error::InUse) => return Err(Error::InUse),
                _ => {} // gone, or there was nothing
            }
        }
        self.unequip()?;
        // Now it cannot have anything mapped, so it needs no page tables.
        self.strip(loaded.pieces[0].unwrap())?;
        let mut memory = loaded.rest;
        for piece in pieces().rev() {
            memory = piece.merge(memory)?;
        }
        Ok(memory)
    }
}

/// How many page tables this much memory can need, in one piece, if large pages
/// fit. (The two at the top are extra.)
fn tables_for(pages: usize) -> usize {
    match pages {
        0 => 0,
        1..LARGE => 4,
        _ => 6 + pages / (LARGE * LARGE),
    }
}

/// The memory that a program is using, and what is left.
pub struct Loaded {
    /// In this order: page tables, and then everything else.
    pieces: [Option<Memory>; 9],
    used: usize,
    rest: Memory,
}

impl Loaded {
    fn cut(&mut self, pages: usize, slots: &[u64]) -> Result<Memory, Error> {
        let slot = *slots.get(self.used).ok_or(Error::InUse)?;
        let (piece, rest) = self.rest.split(pages, slot)?;
        self.pieces[self.used] = Some(piece);
        self.used += 1;
        self.rest = rest;
        Ok(piece)
    }

    /// The memory that is left over.
    pub fn rest(&self) -> Memory {
        self.rest
    }

    /// After others have used that, and given it back.
    pub fn with_rest(self, rest: Memory) -> Loaded {
        Loaded { rest, ..self }
    }

    pub fn pages(&self) -> usize {
        self.pieces.iter().flatten().map(|piece| piece.pages).sum()
    }

    /// How many of those are for page tables.
    pub fn table_pages(&self) -> usize {
        self.pieces[0].map_or(0, |piece| piece.pages)
    }
}

/// What we wrote here is code. Push it out of the data cache, to where
/// instructions are fetched from.
fn publish_code(code: &[u8]) {
    for line in code.chunks(16) {
        unsafe { asm!("dc cvau, {}", in(reg) line.as_ptr(), options(nostack)) };
    }
    unsafe { asm!("dsb ish", options(nostack)) };
}

pub fn yield_now() {
    let _ = system_call(Call { number: 4, ..Default::default() });
}

/// One end of a queue: see ../../queue, which is verified. This connects it to
/// real memory and real signals.
struct End {
    ours: LiveView,
    theirs: LiveView,
    signals_out: Sender,
    signals_in: Receiver,
}

impl queue::Link for End {
    fn load(&mut self, i: usize) -> u64 {
        self.theirs[i].load(SeqCst)
    }
    fn store(&mut self, i: usize, v: u64) {
        self.ours[i].store(v, SeqCst)
    }
    fn signal(&mut self) {
        let _ = self.signals_out.signal();
    }
    fn wait(&mut self) {
        // Other messages do no harm: the queue looks again, and waits again.
        if self.signals_in.receive().is_err() {
            stop();
        }
    }
}

/// The end of a queue where items go in.
pub struct QueueSender(queue::Producer, End);
/// The end where they come out.
pub struct QueueReceiver(queue::Consumer, End);

// How a producer asks for its two pages.
const ITEMS_PAGE: u64 = 0;
const COUNTS_PAGE: u64 = 1;

impl QueueSender {
    /// Connect to a program that calls `QueueReceiver::accept`. This needs two
    /// empty slots, and two places. `reply` must not be used for anything else
    /// from now on: that is where signals arrive.
    pub fn connect(
        server: Sender, reply: Receiver, slots: [u64; 2], place: usize) -> Result<Self, Error> {
        for (question, slot) in [ITEMS_PAGE, COUNTS_PAGE].into_iter().zip(slots) {
            if !server.call_into(question, reply, slot)?.gift {
                return Err(Error::NoCapability);
            }
        }
        let end = End {
            ours: Memory::page(slots[0]).live(place, true)?,
            theirs: Memory::page(slots[1]).live(place + 1, false)?,
            signals_out: server,
            signals_in: reply,
        };
        Ok(QueueSender(queue::Producer::new(), end))
    }

    /// Add an item. Waits if there is no room. Returns `false` if the other side
    /// has broken the queue.
    pub fn send(&mut self, item: u64) -> bool {
        self.0.send(&mut self.1, item)
    }
}

impl QueueReceiver {
    /// Wait for a producer to connect. We own both pages, which must be live and
    /// empty, so that nobody can take them away from us. `reply` is a slot for
    /// the capability to signal the producer.
    pub fn accept(
        clients: Receiver, reply: Sender, items: Memory, counts: Memory, place: usize)
        -> Result<Self, Error> {
        for question in [ITEMS_PAGE, COUNTS_PAGE] {
            let request = clients.receive_into(reply)?;
            if !request.gift || request.value != question {
                return Err(Error::BadCall);
            }
            let page = if question == ITEMS_PAGE {
                items.lend_to_write()
            } else {
                counts.lend_to_read()
            };
            reply.try_send_with(0, page)?;
        }
        let end = End {
            ours: counts.live(place, true)?,
            theirs: items.live(place + 1, false)?,
            signals_out: reply,
            signals_in: clients,
        };
        Ok(QueueReceiver(queue::Consumer::new(), end))
    }

    /// Take the oldest item. Waits if there is none. Returns `None` if the other
    /// side has broken the queue.
    pub fn receive(&mut self) -> Option<u64> {
        self.0.receive(&mut self.1)
    }
}

/// End this program.
pub fn exit() -> ! {
    unsafe { asm!("svc #0", in("x7") 16u64, options(nostack)) };
    stop()
}

/// Do something illegal, so that the kernel stops us.
pub fn stop() -> ! {
    unsafe { asm!("brk #0", options(noreturn)) }
}

// ------------------------------------------------------------------- Printing

/// By convention, a program that prints has a capability to send to the console
/// server in slot 0. In other programs, printing does nothing.
///
/// Each message holds up to 8 characters. Unused bytes are 0. The server prints
/// them when it receives a message with no characters at all.
///
/// For long texts, there is a faster way: see `PrintPage`.
struct Console;
pub const CONSOLE: Sender = Sender(0);

impl fmt::Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for part in s.as_bytes().chunks(8) {
            let mut bytes = [0; 8];
            bytes[..part.len()].copy_from_slice(part);
            CONSOLE.send(u64::from_le_bytes(bytes)).map_err(|_| fmt::Error)?;
        }
        Ok(())
    }
}

pub fn print_text(text: fmt::Arguments) {
    let _ = fmt::Write::write_fmt(&mut Console, text);
    // The server receives nothing else while it prints, so sending twice means
    // that our text is out when we continue.
    let _ = CONSOLE.send(0);
    let _ = CONSOLE.send(0);
}

/// Prints whole pages. The console server lends us a page to write in. To print
/// it, we give it up, and the server lends it to us again when it is done.
///
/// The server owns the page. If it were ours, we could take it away while the
/// server reads it, and the server would crash.
pub struct PrintPage {
    slot: u64,
    reply: Receiver,
}

impl PrintPage {
    /// Uses an empty slot for the page, and `reply` for the server's answers.
    pub fn new(slot: u64, reply: Receiver) -> Result<PrintPage, Error> {
        let page = PrintPage { slot, reply };
        page.ask(0)?;
        Ok(page)
    }

    fn ask(&self, length: usize) -> Result<(), Error> {
        let answer = CONSOLE.call_into(length as u64, self.reply, self.slot)?;
        if answer.gift { Ok(()) } else { Err(Error::NoCapability) }
    }

    /// Print up to a page, using this place in our address space.
    pub fn print(&mut self, place: usize, text: &[u8]) -> Result<(), Error> {
        let page = Memory::page(self.slot);
        page.write(place)?[..text.len()].copy_from_slice(text);
        page.give_up()?;
        self.ask(text.len())
    }
}

#[macro_export]
macro_rules! print {
    ($($arg:tt)*) => { $crate::print_text(format_args!($($arg)*)) };
}

#[macro_export]
macro_rules! println {
    () => { $crate::print!("\n") };
    ($($arg:tt)*) => { $crate::print_text(format_args!("{}\n", format_args!($($arg)*))) };
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("{info}");
    stop()
}

// ------------------------------------------------------------ The serial port

/// The registers of the PL011 serial port, for the programs that have it in
/// their address space. In any other program, using this is a fault.
pub mod serial_port {
    use core::arch::asm;

    const ADDRESS: usize = 0x1f_0000; // USER_UART in kernel/src/mmu.rs

    pub const DATA: usize = 0;
    pub const FLAGS: usize = 0x18;
    pub const CONTROL: usize = 0x30;
    pub const INTERRUPTS: usize = 0x38;

    // Plain loads and stores: the only kinds a virtual device can decode.

    pub fn read(register: usize) -> u32 {
        let value;
        unsafe { asm!("ldr {v:w}, [{a}]", v = out(reg) value, a = in(reg) ADDRESS + register) };
        value
    }

    pub fn write(register: usize, value: u32) {
        unsafe { asm!("str {v:w}, [{a}]", v = in(reg) value, a = in(reg) ADDRESS + register) };
    }
}
