//! What all user programs share: how they start, system calls, and printing.
//! Nobody needs to trust this. A program that gets it wrong only hurts itself.
#![no_std]

use core::arch::{asm, global_asm};
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering::{Relaxed, SeqCst}};

const _: (&[u8], &[u8]) = // rebuild when they change
    (include_bytes!("../user.ld"), include_bytes!("../child.ld"));

// The image starts with a header that tells the kernel where each part ends
// (see user.ld, and kernel/src/image.rs, which reads it). We start without a
// stack, so setting one up comes first: see restart.rs.
global_asm!(
    ".section .header, \"ax\"",
    ".quad _start, __text_end, __rodata_end, __data_end, __stack_bottom, __stack_top, __file_end",
    // Without something here, the linker would leave the stack out of the image.
    ".section .stack_end, \"aw\"",
    ".quad 0",
    ".text",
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
    /// This is not from the kernel: the server does not know, or it has failed.
    NoAnswer,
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
    let into = call.into.map_or(0, |slot| slot.wrapping_add(1));
    let (result, value, badge, gift): (u64, u64, u64, u64);
    // The kernel preserves every register except x0, x1, x2 and x4.
    unsafe {
        asm!("svc #0", in("x7") call.number, in("x3") call.reply, in("x5") rights,
             in("x6") into, inout("x0") call.slot => result,
             inout("x1") call.message => value, out("x2") badge, inout("x4") pass => gift,
             options(nostack));
    }
    let message = check(result).map(|_| Message { value, badge, gift: gift != 0 });
    if call.number == 3 && message.is_ok() { restart::perhaps_fail(); }
    message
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

    /// The same for a capability for an endpoint that we own: the copy has this badge.
    pub fn try_send_with_badge(self, value: u64, gift: Gift, badge: u64) -> Result<(), Error> {
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 2u64, in("x1") value, in("x2") badge, in("x4") gift.slot + 1,
                 in("x5") gift.rights | 16, inout("x0") self.0 => result, options(nostack));
        }
        check(result)
    }

    /// Send, then wait for the answer on `reply`, in one step. The server gets
    /// a copy of `reply` that only allows sending, to answer with. If it has no answer, then it signals instead: every
    /// number could be taken for one.
    pub fn call(self, value: u64, reply: Receiver) -> Result<u64, Error> {
        let answer = system_call(Call {
            number: 5, slot: self.0, message: value, reply: reply.0,
            gift: Some(Gift { slot: reply.0, rights: SEND }), into: None,
        })?;
        if answer.badge == NEWS { Err(Error::NoAnswer) } else { Ok(answer.value) }
    }

    /// The same, for an answer that brings a capability into slot `into`.
    pub fn call_into(self, value: u64, reply: Receiver, into: u64) -> Result<Message, Error> {
        system_call(Call {
            number: 5, slot: self.0, message: value, reply: reply.0,
            gift: Some(Gift { slot: reply.0, rights: SEND }), into: Some(into),
        })
    }

    /// The same, but this one does not get the right to answer: we wait for somebody else who has it. (Memory only
    /// comes with answers, never to somebody who just receives.)
    pub fn tell_and_wait(self, value: u64, reply: Receiver, into: u64) -> Result<Message, Error> {
        system_call(Call { number: 5, slot: self.0, message: value, reply: reply.0, gift: None, into: Some(into) })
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
        self.answer_with(client, value, None, into)
    }

    /// The same, and pass on a capability to the client.
    pub fn answer_with(self, client: Sender, value: u64, with: Option<Gift>, into: Sender)
        -> Result<Message, Error>
    {
        self.answer_with_badge(client, value, with, None, into)
    }

    /// The same, where the capability is for an endpoint of ours, and has this badge.
    pub fn answer_with_badge(self, client: Sender, value: u64, with: Option<Gift>,
        new_badge: Option<u64>, into: Sender) -> Result<Message, Error>
    {
        let (pass, rights) = with.map_or((0, 0), |g| (g.slot + 1, g.rights));
        let rights = rights | if new_badge.is_some() { 16 } else { 0 };
        let (done, result, received, badge, gift): (u64, u64, u64, u64, u64);
        unsafe {
            asm!("svc #0", inout("x7") 25u64 => done, inout("x0") client.0 => result,
                 inout("x1") value => received, inout("x2") new_badge.unwrap_or(0) => badge,
                 in("x3") self.0,
                 inout("x4") pass => gift, in("x5") rights, in("x6") into.0.wrapping_add(1),
                 options(nostack));
        }
        if done != 3 {
            // Somebody more important ran after the reply, so the kernel stopped there.
            return self.receive_into(into);
        }
        let message = check(result).map(|_| Message { value: received, badge, gift: gift != 0 });
        if message.is_ok() { restart::perhaps_fail(); }
        message
    }

    /// We have served the device behind this endpoint: it may interrupt again.
    pub fn acknowledge(self) -> Result<(), Error> {
        self.acknowledge_until(0)
    }

    /// The same for the clock: it "interrupts" at this time.
    pub fn acknowledge_until(self, time: u64) -> Result<(), Error> {
        system_call(Call { number: 6, slot: self.0, message: time, ..Default::default() })
            .map(|_| ())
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
        Ok(self.pieces(at, into))
    }

    /// The same for a server that prepares its memory: if it has started again, then it is cut already.
    pub fn split_once(self, at: usize, into: u64) -> Result<(Memory, Memory), Error> {
        if restart::has_happened() { Ok(self.pieces(at, into)) } else { self.split(at, into) }
    }

    fn pieces(self, at: usize, into: u64) -> (Memory, Memory) {
        (
            Memory { pages: at, ..self },
            Memory { slot: into, pages: self.pages - at, first: self.first + at },
        )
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

/// Live memory: it can change while we look at it, so all we get is atomics. If
/// we can only read it, then storing something is a fault.
pub struct LiveView(Memory, usize);

impl Memory {
    pub fn live(self, place: usize, write: bool) -> Result<LiveView, Error> {
        self.map(place, 2 | write as u64).map(|address| LiveView(self, address))
    }
}

impl core::ops::Deref for LiveView {
    type Target = [AtomicU64];
    fn deref(&self) -> &Self::Target {
        unsafe { core::slice::from_raw_parts(self.1 as *const _, self.0.pages * PAGE_SIZE / 8) }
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

    /// If all that we may do is to read them.
    pub fn constant_registers(self, place: usize) -> Result<Registers, Error> {
        self.map(place, 2).map(|address| Registers(self, address))
    }
}

impl Drop for Registers {
    fn drop(&mut self) {
        let _ = page_call(8, self.0.slot, 0, 0);
    }
}

/// Give up a capability that we do not own.
pub fn give_up(slot: u64) -> Result<(), Error> {
    page_call(9, slot, 0, 0)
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

    /// The same for an endpoint that we own, with another badge on the copy. So whoever
    /// receives there can tell our clients apart.
    pub fn give_with_badge(self, gift: Gift, badge: u64, slot: u64) -> Result<(), Error> {
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 12u64, in("x4") gift.slot + 1, in("x5") gift.rights | 16,
                 in("x2") badge, in("x6") slot + 1, inout("x0") self.0 => result,
                 options(nostack));
        }
        check(result)
    }

    /// Does it not run, nor wait for anything? This empties its last slot, so it cannot
    /// signal its end any more after that.
    pub fn has_ended(self) -> bool {
        self.drop_slot(LAST_WORDS) != Err(Error::NoCapability)
    }

    /// Empty one of its slots. It may not own what is there.
    pub fn drop_slot(self, slot: u64) -> Result<(), Error> {
        page_call_for(self.0 + 1, 9, slot, 0, 0)
    }

    /// The memory in this slot is not visible to it any more.
    pub fn unmap(self, slot: u64) -> Result<(), Error> { page_call_for(self.0 + 1, 8, slot, 0, 0) }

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

    /// Let it into our address space: then it sees all our memory. It must not have any slots
    /// yet.
    pub fn join_us(self) -> Result<(), Error> {
        page_call_for(0, 26, self.0, 0, 0)
    }

    /// The same, into the address space of another thread that we control.
    pub fn join(self, other: Thread) -> Result<(), Error> {
        page_call_for(other.0 + 1, 26, self.0, 0, 0)
    }

    /// Send it back to the address space that was made for it.
    pub fn go_back(self) -> Result<(), Error> {
        page_call_for(self.0 + 1, 26, self.0, 0, 0)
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

/// How many pages `Thread::load` needs for this image, at most, or `None` if it makes no
/// sense: then it is no program.
pub fn pages_for(image: &[u8]) -> Option<usize> {
    let word = |i: usize| {
        let bytes = image.get(8 * i..8 * i + 8)?;
        Some(u64::from_le_bytes(bytes.try_into().ok()?) as usize)
    };
    let [entry, text, rodata, data, bottom, top, file] =
        [word(0)?, word(1)?, word(2)?, word(3)?, word(4)?, word(5)?, word(6)?];
    let is_good = WINDOW <= entry && entry < text && text <= rodata && rodata <= data
        && data < bottom && bottom < top && top < WINDOW + PLACES * PAGE_SIZE
        && WINDOW <= file && file <= data && image.len() <= data - WINDOW
        && [text, rodata, data, bottom, top].iter().all(|a| a % PAGE_SIZE == 0);
    if !is_good {
        return None;
    }
    let parts = [(WINDOW, text), (text, rodata), (rodata, data), (bottom, top)];
    // Two page tables at the top, and one page because `load` always leaves some.
    Some(3 + parts.iter().map(|(start, end)| {
        let pages = (end - start) / PAGE_SIZE;
        // Large pages may need a gap before them.
        pages + tables_for(pages) + if pages >= LARGE { LARGE } else { 0 }
    }).sum::<usize>())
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
        if session::is_piped() {
            // If nobody reads what we write, then there is no reason to go on.
            return if session::write(s.as_bytes()) { Ok(()) } else { exit() };
        }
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
    if session::is_piped() { return; }
    // The server receives nothing else while it prints, so sending twice means
    // that our text is out when we continue.
    let _ = CONSOLE.send(0);
    let _ = CONSOLE.send(0);
}

/// For the shell: the program with this badge gets the keys now, so it shares lines with us.
pub fn share_lines_with(badge: u64) {
    let _ = Sender(0).send(0xff << 56 | badge);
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
    restart::after_panic()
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

/// The disk, for the one program that may use it as a whole: the file server.
///
/// There are two buffers, which the disk and the client see at the same time: the disk
/// writes into one and reads from the other. So nothing has to be copied in between.
pub struct Disk {
    driver: Sender,
    reply: Receiver,
    pub sectors: u64,
    input: LiveView,
    output: LiveView,
}

/// What the client asks the driver. The kind is in the upper 4 bits. For transfers, the
/// next 12 bits say how many sectors, and the others which is the first.
pub mod disk_request {
    pub const SIZE: u64 = 0;
    pub const INPUT_BUFFER: u64 = 1;
    pub const OUTPUT_BUFFER: u64 = 2;
    pub const READ: u64 = 3;
    pub const WRITE: u64 = 4;
    /// Make sure that everything that was written survives when the power goes off.
    pub const FLUSH: u64 = 5;
    /// The answer if something went wrong. Otherwise, it is 0, or the size.
    pub const FAILED: u64 = u64::MAX;
}

/// How much memory a table of handles needs.
pub const TABLE_PAGES: usize = 640;

/// Room for a table with `count` of these, all like this one. The memory stays mapped at `place` for ever.
pub fn table_in<T: Copy>(memory: Memory, place: usize, count: usize, like: T) -> Result<&'static mut [T], Error> {
    assert!(count.checked_mul(size_of::<T>()).is_some_and(|n| n <= memory.pages * PAGE_SIZE) && align_of::<T>() <= PAGE_SIZE);
    let mut view = memory.write(place)?;
    let place = view.as_mut_ptr().cast::<T>();
    core::mem::forget(view);
    Ok(unsafe {
        (0..count).for_each(|i| place.add(i).write(like));
        core::slice::from_raw_parts_mut(place, count)
    })
}

/// How large each of the two buffers is.
pub const DISK_BUFFER_PAGES: usize = 64;

impl Disk {
    /// Meet the driver. We get the buffers in these two slots, and map them at `place` and
    /// behind.
    pub fn connect(driver: Sender, reply: Receiver, slots: [u64; 2], place: usize)
        -> Result<Disk, Error>
    {
        let sectors = driver.call(disk_request::SIZE << 60, reply)?;
        if sectors == disk_request::FAILED {
            return Err(Error::NoCapability);
        }
        let buffer = |i: usize, kind: u64| {
            let memory = Memory { slot: slots[i], pages: DISK_BUFFER_PAGES, first: 0 };
            let see = || memory.live(place + i * DISK_BUFFER_PAGES, i == 1);
            // After a restart, we still have them, and the driver could not lend them twice.
            if let (true, Ok(view)) = (restart::has_happened(), see()) { return Ok(view); }
            driver.call_into(kind << 60, reply, slots[i])?;
            see()
        };
        let input = buffer(0, disk_request::INPUT_BUFFER)?;
        let output = buffer(1, disk_request::OUTPUT_BUFFER)?;
        Ok(Disk { driver, reply, sectors, input, output })
    }

    /// Send this to the driver: see `disk_request`.
    pub fn request(&mut self, message: u64) -> u64 { self.driver.call(message, self.reply).unwrap_or(disk_request::FAILED) }

    /// Copy the beginning of what the disk has written.
    pub fn get(&self, to: &mut [u8]) {
        for (bytes, word) in to.chunks_mut(8).zip(self.input.iter()) {
            bytes.copy_from_slice(&word.load(Relaxed).to_le_bytes()[..bytes.len()]);
        }
    }

    /// Put this at the beginning of what the disk reads. These have to be whole sectors.
    pub fn put(&mut self, data: &[u8]) {
        for (bytes, word) in data.chunks_exact(8).zip(self.output.iter()) {
            word.store(u64::from_le_bytes(bytes.try_into().unwrap()), Relaxed);
        }
    }

    fn ask(&mut self, kind: u64, first: u64, sectors: usize) -> bool {
        first < 1 << 48 && self.request(kind << 60 | (sectors as u64) << 48 | first) == 0
    }

    const MOST: usize = DISK_BUFFER_PAGES * PAGE_SIZE;

    /// Read whole sectors. Returns whether that worked.
    pub fn read(&mut self, mut first: u64, buffer: &mut [u8]) -> bool {
        for part in buffer.chunks_mut(Self::MOST) {
            let sectors = part.len() / fat::SECTOR;
            if !self.ask(disk_request::READ, first, sectors) {
                return false;
            }
            self.get(part);
            first += sectors as u64;
        }
        true
    }

    /// Write whole sectors.
    pub fn write(&mut self, mut first: u64, buffer: &[u8]) -> bool {
        for part in buffer.chunks(Self::MOST) {
            self.put(part);
            let sectors = part.len() / fat::SECTOR;
            if !self.ask(disk_request::WRITE, first, sectors) {
                return false;
            }
            first += sectors as u64;
        }
        true
    }

    pub fn flush(&mut self) -> bool {
        self.ask(disk_request::FLUSH, 0, 0)
    }
}

/// Files on the disk, through the file server.
///
/// We only see one folder and what is in it, or a single file, whose path is then empty. Which
/// one depends on the capability that somebody has given us: see `narrow`. There is no way
/// to name anything else.
///
/// The server lends us a buffer. We write our request there, and lose access to it when we
/// call the server. Its answer comes with the buffer, and with what we asked for in it.
pub struct Files {
    server: Sender,
    reply: Receiver,
    buffer: Memory,
    place: usize,
}

/// What a client writes into the buffer, in units of 8 bytes: what it wants, two numbers, the
/// length of the path, and then the path.
pub mod file_request {
    /// Values of the message itself.
    pub const CONNECT: u64 = 0;
    pub const REQUEST: u64 = 1;
    /// Get the capability for the handle that we have just made with `NARROW`.
    pub const COLLECT: u64 = 2;

    /// Is it a directory (1) or not (0)? The buffer has the size then.
    pub const LOOK: u64 = 0;
    /// From this offset, at most so many bytes. Answers with how many there were.
    pub const READ: u64 = 1;
    /// What is in a directory: if the first number is 1, then after a certain name, which comes
    /// right after the path. The second number is its length. Answers with how many of them are in
    /// the buffer. For each, there is the kind, with 1 byte, the length of its name, with 2, a
    /// spare one, its size, with 8, and its name.
    pub const LIST: u64 = 2;

    /// Start a new file, which is not in any folder yet. Each client can have one.
    pub const BEGIN: u64 = 3;
    /// Add so many bytes to it. They are in the place of the path.
    pub const APPEND: u64 = 4;
    /// Give it this path. If there is such a file already, then the new one replaces it, at
    /// once: even if the power goes off, one of them is there.
    pub const COMMIT: u64 = 5;
    pub const REMOVE: u64 = 6;
    pub const MAKE_FOLDER: u64 = 7;
    /// Make a handle for somebody else that allows less than ours: only what is at this path
    /// and below. The first number is 1 if they may change something there, or 2 if they may make
    /// others from it, or 3 for both. Answers its number.
    pub const NARROW: u64 = 8;
    /// End the handle with this number, and all that were made from it. It has to come from
    /// ours.
    pub const WITHDRAW: u64 = 9;
    /// Give this another place, with everything in it, at once. The new path comes after the old one, and the second number
    /// is its length. There must be nothing yet. Only our own file system can do this.
    pub const MOVE: u64 = 10;

    /// Larger answers are errors: this and the numbers in `FileError`.
    pub const FAILED: u64 = 1 << 63;
    pub const PATH_AT: usize = 32;
    pub const LONGEST_PATH: usize = 1024;
}

pub const FILE_BUFFER_PAGES: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileError {
    /// The disk failed, or what is on it makes no sense.
    Disk = 1,
    NotFound = 2,
    /// A directory where a file has to be, or the other way round.
    WrongKind = 3,
    /// We asked for something that makes no sense.
    BadRequest = 4,
    /// There is no file server, or no disk.
    NoServer = 5,
    Full = 6,
    BadName = 7,
    /// We may not do this here, or have no access to this at all.
    NotAllowed = 8,
    /// There are too many clients or handles.
    TooMany = 9,
    /// The server had to start again, and has forgotten us. Perhaps it has done what we asked for, or perhaps not.
    Restarted = 10,
}

impl FileError {
    pub fn from_number(n: u64) -> FileError {
        match n.wrapping_sub(file_request::FAILED) {
            2 => FileError::NotFound,
            3 => FileError::WrongKind,
            5 => FileError::NoServer,
            4 => FileError::BadRequest,
            6 => FileError::Full,
            7 => FileError::BadName,
            8 => FileError::NotAllowed,
            9 => FileError::TooMany,
            10 => FileError::Restarted,
            _ => FileError::Disk,
        }
    }
}

impl fmt::Display for FileError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            FileError::Disk => "the disk cannot be read",
            FileError::NotFound => "there is no such file",
            FileError::WrongKind => "this is not the right kind of file",
            FileError::BadRequest => "the file server does not understand this",
            FileError::NoServer => "there is no disk",
            FileError::Full => "the disk is full",
            FileError::BadName => "this name is not allowed",
            FileError::NotAllowed => "this is not allowed",
            FileError::TooMany => "too many programs use files",
            FileError::Restarted => "the file server had to start again: please try again",
        })
    }
}

impl Files {
    /// Meet the server. Our buffer will be in this slot, and visible at `place`.
    pub fn connect(server: Sender, reply: Receiver, slot: u64, place: usize)
        -> Result<Files, FileError>
    {
        let buffer = Memory { slot, pages: FILE_BUFFER_PAGES, first: 0 };
        match server.call_into(file_request::CONNECT, reply, slot) {
            Ok(m) if m.value == 0 && m.gift => Ok(Files { server, reply, buffer, place }),
            Ok(m) => Err(FileError::from_number(m.value)),
            // We have no capability to talk to the server.
            Err(Error::NoCapability) => Err(FileError::NotAllowed),
            Err(_) => Err(FileError::NoServer),
        }
    }

    /// Make a capability for somebody else, in our slot `into`: for the folder or file at this
    /// path, seen from ours. They may change something there only if `may_change`, and if we
    /// may. The same for `may_share`: only then can they make others from it in this way.
    /// Returns a number for `withdraw`.
    pub fn narrow(&mut self, path: &str, may_change: bool, may_share: bool, into: u64) -> Result<u64, FileError> {
        let rights = may_change as u64 | (may_share as u64) << 1;
        let number = self.ask(file_request::NARROW, rights, 0, path)?;
        match self.server.call_into(file_request::COLLECT, self.reply, into) {
            Ok(m) if m.value == 0 && m.gift => Ok(number),
            Ok(m) => Err(FileError::from_number(m.value)),
            Err(_) => Err(FileError::NoServer),
        }
    }

    /// Nobody can use this any more, nor anything that was made from it.
    pub fn withdraw(&mut self, number: u64) -> Result<(), FileError> {
        self.ask(file_request::WITHDRAW, number, 0, "").map(|_| ())
    }

    fn ask(&mut self, what: u64, a: u64, b: u64, path: &str) -> Result<u64, FileError> {
        if path.len() > file_request::LONGEST_PATH {
            return Err(FileError::NotFound);
        }
        self.ask_with(what, a, b, path.as_bytes())
    }

    fn ask_with(&mut self, what: u64, a: u64, b: u64, path: &[u8]) -> Result<u64, FileError> {
        self.ask_for(what, a, b, path.len(), path)
    }

    /// The path has this length, and more can come after it.
    fn ask_for(&mut self, what: u64, a: u64, b: u64, length: usize, path: &[u8]) -> Result<u64, FileError> {
        use file_request::*;
        if let Some(answer) = self.try_to_ask(what, a, b, length, path)? { return Ok(answer); }
        // It has started again, and does not know us any more. If our right still means something there, then we go on. (Most
        // do not: it only knows the first one, for everything.) But our new file is lost.
        *self = Files::connect(self.server, self.reply, self.buffer.slot, self.place)
            .map_err(|e| if e == FileError::Disk { e } else { FileError::Restarted })?;
        if what == APPEND || what == COMMIT { return Err(FileError::Restarted); }
        self.try_to_ask(what, a, b, length, path)?.ok_or(FileError::Restarted)
    }

    /// This is `None` if the server has done nothing, because it does not know us.
    fn try_to_ask(&mut self, what: u64, a: u64, b: u64, length: usize, path: &[u8]) -> Result<Option<u64>, FileError> {
        use file_request::*;
        {
            let mut view = self.buffer.write(self.place).map_err(|_| FileError::NoServer)?;
            for (i, word) in [what, a, b, length as u64].into_iter().enumerate() {
                view[8 * i..][..8].copy_from_slice(&word.to_le_bytes());
            }
            view[PATH_AT..][..path.len()].copy_from_slice(path);
        }
        match self.server.call_into(REQUEST, self.reply, self.buffer.slot) {
            // Every answer brings our buffer, if we have one.
            Ok(m) if !m.gift && matches!(FileError::from_number(m.value), FileError::BadRequest | FileError::NotAllowed) => Ok(None),
            Ok(m) if m.value < FAILED => Ok(Some(m.value)),
            Ok(m) => Err(FileError::from_number(m.value)),
            Err(_) => Err(FileError::NoServer),
        }
    }

    fn view(&self) -> Result<ReadView, FileError> {
        self.buffer.read(self.place).map_err(|_| FileError::NoServer)
    }

    /// The size of a file, or `None` for a directory.
    pub fn size(&mut self, path: &str) -> Result<Option<usize>, FileError> {
        if self.ask(file_request::LOOK, 0, 0, path)? != 0 {
            return Ok(None);
        }
        Ok(Some(u64::from_le_bytes(self.view()?[..8].try_into().unwrap()) as usize))
    }

    /// Read from this place in a file on. Returns how much there was, which is less than the
    /// buffer has room for only at the end of the file.
    pub fn read(&mut self, path: &str, offset: usize, buffer: &mut [u8]) -> Result<usize, FileError> {
        let mut done = 0;
        for part in buffer.chunks_mut(FILE_BUFFER_PAGES * PAGE_SIZE) {
            let wanted = part.len();
            let n = self.ask(file_request::READ, (offset + done) as u64, wanted as u64, path)?;
            let n = (n as usize).min(wanted);
            part[..n].copy_from_slice(&self.view()?[..n]);
            done += n;
            if n < wanted {
                break;
            }
        }
        Ok(done)
    }

    /// Start a new file. Then come any number of `append`, and at last `commit`: before that,
    /// nobody sees anything of it.
    pub fn begin(&mut self) -> Result<(), FileError> {
        self.ask(file_request::BEGIN, 0, 0, "").map(|_| ())
    }

    pub fn append(&mut self, data: &[u8]) -> Result<(), FileError> {
        for part in data.chunks(FILE_BUFFER_PAGES * PAGE_SIZE - file_request::PATH_AT) {
            self.ask_with(file_request::APPEND, 0, 0, part)?;
        }
        Ok(())
    }

    /// Give the new file its name, in place of any older file.
    pub fn commit(&mut self, path: &str) -> Result<(), FileError> {
        self.ask(file_request::COMMIT, 0, 0, path).map(|_| ())
    }

    pub fn write(&mut self, path: &str, data: &[u8]) -> Result<(), FileError> {
        self.begin()?;
        self.append(data)?;
        self.commit(path)
    }

    /// Delete a file or an empty folder.
    pub fn remove(&mut self, path: &str) -> Result<(), FileError> {
        self.ask(file_request::REMOVE, 0, 0, path).map(|_| ())
    }

    /// Give a file or a folder another name or place, with everything in it. Nothing may be there yet. The server
    /// for the second disk does not know this.
    pub fn move_to(&mut self, path: &str, to: &str) -> Result<(), FileError> {
        let mut both = [0; 2 * file_request::LONGEST_PATH];
        let all = path.len() + to.len();
        if path.len().max(to.len()) > file_request::LONGEST_PATH { return Err(FileError::BadName); }
        both[..path.len()].copy_from_slice(path.as_bytes());
        both[path.len()..all].copy_from_slice(to.as_bytes());
        self.ask_for(file_request::MOVE, 0, to.len() as u64, path.len(), &both[..all]).map(|_| ())
    }

    pub fn make_folder(&mut self, path: &str) -> Result<(), FileError> {
        self.ask(file_request::MAKE_FOLDER, 0, 0, path).map(|_| ())
    }

    /// Call `f` with everything in a directory: its name, and its size, or `None` if it is a
    /// directory too.
    pub fn list(&mut self, path: &str, mut f: impl FnMut(&str, Option<usize>)) -> Result<(), FileError> {
        // The path, and then the last name that we have seen.
        let mut both = [0; 2 * file_request::LONGEST_PATH];
        let length = path.len();
        both.get_mut(..length).ok_or(FileError::NotFound)?.copy_from_slice(path.as_bytes());
        let mut last = None;
        loop {
            let end = length + last.unwrap_or(0);
            let n = self.ask_for(file_request::LIST, last.is_some() as u64, last.unwrap_or(0) as u64, length, &both[..end])?;
            if n == 0 {
                return Ok(());
            }
            let view = self.view()?;
            let mut rest = &view[..];
            for _ in 0..n {
                let (head, after) = rest.split_first_chunk::<12>().ok_or(FileError::Disk)?;
                let is_directory = &head[0];
                let count = u16::from_le_bytes([head[1], head[2]]) as usize;
                let (name, after) = after.split_at_checked(count).ok_or(FileError::Disk)?;
                let size = u64::from_le_bytes(head[4..].try_into().unwrap()) as usize;
                both.get_mut(length..length + count).ok_or(FileError::Disk)?.copy_from_slice(name);
                last = Some(count);
                f(core::str::from_utf8(name).unwrap_or("?"), (*is_directory == 0).then_some(size));
                rest = after;
            }
        }
    }
}

/// Time, through the clock server. All times are in nanoseconds.
#[derive(Clone, Copy)]
pub struct Clock {
    pub server: Sender,
    pub reply: Receiver,
}

/// From the launcher, which has badge 1 there, plus somebody's badge: they are gone, and so are their alarms.
pub const CLOCK_FORGET: u64 = 0xfe << 56;
/// What a client tells the clock server: one of these, or how long to wait.
pub const CLOCK_NOW: u64 = 1 << 63;
pub const CLOCK_DATE: u64 = CLOCK_NOW + 1;
/// Added to how long to wait: the last such alarm of this client does not count any more.
pub const CLOCK_ONLY: u64 = 1 << 62;

impl Clock {
    /// How long the machine has been running.
    pub fn now(self) -> Result<u64, Error> {
        self.ask(CLOCK_NOW)
    }

    /// If the server only had to start again, then it has an answer the next time.
    fn ask(self, question: u64) -> Result<u64, Error> {
        let ask = || self.server.call(question, self.reply);
        ask().or_else(|_| ask()).or_else(|_| ask())
    }

    /// The date and time, in seconds since the beginning of 1970, in UTC. This fails if the
    /// machine does not know.
    pub fn date(self) -> Result<u64, Error> {
        self.ask(CLOCK_DATE)
    }

    /// Wait for at least so long.
    pub fn sleep(self, time: u64) -> Result<(), Error> {
        match self.server.call(time.min(CLOCK_ONLY - 1), self.reply) {
            // It always wakes us with a signal.
            Ok(_) | Err(Error::NoAnswer) => Ok(()),
            Err(e) => Err(e),
        }
    }

    /// Have the clock server signal this endpoint of ours after some time. So one can wait
    /// for a message there, but not for ever: the news that comes instead has our badge.
    pub fn alarm(self, endpoint: Receiver, time: u64) -> Result<(), Error> {
        let gift = Gift { slot: endpoint.0, rights: SEND };
        self.server.send_with(time.min(CLOCK_ONLY - 1), gift)
    }

    /// The same, in place of the last alarm that we have set in this way. So there is never more than one. Set it again
    /// after every signal: if the clock had to start again, it can come too early.
    pub fn only_alarm(self, endpoint: Receiver, time: u64) -> Result<(), Error> {
        let gift = Gift { slot: endpoint.0, rights: SEND };
        self.server.send_with(CLOCK_ONLY | time.min(CLOCK_ONLY - 1), gift)
    }
}

/// As the slot for what comes with a message: we take nothing.
pub const NOWHERE: Sender = Sender(u64::MAX);

/// A server that we cannot rely on: perhaps it has crashed, and will never answer. The kernel tells us so, and until then
/// we ask again if no answer comes, however long that takes: the machine may be very busy. It has to do the same when it gets a question twice, and to answer with the
/// question itself, so that we know which one it means, or with `u64::MAX`.
pub struct Doubtful {
    pub server: Sender,
    /// An endpoint only for this: its answers come there, and alarms, and a signal with the badge `END` when it ends.
    pub reply: Receiver,
    pub clock: Clock,
    pub is_lost: bool,
}

impl Doubtful {
    const AGAIN: u64 = 5_000_000;
    /// As in kernel/src/programs.rs.
    const END: u64 = 5;

    /// Has it done that?
    pub fn ask(&mut self, question: u64) -> bool {
        if self.is_lost { return false; }
        loop {
            // This has to be there before, as the answer can come at once.
            let _ = self.clock.only_alarm(self.reply, Self::AGAIN);
            // Ask, if it waits for questions, and wait for the answer: in one step, or the answer could come in between,
            // and get lost. (It sometimes does, if something more important happens then.)
            let gift = Gift { slot: self.reply.0, rights: SEND };
            let answer = self.reply.answer_with(self.server, question, Some(gift), NOWHERE);
            match answer {
                Ok(m) if m.badge != NEWS && m.value == question => return true,
                Ok(m) if m.badge != NEWS && m.value == u64::MAX => return false,
                Ok(m) if m.badge == NEWS && m.value & 1 << Self::END != 0 => break,
                Ok(_) => {}
                Err(_) => break,
            }
        }
        self.is_lost = true;
        println!("the server for names has crashed: programs can no longer connect to others");
        false
    }
}

/// Random numbers that nobody can guess, through the server for them.
#[derive(Clone, Copy)]
pub struct Randomness {
    pub server: Sender,
    pub reply: Receiver,
}

impl Randomness {
    /// This fails if the machine has no source of randomness.
    pub fn next(self) -> Result<u64, Error> {
        let ask = || self.server.call(0, self.reply);
        // If the server only had to start again, then it has an answer the next time. Nobody should use something worse
        // because of that.
        ask().or_else(|_| ask()).or_else(|_| ask())
    }

    /// As many of them as one likes, without asking again.
    pub fn generator(self) -> Result<random::Random, Error> {
        let mut seed = [0; 8];
        for pair in seed.chunks_exact_mut(2) {
            let n = self.next()?;
            (pair[0], pair[1]) = (n as u32, (n >> 32) as u32);
        }
        Ok(random::Random::new(seed))
    }
}

/// Other threads in our address space that work for us, each on a stack of its own.
pub struct Team {
    threads: Threads,
    slots: Slots,
    /// The first member's stack. The others are in the slots from `first_slot` on, and behind
    /// them are two more that we use now and then.
    stack: Memory,
    first_slot: u64,
    place: usize,
    /// Members signal here when they end. It must not be used for anything else.
    ends: Receiver,
    priority: u64,
}

/// How much memory each member of a team has for its stack. Between them, there is always a
/// page with nothing, so that overflowing a stack faults instead of damaging another.
pub const STACK_PAGES: usize = 16;

global_asm!(
    // x0 points to a `Job`, which begins with these two.
    ".global team_member_start",
    "team_member_start:",
    "ldp x9, x1, [x0]",
    "mov sp, x9",
    "blr x1",
    "mov x7, #16", // EXIT
    "svc #0",
);

/// What a new member finds at the top of its stack.
#[repr(C)]
struct Job<F> {
    stack: u64,
    run: unsafe extern "C" fn(*const Job<F>),
    number: usize,
    work: *const F,
    is_done: AtomicU64,
}

unsafe extern "C" fn run_job<F: Fn(usize)>(job: *const Job<F>) {
    let job = unsafe { &*job };
    unsafe { (*job.work)(job.number) };
    job.is_done.store(1, SeqCst);
}

/// The largest `Job`. It does not depend on `F`, which it only points to.
const JOB_SIZE: usize = 64;

/// It is at the top of the stack that begins at this place.
fn job_at<F>(place: usize) -> *mut Job<F> {
    const { assert!(core::mem::size_of::<Job<F>>() <= JOB_SIZE) };
    (WINDOW + (place + STACK_PAGES) * PAGE_SIZE - JOB_SIZE) as *mut Job<F>
}

impl<F: Fn(usize) + Sync> Job<F> {
    /// # Safety
    /// There has to be a stack, which nobody uses, and `work` must exist until they end.
    unsafe fn write(job: *mut Job<F>, number: usize, work: &F) {
        job.write(Job {
            stack: job as u64, run: run_job::<F>, number, work, is_done: AtomicU64::new(0),
        });
    }

    /// # Safety
    /// `write` must have been there before.
    unsafe fn is_done(job: *const Job<F>) -> bool {
        (*job).is_done.load(SeqCst) == 1
    }
}

impl Team {
    /// We need `STACK_PAGES` of memory for each of the threads, more than 16 `slots` for each,
    /// one more free slot of our own than there are threads, from `first_slot` on, and room in our address space
    /// from `place` on, `STACK_PAGES + 1` for each.
    pub fn new(threads: Threads, slots: Slots, stacks: Memory, first_slot: u64, place: usize,
        ends: Receiver, priority: u64) -> Result<Team, Error>
    {
        let size = threads.count;
        if size == 0 || stacks.pages != size * STACK_PAGES || slots.count <= size * SLOTS as usize {
            return Err(Error::InUse);
        }
        let mut team = Team { threads, slots, stack: stacks, first_slot, place, ends, priority };
        let mut rest = stacks;
        for i in 0..size - 1 {
            let (one, others) = rest.split(STACK_PAGES, first_slot + i as u64)?;
            if i == 0 {
                team.stack = one;
            }
            rest = others;
        }
        for i in 0..size {
            team.stack_of(i).map(team.place_of(i), 1)?;
        }
        Ok(team)
    }

    pub fn size(&self) -> usize {
        self.threads.count
    }

    fn stack_of(&self, i: usize) -> Memory {
        match i {
            0 => self.stack,
            _ => Memory {
                slot: self.first_slot + i as u64 - 1, pages: STACK_PAGES,
                first: self.stack.first + i * STACK_PAGES,
            },
        }
    }

    fn place_of(&self, i: usize) -> usize {
        self.place + i * (STACK_PAGES + 1) + 1
    }

    fn job<F>(&self, i: usize) -> *mut Job<F> {
        job_at(self.place_of(i))
    }

    /// Have every member do `work`, which gets the member's number, from 0. Returns when all
    /// have finished. So they can use our variables, by the usual rules of Rust: `Sync` means
    /// that several threads can use something at the same time.
    ///
    /// If a member fails, then so do we: what it was working on may be unfinished.
    pub fn run<F: Fn(usize) + Sync>(&mut self, work: F) -> Result<(), Error> {
        let mut started = 0;
        let mut result = Ok(());
        while started < self.size() && result.is_ok() {
            result = self.start_member(started, &work);
            started += 1;
        }
        // Whatever happens, nobody may still be running when `work` goes away.
        let mut failed = false;
        for i in 0..started {
            let thread = self.threads.get(i);
            // This works only when the thread has ended. When one ends, it signals, but that
            // does not say which one: so just try again.
            while result.is_ok() && !thread.has_ended() {
                result = self.ends.receive().map(|_| ());
            }
            thread.stop().expect("a member of the team that we cannot stop");
            let _ = thread.drop_slot(LAST_WORDS);
            failed |= !unsafe { Job::is_done(self.job::<F>(i)) };
            result = result.and(thread.unequip()).and(thread.go_back());
        }
        result?;
        assert!(!failed, "a member of the team has failed");
        Ok(())
    }

    fn start_member<F: Fn(usize) + Sync>(&mut self, i: usize, work: &F) -> Result<(), Error> {
        extern "C" {
            fn team_member_start();
        }
        let (thread, job) = (self.threads.get(i), self.job::<F>(i));
        unsafe { Job::write(job, i, work) };
        thread.join_us()?;
        self.equip_member(i)?;
        thread.give(Gift { slot: self.ends.0, rights: SEND }, LAST_WORDS)?;
        thread.start(team_member_start as *const () as u64, job as u64, self.priority)
    }

    /// Give member `i` its 16 slots: from the end, those behind them are for the members
    /// before it. The kernel only takes a whole piece, so cut it out, and join all again.
    fn equip_member(&mut self, i: usize) -> Result<(), Error> {
        let spare = self.first_slot + self.size() as u64 - 1;
        let behind = if i == 0 { None } else {
            Some(self.slots.take(i * SLOTS as usize, spare + 1)?)
        };
        let some = self.slots.take(SLOTS as usize, spare)?;
        let result = self.threads.get(i).equip(some);
        self.slots.put_back(some)?;
        if let Some(behind) = behind {
            self.slots.put_back(behind)?;
        }
        result
    }

    /// Give everything back: the memory in one piece again.
    pub fn dissolve(self) -> Result<Memory, Error> {
        for i in 0..self.size() {
            page_call(8, self.stack_of(i).slot, 0, 0)?;
        }
        let mut all = self.stack_of(self.size() - 1);
        for i in (0..self.size() - 1).rev() {
            all = self.stack_of(i).merge(all)?;
        }
        Ok(all)
    }
}

/// What the shell can ask of the launcher.
pub mod launcher;
pub mod restart;
pub mod gate;
pub mod names;
pub mod text;
pub mod line;
pub mod screen;

/// What programs from the disk can ask of the launcher, which starts them, and of the shell. It gives them slots
/// with some capabilities, and lends them more memory and threads on request. When a program
/// ends, the launcher takes everything back.
pub mod session {
    use super::*;
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::sync::atomic::{AtomicBool, Ordering};

    // What a program finds in its slots. (The console is in slot 0, and 11 to 15 are for the
    // program's own memory and its last words.)
    pub const CLOCK: Clock = Clock { server: Sender(1), reply: OWN };
    /// An endpoint of its own.
    pub const OWN: Receiver = Receiver(2);
    /// A folder of its own, where it may change everything.
    pub const FILE_SERVER: Sender = Sender(3);
    pub const LAUNCHER: Sender = Sender(4);
    pub const FILE_BUFFER: u64 = 5;
    pub const RANDOMNESS: Randomness = Randomness { server: Sender(6), reply: OWN };
    /// These are empty, for whatever the program likes: up to 9, and from 16 on.
    pub const FIRST_FREE: u64 = 7;
    /// The shell, for reading what the user types.
    pub const INPUT_SLOT: u64 = 10;
    pub const SHELL: Sender = Sender(INPUT_SLOT);
    /// How many slots it has.
    pub const ALL_SLOTS: u64 = 80;
    /// If one of the first arguments names a file, a folder, or something in the network, then
    /// the program may use that: the capabilities are here. The slots after these are for the buffers.
    pub const GIVEN: u64 = 48;
    pub const MOST_GIVEN: u64 = 16;

    // Requests have their kind in the upper 8 bits.
    /// More of a line that the user types. The answer has up to 7 characters, and in the
    /// upper 8 bits their number, and one of the flags below.
    pub const LINE: u64 = 1;
    /// A single key, at once.
    pub const KEY: u64 = 2;
    /// So many pages of memory. They come with the answer.
    pub const MEMORY: u64 = 3;
    /// Helpers begin at this address.
    pub const ENTRY: u64 = 4;
    /// Start a helper: another thread in our address space, with this argument. The answer
    /// is its number.
    pub const HELPER: u64 = 5;
    /// The answer comes when this helper has ended.
    pub const WAIT: u64 = 6;
    /// More of what comes after the program's name, from this character on.
    pub const ARGUMENTS: u64 = 7;
    /// To the shell: where does our text go? The answer is 1 if another program gets it, as in `A | B`.
    /// Otherwise, it goes to the console.
    pub const OUTPUT: u64 = 8;
    /// `WRITE + n`: these n bytes, at most 7. The answer comes when there is room for them, or `FAILED` when
    /// nobody wants them any more.
    pub const WRITE: u64 = 8;
    /// Up to 7 bytes, as soon as there are any. For keys or another program's output.
    pub const READ: u64 = 16;

    pub const FAILED: u64 = u64::MAX;
    pub const LAST_PART: u64 = 0x80 << 56;
    pub const END_OF_INPUT: u64 = 0x40 << 56;

    fn ask(kind: u64, value: u64) -> Result<u64, Error> {
        let server = if kind == LINE || kind == KEY || kind >= OUTPUT { SHELL } else { LAUNCHER };
        match server.call(kind << 56 | value, OWN)? {
            FAILED => Err(Error::InUse),
            answer => Ok(answer),
        }
    }

    /// Put the characters of an answer into the buffer. Returns how many there are now.
    fn add_part(buffer: &mut [u8], at: usize, answer: u64) -> usize {
        let count = ((answer >> 56 & 7) as usize).min(buffer.len() - at);
        buffer[at..at + count].copy_from_slice(&answer.to_le_bytes()[..count]);
        at + count
    }

    /// What the user types until Enter, or `None` if there is nothing more to come.
    pub fn read_line(buffer: &mut [u8]) -> Option<&str> {
        let mut length = 0;
        loop {
            let answer = ask(LINE, 0).ok()?;
            if answer & END_OF_INPUT != 0 {
                return None;
            }
            length = add_part(buffer, length, answer);
            if answer & LAST_PART != 0 {
                return Some(core::str::from_utf8(&buffer[..length]).unwrap_or(""));
            }
        }
    }

    /// Does our text go to another program?
    pub fn is_piped() -> bool {
        use core::sync::atomic::AtomicU8;
        static ANSWER: AtomicU8 = AtomicU8::new(0);
        // Programs that are there from the start are at lower addresses, and have no shell.
        if (is_piped as *const () as usize) < WINDOW { return false; }
        if ANSWER.load(Ordering::Relaxed) == 0 {
            ANSWER.store(if ask(OUTPUT, 0) == Ok(1) { 2 } else { 1 }, Ordering::Relaxed);
        }
        ANSWER.load(Ordering::Relaxed) == 2
    }

    /// Any bytes, to where our text goes. Returns whether somebody still wants them.
    pub fn write(bytes: &[u8]) -> bool {
        if !is_piped() { return false; }
        bytes.chunks(7).all(|part| {
            let mut word = [0; 8];
            word[..part.len()].copy_from_slice(part);
            ask(WRITE + part.len() as u64, u64::from_le_bytes(word)).is_ok()
        })
    }

    /// Any bytes, from the keyboard or another program. Returns how many: at least one, or 0 at the end.
    pub fn read(buffer: &mut [u8]) -> usize {
        let mut length = 0;
        while buffer.len() - length >= 7 {
            let Ok(answer) = ask(READ, 0) else { break };
            if answer & END_OF_INPUT != 0 { break; }
            let before = length;
            length = add_part(buffer, length, answer);
            // There was no more at the moment.
            if length - before < 7 { break; }
        }
        length
    }

    /// The next key, without waiting for Enter, and without showing it.
    pub fn read_key() -> Option<u8> {
        ask(KEY, 0).ok().filter(|a| a & END_OF_INPUT == 0).map(|a| a as u8)
    }

    /// What the user typed after the name of our program.
    pub fn arguments(buffer: &mut [u8]) -> &str {
        let mut length = 0;
        while let Ok(answer) = ask(ARGUMENTS, length as u64) {
            let before = length;
            length = add_part(buffer, length, answer);
            if answer & LAST_PART != 0 || length == before {
                break;
            }
        }
        core::str::from_utf8(&buffer[..length]).unwrap_or("")
    }

    /// Our own folder.
    pub fn files() -> Result<Files, FileError> {
        Files::connect(FILE_SERVER, OWN, FILE_BUFFER, 1 << 20)
    }

    /// The file or folder that the argument with this number names, from 0. We may only read
    /// it, unless there was a `+` before the name.
    pub fn given(argument: usize) -> Result<Files, FileError> {
        let i = argument as u64;
        if i >= MOST_GIVEN {
            return Err(FileError::NotAllowed);
        }
        let place = (1 << 20) + (4 + argument) * 32;
        Files::connect(Sender(GIVEN + i), OWN, GIVEN + MOST_GIVEN + i, place)
    }

    /// The connections that the argument with this number allows, from 0: to other computers,
    /// if it is like `https://HOST/PATH` or `HOST:PORT`, or from others, if it is like `:80`.
    pub fn given_network(argument: usize) -> Result<network::Network, network::NetError> {
        let i = argument as u64;
        if i >= MOST_GIVEN {
            return Err(network::NetError::NotAllowed);
        }
        let place = (1 << 20) + (4 + argument) * 32;
        network::Network::meet(Sender(GIVEN + i), OWN, GIVEN + MOST_GIVEN + i, place)
    }

    /// What such an argument means: a host, and a port. Nothing before the `:` means that
    /// others may connect to us.
    pub fn network_argument(word: &str) -> Option<(&str, u16)> {
        let web = [("http://", 80), ("https://", 443)];
        let web = web.iter().find_map(|(start, port)| Some((word.strip_prefix(start)?, *port)));
        let place = web.map_or(word, |(rest, _)| rest.split('/').next().unwrap());
        match place.rsplit_once(':') {
            Some((host, port)) if !host.contains([':', '/']) => {
                let port = port.parse().ok().filter(|p| *p != 0)?;
                (host != "" || web.is_none()).then_some((host, port))
            }
            None if place != "" => web.map(|(_, port)| (place, port)),
            _ => None,
        }
    }

    /// Borrow more memory, until we end. It comes into this slot.
    pub fn memory(pages: usize, slot: u64) -> Result<Memory, Error> {
        match LAUNCHER.call_into(MEMORY << 56 | pages as u64, OWN, slot)? {
            Message { value: FAILED, .. } => Err(Error::InUse),
            // The answer says which page is the first one, so we know where large ones fit.
            m => Ok(super::Memory { slot, pages, first: m.value as usize }),
        }
    }

    /// Memory for things whose sizes we do not know in advance, for Rust's `alloc`. A program
    /// that wants this says: `#[global_allocator] static HEAP: Heap = Heap::new(FIRST_SLOT, SLOTS);`
    ///
    /// It borrows memory from the launcher when it needs more, each time as much as it has already.
    /// So it needs few slots. All sizes are powers of 2, and there is a list of free pieces
    /// for each size, so everything takes the same few steps, however much there is.
    ///
    /// Helpers can use it too. But they have no capabilities, so only the first thread can borrow
    /// more: before it starts helpers, it should `reserve` what they will need.
    pub struct Heap {
        busy: AtomicBool,
        state: UnsafeCell<HeapState>,
        first_slot: u64,
        slots: u64,
    }

    struct HeapState {
        /// The first free piece of each size. In each piece is the address of the next one.
        free: [usize; 48],
        /// What has never been used: addresses.
        rest: usize,
        end: usize,
        /// How much there is, in pages, and where there is room for more.
        pages: usize,
        next: usize,
        used_slots: u64,
    }

    // Safe because only whoever has set `busy` looks inside.
    unsafe impl Sync for Heap {}

    /// Far away from everything else: pages from here on.
    const HEAP_AT: usize = 1 << 28;

    impl Heap {
        pub const fn new(first_slot: u64, slots: u64) -> Heap {
            let state = HeapState { free: [0; 48], rest: 0, end: 0, pages: 0, next: HEAP_AT, used_slots: 0 };
            Heap { busy: AtomicBool::new(false), state: UnsafeCell::new(state), first_slot, slots }
        }

        fn with<R>(&self, f: impl FnOnce(&mut HeapState) -> R) -> R {
            while self.busy.swap(true, Ordering::Acquire) {
                let _ = yield_now();
            }
            let result = f(unsafe { &mut *self.state.get() });
            self.busy.store(false, Ordering::Release);
            result
        }

        /// Which list, for pieces of at least this size and alignment. Large pieces begin with
        /// a page, and small ones at a multiple of their size.
        fn list(layout: Layout) -> Option<usize> {
            let size = layout.size().max(layout.align()).max(16).checked_next_power_of_two()?;
            let list = size.trailing_zeros() as usize;
            (list < 48 && layout.align() <= PAGE_SIZE).then_some(list)
        }

        /// Use this memory too, which stays mapped at `place` for ever. Programs that are there at
        /// boot can have a heap in this way, as they cannot borrow anything.
        pub fn give(&self, memory: super::Memory, place: usize) -> Result<(), Error> {
            let mut view = memory.write(memory.good_place(place))?;
            let start = view.as_mut_ptr() as usize;
            core::mem::forget(view);
            self.with(|s| {
                s.cut_rest();
                (s.rest, s.end) = (start, start + memory.pages * PAGE_SIZE);
            });
            Ok(())
        }

        /// Have at least so many bytes that nobody has used yet.
        pub fn reserve(&self, bytes: usize) -> Result<(), Error> {
            self.with(|s| {
                if bytes <= s.end - s.rest { Some(()) } else { self.grow(s, bytes) }
            })
            .ok_or(Error::InUse)
        }

        /// Get more memory: at least so many bytes, all together.
        fn grow(&self, s: &mut HeapState, needed: usize) -> Option<()> {
            let needed = needed.div_ceil(PAGE_SIZE);
            if s.used_slots == self.slots {
                return None;
            }
            // If there is not that much, then what we need may still be there.
            for pages in [needed.max(256).max(s.pages), needed] {
                let slot = self.first_slot + s.used_slots;
                let Ok(memory) = memory(pages, slot) else { continue };
                s.used_slots += 1;
                // Large pages do not fit everywhere. So this need not come right after the last.
                let place = memory.good_place(s.next);
                let mut view = memory.write(place).ok()?;
                s.next = place + pages;
                s.pages += pages;
                s.cut_rest();
                s.rest = view.as_mut_ptr() as usize;
                s.end = s.rest + pages * PAGE_SIZE;
                core::mem::forget(view);
                return Some(());
            }
            None
        }
    }

    impl HeapState {
        fn put(&mut self, piece: usize, list: usize) {
            unsafe { *(piece as *mut usize) = self.free[list] };
            self.free[list] = piece;
        }

        /// Make free pieces out of what has never been used, as large as possible.
        fn cut_rest(&mut self) {
            while self.rest + 16 <= self.end {
                let mut list = (self.end - self.rest).ilog2();
                // Small ones have to begin at a multiple of their size.
                if self.rest % PAGE_SIZE != 0 {
                    list = list.min(self.rest.trailing_zeros());
                }
                self.put(self.rest, list as usize);
                self.rest += 1 << list;
            }
        }
    }

    unsafe impl GlobalAlloc for Heap {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let Some(list) = Self::list(layout) else { return core::ptr::null_mut() };
            self.with(|s| {
                let piece = s.free[list];
                if piece != 0 {
                    s.free[list] = unsafe { *(piece as *const usize) };
                    return piece as *mut u8;
                }
                let size = 1 << list;
                loop {
                    let piece = s.rest.next_multiple_of(size.min(PAGE_SIZE));
                    if piece + size <= s.end {
                        s.rest = piece + size;
                        return piece as *mut u8;
                    }
                    if self.grow(s, size).is_none() {
                        return core::ptr::null_mut();
                    }
                }
            })
        }

        unsafe fn dealloc(&self, piece: *mut u8, layout: Layout) {
            let list = Self::list(layout).unwrap();
            self.with(|s| s.put(piece as usize, list))
        }
    }

    /// Do `work` on so many other threads at the same time. Each gets a number, from 0. When
    /// this returns, all have finished, so they can use our variables: see `Team`.
    ///
    /// This uses as many of our slots from `first_slot` on, and room in our address space from
    /// `place` on, `STACK_PAGES + 1` for each.
    pub struct Helpers {
        size: usize,
        place: usize,
    }

    impl Helpers {
        pub fn new(size: usize, first_slot: u64, place: usize) -> Result<Helpers, Error> {
            let helpers = Helpers { size, place };
            for i in 0..size {
                memory(STACK_PAGES, first_slot + i as u64)?.map(helpers.place_of(i), 1)?;
            }
            extern "C" {
                fn team_member_start();
            }
            ask(ENTRY, team_member_start as *const () as u64)?;
            Ok(helpers)
        }

        fn place_of(&self, i: usize) -> usize {
            self.place + i * (STACK_PAGES + 1) + 1
        }

        /// Start them, but do not wait. Fills in their numbers, and returns how many there are.
        fn start_all<F: Fn(usize) + Sync>(&mut self, work: &F, numbers: &mut [u64]) -> (usize, Result<(), Error>) {
            for i in 0..self.size {
                let job = job_at::<F>(self.place_of(i));
                unsafe { Job::write(job, i, work) };
                match ask(HELPER, job as u64) {
                    Ok(number) => numbers[i] = number,
                    Err(e) => return (i, Err(e)),
                }
            }
            (self.size, Ok(()))
        }

        /// The same as `run`, but they go on until our program ends. Returns how many there are.
        pub fn start<F: Fn(usize) + Sync>(mut self, work: &'static F) -> usize {
            self.start_all(work, &mut [0; ALL_SLOTS as usize]).0
        }

        pub fn run<F: Fn(usize) + Sync>(&mut self, work: F) -> Result<(), Error> {
            let mut numbers = [0; ALL_SLOTS as usize];
            let (started, result) = self.start_all(&work, &mut numbers);
            let mut failed = false;
            for i in 0..started {
                // If the launcher does not answer, then we cannot know whether it still runs.
                ask(WAIT, numbers[i]).expect("a helper that we cannot wait for");
                failed |= !unsafe { Job::is_done(job_at::<F>(self.place_of(i))) };
            }
            assert!(!failed, "a helper has failed");
            result
        }
    }
}

/// Connections to other computers, through a stack: a program that does TCP/IP for us alone, and that
/// can only go where we may. As with files, it lends us a buffer, which has our requests and its answers.
pub mod network {
    use super::*;

    // Values of messages:
    pub const MEET: u64 = 0;
    pub const REQUEST: u64 = 1;

    // What a stack finds in its slots, besides what all programs have: see stack.rs.
    /// It receives here, from its program, the gate, and the clock.
    pub const STACK_EVENTS: Receiver = Receiver(3);
    /// This signal comes from the launcher: the program has ended.
    pub const STACK_LEAVE: u64 = 1 << 1;
    pub const STACK_GATE: u64 = 5;
    pub const STACK_NAMES: u64 = 7;
    /// Its own memory, to lend to the program.
    /// Memory for its connections: so many pages for each. Its argument says for how many, and where it is.
    pub const STACK_ROOMS: u64 = 20;
    pub const ROOM_PAGES: usize = 20;
    pub const MOST_CONNECTIONS: usize = 256;
    pub const STACK_BUFFER: u64 = 8;

    // What a request asks for. Then come two numbers, with 8 bytes each.
    /// A port, and the length of the host's name, which comes after that. The answer is the
    /// number of the connection.
    pub const CONNECT: u64 = 0;
    /// Others can connect to this port.
    pub const LISTEN: u64 = 1;
    /// Wait until somebody has connected to this port: the number of the connection.
    pub const ACCEPT: u64 = 2;
    /// A connection, and how many bytes come after that. Answers how many it has taken.
    pub const SEND_DATA: u64 = 3;
    /// A connection, and how much there is room for. Waits until something has arrived. The
    /// answer is 0 when the other side has closed the connection.
    pub const RECEIVE_DATA: u64 = 4;
    pub const CLOSE: u64 = 5;
    /// Our address: 4 bytes.
    pub const ADDRESS: u64 = 6;
    pub const DATA_AT: usize = 24;

    /// Larger answers are errors: this and the numbers in `NetError`.
    pub const FAILED: u64 = 1 << 63;
    pub const BUFFER_PAGES: usize = 16;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum NetError {
        /// There is no network card, or nobody has given us an address yet.
        NoNetwork = 1,
        UnknownHost = 2,
        /// The other computer does not answer, or does not want us.
        Unreachable = 3,
        Closed = 4,
        /// There are too many connections already.
        TooMany = 5,
        BadRequest = 6,
        /// Nobody has given us the right to do this.
        NotAllowed = 7,
    }

    impl NetError {
        fn from_number(n: u64) -> NetError {
            match n.wrapping_sub(FAILED) {
                2 => NetError::UnknownHost,
                3 => NetError::Unreachable,
                4 => NetError::Closed,
                5 => NetError::TooMany,
                6 => NetError::BadRequest,
                7 => NetError::NotAllowed,
                _ => NetError::NoNetwork,
            }
        }
    }

    impl fmt::Display for NetError {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str(match self {
                NetError::NoNetwork => "there is no network",
                NetError::UnknownHost => "nobody knows this name",
                NetError::Unreachable => "the other computer does not accept this connection",
                NetError::Closed => "the connection is closed",
                NetError::TooMany => "there are too many connections",
                NetError::BadRequest => "the network does not understand this",
                NetError::NotAllowed => "this connection is not allowed",
            })
        }
    }

    pub struct Network {
        server: Sender,
        reply: Receiver,
        buffer: Memory,
        place: usize,
    }

    /// The number of a connection.
    #[derive(Clone, Copy, Debug)]
    pub struct Connection(u64);

    impl Network {
        /// Meet the server. Our buffer will be in this slot, and visible at `place`.
        pub fn meet(server: Sender, reply: Receiver, slot: u64, place: usize) -> Result<Network, NetError> {
            let buffer = Memory { slot, pages: BUFFER_PAGES, first: 0 };
            match server.call_into(MEET, reply, slot) {
                Ok(m) if m.value == 0 && m.gift => Ok(Network { server, reply, buffer, place }),
                Ok(m) => Err(NetError::from_number(m.value)),
                Err(Error::NoCapability) => Err(NetError::NotAllowed),
                Err(_) => Err(NetError::NoNetwork),
            }
        }

        fn ask(&mut self, what: u64, a: u64, b: u64, data: &[u8]) -> Result<usize, NetError> {
            {
                let mut view = self.buffer.write(self.place).map_err(|_| NetError::NoNetwork)?;
                for (i, word) in [what, a, b].into_iter().enumerate() {
                    view[8 * i..][..8].copy_from_slice(&word.to_le_bytes());
                }
                view[DATA_AT..][..data.len()].copy_from_slice(data);
            }
            match self.server.call_into(REQUEST, self.reply, self.buffer.slot) {
                Ok(m) if m.value < FAILED => Ok(m.value as usize),
                Ok(m) => Err(NetError::from_number(m.value)),
                Err(_) => Err(NetError::NoNetwork),
            }
        }

        /// Connect to a port of another computer, by its name or its address.
        pub fn connect(&mut self, host: &str, port: u16) -> Result<Connection, NetError> {
            if host.len() > 255 {
                return Err(NetError::UnknownHost);
            }
            let n = self.ask(CONNECT, port as u64, host.len() as u64, host.as_bytes())?;
            Ok(Connection(n as u64))
        }

        /// Let others connect to this port of ours. Nobody else can have it then.
        pub fn listen(&mut self, port: u16) -> Result<(), NetError> {
            self.ask(LISTEN, port as u64, 0, &[]).map(|_| ())
        }

        /// Wait until somebody does.
        pub fn accept(&mut self, port: u16) -> Result<Connection, NetError> {
            self.ask(ACCEPT, port as u64, 0, &[]).map(|n| Connection(n as u64))
        }

        pub fn send(&mut self, c: Connection, mut data: &[u8]) -> Result<(), NetError> {
            while !data.is_empty() {
                let n = data.len().min(BUFFER_PAGES * PAGE_SIZE - DATA_AT);
                let sent = self.ask(SEND_DATA, c.0, n as u64, &data[..n])?;
                data = &data[sent.min(n)..];
            }
            Ok(())
        }

        /// Wait for data. Returns how much there is, or 0 when the other side has finished.
        pub fn receive(&mut self, c: Connection, buffer: &mut [u8]) -> Result<usize, NetError> {
            let n = self.ask(RECEIVE_DATA, c.0, buffer.len() as u64, &[])?.min(buffer.len());
            let view = self.buffer.read(self.place).map_err(|_| NetError::NoNetwork)?;
            buffer[..n].copy_from_slice(&view[..n]);
            Ok(n)
        }

        /// We have nothing more to say. What we have sent still arrives.
        pub fn close(&mut self, c: Connection) -> Result<(), NetError> {
            self.ask(CLOSE, c.0, 0, &[]).map(|_| ())
        }

        pub fn address(&mut self) -> Result<[u8; 4], NetError> {
            self.ask(ADDRESS, 0, 0, &[])?;
            let view = self.buffer.read(self.place).map_err(|_| NetError::NoNetwork)?;
            Ok(view[..4].try_into().unwrap())
        }
    }
}
