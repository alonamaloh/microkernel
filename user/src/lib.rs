//! What all user programs share: how they start, system calls, and printing.
//! Nobody needs to trust this. A program that gets it wrong only hurts itself.
#![no_std]

use core::arch::{asm, global_asm};
use core::fmt;

const _: &[u8] = include_bytes!("../user.ld"); // rebuild when it changes

// The image starts with a header that tells the kernel where each part ends
// (see user.ld, and kernel/src/image.rs, which reads it). We start without a
// stack, so setting one up comes first.
global_asm!(
    ".section .header, \"ax\"",
    ".quad _start, __text_end, __rodata_end, __data_end, __stack_bottom, __stack_top",
    // Without something here, the linker would leave the stack out of the image.
    ".section .stack_end, \"aw\"",
    ".quad 0",
    ".text",
    ".global _start",
    "_start:",
    "adrp x0, __stack_top",
    "add  x0, x0, :lo12:__stack_top",
    "mov  sp, x0",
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
        _ => Err(Error::BadCall),
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Message {
    pub value: u64,
    /// Identifies the sender. The kernel fills it in, so nobody can lie.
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

/// A capability for a page of memory. The kernel applies the rules that Rust has
/// for references: one can write, or any number can read. So the views below
/// are as safe as other references, even though the page is shared.
#[derive(Clone, Copy)]
pub struct Page(pub u64);

pub const PAGE_SIZE: usize = 4096;
/// The kernel lets us map pages from here on, at `PLACES` consecutive places.
const WINDOW: usize = 0x20_0000;
pub const PLACES: usize = 512;

/// A page we can read, and nobody can change. Goes away with this value.
pub struct ReadView(Page, usize);
/// A page we can write, and nobody else can see. Goes away with this value.
pub struct WriteView(Page, usize);

impl Page {
    fn map(self, place: usize, expect: u64) -> Result<usize, Error> {
        assert!(place < PLACES);
        let address = WINDOW + place * PAGE_SIZE;
        page_call(7, self.0, address as u64, expect)?;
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
        Gift { slot: self.0, rights: RECEIVE }
    }

    /// Lend the page. In the meantime, we cannot use it at all.
    pub fn lend_to_write(self) -> Gift {
        Gift { slot: self.0, rights: SEND | RECEIVE }
    }

    /// Give the page away. If we own it, then the receiver will.
    pub fn move_away(self) -> Gift {
        Gift { slot: self.0, rights: MOVE }
    }

    /// Return a page that we borrowed.
    pub fn give_up(self) -> Result<(), Error> {
        page_call(9, self.0, 0, 0)
    }

    /// Take back a page that we own. If somebody still has it, then this fails,
    /// or with `force`, they lose it.
    pub fn take_back(self, force: bool) -> Result<(), Error> {
        page_call(10, self.0, 0, force as u64)
    }
}

/// These calls all use their registers in the same way.
fn page_call(number: u64, slot: u64, address: u64, options: u64) -> Result<(), Error> {
    let result: u64;
    unsafe {
        asm!("svc #0", in("x7") number, in("x1") address, in("x5") options,
             inout("x0") slot => result, options(nostack));
    }
    check(result)
}

impl core::ops::Deref for ReadView {
    type Target = [u8; PAGE_SIZE];
    fn deref(&self) -> &[u8; PAGE_SIZE] {
        unsafe { &*(self.1 as *const _) }
    }
}
impl core::ops::Deref for WriteView {
    type Target = [u8; PAGE_SIZE];
    fn deref(&self) -> &[u8; PAGE_SIZE] {
        unsafe { &*(self.1 as *const _) }
    }
}
impl core::ops::DerefMut for WriteView {
    fn deref_mut(&mut self) -> &mut [u8; PAGE_SIZE] {
        unsafe { &mut *(self.1 as *mut _) }
    }
}
impl Drop for ReadView {
    fn drop(&mut self) {
        let _ = page_call(8, self.0 .0, 0, 0);
    }
}
impl Drop for WriteView {
    fn drop(&mut self) {
        let _ = page_call(8, self.0 .0, 0, 0);
    }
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
        Page(self.slot).write(place)?[..text.len()].copy_from_slice(text);
        Page(self.slot).give_up()?;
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
