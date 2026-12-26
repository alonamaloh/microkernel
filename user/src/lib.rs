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
}

#[derive(Clone, Copy, Debug)]
pub struct Message {
    pub value: u64,
    /// Identifies the sender. The kernel fills it in, so nobody can lie.
    pub badge: u64,
    /// Did a capability come with it?
    pub gift: bool,
}

/// A copy of one of our capabilities, to pass on. The kernel allows this only
/// for some of them. The copy never has more rights than ours.
#[derive(Clone, Copy)]
pub struct Gift {
    pub slot: u64,
    pub rights: u64,
}

pub const SEND: u64 = 1;
pub const RECEIVE: u64 = 2;
pub const GRANT: u64 = 4; // the right to pass it on again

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
    match result {
        0 => Ok(Message { value, badge, gift: gift != 0 }),
        1 => Err(Error::WouldBlock),
        3 => Err(Error::NoCapability),
        4 => Err(Error::ReplyBusy),
        5 => Err(Error::CannotMap),
        _ => Err(Error::BadCall),
    }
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

    /// Send, then wait for the answer on `reply`, in one step. The server gets
    /// a copy of `reply` that only allows sending, to answer with.
    pub fn call(self, value: u64, reply: Receiver) -> Result<u64, Error> {
        system_call(Call {
            number: 5, slot: self.0, message: value, reply: reply.0,
            gift: Some(Gift { slot: reply.0, rights: SEND }), into: None,
        })
        .map(|m| m.value)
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

/// A capability for a page of memory.
#[derive(Clone, Copy)]
pub struct Page(pub u64);

pub const PAGE_SIZE: usize = 4096;
/// The kernel lets us map pages from here on, at `PLACES` consecutive places.
const WINDOW: usize = 0x20_0000;
pub const PLACES: usize = 512;

impl Page {
    /// Make the page visible in our address space, at one of the places. It
    /// stays there for good.
    pub fn map(self, place: usize, write: bool) -> Result<*mut u8, Error> {
        let address = WINDOW + place * PAGE_SIZE;
        let result: u64;
        unsafe {
            asm!("svc #0", in("x7") 7u64, in("x1") address, in("x5") write as u64,
                 inout("x0") self.0 => result, options(nostack));
        }
        match result {
            0 => Ok(address as *mut u8),
            3 => Err(Error::NoCapability),
            _ => Err(Error::CannotMap),
        }
    }

    /// A copy of the capability that only allows reading, to pass on.
    pub fn read_only(self) -> Gift {
        Gift { slot: self.0, rights: RECEIVE }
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
/// A message that brings a page is different: it asks for that many bytes from
/// the page to be printed.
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
