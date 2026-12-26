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
}

#[derive(Clone, Copy, Debug)]
pub struct Message {
    pub value: u64,
    /// Identifies the sender. The kernel fills it in, so nobody can lie.
    pub badge: u64,
}

fn system_call(number: u64, slot: u64, message: u64, reply: u64) -> Result<Message, Error> {
    let (result, value, badge): (u64, u64, u64);
    // The kernel preserves every register except x0, x1 and x2.
    unsafe {
        asm!("svc #0", in("x7") number, in("x3") reply, inout("x0") slot => result,
             inout("x1") message => value, out("x2") badge, options(nostack));
    }
    match result {
        0 => Ok(Message { value, badge }),
        1 => Err(Error::WouldBlock),
        3 => Err(Error::NoCapability),
        4 => Err(Error::ReplyBusy),
        _ => Err(Error::BadCall),
    }
}

impl Sender {
    /// Send, waiting until somebody receives it.
    pub fn send(self, value: u64) -> Result<(), Error> {
        system_call(1, self.0, value, 0).map(|_| ())
    }

    /// Send only if somebody is already waiting to receive.
    pub fn try_send(self, value: u64) -> Result<(), Error> {
        system_call(2, self.0, value, 0).map(|_| ())
    }

    /// Send, then wait for the answer on `reply`, in one step.
    pub fn call(self, value: u64, reply: Receiver) -> Result<u64, Error> {
        system_call(5, self.0, value, reply.0).map(|m| m.value)
    }
}

impl Receiver {
    /// Wait for a message.
    pub fn receive(self) -> Result<Message, Error> {
        system_call(3, self.0, 0, 0)
    }

    /// We have served the device behind this endpoint: it may interrupt again.
    pub fn acknowledge(self) -> Result<(), Error> {
        system_call(6, self.0, 0, 0).map(|_| ())
    }

    /// Never continue. There is no way to exit yet.
    pub fn wait_forever(self) -> ! {
        while self.receive().is_ok() {}
        stop()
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
struct Console;
const CONSOLE: Sender = Sender(0);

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
