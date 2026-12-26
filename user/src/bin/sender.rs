//! Uses its capabilities, then tries to get away with more.
#![no_std]
#![no_main]

use user::{println, stop, Error, Gift, PrintPage, Receiver, Sender, SEND};

const SQUARE: Sender = Sender(1);
const REPLY: Receiver = Receiver(2);
#[no_mangle]
extern "C" fn main() -> ! {
    println!("hello from a Rust program at EL0");

    for n in 1..=20 {
        assert_eq!(SQUARE.call(n, REPLY), Ok(n * n));
    }
    println!("asked the square server 20 times: all correct");

    let mut page = PrintPage::new(3, REPLY).unwrap();
    page.print(0, b"this whole line is on a page that the console server lent me\n").unwrap();
    page.print(0, b"and here is the same page again\n").unwrap();

    // Receiving with a capability that only allows sending would steal others'
    // messages. The other two slots hold nothing, and do not exist.
    assert_eq!(Receiver(0).receive().err(), Some(Error::NoCapability));
    assert_eq!(Sender(4).send(0), Err(Error::NoCapability));
    assert_eq!(Sender(u64::MAX).send(0), Err(Error::NoCapability));
    println!("using capabilities I do not have: refused");

    // We may print, but not let others print in our name.
    let console = Gift { slot: 0, rights: SEND };
    assert_eq!(SQUARE.send_with(1, console), Err(Error::NoCapability));
    println!("passing on a capability without permission: refused");

    let kernel = 0xffff_ff80_4020_0000 as *const u64;
    let secret = unsafe { kernel.read_volatile() };
    println!("read the kernel's memory: {secret:#x}"); // never reached
    stop()
}
