//! Uses its capabilities, then tries to get away with more.
#![no_std]
#![no_main]

use user::{println, stop, Error, Gift, Page, Receiver, Sender, CONSOLE, PAGE_SIZE, SEND};

const SQUARE: Sender = Sender(1);
const SQUARE_REPLY: Receiver = Receiver(2);
const PAGE: Page = Page(3);

/// Print through a page that we share with the console server, instead of
/// sending 8 characters at a time.
fn print_page(text: &str) -> Result<(), Error> {
    let page = PAGE.map(0, true)?;
    let shared = unsafe { core::slice::from_raw_parts_mut(page, PAGE_SIZE) };
    shared[..text.len()].copy_from_slice(text.as_bytes());
    CONSOLE.send_with(text.len() as u64, PAGE.read_only())?;
    CONSOLE.send(0) // wait until it has printed that
}

#[no_mangle]
extern "C" fn main() -> ! {
    println!("hello from a Rust program at EL0");

    for n in 1..=20 {
        assert_eq!(SQUARE.call(n, SQUARE_REPLY), Ok(n * n));
    }
    println!("asked the square server 20 times: all correct");

    print_page("this line went to the console in a single message, by sharing memory\n").unwrap();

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
