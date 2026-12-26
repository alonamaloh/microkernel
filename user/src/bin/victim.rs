//! For the hostile tests: borrows a page, and keeps writing to it as fast as it
//! can. When the owner takes it back, that has to stop at once.
#![no_std]
#![no_main]

use user::{stop, Memory, Receiver, Sender};

const PAGES: Receiver = Receiver(0);
const SLOT: u64 = 1;

#[no_mangle]
extern "C" fn main() -> ! {
    if !matches!(PAGES.receive_into(Sender(SLOT)), Ok(m) if m.gift) {
        stop();
    }
    let mut page = Memory::page(SLOT).write(0).unwrap();
    let count = page.as_mut_ptr().cast::<u64>();
    for _ in 0..400_000_000 {
        unsafe { count.write_volatile(count.read_volatile() + 1) };
    }
    stop()
}
