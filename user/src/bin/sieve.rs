//! A program with a lot of memory, which parent.rs starts: finds all prime numbers
//! below 50 million, and sends their number.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU8, Ordering::Relaxed};
use user::{exit, Sender};

const PARENT: Sender = Sender(0);

const LIMIT: usize = 50_000_000;
/// One byte for each number: 0 if nothing is known to divide it.
static COMPOSITE: [AtomicU8; LIMIT] = [const { AtomicU8::new(0) }; LIMIT];

#[no_mangle]
extern "C" fn main() -> ! {
    let mut count = 0;
    for n in 2..LIMIT {
        if COMPOSITE[n].load(Relaxed) == 0 {
            count += 1;
            for multiple in (n * n..LIMIT).step_by(n) {
                COMPOSITE[multiple].store(1, Relaxed);
            }
        }
    }
    let _ = PARENT.send(count);
    exit()
}
