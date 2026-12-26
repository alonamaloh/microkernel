//! A program that parent.rs starts. Its argument says what to do.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::{exit, stop, Sender};

const PARENT: Sender = Sender(0);

/// Every new child must find its memory as it was in the image.
static STARTED: AtomicU64 = AtomicU64::new(0);

#[no_mangle]
extern "C" fn main(argument: u64) -> ! {
    if STARTED.fetch_add(1, Relaxed) != 0 {
        stop();
    }
    match argument {
        0 => {
            let _ = PARENT.send(0); // now we are running
            loop {
                core::hint::spin_loop(); // until somebody stops us
            }
        }
        1 => stop(), // crash
        n => {
            let _ = PARENT.send(n * n);
            exit()
        }
    }
}
