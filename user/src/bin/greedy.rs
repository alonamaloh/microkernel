//! Takes all that it can get, and never gives anything back: memory, helpers that never stop, and the time
//! of all servers. The others have to go on all the same, and Ctrl-C has to stop it. (This is a test: see
//! kernel/type.sh.)
#![no_std]
#![no_main]

use user::println;
use user::session::{self, Helpers, CLOCK, RANDOMNESS};

/// Helpers have no capabilities, so they can only burn time.
static BURN: fn(usize) = |_| loop {
    core::hint::spin_loop();
};

#[no_mangle]
extern "C" fn main() -> ! {
    // Each helper needs a stack: they are in the slots from 16 on.
    let helpers = [16, 8, 4, 2, 1].into_iter().find_map(|n| Helpers::new(n, 16, (1 << 21) + n * 1024).ok());
    let count = helpers.map_or(0, |h| h.start(&BURN));
    // All memory that is left, first in large pieces and then in small ones.
    let (mut pages, mut slot, mut size) = (0, 32, 1 << 18);
    while size > 0 && slot < session::GIVEN - 1 {
        match session::memory(size, slot) {
            Ok(_) => (pages, slot) = (pages + size, slot + 1),
            Err(_) => size /= 2,
        }
    }
    println!("I took {} MB, and {count} helpers", pages / 256);
    // And as many alarms as there are, for next week. (If there are none left for us, then they come at once.)
    for _ in 0..20_000 {
        let _ = session::CLOCK.alarm(session::OWN, 7 * 86_400_000_000_000);
    }
    let mut files = session::files().unwrap();
    loop {
        let _ = CLOCK.now();
        let _ = RANDOMNESS.next();
        let _ = files.write("greed", b"more");
        // From the second time on, this slot is full. The launcher should not mind.
        let _ = session::memory(1, session::GIVEN - 1);
    }
}
