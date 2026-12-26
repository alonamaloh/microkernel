//! Creates and destroys programs, over and over, with the same few pages.
#![no_std]
#![no_main]

use user::{exit, println, Gift, Page, Receiver, Thread, LAST_WORDS, NEWS, SEND};

const FROM_CHILD: Receiver = Receiver(1);
const THREAD: Thread = Thread(2);
const PAGES: [Page; 8] =
    [Page(4), Page(5), Page(6), Page(7), Page(8), Page(9), Page(10), Page(11)];

static CHILD: &[u8] = include_bytes!("../../target/images/child");

fn start(argument: u64) {
    let to_us = Gift { slot: FROM_CHILD.0, rights: SEND };
    THREAD.give(to_us, 0).unwrap();
    THREAD.give(to_us, LAST_WORDS).unwrap();
    THREAD.load(CHILD, &PAGES, 0, argument, 1).unwrap();
}

fn wait_until_it_ends() {
    while FROM_CHILD.receive().unwrap().badge != NEWS {}
}

#[no_mangle]
extern "C" fn main() -> ! {
    const TIMES: u64 = 1000;
    for n in 2..2 + TIMES {
        start(n);
        assert_eq!(FROM_CHILD.receive().unwrap().value, n * n);
        wait_until_it_ends();
        THREAD.clean_up(&PAGES).unwrap();
    }
    println!("created and destroyed {TIMES} programs");

    start(1);
    wait_until_it_ends();
    THREAD.clean_up(&PAGES).unwrap();
    println!("a child crashed, and I noticed");

    // By now the other core is running the child, most of the time. It has to
    // stop much sooner than at the end of its time slice.
    let (mut running, mut slow) = (0, 0);
    for _ in 0..100 {
        start(0);
        FROM_CHILD.receive().unwrap();
        for _ in 0..10_000 {
            core::hint::spin_loop();
        }
        let asked = THREAD.stop().unwrap();
        running += (asked > 1) as u32;
        slow += (asked > 5_000) as u32;
        THREAD.clean_up(&PAGES).unwrap();
    }
    assert!(running >= 10 && slow <= 10, "running: {running}, slow: {slow}");
    println!("stopped 100 programs that would have run forever");
    exit()
}
