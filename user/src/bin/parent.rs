//! Creates and destroys programs, over and over, in the same memory. At boot, it
//! owns all the memory that nobody else needs.
#![no_std]
#![no_main]

use user::{exit, println, Error, Gift, Loaded, Memory, Receiver, Thread, LAST_WORDS, NEWS, SEND};

const FROM_CHILD: Receiver = Receiver(1);
const THREAD: Thread = Thread(2);
const MEMORY: u64 = 3;
const EMPTY_SLOTS: [u64; 9] = [4, 5, 6, 7, 8, 9, 10, 11, 12];

static CHILD: &[u8] = include_bytes!("../../target/images/child");
static GIANT: &[u8] = include_bytes!("../../target/images/giant");
static SIEVE: &[u8] = include_bytes!("../../target/images/sieve");

fn start(program: &[u8], memory: Memory, argument: u64) -> Loaded {
    let to_us = Gift { slot: FROM_CHILD.0, rights: SEND };
    THREAD.give(to_us, 0).unwrap();
    THREAD.give(to_us, LAST_WORDS).unwrap();
    THREAD.load(program, memory, &EMPTY_SLOTS, 0, argument, 1).unwrap()
}

/// What the child sends us. It must not be a signal that an earlier child has ended.
fn answer() -> u64 {
    let message = FROM_CHILD.receive().unwrap();
    assert!(message.badge != NEWS, "somebody ended whom I did not wait for");
    message.value
}

fn wait_until_it_ends() {
    while FROM_CHILD.receive().unwrap().badge != NEWS {}
}

#[no_mangle]
extern "C" fn main(free_pages: usize, first_page: usize) -> ! {
    let mut memory = Memory { slot: MEMORY, pages: free_pages, first: first_page };
    const TIMES: u64 = 1000;
    for n in 2..2 + TIMES {
        let loaded = start(CHILD, memory, n);
        assert_eq!(answer(), n * n);
        wait_until_it_ends();
        memory = THREAD.clean_up(loaded).unwrap();
    }
    println!("created and destroyed {TIMES} programs");

    let loaded = start(CHILD, memory, 1);
    wait_until_it_ends();
    memory = THREAD.clean_up(loaded).unwrap();
    println!("a child crashed, and I noticed");

    // By now the other core is running the child, most of the time. It has to
    // stop much sooner than at the end of its time slice.
    let (mut running, mut slow) = (0, 0);
    for _ in 0..100 {
        let loaded = start(CHILD, memory, 0);
        answer();
        for _ in 0..10_000 {
            core::hint::spin_loop();
        }
        // It may be running, so nobody can take away its page tables now.
        assert_eq!(THREAD.strip(memory), Err(Error::NoCapability));
        let asked = THREAD.stop().unwrap();
        if asked > 1 {
            // It was running, so its core ended it, and that tells us. (If it was only
            // ready to run, `stop` just takes it out of the queue, without a signal.)
            wait_until_it_ends();
        }
        running += (asked > 1) as u32;
        slow += (asked > 5_000) as u32;
        memory = THREAD.clean_up(loaded).unwrap();
    }
    assert!(running >= 10 && slow <= 10, "running: {running}, slow: {slow}");
    println!("stopped 100 programs that would have run forever");

    let loaded = start(SIEVE, memory, 0);
    let (primes, used) = (answer(), loaded.pages() / 256);
    wait_until_it_ends();
    memory = THREAD.clean_up(loaded).unwrap();
    println!("a program with {used} MB of memory found {primes} primes below 50 million");

    if memory.pages > 0xd_0000 {
        let loaded = start(GIANT, memory, 0);
        let good = answer();
        let (used, tables) = (loaded.pages() / 256, loaded.table_pages() * 4);
        wait_until_it_ends();
        memory = THREAD.clean_up(loaded).unwrap();
        println!("a program used {used} MB, with {tables} KB of page tables: {good} pages are good");
    }

    // Everything is one piece again.
    assert_eq!(memory.pages, free_pages);
    println!("I have {} MB of memory left", memory.pages / 256);
    exit()
}
