//! Creates and destroys programs, over and over, in the same memory. At boot, it
//! owns all the memory that nobody else needs.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::{Team, STACK_PAGES};
use user::{exit, println, Endpoints, Error, Gift, Loaded, Memory, Receiver, Sender, Slots, Thread, Threads, LAST_WORDS, NEWS, RECEIVE, SEND, SLOTS};

const FROM_CHILD: Receiver = Receiver(1);
const THREADS: u64 = 2;
const MEMORY: u64 = 3;
const ENDPOINTS: u64 = 4;
const SPARE_SLOTS: u64 = 5;
const EMPTY_SLOTS: [u64; 9] = [7, 8, 9, 10, 11, 12, 13, 14, 15];
const ONE_MORE: u64 = 16;
const FOR_CHILD: u64 = 17;
/// From here on, `many_at_once` uses this many slots for each program.
const FIRST_OF_MANY: u64 = 32;
const EACH: usize = 10;
const MANY: usize = 1000;

static CHILD: &[u8] = include_bytes!("../../target/images/child");
static ECHO: &[u8] = include_bytes!("../../target/images/echo");
static GIANT: &[u8] = include_bytes!("../../target/images/giant");
static SIEVE: &[u8] = include_bytes!("../../target/images/sieve");

fn start(thread: Thread, program: &[u8], memory: Memory, argument: u64) -> Loaded {
    thread.equip(Slots { slot: FOR_CHILD, count: SLOTS as usize }).unwrap();
    start_with(FROM_CHILD, thread, program, memory, argument)
}

/// The child sends its answer to this endpoint.
fn start_with(
    answers: Receiver, thread: Thread, program: &[u8], memory: Memory, argument: u64) -> Loaded {
    let to_us = Gift { slot: answers.0, rights: SEND };
    thread.give(to_us, 0).unwrap();
    thread.give(to_us, LAST_WORDS).unwrap();
    thread.load(program, memory, &EMPTY_SLOTS, 0, argument, 1).unwrap()
}

/// Start very many programs, and end the first one only when all of them are there.
fn many_at_once(
    threads: Threads, endpoints: &mut Endpoints, slots: &mut Slots, mut memory: Memory) -> Memory {
    static mut LOADED: [Option<(Loaded, Slots)>; MANY] = [const { None }; MANY];
    let programs = unsafe { &mut *(&raw mut LOADED) };
    let total = memory.pages;
    let answers = endpoints.open(ONE_MORE, 0).unwrap();
    for (n, place) in programs.iter_mut().enumerate() {
        let thread = threads.get(n);
        let ours: [u64; EACH] = core::array::from_fn(|i| FIRST_OF_MANY + (n * EACH + i) as u64);
        let some = slots.take(SLOTS as usize, ours[0]).unwrap();
        thread.equip(some).unwrap();
        thread.give(Gift { slot: answers.0, rights: SEND }, 0).unwrap();
        let loaded = thread.load(CHILD, memory, &ours[1..], 0, n as u64 + 2, 1).unwrap();
        memory = loaded.rest();
        *place = Some((loaded, some));
    }
    let used = (total - memory.pages) / 256;
    // They all wait until we listen, in one long queue.
    let mut sum = 0;
    for _ in 0..MANY {
        sum += answers.receive().unwrap().value;
    }
    assert_eq!(sum, (2..MANY as u64 + 2).map(|n| n * n).sum::<u64>());
    // Take the endpoint back from all of them. In between, nobody can pass it on.
    let first = threads.get(0);
    first.stop().unwrap();
    assert_eq!(user::revoke_some(answers.0), Err(Error::Unfinished));
    let gift = Gift { slot: answers.0, rights: SEND };
    assert_eq!(first.give(gift, 5), Err(Error::InUse));
    assert_eq!(endpoints.close(answers), Err(Error::InUse));
    user::revoke(answers.0).unwrap();
    first.give(gift, 5).unwrap();
    user::revoke(answers.0).unwrap();
    for (n, place) in programs.iter_mut().enumerate().rev() {
        let thread = threads.get(n);
        let (loaded, some) = place.take().unwrap();
        memory = thread.clean_up(loaded.with_rest(memory)).unwrap();
        slots.put_back(some).unwrap();
    }
    assert_eq!(memory.pages, total);
    endpoints.close(answers).unwrap();
    println!("had {MANY} programs at the same time, with {used} MB of memory");
    memory
}

/// Several threads in our own address space.
fn team(threads: Threads, endpoints: &mut Endpoints, slots: &mut Slots, memory: Memory) -> Memory {
    const SIZE: usize = 8;
    const LIMIT: usize = 400_000;
    let (ours, rest) = threads.split(SIZE, FIRST_OF_MANY).unwrap();
    let for_them = slots.take((SIZE + 1) * SLOTS as usize, FIRST_OF_MANY + 1).unwrap();
    let ends = endpoints.open(ONE_MORE, 0).unwrap();
    let (stacks, memory) = memory.split(SIZE * STACK_PAGES, FIRST_OF_MANY + 2).unwrap();
    let mut team = Team::new(ours, for_them, stacks, FIRST_OF_MANY + 3, 1 << 20, ends, 1).unwrap();

    // They all add to the same number. If they did not see the same memory, or did not
    // really share it, then the sum would be wrong.
    let sum = AtomicU64::new(0);
    let mut answers = 0;
    for _ in 0..20 {
        team.run(|i| {
            for _ in 0..1000 {
                sum.fetch_add(i as u64 + 1, Relaxed);
            }
        })
        .unwrap();
        answers += 1000 * (SIZE * (SIZE + 1) / 2) as u64;
        assert_eq!(sum.load(Relaxed), answers);
    }
    // They share out work: whoever is free takes the next piece.
    let (next, primes) = (AtomicU64::new(0), AtomicU64::new(0));
    team.run(|_| loop {
        let start = next.fetch_add(1000, Relaxed);
        if start >= LIMIT as u64 {
            return;
        }
        let is_prime = |n: &u64| *n > 1 && (2..).take_while(|d| d * d <= *n).all(|d| n % d != 0);
        primes.fetch_add((start..start + 1000).filter(is_prime).count() as u64, Relaxed);
    })
    .unwrap();
    assert_eq!(primes.load(Relaxed), 33_860);

    // An address space with a guest keeps its page tables, even if nothing is mapped there.
    let (one, two) = (ours.get(0), ours.get(1));
    let (tables, memory) = memory.split(8, FIRST_OF_MANY + 31).unwrap();
    one.furnish(tables).unwrap();
    two.join(one).unwrap();
    assert_eq!(one.strip(tables), Err(Error::InUse));
    two.go_back().unwrap();
    one.strip(tables).unwrap();
    let memory = tables.merge(memory).unwrap();
    // Nobody can bring slots along, as something could be mapped from there.
    let some = slots.take(SLOTS as usize, FIRST_OF_MANY + 30).unwrap();
    one.equip(some).unwrap();
    assert_eq!(one.join_us(), Err(Error::InUse));
    one.unequip().unwrap();
    slots.put_back(some).unwrap();

    let stacks = team.dissolve().unwrap();
    endpoints.close(ends).unwrap();
    slots.put_back(for_them).unwrap();
    ours.merge(rest).unwrap();
    println!("a team of {SIZE} threads in my own memory found {} primes", primes.load(Relaxed));
    stacks.merge(memory).unwrap()
}

/// What the child sends us. It must not be a signal that an earlier child has ended.
fn answer() -> u64 {
    answer_from(FROM_CHILD)
}

fn answer_from(child: Receiver) -> u64 {
    let message = child.receive().unwrap();
    assert!(message.badge != NEWS, "somebody ended whom I did not wait for");
    message.value
}

fn wait_until_it_ends() {
    while FROM_CHILD.receive().unwrap().badge != NEWS {}
}

#[no_mangle]
extern "C" fn main(free_pages: usize, first_page: usize, threads: usize, endpoints: usize,
    spare_slots: usize, our_slots: usize) -> ! {
    let mut endpoints = Endpoints { slot: ENDPOINTS, count: endpoints };
    let threads = Threads { slot: THREADS, count: threads };
    let thread = threads.get(0);
    let mut slots = Slots { slot: SPARE_SLOTS, count: spare_slots };
    let mut memory = Memory { slot: MEMORY, pages: free_pages, first: first_page };
    const TIMES: u64 = 1000;
    for n in 2..2 + TIMES {
        // Each on another thread, if there are enough.
        let thread = threads.get(n as usize % threads.count);
        // Its answer comes through an endpoint that did not exist before.
        let from_child = endpoints.open(ONE_MORE, n).unwrap();
        let some = slots.take(SLOTS as usize, FOR_CHILD).unwrap();
        thread.equip(some).unwrap();
        let loaded = start_with(from_child, thread, CHILD, memory, n);
        assert_eq!(answer_from(from_child), n * n);
        while from_child.receive().unwrap().badge != NEWS {}
        memory = thread.clean_up(loaded).unwrap();
        endpoints.close(from_child).unwrap();
        slots.put_back(some).unwrap();
    }
    println!("created and destroyed {TIMES} programs, on {} threads, each with a new endpoint",
        threads.count.min(TIMES as usize));

    if threads.count >= MANY && our_slots >= FIRST_OF_MANY as usize + MANY * EACH {
        memory = many_at_once(threads, &mut endpoints, &mut slots, memory);
    }
    // For everything that follows: `start` gives them to the thread.
    slots.take(SLOTS as usize, FOR_CHILD).unwrap();

    let loaded = start(thread, CHILD, memory, 1);
    wait_until_it_ends();
    memory = thread.clean_up(loaded).unwrap();
    println!("a child crashed, and I noticed");

    // By now another core is running the child, most of the time. It has to
    // stop much sooner than at the end of its time slice.
    let (mut running, mut slow) = (0, 0);
    for _ in 0..100 {
        let loaded = start(thread, CHILD, memory, 0);
        answer();
        for _ in 0..10_000 {
            core::hint::spin_loop();
        }
        // It may be running, so nobody can take away its page tables now.
        assert_eq!(thread.strip(memory), Err(Error::NoCapability));
        let asked = thread.stop().unwrap();
        if asked > 1 {
            // It was running, so its core ended it, and that tells us. (If it was only
            // ready to run, `stop` just takes it out of the queue, without a signal.)
            wait_until_it_ends();
        }
        running += (asked > 1) as u32;
        slow += (asked > 5_000) as u32;
        memory = thread.clean_up(loaded).unwrap();
    }
    assert!(slow <= 10, "running: {running}, slow: {slow}");
    println!("stopped 100 programs that would have run forever{}",
        if running >= 10 { "" } else { ", but they were not running: is there only one core?" });

    let loaded = start(thread, SIEVE, memory, 0);
    let (primes, used) = (answer(), loaded.pages() / 256);
    wait_until_it_ends();
    memory = thread.clean_up(loaded).unwrap();
    println!("a program with {used} MB of memory found {primes} primes below 50 million");

    // A server that is less important than its client: when it answers, the client takes
    // over at once, before the server can wait for the next request.
    let requests = endpoints.open(ONE_MORE, 0).unwrap();
    thread.equip(Slots { slot: FOR_CHILD, count: SLOTS as usize }).unwrap();
    thread.give(Gift { slot: requests.0, rights: RECEIVE }, 0).unwrap();
    let loaded = thread.load(ECHO, memory, &EMPTY_SLOTS, 0, 0, 0).unwrap();
    for n in 0..100 {
        assert_eq!(Sender(requests.0).call(n, FROM_CHILD), Ok(n));
    }
    memory = thread.clean_up(loaded).unwrap();
    endpoints.close(requests).unwrap();
    println!("a less important server answered 100 times");

    memory = team(threads, &mut endpoints, &mut slots, memory);

    if memory.pages > 0xd_0000 {
        let loaded = start(thread, GIANT, memory, 0);
        let good = answer();
        let (used, tables) = (loaded.pages() / 256, loaded.table_pages() * 4);
        wait_until_it_ends();
        memory = thread.clean_up(loaded).unwrap();
        println!("a program used {used} MB, with {tables} KB of page tables: {good} pages are good");
    }

    // Large memory can only be mapped where large pages fit.
    let (large, rest) = memory.split(3 << 9, EMPTY_SLOTS[0]).unwrap();
    let place = large.good_place(0);
    assert_eq!(large.write(place + 1).err(), Some(Error::CannotMap));
    large.write(place).unwrap()[5] = 6;
    assert_eq!(large.read(place + 512).unwrap()[5], 6);
    memory = large.merge(rest).unwrap();

    // Memory with very many copies. While we take it back, we cannot divide it either.
    // That is also true if the copies go away in another way, until we have finished.
    let (shared, rest) = memory.split(2, EMPTY_SLOTS[0]).unwrap();
    let many = slots.take(100, EMPTY_SLOTS[1]).unwrap();
    let holder = threads.get(1);
    holder.equip(many).unwrap();
    for slot in 0..100 {
        holder.give(shared.lend_to_read(), slot).unwrap();
    }
    assert_eq!(user::revoke_some(shared.slot), Err(Error::Unfinished));
    assert_eq!(holder.give(shared.lend_to_read(), 0), Err(Error::InUse));
    for slot in 0..100 {
        let _ = holder.drop_slot(slot);
    }
    assert_eq!(shared.split(1, EMPTY_SLOTS[2]).err(), Some(Error::InUse));
    shared.take_back(true).unwrap();
    let (one, two) = shared.split(1, EMPTY_SLOTS[2]).unwrap();
    memory = one.merge(two).unwrap().merge(rest).unwrap();
    holder.unequip().unwrap();
    slots.put_back(many).unwrap();

    // One can also give away a part of the threads. The numbers in it start from 0.
    let (few, rest) = threads.split(3, EMPTY_SLOTS[0]).unwrap();
    assert_eq!(few.get(2).stop(), Ok(1));
    assert_eq!(Threads { count: 4, ..few }.get(3).stop(), Err(Error::NoCapability));
    assert_eq!(rest.get(rest.count - 1).stop(), Ok(1));
    assert_eq!(few.merge(rest).unwrap().count, threads.count);

    // Everything is one piece again.
    assert_eq!(memory.pages, free_pages);
    println!("I have {} MB of memory left", memory.pages / 256);
    exit()
}
