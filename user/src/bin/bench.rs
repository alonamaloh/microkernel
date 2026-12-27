//! Measures how long things take while there are few or very many other programs: see
//! bench.sh. Only kernels built with `--features bench` contain this, and only they let
//! programs read the clock.
#![no_std]
#![no_main]

use core::arch::asm;
use user::{exit, println, Endpoints, Error, Gift, Loaded, Memory, Receiver, Sender, Slots, Threads};
use user::{Thread, RECEIVE, SEND, SLOTS};

static CHILD: &[u8] = include_bytes!("../../target/images/child");
static ECHO: &[u8] = include_bytes!("../../target/images/echo");

// Our slots.
const REPLY: Receiver = Receiver(1);
const THREADS: u64 = 2;
const MEMORY: u64 = 3;
const ENDPOINTS: u64 = 4;
const SPARE_SLOTS: u64 = 5;
const TABLE: u64 = 6; // memory for our own list of programs
const ANSWERS: u64 = 7; // where all the waiting programs wait
const REQUESTS: u64 = 8;
const EXTRA: u64 = 9;
const PAGE: u64 = 10;
const FOR_ECHO: u64 = 12; // and the next ones
const FOR_ONE: u64 = 32;
const FIRST_OF_MANY: u64 = 64;
const EACH: usize = 10;

/// In ticks. How many there are in a second depends on the machine.
fn clock() -> u64 {
    let now: u64;
    unsafe { asm!("isb", "mrs {}, cntvct_el0", "isb", out(reg) now) };
    now
}

fn ticks_per_second() -> u64 {
    let n: u64;
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) n) };
    n
}

/// How long `f` takes, in nanoseconds: the median of 21 groups, so that it does not
/// matter if something else interrupts us now and then.
fn time(times: u64, mut f: impl FnMut()) -> u64 {
    let mut groups = [0; 21];
    for group in &mut groups {
        let start = clock();
        for _ in 0..times {
            f();
        }
        *group = clock() - start;
    }
    groups.sort_unstable();
    groups[10] * 1_000_000_000 / ticks_per_second() / times
}

/// How often a long call had to be made, and how long these calls took.
struct Pieces {
    count: u64,
    total: u64,
    longest: u64,
}

impl core::fmt::Display for Pieces {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        write!(f, "{} us, in {} pieces of up to {} us", self.total.div_ceil(1000), self.count,
            self.longest.div_ceil(1000))
    }
}

fn pieces(mut piece: impl FnMut() -> Result<(), Error>) -> Pieces {
    let mut p = Pieces { count: 0, total: 0, longest: 0 };
    loop {
        let mut result = Ok(());
        let t = once(|| result = piece());
        p.count += 1;
        p.total += t;
        p.longest = p.longest.max(t);
        match result {
            Err(Error::Unfinished) => {}
            other => {
                other.unwrap();
                return p;
            }
        }
    }
}

fn once(f: impl FnOnce()) -> u64 {
    let start = clock();
    f();
    (clock() - start) * 1_000_000_000 / ticks_per_second()
}

struct Ours {
    threads: Threads,
    endpoints: Endpoints,
    slots: Slots,
}

/// Start a program with one endpoint in slot 0.
fn launch(ours: &mut Ours, index: usize, program: &[u8], gift: Gift, memory: Memory,
    slots: &[u64], argument: u64) -> (Loaded, Slots) {
    let thread = ours.threads.get(index);
    let some = ours.slots.take(SLOTS as usize, slots[0]).unwrap();
    thread.equip(some).unwrap();
    thread.give(gift, 0).unwrap();
    (thread.load(program, memory, &slots[1..], 0, argument, 1).unwrap(), some)
}

fn finish(ours: &mut Ours, thread: Thread, loaded: Loaded, some: Slots) -> Memory {
    let memory = thread.clean_up(loaded).unwrap();
    ours.slots.put_back(some).unwrap();
    memory
}

fn own_slots<const N: usize>(first: u64) -> [u64; N] {
    core::array::from_fn(|i| first + i as u64)
}

/// Time everything while `n` other programs wait.
fn measure(ours: &mut Ours, n: usize, memory: Memory) -> Memory {
    // Our list of them does not fit into our image.
    let size = core::mem::size_of::<Option<(Loaded, Slots)>>();
    let (table, mut memory) =
        memory.split((n * size).div_ceil(user::PAGE_SIZE), TABLE).unwrap();
    let mut view = table.write(1 << 20).unwrap();
    let programs: &mut [Option<(Loaded, Slots)>] =
        unsafe { core::slice::from_raw_parts_mut(view.as_mut_ptr().cast(), n) };

    let answers = ours.endpoints.open(ANSWERS, 0).unwrap();
    let to_us = Gift { slot: answers.0, rights: SEND };
    let begin = clock();
    for i in 0..n {
        let slots: [u64; EACH] = own_slots(FIRST_OF_MANY + (i * EACH) as u64);
        let started = launch(ours, i, CHILD, to_us, memory, &slots, i as u64 + 2);
        memory = started.0.rest();
        unsafe { (&raw mut programs[i]).write(Some(started)) };
    }
    let starting = (clock() - begin) * 1_000_000 / ticks_per_second() / n as u64;
    // Let the last ones run until they wait too.
    let until = clock() + ticks_per_second() / 5;
    while clock() < until {
        user::yield_now();
    }

    // A server on another thread.
    let requests = ours.endpoints.open(REQUESTS, 0).unwrap();
    let (server, echo_slots) = (n, own_slots::<EACH>(FOR_ECHO));
    let echo = launch(ours, server, ECHO, Gift { slot: requests.0, rights: RECEIVE }, memory,
        &echo_slots, 0);
    memory = echo.0.rest();
    let spare = ours.threads.get(n + 1);

    let nothing = time(2000, || { let _ = Receiver(PAGE).acknowledge(); });
    let call = time(500, || assert_eq!(Sender(requests.0).call(7, REPLY), Ok(7)));
    let signal = time(1000, || {
        Sender(REPLY.0).signal().unwrap();
        REPLY.receive().unwrap();
    });
    let some = ours.slots.take(SLOTS as usize, EXTRA).unwrap();
    let equip = time(500, || {
        spare.equip(some).unwrap();
        spare.unequip().unwrap();
    });
    spare.equip(some).unwrap();
    let lend = time(500, || {
        spare.give(Gift { slot: REPLY.0, rights: SEND }, 1).unwrap();
        user::revoke(REPLY.0).unwrap();
    });
    spare.unequip().unwrap();
    ours.slots.put_back(some).unwrap();
    let (page, rest) = memory.split(memory.pages - 1, PAGE).map(|(a, b)| (b, a)).unwrap();
    let map = time(500, || drop(page.write(0).unwrap()));
    memory = rest.merge(page).unwrap();
    let mut count = 0;
    let create = time(5, || {
        // It answers at `requests`, which the server reads: that ends it, and nobody minds.
        count += 1;
        let slots: [u64; EACH] = own_slots(FOR_ONE);
        let gift = Gift { slot: REPLY.0, rights: SEND };
        let (loaded, some) = launch(ours, n + 1, CHILD, gift, memory, &slots, 3);
        assert_eq!(REPLY.receive().unwrap().value, 9);
        memory = finish(ours, ours.threads.get(n + 1), loaded, some);
    });
    // Leave the middle of the long queue.
    let mut middle = [0; 5];
    for (i, t) in middle.iter_mut().enumerate() {
        let thread = ours.threads.get(n / 2 + i - 2);
        *t = once(|| assert_eq!(thread.stop(), Ok(1)));
    }
    middle.sort_unstable();
    println!("{n:>6} | {nothing:>5} {call:>6} {signal:>6} {equip:>6} {lend:>6} {map:>6} {:>6} \
              {create:>8} {:>8}", middle[2], starting * 1000);

    memory = finish(ours, ours.threads.get(server), echo.0.with_rest(memory), echo.1);
    ours.endpoints.close(requests).unwrap();
    // The long ones, which the kernel does in pieces.
    let revoke = pieces(|| user::revoke_some(answers.0));
    let many = ours.slots.take(SLOTS as usize * n, EXTRA).unwrap();
    let equip = pieces(|| spare.equip_some(many));
    let unequip = pieces(|| spare.unequip_some());
    ours.slots.put_back(many).unwrap();
    println!("       | in pieces: take back an endpoint from {n} programs: {revoke}");
    println!("       |   give {} slots: {equip}; and take them: {unequip}", SLOTS as usize * n);

    for i in (0..n).rev() {
        let (loaded, some) = programs[i].take().unwrap();
        memory = finish(ours, ours.threads.get(i), loaded.with_rest(memory), some);
    }
    ours.endpoints.close(answers).unwrap();
    drop(view);
    table.merge(memory).unwrap()
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, threads: usize, endpoints: usize,
    spare_slots: usize, our_slots: usize) -> ! {
    // Wait until the other programs are done.
    let until = clock() + ticks_per_second();
    while clock() < until {
        user::yield_now();
    }
    let mut ours = Ours {
        threads: Threads { slot: THREADS, count: threads },
        endpoints: Endpoints { slot: ENDPOINTS, count: endpoints },
        slots: Slots { slot: SPARE_SLOTS, count: spare_slots },
    };
    let mut memory = Memory { slot: MEMORY, pages, first };
    println!("nanoseconds, while so many other programs wait:");
    println!(" others |  none   call signal  equip   lend    map  leave   create   start");
    for n in [10, 100, 1000, 8000] {
        if threads > n + 2 && our_slots > FIRST_OF_MANY as usize + n * EACH
            && spare_slots > 2 * SLOTS as usize * (n + 2) && pages > 90 * n {
            memory = measure(&mut ours, n, memory);
        }
    }
    // Large memory. The kernel only accepts places where large pages fit.
    for size in [64 << 8, 1 << 18, 3 << 18] {
        if memory.pages <= size {
            break;
        }
        let (piece, rest) = memory.split(size, EXTRA).unwrap();
        let place = piece.good_place(1 << 20);
        assert_eq!(piece.write(place + 1).err(), Some(Error::CannotMap));
        let mut view = None;
        let there = once(|| view = piece.write(place).ok());
        assert!(view.is_some(), "our page tables are full");
        let gone = once(|| drop(view));
        println!("{} MB: {there} ns to map, {gone} ns to unmap", size >> 8);
        memory = piece.merge(rest).unwrap();
    }
    exit()
}
