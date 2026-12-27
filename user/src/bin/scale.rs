//! Measures how much several cores get done together, when their programs have nothing to
//! do with each other: see scale.sh.
#![no_std]
#![no_main]

use core::arch::asm;
use user::{exit, println, Endpoints, Gift, Loaded, Memory, Receiver, Slots, Threads};
use user::{RECEIVE, SEND, SLOTS};

static LOAD: &[u8] = include_bytes!("../../target/images/load");

const THREADS: u64 = 2;
const MEMORY: u64 = 3;
const ENDPOINTS: u64 = 4;
const SPARE_SLOTS: u64 = 5;
const RESULTS: u64 = 6;
const FIRST: u64 = 16; // from here on, so many for each program:
const EACH: u64 = 16;
const MOST: usize = 16;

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

struct Ours {
    threads: Threads,
    endpoints: Endpoints,
    slots: Slots,
    memory: Memory,
}

/// How often all of `n` programs together do `what`, per second, and how much the one that
/// got the least did, in percent of a fair part. If it takes a partner, then there are
/// twice as many programs.
fn measure(ours: &mut Ours, n: usize, what: u64) -> (u64, u64) {
    let results = ours.endpoints.open(RESULTS, 0).unwrap();
    let length = ticks_per_second() / 20 >> 10;
    // Enough time to start them all.
    let start = (clock() + ticks_per_second() / 50 >> 10) + 1;
    let pairs = what == 2;
    let mut running: [Option<(Loaded, Slots, Option<Memory>)>; 2 * MOST] =
        [const { None }; 2 * MOST];
    let programs = if pairs { 2 * n } else { n };
    // First the partners, so that they wait already.
    for i in (0..programs).rev() {
        let mine = FIRST + i as u64 * EACH;
        let own: [u64; EACH as usize] = core::array::from_fn(|k| mine + k as u64);
        let thread = ours.threads.get(i);
        let some = ours.slots.take(SLOTS as usize, own[0]).unwrap();
        thread.equip(some).unwrap();
        thread.give(Gift { slot: RESULTS, rights: SEND }, 0).unwrap();
        let partner = i >= n;
        if pairs {
            // Our numbers 2k and 2k + 1, in slots that belong to the first of the two.
            let (there, back) = pair_slots(i % n);
            if partner {
                ours.endpoints.open(there, 0).unwrap();
                ours.endpoints.open(back, 0).unwrap();
            }
            let (to, from) = if partner { (back, there) } else { (there, back) };
            thread.give(Gift { slot: to, rights: SEND }, 1).unwrap();
            thread.give(Gift { slot: from, rights: RECEIVE }, 2).unwrap();
        }
        let page = (what == 4).then(|| {
            let (page, rest) = ours.memory.split(1, own[1]).unwrap();
            ours.memory = rest;
            thread.give(page.lend_to_write(), 3).unwrap();
            page
        });
        let what = if partner { 3 } else { what };
        let argument = start << 20 | length << 4 | what;
        let loaded = thread.load(LOAD, ours.memory, &own[2..11], 0, argument, 1).unwrap();
        ours.memory = loaded.rest();
        running[i] = Some((loaded, some, page));
    }
    let late = clock() >> 10 > start;
    let (mut total, mut least) = (0, u64::MAX);
    for _ in 0..n {
        let done = results.receive().unwrap().value;
        total += done;
        least = least.min(done);
    }
    for i in 0..programs {
        let (loaded, some, page) = running[i].take().unwrap();
        ours.memory = ours.threads.get(i).clean_up(loaded.with_rest(ours.memory)).unwrap();
        ours.slots.put_back(some).unwrap();
        if let Some(page) = page {
            page.take_back(true).unwrap();
            ours.memory = page.merge(ours.memory).unwrap();
        }
    }
    if pairs {
        for i in 0..n {
            let (there, back) = pair_slots(i);
            ours.endpoints.close(Receiver(back)).unwrap();
            ours.endpoints.close(Receiver(there)).unwrap();
        }
    }
    ours.endpoints.close(results).unwrap();
    assert!(!late && total > 0);
    (total * ticks_per_second() / (length << 10), least * n as u64 * 100 / total)
}

fn pair_slots(i: usize) -> (u64, u64) {
    let first = FIRST + 2 * MOST as u64 * EACH + 2 * i as u64;
    (first, first + 1)
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, threads: usize, endpoints: usize,
    spare_slots: usize, _our_slots: usize, cores: usize) -> ! {
    // Wait until the other programs are done.
    let until = clock() + ticks_per_second();
    while clock() < until {
        user::yield_now();
    }
    let mut ours = Ours {
        threads: Threads { slot: THREADS, count: threads },
        endpoints: Endpoints { slot: ENDPOINTS, count: endpoints },
        slots: Slots { slot: SPARE_SLOTS, count: spare_slots },
        memory: Memory { slot: MEMORY, pages, first },
    };
    println!("Thousands per second, all programs together, on {cores} cores. Behind it: how");
    println!("much the unluckiest program did, compared with a fair part.");
    println!(" programs |   computing  simplest call  call after 10 us   messages   map+unmap");
    for n in 1..=cores.min(MOST) {
        // The median of 5.
        let r = [5, 0, 1, 2, 4].map(|what| {
            let mut all = [0; 5].map(|_| measure(&mut ours, n, what));
            all.sort_unstable();
            (all[2].0 / 1000, all[2].1)
        });
        println!("{n:>9} | {:>6} {:>3}% {:>9} {:>3}% {:>12} {:>3}% {:>5} {:>3}% {:>6} {:>3}%",
            r[0].0, r[0].1, r[1].0, r[1].1, r[2].0, r[2].1, r[3].0, r[3].1, r[4].0, r[4].1);
    }
    exit()
}
