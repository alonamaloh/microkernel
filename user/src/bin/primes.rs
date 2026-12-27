//! A program on the disk: `primes 10000000 4` counts the prime numbers below 10 million with
//! 4 threads. Without numbers, it goes on until somebody stops it.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::session::{self, Helpers, CLOCK};
use user::{exit, println};

fn is_prime(n: u64) -> bool {
    n == 2 || n > 2 && n % 2 == 1 && (3..).step_by(2).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

fn search_for_ever() -> ! {
    let (mut found, mut show) = (0, 1);
    for n in 2.. {
        if is_prime(n) {
            found += 1;
            if found == show {
                println!("prime number {found} is {n}");
                show *= 10;
            }
        }
    }
    exit()
}

fn count(limit: u64, helpers: usize) {
    const PIECE: u64 = 1000;
    let before = CLOCK.now().unwrap();
    let (next, found) = (AtomicU64::new(0), AtomicU64::new(0));
    // Whoever is free takes the next piece.
    let work = |_| loop {
        let start = next.fetch_add(PIECE, Relaxed);
        if start >= limit {
            return;
        }
        let n = (start..limit.min(start + PIECE)).filter(|n| is_prime(*n)).count();
        found.fetch_add(n as u64, Relaxed);
    };
    match Helpers::new(helpers, 16, 1 << 22) {
        Ok(mut h) => h.run(work).unwrap(),
        Err(e) => return println!("I cannot have so many helpers: {e:?}"),
    }
    let ms = (CLOCK.now().unwrap() - before) / 1_000_000;
    println!("{} prime numbers below {limit}, found by {helpers} threads in {ms} ms",
        found.load(Relaxed));
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 100];
    let mut numbers = session::arguments(&mut buffer).split_whitespace().map(str::parse);
    match (numbers.next(), numbers.next()) {
        (None, _) => search_for_ever(),
        (Some(Ok(limit)), None) => count(limit, 1),
        (Some(Ok(limit)), Some(Ok(helpers))) if (1..=16).contains(&helpers) => {
            count(limit, helpers as usize)
        }
        _ => println!("usage: primes [LIMIT [THREADS]], with up to 16 threads"),
    }
    exit()
}
