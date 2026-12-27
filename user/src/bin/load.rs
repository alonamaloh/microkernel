//! Keeps a core busy for scale.rs, and counts how often it gets something done.
#![no_std]
#![no_main]

use core::arch::asm;
use user::{exit, stop, Memory, Receiver, Sender};

const RESULT: Sender = Sender(0);
const TO_PARTNER: Sender = Sender(1);
const FROM_PARTNER: Receiver = Receiver(2);
const PAGE: Memory = Memory::page(3);
const EMPTY: Receiver = Receiver(4);

fn clock() -> u64 {
    let now: u64;
    unsafe { asm!("isb", "mrs {}, cntvct_el0", "isb", out(reg) now) };
    now
}

/// Do it over and over again, from one time until another.
fn count(start: u64, end: u64, mut f: impl FnMut()) -> ! {
    while clock() < start {}
    let mut n = 0;
    while clock() < end {
        f();
        n += 1;
    }
    let _ = RESULT.send(n);
    exit()
}

/// Something that takes about `ticks`, without the kernel.
fn compute(ticks: u64) {
    let until = clock() + ticks;
    while clock() < until {}
}

/// What to do is in the lowest 4 bits. Then come the length in units of 1024 ticks, with
/// 16 bits, and when to start, in the same units.
#[no_mangle]
extern "C" fn main(argument: u64) -> ! {
    let start = (argument >> 20) << 10;
    let end = start + ((argument >> 4 & 0xffff) << 10);
    match argument & 15 {
        0 => count(start, end, || { let _ = EMPTY.acknowledge(); }),
        1 => count(start, end, || {
            compute(240); // 10 microseconds on Apple's processors
            let _ = EMPTY.acknowledge();
        }),
        2 => count(start, end, || {
            if TO_PARTNER.send(1).is_err() || FROM_PARTNER.receive().is_err() { stop() }
        }),
        // The partner. It runs until somebody stops it.
        3 => loop {
            if FROM_PARTNER.receive().is_err() || TO_PARTNER.send(1).is_err() { stop() }
        },
        4 => count(start, end, || drop(PAGE.write(1 << 20).unwrap())),
        5 => count(start, end, || compute(24)),
        _ => stop(),
    }
}
