//! A program on the disk that makes a password that nobody can guess: `password`, or
//! `password LENGTH`.
#![no_std]
#![no_main]

use user::session::{self, RANDOMNESS};
use user::{exit, println};

// Without those that look like others: 0 and O, 1 and l and I.
const LETTERS: &[u8] = b"23456789abcdefghijkmnopqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ";

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 100];
    let length = match session::arguments(&mut buffer).trim() {
        "" => Some(20),
        n => n.parse().ok().filter(|n| (1..=100).contains(n)),
    };
    let Some(length) = length else {
        println!("usage: password [LENGTH], with a length from 1 to 100");
        exit()
    };
    let Ok(mut random) = RANDOMNESS.generator() else {
        println!("this machine has no source of random numbers");
        exit()
    };
    let mut password = [0; 100];
    for place in &mut password[..length] {
        // Take 6 bits, and try again if there is no such letter: so all are equally likely.
        *place = loop {
            if let Some(letter) = LETTERS.get(random.next() as usize % 64) {
                break *letter;
            }
        };
    }
    println!("{}", core::str::from_utf8(&password[..length]).unwrap());
    exit()
}
