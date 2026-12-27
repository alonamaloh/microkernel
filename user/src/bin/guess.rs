//! A game on the disk that reads the keyboard: `guess`.
#![no_std]
#![no_main]

use user::session::{self, RANDOMNESS};
use user::{exit, print, println};

#[no_mangle]
extern "C" fn main() -> ! {
    let Ok(number) = RANDOMNESS.next() else {
        println!("this machine has no source of random numbers");
        exit()
    };
    let secret = number % 100 + 1;
    println!("I am thinking of a number from 1 to 100.");
    let mut buffer = [0; 20];
    for tries in 1.. {
        print!("your guess: ");
        let Some(line) = session::read_line(&mut buffer) else { break };
        match line.trim().parse::<u64>() {
            Ok(n) if n == secret => {
                println!("{n} is right, after {tries} tries!");
                break;
            }
            Ok(n) => println!("{n} is too {}", if n < secret { "small" } else { "large" }),
            Err(_) => println!("that is no number"),
        }
    }
    exit()
}
