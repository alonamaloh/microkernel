//! A program on the disk: `run programs/hello`.
#![no_std]
#![no_main]

use user::{exit, println};

#[no_mangle]
extern "C" fn main() -> ! {
    println!("hello from a program that was loaded from the disk");
    exit()
}
