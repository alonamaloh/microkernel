//! A program on the disk that never ends: `run programs/primes`, and stop it with Ctrl-C.
#![no_std]
#![no_main]

use user::println;

#[no_mangle]
extern "C" fn main() -> ! {
    let mut found = 0u64;
    let mut n = 2u64;
    let mut show = 1;
    loop {
        if (2..).take_while(|d| d * d <= n).all(|d| n % d != 0) {
            found += 1;
            if found == show {
                println!("prime number {found} is {n}");
                show *= 10;
            }
        }
        n += 1;
    }
}
