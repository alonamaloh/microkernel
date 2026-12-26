//! Computes for a long time without a single system call. Before there was a
//! timer, nobody else could have run until it finished.
#![no_std]
#![no_main]

use user::{println, Receiver, Sender};

const SHELL: Sender = Sender(1);
const NEVER: Receiver = Receiver(2);

const LIMIT: u32 = 2_000_000;

fn is_prime(n: u32) -> bool {
    n >= 2 && (2..).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

#[no_mangle]
extern "C" fn main() -> ! {
    let primes = (0..LIMIT).filter(|&n| is_prime(n)).count();
    // An interrupt that damaged our registers would probably change the count.
    assert_eq!(primes, 148_933);
    println!("the busy program is done: {primes} primes below {LIMIT}");
    let _ = SHELL.send(0); // it can start
    NEVER.wait_forever()
}
