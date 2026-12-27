//! A program on the disk that says what day it is: `date`.
#![no_std]
#![no_main]

use user::session::CLOCK;
use user::{exit, println};

/// Year, month and day, from the days since the beginning of 1970.
fn calendar(mut days: u64) -> (u64, usize, u64) {
    let mut year = 1970;
    loop {
        let is_leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
        let february = if is_leap { 29 } else { 28 };
        for (i, length) in [31, february, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].into_iter().enumerate() {
            if days < length {
                return (year, i + 1, days + 1);
            }
            days -= length;
        }
        year += 1;
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    match CLOCK.date() {
        Ok(s) => {
            let (year, month, day) = calendar(s / 86400);
            println!("{year}-{month:02}-{day:02} {:02}:{:02}:{:02} UTC", s / 3600 % 24, s / 60 % 60, s % 60);
        }
        Err(_) => println!("this machine does not know the date"),
    }
    exit()
}
