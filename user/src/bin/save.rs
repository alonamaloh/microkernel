//! Saves what another program prints: `primes 100 | save +FILE`, or shorter `primes 100 > FILE`.
#![no_std]
#![no_main]

use user::session;
use user::{exit, println, FileError};

fn save() -> Result<(), FileError> {
    let mut file = session::given(0)?;
    let mut buffer = [0; 14_000];
    // Nobody sees the new file before it is complete.
    file.begin()?;
    loop {
        let n = session::read(&mut buffer);
        if n == 0 { return file.commit(""); }
        file.append(&buffer[..n])?;
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    if let Err(e) = save() { println!("{e}"); }
    exit()
}
