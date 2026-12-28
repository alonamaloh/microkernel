//! For the tests: takes as much of the disk as it can get. Something must be left for the user. `fill empty` gives
//! it back.
#![no_std]
#![no_main]

use core::fmt::Write;
use user::session;
use user::text::Text;
use user::{exit, println, FileError};

fn name(n: usize) -> Text {
    let mut name = Text::EMPTY;
    let _ = write!(name, "part{n}");
    name
}

fn fill(empty: bool) -> Result<usize, FileError> {
    let mut files = session::files()?;
    let mut size = 1 << 20;
    let mut n = 0;
    if empty {
        while files.remove(name(n).as_str()).is_ok() { n += 1; }
        return Ok(n);
    }
    let some = [b'x'; 16384];
    let mut total = 0;
    while size >= some.len() {
        let mut one = || -> Result<(), FileError> {
            files.begin()?;
            for _ in 0..size / some.len() { files.append(&some)?; }
            files.commit(name(n).as_str())
        };
        match one() {
            Ok(()) => (total, n) = (total + size, n + 1),
            Err(FileError::Full) => size /= 2,
            Err(e) => return Err(e),
        }
    }
    Ok(total >> 20)
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 100];
    let empty = session::arguments(&mut buffer) == "empty";
    match fill(empty) {
        Ok(n) if empty => println!("removed {n} files"),
        Ok(n) => println!("I got {n} MB of the disk, and no more"),
        Err(e) => println!("{e}"),
    }
    exit()
}
