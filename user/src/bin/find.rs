//! Shows only the lines with a text: `fetch http://HOST/ | find WORD`, or `find WORD FILE`.
#![no_std]
#![no_main]

use user::session;
use user::{exit, print, println, FileError};

/// Longer lines count as several.
struct Lines<'a> { wanted: &'a [u8], line: [u8; 4096], length: usize }

impl Lines<'_> {
    fn add(&mut self, bytes: &[u8]) {
        for b in bytes {
            if *b != b'\n' {
                self.line[self.length] = *b;
                self.length += 1;
            }
            if *b == b'\n' || self.length == self.line.len() { self.show(); }
        }
    }

    fn show(&mut self) {
        let line = &self.line[..self.length];
        if self.wanted.is_empty() || line.windows(self.wanted.len()).any(|w| w == self.wanted) {
            for part in line.utf8_chunks() { print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" }); }
            println!();
        }
        self.length = 0;
    }
}

fn find(arguments: &str) -> Result<(), FileError> {
    let (wanted, file) = arguments.split_once(' ').unwrap_or((arguments, ""));
    let mut lines = Lines { wanted: wanted.as_bytes(), line: [0; 4096], length: 0 };
    let mut buffer = [0; 14_000];
    let (mut file, mut at) = (if file == "" { None } else { Some(session::given(1)?) }, 0);
    loop {
        let n = match &mut file {
            Some(file) => file.read("", at, &mut buffer)?,
            None => session::read(&mut buffer),
        };
        lines.add(&buffer[..n]);
        at += n;
        if n == 0 { break; }
    }
    if lines.length > 0 { lines.show(); }
    Ok(())
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 2000];
    if let Err(e) = find(session::arguments(&mut buffer)) { println!("{e}"); }
    exit()
}
