//! A text editor: `edit +FILE`. It can only change this one file.
#![no_std]
#![no_main]

extern crate alloc;

#[path = "../document.rs"]
mod document;

use alloc::string::String;
use alloc::vec;
use core::fmt::{self, Write};
use document::{Document, Wish};
use user::session::{self, Heap};
use user::{exit, print, println, FileError, Files};

#[global_allocator]
static HEAP: Heap = Heap::new(16, 28);

struct Screen(String);

impl Write for Screen {
    fn write_str(&mut self, s: &str) -> fmt::Result { self.0.write_str(s) }
}

fn read(files: &mut Files) -> Result<String, FileError> {
    let size = match files.size("") {
        Ok(size) => size.ok_or(FileError::WrongKind)?,
        // It will be a new one.
        Err(FileError::NotFound) => return Ok(String::new()),
        Err(e) => return Err(e),
    };
    let mut bytes = vec![0; size];
    let n = files.read("", 0, &mut bytes)?;
    bytes.truncate(n);
    // Changing something else would damage it.
    String::from_utf8(bytes).map_err(|_| FileError::WrongKind)
}

fn write(files: &mut Files, text: &str) -> Result<(), FileError> {
    files.begin()?;
    files.append(text.as_bytes())?;
    files.commit("")
}

fn edit(name: &str) -> Result<(), FileError> {
    let mut files = session::given(0)?;
    let mut d = Document::new(&read(&mut files)?, 24, 80);
    // Where is the cursor, if it goes as far as it can? The answer comes like a key.
    print!("\x1b[999;999H\x1b[6n");
    let mut screen = Screen(String::new());
    loop {
        d.draw(name, &mut screen);
        print!("{}", screen.0);
        screen.0.clear();
        let Some(key) = session::read_key() else { break };
        match d.key(key) {
            Wish::Nothing => {}
            Wish::Quit => break,
            Wish::Save => match write(&mut files, &d.text()) {
                Ok(()) => (d.has_changed, d.message) = (false, String::from("saved")),
                Err(e) => { let _ = write!(d.message, "NOT saved: {e}"); }
            },
        }
    }
    println!("\x1b[2J\x1b[1;1H");
    Ok(())
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 2000];
    let line = session::arguments(&mut buffer);
    match line.split_whitespace().next() {
        None => println!("which file? For example: edit +notes.txt. Without the +, I cannot save anything."),
        Some(name) => if let Err(e) = edit(name) { println!("{e}"); },
    }
    exit()
}
