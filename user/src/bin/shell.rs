//! The shell. It squares numbers, shows files from the disk, and runs programs from there.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicBool, Ordering::Relaxed};
use user::{exit, print, println, stop, FileError, Files, Gift, Memory, Receiver, Sender, Slots};
use user::{Threads, GRANT, LAST_WORDS, NEWS, PAGE_SIZE, RECEIVE, SEND, SLOTS};

// Our slots:
const CONSOLE: u64 = 0;
/// Keys arrive here, and the news that a program has ended.
const KEYS: Receiver = Receiver(1);
const SQUARE: Sender = Sender(2);
const SQUARE_REPLY: Receiver = Receiver(3);
const FILE_SERVER: Sender = Sender(4);
const FILE_REPLY: Receiver = Receiver(5);
/// For the programs that we start, one at a time.
const THREADS: Threads = Threads { slot: 6, count: 1 };
const THEIR_SLOTS: Slots = Slots { slot: 7, count: SLOTS as usize };
const MEMORY: Memory = Memory { slot: 8, pages: 0x2000, first: 0 };
const FILE_BUFFER: u64 = 9;
const IMAGE: u64 = 10;
/// For the programs that we start too: the clock, an endpoint of their own, and files.
const CLOCK: u64 = 11;
const THEIR_ENDPOINT: u64 = 12;
const THEIR_FILES: u64 = 13;
const EMPTY_SLOTS: [u64; 9] = [16, 17, 18, 19, 20, 21, 22, 23, 24];

// Where we map things, as page numbers.
const FILE_BUFFER_AT: usize = 0;
const IMAGE_AT: usize = 0x1_0000;
const LOADING_AT: usize = 0x2_0000;

const CTRL_C: u8 = 3;
const CTRL_D: u8 = 4;
const BACKSPACE: u8 = 8;
const DELETE: u8 = 127; // what a Mac sends for backspace

const MAX_DIGITS: usize = 9; // so that the square fits in 64 bits

/// Was there a Ctrl-D while a program was running?
static INPUT_ENDED: AtomicBool = AtomicBool::new(false);

/// The next key, unless some news arrives.
fn read_key() -> Option<u8> {
    match KEYS.receive() {
        Ok(message) if message.badge == NEWS => None,
        Ok(message) => Some(message.value as u8),
        Err(_) => stop(),
    }
}

struct Line {
    bytes: [u8; 100],
    length: usize,
}

impl Line {
    fn text(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.length]).unwrap_or("")
    }

    fn is_number(&self) -> bool {
        self.length > 0 && self.bytes[..self.length].iter().all(u8::is_ascii_digit)
    }
}

/// Read a line, or `None` at the end of the input. Keys that mean nothing are ignored.
fn read_line() -> Option<Line> {
    let mut line = Line { bytes: [0; 100], length: 0 };
    if INPUT_ENDED.load(Relaxed) {
        return None;
    }
    loop {
        let Some(key) = read_key() else { continue };
        match key {
            CTRL_D => return None,
            CTRL_C => {
                println!();
                line.length = 0;
                return Some(line);
            }
            b'\r' => {
                println!();
                return Some(line);
            }
            BACKSPACE | DELETE if line.length > 0 => {
                line.length -= 1;
                print!("\x08 \x08"); // back, overwrite, back
            }
            b'0'..=b'9' if line.is_number() && line.length == MAX_DIGITS => {}
            b' '..=b'~' if line.length < line.bytes.len() => {
                line.bytes[line.length] = key;
                line.length += 1;
                print!("{}", key as char);
            }
            _ => {}
        }
    }
}

fn list(files: &mut Files, path: &str) -> Result<(), FileError> {
    files.list(path, |name, size| match size {
        // macOS puts many files there that say things about others.
        _ if name.starts_with('.') => {}
        Some(size) => println!("{size:>10}  {name}"),
        None => println!("            {name}/"),
    })
}

fn show(files: &mut Files, path: &str) -> Result<(), FileError> {
    let mut buffer = [0; 512];
    let mut at = 0;
    loop {
        let n = files.read(path, at, &mut buffer)?;
        for part in buffer[..n].utf8_chunks() {
            print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" });
        }
        at += n;
        if n < buffer.len() {
            return Ok(());
        }
    }
}

/// `write FILE TEXT`
fn write(files: &mut Files, argument: &str) -> Result<(), FileError> {
    let (path, text) = argument.split_once(' ').unwrap_or((argument, ""));
    files.begin()?;
    files.append(text.trim().as_bytes())?;
    files.append(b"\n")?;
    files.commit(path)
}

/// `copy FROM TO`
fn copy(files: &mut Files, argument: &str) -> Result<(), FileError> {
    let Some((from, to)) = argument.split_once(' ') else { return Err(FileError::NotFound) };
    let mut buffer = [0; 4 * PAGE_SIZE];
    let mut at = 0;
    files.begin()?;
    loop {
        let n = files.read(from, at, &mut buffer)?;
        files.append(&buffer[..n])?;
        at += n;
        if n < buffer.len() {
            return files.commit(to.trim());
        }
    }
}

fn remove(files: &mut Files, path: &str) -> Result<(), FileError> {
    files.remove(path)
}

fn folder(files: &mut Files, path: &str) -> Result<(), FileError> {
    files.make_folder(path)
}

/// Load a program, and wait until it ends.
fn run(files: &mut Files, path: &str) -> Result<(), FileError> {
    let Some(size) = files.size(path)? else { return Err(FileError::WrongKind) };
    let pages = size.div_ceil(PAGE_SIZE);
    if pages == 0 || pages > MEMORY.pages / 2 {
        println!("this cannot be a program");
        return Ok(());
    }
    let (image, rest) = MEMORY.split(pages, IMAGE).unwrap();
    let thread = THREADS.get(0);
    let mut loaded = None;
    let mut result = Ok(());
    {
        let mut view = image.write(image.good_place(IMAGE_AT)).unwrap();
        match files.read(path, 0, &mut view[..size]) {
            Err(e) => result = Err(e),
            Ok(n) if n < size || !is_program(&view[..size]) => println!("this is not a program"),
            Ok(_) => {
                thread.equip(THEIR_SLOTS).unwrap();
                thread.give(Gift { slot: CONSOLE, rights: SEND }, 0).unwrap();
                thread.give(Gift { slot: CLOCK, rights: SEND }, 1).unwrap();
                let all = SEND | RECEIVE | GRANT;
                thread.give(Gift { slot: THEIR_ENDPOINT, rights: all }, 2).unwrap();
                thread.give(Gift { slot: THEIR_FILES, rights: SEND }, 3).unwrap();
                thread.give(Gift { slot: KEYS.0, rights: SEND }, LAST_WORDS).unwrap();
                match thread.load(&view[..size], rest, &EMPTY_SLOTS, LOADING_AT, 0, 1) {
                    Ok(l) => loaded = Some(l),
                    Err(e) => println!("cannot load it: {e:?}"),
                }
            }
        }
    }
    if let Some(l) = loaded {
        loop {
            match read_key() {
                None => break, // it has ended
                Some(CTRL_C) => {
                    thread.stop().unwrap();
                    println!("\nstopped");
                    break;
                }
                Some(CTRL_D) => INPUT_ENDED.store(true, Relaxed),
                Some(_) => {} // it cannot read keys yet
            }
        }
        thread.clean_up(l).unwrap();
        // Nobody else may still send there, when the next program uses it.
        user::revoke(THEIR_ENDPOINT).unwrap();
    }
    image.merge(rest).unwrap();
    result
}

/// Does this look like something that `Thread::load` understands? All our programs start
/// like that: see child.ld.
fn is_program(image: &[u8]) -> bool {
    let word = |i: usize| {
        image.get(8 * i..8 * i + 8).map_or(0, |b| u64::from_le_bytes(b.try_into().unwrap()))
    };
    const START: u64 = 0x4000_0000;
    let [entry, text, rodata, data, bottom, top, file] = [0, 1, 2, 3, 4, 5, 6].map(word);
    let limit = START + (MEMORY.pages / 2 * PAGE_SIZE) as u64;
    let page = PAGE_SIZE as u64;
    START <= entry && entry < text && text <= rodata && rodata <= data && data < bottom
        && bottom < top && top < limit && START <= file && file <= data
        && [text, rodata, data, bottom, top].iter().all(|a| a % page == 0)
        && image.len() as u64 <= data - START
}

fn help() {
    println!("a number        shows its square");
    println!("list [folder]   shows what is on the disk");
    println!("show FILE       shows a text");
    println!("run FILE        runs a program. Ctrl-C stops it");
    println!("write FILE TEXT makes a file with this line");
    println!("copy FILE NEW   copies a file");
    println!("folder NAME     makes a folder");
    println!("remove FILE     deletes a file or an empty folder");
}

#[no_mangle]
extern "C" fn main() -> ! {
    // The busy program sends us a 0 when it is done, so that its output comes first.
    while read_key() != Some(0) {}
    println!("Type a number and press Enter to get its square, or help. Ctrl-D ends.");
    let mut files = None;
    loop {
        print!("> ");
        let Some(line) = read_line() else { break };
        let text = line.text().trim();
        let (command, argument) = text.split_once(' ').unwrap_or((text, ""));
        let argument = argument.trim();
        if line.is_number() {
            let n = text.parse().unwrap_or(0);
            match SQUARE.call(n, SQUARE_REPLY) {
                Ok(square) => println!("its square is {square}"),
                Err(e) => println!("the square server did not answer: {e:?}"),
            }
            continue;
        }
        let what: fn(&mut Files, &str) -> Result<(), FileError> = match command {
            "" => continue,
            "list" => list,
            "show" if argument != "" => show,
            "run" if argument != "" => run,
            "write" if argument != "" => write,
            "copy" if argument != "" => copy,
            "folder" if argument != "" => folder,
            "remove" if argument != "" => remove,
            _ => {
                help();
                continue;
            }
        };
        if files.is_none() {
            files = Files::connect(FILE_SERVER, FILE_REPLY, FILE_BUFFER, FILE_BUFFER_AT).ok();
        }
        let result = match &mut files {
            Some(files) => what(files, argument),
            None => Err(FileError::NoServer),
        };
        if let Err(e) = result {
            println!("{e}");
        }
    }
    println!("\ngoodbye");
    exit()
}
