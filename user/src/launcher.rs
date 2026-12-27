//! What the shell can ask of the launcher, which starts programs and gives them their rights. The
//! shell itself cannot give any program anything: see user/SHELL.md.

use crate::{FileError, Files, Receiver, Sender};
use core::fmt;

// As with `session`, requests have their kind in the upper 8 bits.
/// Up to 7 more characters of a command line.
pub const TEXT: u64 = 16;
/// Run this line, and forget it: `PROGRAM ARGUMENTS`. The answer is the program's number.
pub const RUN: u64 = 17;
/// The number that the next program will get.
pub const NEXT: u64 = 18;
/// Stop the program with this number, and take everything back.
pub const STOP: u64 = 19;
/// The number of a program that has ended by itself. Nobody else gets it before we ask.
pub const ENDED: u64 = 20;
/// How many pages this program has, and in the lowest 16 bits how many threads.
pub const SIZE: u64 = 21;
/// How many pages nobody has.
pub const FREE: u64 = 22;
/// The right to use a disk, which comes with the answer: 0 is our own, 1 is for exchanging files.
pub const DISK: u64 = 23;

/// Larger answers are errors: with the numbers in `FileError`, or these.
pub const FAILED: u64 = 1 << 63;
pub const TOO_MANY: u64 = FAILED + 20;
pub const NO_PROGRAM: u64 = FAILED + 21;
pub const NO_MEMORY: u64 = FAILED + 22;

#[derive(Clone, Copy, PartialEq)]
pub enum RunError {
    File(FileError),
    TooMany,
    NoProgram,
    NoMemory,
}

impl RunError {
    pub fn number(self) -> u64 {
        match self {
            RunError::File(e) => FAILED + e as u64,
            RunError::TooMany => TOO_MANY,
            RunError::NoProgram => NO_PROGRAM,
            RunError::NoMemory => NO_MEMORY,
        }
    }
}

impl From<FileError> for RunError {
    fn from(e: FileError) -> RunError { RunError::File(e) }
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            RunError::File(e) => e.fmt(f),
            RunError::TooMany => f.write_str("there are too many programs already"),
            RunError::NoProgram => f.write_str("this is not a program"),
            RunError::NoMemory => f.write_str("there is not enough memory"),
        }
    }
}

/// The shell's side.
pub struct Launcher {
    pub server: Sender,
    pub reply: Receiver,
}

impl Launcher {
    fn ask(&self, kind: u64, value: u64) -> Result<u64, RunError> {
        match self.server.call(kind << 56 | value, self.reply) {
            Ok(answer) if answer < FAILED => Ok(answer),
            Ok(TOO_MANY) => Err(RunError::TooMany),
            Ok(NO_PROGRAM) => Err(RunError::NoProgram),
            Ok(NO_MEMORY) => Err(RunError::NoMemory),
            Ok(e) => Err(RunError::File(FileError::from_number(e))),
            Err(_) => Err(RunError::File(FileError::NoServer)),
        }
    }

    pub fn run(&self, line: &str) -> Result<usize, RunError> {
        for part in line.as_bytes().chunks(7) {
            let mut word = [0; 8];
            word[..part.len()].copy_from_slice(part);
            self.ask(TEXT, u64::from_le_bytes(word))?;
        }
        self.ask(RUN, 0).map(|t| t as usize)
    }

    pub fn next(&self) -> Option<usize> { self.ask(NEXT, 0).ok().map(|t| t as usize) }

    pub fn stop(&self, t: usize) { let _ = self.ask(STOP, t as u64); }

    pub fn ended(&self) -> Option<usize> { self.ask(ENDED, 0).ok().map(|t| t as usize) }

    /// Pages and threads.
    pub fn size(&self, t: usize) -> Option<(usize, usize)> {
        self.ask(SIZE, t as u64).ok().map(|n| ((n >> 16) as usize, (n & 0xffff) as usize))
    }

    pub fn free_pages(&self) -> usize { self.ask(FREE, 0).unwrap_or(0) as usize }

    /// Meet the file server for this disk. We get a final handle for all of it, without the right to
    /// pass it on. It comes into `slot`, and our buffer into the next one.
    pub fn disk(&self, which: u64, slot: u64, place: usize) -> Result<Files, FileError> {
        match self.server.call_into(DISK << 56 | which, self.reply, slot) {
            Ok(m) if m.value == 0 && m.gift => Files::connect(Sender(slot), self.reply, slot + 1, place),
            Ok(m) if m.value >= FAILED => Err(FileError::from_number(m.value)),
            _ => Err(FileError::NoServer),
        }
    }
}
