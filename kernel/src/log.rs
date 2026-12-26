//! Unverified. Once user programs run, the serial port belongs to the console
//! server. The kernel then behaves like a device: it writes its messages to a
//! live page that the server can read, and "interrupts" it.
//!
//! The page is a ring of 64-bit words, with up to 8 characters each. The first
//! word counts how many were ever written. user/src/bin/console.rs reads it.
//!
//! For the proofs in system.rs, this page is a device too: memory outside the
//! kernel that can change by itself.

use crate::image::Bytes;
use crate::machine::HIGH;
use core::cell::UnsafeCell;
use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};

#[link_section = ".user"] // users can see it, so it cannot be kernel memory
static PAGE: Bytes<4096> = Bytes(UnsafeCell::new([0; 4096]));
const FIRST: u64 = 16;
const WORDS: u64 = 512 - FIRST;

static WRITING: AtomicBool = AtomicBool::new(false);
/// Is there something that the console server has not been told about?
static NEWS: AtomicBool = AtomicBool::new(false);

pub fn physical_address() -> u64 {
    PAGE.0.get() as u64 - HIGH
}

struct Ring;

impl Write for Ring {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let words = unsafe { &*PAGE.0.get().cast::<[AtomicU64; 512]>() };
        for part in s.as_bytes().chunks(8) {
            let mut bytes = [0; 8];
            bytes[..part.len()].copy_from_slice(part);
            let count = words[0].load(SeqCst);
            words[(FIRST + count % WORDS) as usize].store(u64::from_le_bytes(bytes), SeqCst);
            words[0].store(count + 1, SeqCst);
        }
        Ok(())
    }
}

pub fn write_line(line: fmt::Arguments) {
    while WRITING.swap(true, SeqCst) {
        core::hint::spin_loop();
    }
    let _ = writeln!(Ring, "{line}");
    WRITING.store(false, SeqCst);
    NEWS.store(true, SeqCst);
}

/// Has anything been written since the last time we asked?
pub fn has_news() -> bool {
    NEWS.swap(false, SeqCst)
}
