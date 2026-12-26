//! A program with 3 GB of memory. parent.rs starts it if the machine has enough:
//! try `MEMORY=4G ./boot.sh`. It writes to every page, and checks that they are
//! all different.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::{exit, stop, Sender, PAGE_SIZE};

const PARENT: Sender = Sender(0);

const PAGES: usize = 3 << 18;
// (The compiler would build an array of this size in its own memory.)
core::arch::global_asm!(".bss", ".balign 4096", "giant: .skip {}", const PAGES * PAGE_SIZE);
extern "C" {
    #[link_name = "giant"]
    static MEMORY: [[AtomicU64; PAGE_SIZE / 8]; PAGES];
}

#[no_mangle]
extern "C" fn main() -> ! {
    let memory = unsafe { &MEMORY };
    for (n, page) in memory.iter().enumerate() {
        if page[n % 512].swap(n as u64 + 1, Relaxed) != 0 {
            stop();
        }
    }
    let good = (0..PAGES).filter(|&n| memory[n][n % 512].load(Relaxed) == n as u64 + 1).count();
    let _ = PARENT.send(good as u64);
    exit()
}
