//! A program on the disk that tests what programs there can do: `check`.
#![no_std]
#![no_main]

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::session::{self, Helpers, CLOCK, OWN};
use user::{exit, println, FileError, NEWS};

const MS: u64 = 1_000_000;

fn check_clock() {
    println!("the system started {} ms ago", CLOCK.now().unwrap() / MS);
    for time in [0, 1, 20, 5, 100] {
        let before = CLOCK.now().unwrap();
        CLOCK.sleep(time * MS).unwrap();
        let slept = CLOCK.now().unwrap() - before;
        assert!(slept >= time * MS, "slept only {slept} ns instead of {time} ms");
    }
    // Wait for a message that never comes, but not for ever. Several alarms can be set.
    let before = CLOCK.now().unwrap();
    for time in [90, 30, 60] {
        CLOCK.alarm(OWN, time * MS).unwrap();
    }
    for _ in 0..3 {
        assert_eq!(OWN.receive().unwrap().badge, NEWS);
    }
    // Waiting on the same endpoint for the answer could have swallowed an alarm, so only
    // look at the clock now.
    let waited = CLOCK.now().unwrap() - before;
    assert!(waited >= 90 * MS && waited < 900 * MS, "waited {waited} ns");
    println!("all alarms came");
}

/// The shell may change files, but it does not pass that on.
fn check_files() {
    let mut files = session::files().unwrap();
    let mut start = [0; 8];
    assert_eq!(files.read("welcome.txt", 0, &mut start), Ok(8));
    assert_eq!(&start, b"Welcome!");
    assert_eq!(files.write("welcome.txt", b"gone"), Err(FileError::NotAllowed));
    assert_eq!(files.remove("welcome.txt"), Err(FileError::NotAllowed));
    println!("I can read files, but not change them");
}

fn check_memory() {
    let slot = 16;
    let memory = session::memory(1000, slot).unwrap();
    {
        let mut view = memory.write(memory.good_place(1 << 21)).unwrap();
        assert!(view.iter().all(|b| *b == 0), "somebody else's data");
        view.fill(7);
    }
    assert!(session::memory(1 << 30, slot + 1).is_err(), "so much memory cannot be there");
    println!("I can borrow memory");
}

fn check_helpers() {
    let mut helpers = Helpers::new(4, 20, 1 << 22).unwrap();
    let sum = AtomicU64::new(0);
    for _ in 0..5 {
        helpers.run(|i| {
            for _ in 0..1000 {
                sum.fetch_add(i as u64, Relaxed);
            }
        })
        .unwrap();
    }
    assert_eq!(sum.load(Relaxed), 5 * 1000 * (1 + 2 + 3));
    println!("4 helpers worked in my memory");
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 100];
    println!("my arguments are \"{}\"", session::arguments(&mut buffer));
    check_clock();
    check_files();
    check_memory();
    check_helpers();
    println!("everything works");
    exit()
}
