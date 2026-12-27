//! A program on the disk that tests the clock, and what it may do with files:
//! `run programs/sleeper`.
#![no_std]
#![no_main]

use user::{exit, println, Clock, FileError, Files, Receiver, Sender, NEWS};

const OURS: Receiver = Receiver(2);
const CLOCK: Clock = Clock { server: Sender(1), reply: OURS };
const MS: u64 = 1_000_000;

#[no_mangle]
extern "C" fn main() -> ! {
    let start = CLOCK.now().unwrap();
    println!("the system started {} ms ago", start / MS);
    for time in [0, 1, 20, 5, 300] {
        let before = CLOCK.now().unwrap();
        CLOCK.sleep(time * MS).unwrap();
        let slept = CLOCK.now().unwrap() - before;
        assert!(slept >= time * MS, "slept only {slept} ns instead of {time} ms");
        println!("slept {time} ms, and {} us more", (slept - time * MS) / 1000);
    }
    // Wait for a message that never comes, but not for ever. Several alarms can be set.
    let before = CLOCK.now().unwrap();
    for time in [90, 30, 60] {
        CLOCK.alarm(OURS, time * MS).unwrap();
    }
    for time in [30, 60, 90] {
        assert_eq!(OURS.receive().unwrap().badge, NEWS);
        // Waiting on the same endpoint for the answer could swallow the next alarm, so
        // only look at the end.
        if time == 90 {
            let waited = CLOCK.now().unwrap() - before;
            assert!(waited >= time * MS && waited < 10 * time * MS, "waited {waited} ns");
        }
    }
    println!("all alarms came");

    // The shell may change files, but it does not pass that on.
    let mut files = Files::connect(Sender(3), OURS, 4, 1 << 20).unwrap();
    let mut start = [0; 8];
    assert_eq!(files.read("welcome.txt", 0, &mut start), Ok(8));
    assert_eq!(&start, b"Welcome!");
    assert_eq!(files.write("welcome.txt", b"gone"), Err(FileError::NotAllowed));
    assert_eq!(files.remove("welcome.txt"), Err(FileError::NotAllowed));
    println!("I can read files, but not change them");
    exit()
}
