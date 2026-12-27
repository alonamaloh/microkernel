//! A program on the disk that tests what programs there can do, and what they cannot:
//! `check`, or better `check welcome.txt +new.txt nothing`.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};
use user::network::NetError;
use user::session::{self, Heap, Helpers, CLOCK, OWN, RANDOMNESS};
use user::{exit, println, FileError, Files, Sender, NEWS};

const MS: u64 = 1_000_000;

#[global_allocator]
static HEAP: Heap = Heap::new(24, 10);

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

/// We have a folder of our own, and may use what the user has named. There must be no way to
/// anything else.
fn check_files() {
    let mut ours = session::files().unwrap();
    ours.write("a note", b"mine").unwrap();
    let mut buffer = [0; 100];
    assert_eq!(ours.read("a note", 0, &mut buffer), Ok(4));
    assert_eq!(&buffer[..4], b"mine");
    let _ = ours.make_folder("inside");
    ours.write("inside/deeper", b"too").unwrap();
    for path in ["..", "../..", "../../welcome.txt", "../hello", "inside/../../..", "/..", "./..",
        "inside/../../../welcome.txt", "a note/..", "../check/a note", "/../..//welcome.txt", "."] {
        assert_eq!(ours.size(path), Err(FileError::NotAllowed), "{path}");
        assert_eq!(ours.read(path, 0, &mut buffer), Err(FileError::NotAllowed), "{path}");
        assert_eq!(ours.write(path, b"x"), Err(FileError::NotAllowed), "{path}");
        assert_eq!(ours.remove(path), Err(FileError::NotAllowed), "{path}");
        assert_eq!(ours.narrow(path, false, 8), Err(FileError::NotAllowed), "{path}");
        assert_eq!(ours.list(path, |_, _| {}), Err(FileError::NotAllowed), "{path}");
    }
    // These are names like any others, and there is nothing with these names.
    for path in ["welcome.txt", "/welcome.txt", "programs/hello", "...", "data/check"] {
        assert_eq!(ours.size(path), Err(FileError::NotFound), "{path}");
    }
    for path in ["", "/", "//"] {
        assert_eq!(ours.remove(path), Err(FileError::NotAllowed), "{path}");
    }
    // Somebody else's handles, which are those with small numbers, are not ours to end.
    for number in 0..5000 {
        assert_eq!(ours.withdraw(number), Err(FileError::NotAllowed), "{number}");
    }
    // A large file, in pieces of odd sizes, and many small ones.
    ours.begin().unwrap();
    let mut line = [0; 777];
    for i in 0..300 {
        line.fill(i as u8);
        ours.append(&line).unwrap();
    }
    ours.commit("large").unwrap();
    assert_eq!(ours.size("large"), Ok(Some(300 * 777)));
    for i in [0, 1, 131, 299] {
        assert_eq!(ours.read("large", i * 777 + 5, &mut line), Ok(if i == 299 { 772 } else { 777 }));
        assert!(line[..772].iter().all(|b| *b == i as u8));
    }
    let _ = ours.make_folder("many");
    for i in 0..250u8 {
        let name = [b'a' + i / 26, b'a' + i % 26];
        ours.write(core::str::from_utf8(&name).unwrap(), &[i]).unwrap();
    }
    let mut count = 0;
    ours.list("", |_, _| count += 1).unwrap();
    assert_eq!(count, 250 + 4);
    println!("there is no way out of my own folder");

    // A narrower one for somebody else: only to read, and only what is inside.
    let number = ours.narrow("inside", false, 8).unwrap();
    let mut theirs = Files::connect(Sender(8), OWN, 9, 1 << 21).unwrap();
    assert_eq!(theirs.read("deeper", 0, &mut buffer), Ok(3));
    assert_eq!(theirs.size("../a note"), Err(FileError::NotAllowed));
    assert_eq!(theirs.write("deeper", b"x"), Err(FileError::NotAllowed));
    assert_eq!(theirs.narrow("", true, 10), Err(FileError::NotAllowed));
    let _ = theirs.narrow("deeper", false, 10).unwrap();
    let mut third = Files::connect(Sender(10), OWN, 16, (1 << 21) + 32).unwrap();
    assert_eq!(third.size(""), Ok(Some(3)));
    assert_eq!(third.size("x"), Err(FileError::NotFound));
    // Only from above can one end a handle. Then all below it end too.
    assert_eq!(theirs.withdraw(number), Err(FileError::NotAllowed));
    ours.withdraw(number).unwrap();
    assert!(theirs.size("deeper").is_err() && third.size("").is_err());
    assert!(Files::connect(Sender(8), OWN, 17, 1 << 21).is_err());
    assert!(Files::connect(Sender(10), OWN, 17, 1 << 21).is_err());
    println!("I can lend a part of it, and take that back");
}

/// `check FILE +FILE NOTHING`: we may read the first and change the second. The others may be
/// missing.
fn check_given(arguments: usize) {
    let mut buffer = [0; 100];
    let mut first = session::given(0).unwrap();
    assert!(first.read("", 0, &mut buffer).unwrap() > 0);
    assert_eq!(first.write("", b"x"), Err(FileError::NotAllowed));
    assert_eq!(first.size(".."), Err(FileError::NotAllowed));
    println!("I can read the file that you have named");
    if arguments < 2 {
        return;
    }
    let mut second = session::given(1).unwrap();
    second.write("", b"check was here\n").unwrap();
    assert_eq!(second.size(""), Ok(Some(15)));
    // The third argument was no file.
    assert_eq!(session::given(2).err(), Some(FileError::NotAllowed));
    println!("I can change the file with a + before its name");
}

/// The fourth argument is like `HOST:PORT`: we may connect to there, and nothing else.
fn check_network(word: &str) {
    let (host, port) = session::network_argument(word).unwrap();
    let mut network = session::given_network(3).unwrap();
    for _ in 0..50 {
        if network.address().is_ok() {
            break;
        }
        CLOCK.sleep(100 * MS).unwrap();
    }
    for (other, p) in [(host, port + 1), (host, port / 10), ("example.com", port), ("10.0.2.3", port),
        ("10.0.2", port), ("10.0.2.2.", port), ("10.0.2.2/", port), ("../connect/10.0.2.2", port)] {
        assert_eq!(network.connect(other, p).err(), Some(NetError::NotAllowed), "{other}:{p}");
    }
    for p in [80, port] {
        assert_eq!(network.listen(p), Err(NetError::NotAllowed));
    }
    for number in 0..2000 {
        assert_eq!(network.withdraw(number), Err(NetError::NotAllowed));
    }
    // The third argument allows nothing.
    assert_eq!(session::given_network(2).err(), Some(NetError::NotAllowed));
    let c = network.connect(host, port).unwrap();
    network.close(c).unwrap();
    println!("I can only connect to where you said");
}

fn check_memory() {
    let slot = 18;
    let memory = session::memory(1000, slot).unwrap();
    {
        let mut view = memory.write(memory.good_place(1 << 21)).unwrap();
        assert!(view.iter().all(|b| *b == 0), "somebody else's data");
        view.fill(7);
    }
    assert!(session::memory(1 << 30, slot + 1).is_err(), "so much memory cannot be there");
    println!("I can borrow memory");
}

fn check_randomness() {
    // Each bit should be 1 half of the time, and no number should come twice. A good generator
    // fails this less than once in a million years of tries.
    const N: usize = 2000;
    let mut numbers = [0; N];
    let mut ours = RANDOMNESS.generator().unwrap();
    for (i, n) in numbers.iter_mut().enumerate() {
        *n = if i % 2 == 0 { RANDOMNESS.next().unwrap() }
            else { ours.next() as u64 | (ours.next() as u64) << 32 };
    }
    for bit in 0..64 {
        let ones = numbers.iter().filter(|n| **n >> bit & 1 == 1).count();
        assert!((N / 2 - 250..N / 2 + 250).contains(&ones), "bit {bit} was 1 {ones} times");
    }
    numbers.sort_unstable();
    assert!(numbers.windows(2).all(|n| n[0] != n[1]), "a number came twice");
    println!("I can get random numbers");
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

/// Several threads get pieces of memory of many sizes, and give them back in any order. Nobody
/// may ever find something else in a piece than what they have written there.
fn check_heap() {
    let mut helpers = Helpers::new(4, 34, 1 << 23).unwrap();
    let seed = RANDOMNESS.next().unwrap() as usize;
    // At most 50 pieces of 8 KB for each, and one that is on its way. More than 2 MB, so that
    // large pages have to fit.
    HEAP.reserve(3 << 20).unwrap();
    helpers.run(|i| {
        let mut pieces: Vec<Vec<usize>> = Vec::new();
        let mut random = seed ^ i;
        for round in 0..20_000 {
            random = random.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            let (size, which) = (1 << ((random >> 60) % 13), random >> 33);
            let mark = round * 4 + i;
            if pieces.len() < 50 {
                let piece: Vec<usize> = (0..size / 8 + 1).map(|k| mark + k).collect();
                pieces.push(piece);
            } else {
                let piece = pieces.swap_remove(which % 50);
                assert!(piece.iter().enumerate().all(|(k, n)| *n == piece[0] + k));
                assert!(piece[0] % 4 == i, "this belongs to another thread");
            }
        }
    })
    .unwrap();
    // More than we have so far, and what does not exist.
    let mut large: Vec<u8> = Vec::with_capacity(5 << 20);
    large.resize(5 << 20, 1);
    assert!(Vec::<u8>::new().try_reserve(1 << 45).is_err());
    println!("4 threads shared a heap");
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 100];
    let arguments = session::arguments(&mut buffer);
    println!("my arguments are \"{arguments}\"");
    check_clock();
    check_files();
    if session::given(0).is_ok() {
        check_given(arguments.split_whitespace().count());
    }
    if let Some(word) = arguments.split_whitespace().nth(3) {
        check_network(word);
    }
    check_memory();
    check_randomness();
    check_helpers();
    check_heap();
    println!("everything works");
    exit()
}
