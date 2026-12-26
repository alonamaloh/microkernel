//! Runs the queue between two real threads, and against nonsense. The proofs say
//! that this works; here we check that they are about the right thing.

use queue::{Consumer, Link, Producer, CAPACITY, WORDS};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::sync::{Condvar, Mutex};

type Page = [AtomicU64; WORDS];
fn page() -> Page {
    [const { AtomicU64::new(0) }; WORDS]
}

/// Remembers one signal, like the kernel.
#[derive(Default)]
struct News(Mutex<bool>, Condvar);

struct Side<'a> {
    ours: &'a Page,
    theirs: &'a Page,
    to_them: &'a News,
    to_us: &'a News,
    sleeps: u64,
}

impl Link for Side<'_> {
    fn load(&mut self, i: usize) -> u64 {
        self.theirs[i].load(SeqCst)
    }
    fn store(&mut self, i: usize, v: u64) {
        self.ours[i].store(v, SeqCst)
    }
    fn signal(&mut self) {
        *self.to_them.0.lock().unwrap() = true;
        self.to_them.1.notify_one();
    }
    fn wait(&mut self) {
        self.sleeps += 1;
        let mut news = self.to_us.0.lock().unwrap();
        while !*news {
            news = self.to_us.1.wait(news).unwrap();
        }
        *news = false;
    }
}

/// Each side pauses now and then, so that the other has to sleep.
fn run(items: u64, producer_pauses: u64, consumer_pauses: u64) {
    let (a, b) = (page(), page());
    let (to_a, to_b) = (News::default(), News::default());
    let pause = |n: u64, every: u64| {
        if every != 0 && n % every == 0 {
            std::thread::sleep(std::time::Duration::from_micros(50));
        }
    };
    std::thread::scope(|s| {
        s.spawn(|| {
            let mut link = Side { ours: &a, theirs: &b, to_them: &to_b, to_us: &to_a, sleeps: 0 };
            let mut producer = Producer::new();
            for n in 0..items {
                pause(n, producer_pauses);
                assert!(producer.send(&mut link, n.wrapping_mul(n)));
            }
        });
        let mut link = Side { ours: &b, theirs: &a, to_them: &to_a, to_us: &to_b, sleeps: 0 };
        let mut consumer = Consumer::new();
        for n in 0..items {
            pause(n, consumer_pauses);
            assert_eq!(consumer.receive(&mut link), Some(n.wrapping_mul(n)));
        }
        println!("{items} items, the consumer slept {} times", link.sleeps);
    });
}

#[test]
fn fast() {
    run(20_000_000, 0, 0);
}

#[test]
fn slow_producer() {
    run(200_000, 100, 0);
}

#[test]
fn slow_consumer() {
    run(200_000, 0, 100);
}

/// The other side writes whatever it likes. A bad index would panic here.
struct Nonsense(u64, u64);
impl Nonsense {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        // Often something nearly right: that gets further.
        if self.0 % 4 == 0 { self.0 } else { self.1.wrapping_add(self.0 >> 8 & 0x1ff) }
    }
}
impl Link for Nonsense {
    fn load(&mut self, i: usize) -> u64 {
        assert!(i < WORDS);
        self.next()
    }
    fn store(&mut self, i: usize, v: u64) {
        assert!(i < WORDS);
        if i == 0 { self.1 = v.wrapping_sub(CAPACITY) }
    }
    fn signal(&mut self) {}
    fn wait(&mut self) {}
}

#[test]
fn nonsense() {
    let mut worked = 0;
    for seed in 1..100_000 {
        let mut link = Nonsense(seed, 0);
        let mut producer = Producer::new();
        while producer.send(&mut link, seed) { worked += 1; }
        let mut link = Nonsense(seed, 0);
        let mut consumer = Consumer::new();
        while consumer.receive(&mut link).is_some() { worked += 1; }
    }
    assert!(worked > 1000);
}
