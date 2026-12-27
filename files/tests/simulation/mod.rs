//! A disk in memory, whose power can fail.
#![allow(dead_code)] // no test uses all of it
use files::disk::{Device, Runs, BLOCK};
use files::store::Problem;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use vstd::prelude::Ghost;

pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }
}

pub struct State {
    pub now: Vec<[u8; BLOCK]>,
    /// All that was written since the last flush, and what was there before.
    pub maybe: BTreeMap<u64, Vec<[u8; BLOCK]>>,
    /// The power fails after so many more writes and flushes.
    pub left: usize,
    pub actions: usize,
}

#[derive(Clone)]
pub struct Disk(pub Rc<RefCell<State>>);

impl Disk {
    pub fn new(blocks: usize) -> Disk {
        let state = State { now: vec![[0; BLOCK]; blocks], maybe: BTreeMap::new(), left: usize::MAX, actions: 0 };
        Disk(Rc::new(RefCell::new(state)))
    }

    pub fn act(&self) -> bool {
        let mut s = self.0.borrow_mut();
        s.actions += 1;
        if s.left == 0 { return false; }
        s.left -= 1;
        true
    }

    /// Each sector has one of its possible contents.
    pub fn power_failure(&self, random: &mut Random) {
        let mut s = self.0.borrow_mut();
        for (b, all) in std::mem::take(&mut s.maybe) {
            for sector in 0..8 {
                let part = 512 * sector..512 * (sector + 1);
                let from = all[random.next(all.len())];
                s.now[b as usize][part.clone()].copy_from_slice(&from[part]);
            }
        }
        s.left = usize::MAX;
    }
}

impl Device for Disk {
    fn size(&self) -> u64 { self.0.borrow().now.len() as u64 }

    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> bool {
        if self.0.borrow().left == 0 { return false; }
        *to = self.0.borrow().now[b as usize];
        true
    }

    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> bool {
        let done = self.act();
        let mut s = self.0.borrow_mut();
        let old = s.now[b as usize];
        // Also when the power fails: perhaps some of it was written.
        s.maybe.entry(b).or_insert_with(|| vec![old]).push(*data);
        s.now[b as usize] = *data;
        done
    }

    fn flush(&mut self) -> bool {
        if !self.act() { return false; }
        self.0.borrow_mut().maybe.clear();
        true
    }
}

/// `Problem` has no text of its own.
pub trait Good<T> { fn good(self) -> T; }
impl<T> Good<T> for Result<T, Problem> {
    #[track_caller]
    fn good(self) -> T {
        self.unwrap_or_else(|p| panic!("{}", match p { Problem::Disk => "disk", Problem::Full => "full", Problem::Format => "format" }))
    }
}

impl Runs for Disk {
    /// When the power fails, any part of it may be there: so this is like many writes.
    fn write_run(&mut self, b: u64, data: &Vec<u8>) -> bool {
        assert!(data.len() % BLOCK == 0 && !data.is_empty());
        data.chunks(BLOCK).enumerate().fold(true, |ok, (i, c)| self.write(b + i as u64, c.try_into().unwrap()) && ok)
    }
}

pub fn nothing<T>() -> Ghost<T> { Ghost::assume_new_fallback(|| unreachable!()) }

