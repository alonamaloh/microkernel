//! The clock server. Only it can read the machine's clock. Others can ask for the time, or
//! to be told when some time has passed, or for the date: see `Clock` in the library.
//!
//! The kernel knows one alarm. We set it for whoever wants to wake up first.
#![no_std]
#![no_main]

use core::arch::asm;
use user::{give_up, stop, Memory, Receiver, Sender, CLOCK_DATE, CLOCK_FORGET, CLOCK_NOW, NEWS};

const CLIENTS: Receiver = Receiver(0);
/// The machine's calendar, a device with a battery. We can only read it.
const CALENDAR: Memory = Memory::page(1);
/// From here on, a slot for everybody who sleeps, with what we need to wake them up.
const FIRST: usize = 16;
const MOST: usize = 1 << 16;
/// Badges are smaller: see the launcher.
const BADGES: usize = 1400;

fn clock() -> u64 {
    let now: u64;
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) now) };
    now
}

fn ticks_per_second() -> u64 {
    let n: u64;
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) n) };
    n
}

/// `a * b / c`, for products that need more than 64 bits.
fn scale(a: u64, b: u64, c: u64) -> u64 {
    (a as u128 * b as u128 / c as u128).min(u64::MAX as u128) as u64
}

/// Who sleeps, and until when. This is a heap: nobody wakes up before the one at half their
/// index. So the first is the next, and changes take only a few steps. The slots that
/// nobody uses come after them. The last number says who it is, by badge.
struct Sleepers {
    list: &'static mut [(u64, u32, u32)],
    count: usize,
    /// How many alarms each has, by badge. Nobody can have so many that there are none for others.
    each: &'static mut [u32; BADGES],
}

impl Sleepers {
    /// The slot for the next one who wants to sleep, if there is any left.
    fn free_slot(&self) -> Option<u64> {
        self.list.get(self.count).map(|(_, slot, _)| *slot as u64)
    }

    fn may_add(&self, who: u64) -> bool {
        self.each.get(who as usize).is_some_and(|n| (*n as usize) < (self.list.len() / 16).max(4))
    }

    /// Whoever has just come into that slot sleeps until then.
    fn add(&mut self, until: u64, who: u64) {
        let mut i = self.count;
        self.list[i].0 = until;
        self.list[i].2 = who as u32;
        self.each[who as usize] += 1;
        self.count += 1;
        while i > 0 && self.list[i].0 < self.list[(i - 1) / 2].0 {
            self.list.swap(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    }

    /// The one to wake up next.
    fn first(&self) -> Option<(u64, u64)> {
        self.list[..self.count].first().map(|(until, slot, _)| (*until, *slot as u64))
    }

    fn remove_first(&mut self) {
        self.each[self.list[0].2 as usize] -= 1;
        self.count -= 1;
        self.list.swap(0, self.count);
        self.sink(0);
    }

    /// This one has gone, or its number belongs to somebody else now.
    fn forget(&mut self, who: u64) {
        if self.each.get(who as usize).is_none_or(|n| *n == 0) { return; }
        let mut i = 0;
        while i < self.count {
            if self.list[i].2 as u64 == who {
                let _ = give_up(self.list[i].1 as u64);
                self.count -= 1;
                self.list.swap(i, self.count);
            } else {
                i += 1;
            }
        }
        self.each[who as usize] = 0;
        // Put them in order again.
        for i in (0..self.count / 2).rev() { self.sink(i); }
    }

    /// Move the one at this place behind those that are earlier.
    fn sink(&mut self, mut i: usize) {
        loop {
            let earlier = (2 * i + 1..(2 * i + 3).min(self.count)).min_by_key(|c| self.list[*c].0);
            match earlier {
                Some(c) if self.list[c].0 < self.list[i].0 => {
                    self.list.swap(i, c);
                    i = c;
                }
                _ => return,
            }
        }
    }
}

#[no_mangle]
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, our_slots: usize) -> ! {
    static mut LIST: [(u64, u32, u32); MOST] = [(0, 0, 0); MOST];
    static mut EACH: [u32; BADGES] = [0; BADGES];
    let each = unsafe { &mut *(&raw mut EACH) };
    let list = unsafe { &mut *(&raw mut LIST) };
    let count = our_slots.saturating_sub(FIRST + 1).min(MOST);
    for (i, place) in list[..count].iter_mut().enumerate() {
        place.1 = (FIRST + i) as u32;
    }
    // If there is no room for somebody, we use this slot to say so.
    let last_slot = (FIRST + count) as u64;
    let mut sleepers = Sleepers { list: &mut list[..count], count: 0, each };
    // Its first register counts seconds since 1970.
    let calendar = CALENDAR.constant_registers(0).ok();
    let (start, per_second) = (clock(), ticks_per_second());
    let mut alarm = u64::MAX;
    loop {
        // Wake up everybody whose time has come. A signal cannot get lost, and we never wait.
        while let Some((until, slot)) = sleepers.first() {
            if until > clock() {
                break;
            }
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
            sleepers.remove_first();
        }
        let next = sleepers.first().map_or(u64::MAX, |(until, _)| until);
        if next != alarm {
            alarm = next;
            let _ = CLIENTS.acknowledge_until(alarm);
        }

        let slot = sleepers.free_slot().unwrap_or(last_slot);
        let Ok(message) = CLIENTS.receive_into(Sender(slot)) else { stop() };
        if message.badge == NEWS {
            alarm = u64::MAX; // the kernel only tells us once
        } else if message.badge == 1 && !message.gift && message.value & CLOCK_FORGET == CLOCK_FORGET {
            sleepers.forget(message.value & 0xffff_ffff);
        } else if !message.gift {
            // We do not know whom to tell.
        } else if message.value == CLOCK_NOW {
            let _ = Sender(slot).try_send(scale(clock() - start, 1_000_000_000, per_second));
            let _ = give_up(slot);
        } else if let (CLOCK_DATE, Some(calendar)) = (message.value, &calendar) {
            let _ = Sender(slot).try_send(calendar.read32(0) as u64);
            let _ = give_up(slot);
        } else if message.value > CLOCK_NOW || slot == last_slot || !sleepers.may_add(message.badge) {
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
        } else {
            // One tick more, as the current one has begun already.
            let ticks = scale(message.value, per_second, 1_000_000_000) + 1;
            sleepers.add(clock().saturating_add(ticks), message.badge);
        }
    }
}
