//! The clock server. Only it can read the machine's clock. Others can ask for the time, or
//! to be told when some time has passed, or for the date: see `Clock` in the library.
//!
//! The kernel knows one alarm. We set it for whoever wants to wake up first.
#![no_std]
#![no_main]

use core::arch::asm;
use user::{give_up, restart, stop, Memory, Receiver, Sender, CLOCK_DATE, CLOCK_FORGET, CLOCK_NOW, CLOCK_ONLY, NEWS, NOWHERE};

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

/// Whoever sleeps, or waits for an alarm.
#[derive(Clone, Copy)]
struct Sleeper {
    until: u64,
    /// Our slot with the capability to wake them.
    slot: u32,
    /// By badge.
    who: u32,
}

/// Who sleeps, and until when. This is a heap: nobody wakes up before the one at half their
/// index. So the first is the next, and changes take only a few steps. The slots that
/// nobody uses come after them.
///
/// We keep all of this when we have to start again. So nobody wakes up too early because of that.
struct Sleepers {
    list: [Sleeper; MOST],
    count: usize,
    /// How many slots we have.
    room: usize,
    /// Where each slot is in the list, counted from `FIRST`.
    places: [u32; MOST],
    /// How many alarms each has, by badge. Nobody can have so many that there are none for others.
    each: [u32; BADGES],
    /// The slot of the alarm that each can replace, or 0.
    only: [u32; BADGES],
}

impl Sleepers {
    fn begin(&mut self, room: usize) {
        self.room = room;
        for i in 0..room {
            self.list[i].slot = (FIRST + i) as u32;
            self.places[i] = i as u32;
        }
    }

    /// After a restart: is each slot there once? We could have failed in the middle of a change.
    fn is_complete(&self) -> bool {
        self.count <= self.room && self.room <= MOST
            && (0..self.room).all(|i| self.list.get(self.places[i] as usize).is_some_and(|s| s.slot as usize == FIRST + i))
    }

    /// The slot for the next one who wants to sleep, if there is any left.
    fn free_slot(&self) -> Option<u64> { (self.count < self.room).then(|| self.list[self.count].slot as u64) }

    fn may_add(&self, who: u64, is_only: bool) -> bool {
        let is_new = |who: usize| !is_only || self.only[who] == 0;
        self.each.get(who as usize).is_some_and(|n| (*n as usize) < (self.room / 16).max(4) || !is_new(who as usize))
    }

    fn swap(&mut self, i: usize, j: usize) {
        self.list.swap(i, j);
        for k in [i, j] { self.places[self.list[k].slot as usize - FIRST] = k as u32; }
    }

    /// Whoever has just come into that slot sleeps until then. If this is their only alarm, then it replaces the last one.
    fn add(&mut self, until: u64, who: u64, is_only: bool) {
        let new = self.list[self.count].slot;
        self.list[self.count] = Sleeper { until, slot: new, who: who as u32 };
        self.each[who as usize] += 1;
        self.count += 1;
        self.rise(self.count - 1);
        if is_only {
            let old = core::mem::replace(&mut self.only[who as usize], new);
            if old != 0 {
                let _ = give_up(old as u64);
                self.remove(self.places[old as usize - FIRST] as usize);
            }
        }
    }

    /// The one to wake up next.
    fn first(&self) -> Option<(u64, u64)> { self.list[..self.count].first().map(|s| (s.until, s.slot as u64)) }

    /// The slot has to be empty by now.
    fn remove(&mut self, i: usize) {
        let Sleeper { slot, who, .. } = self.list[i];
        self.each[who as usize] -= 1;
        if self.only[who as usize] == slot { self.only[who as usize] = 0; }
        self.count -= 1;
        self.swap(i, self.count);
        if i < self.count {
            self.sink(i);
            self.rise(i);
        }
    }

    /// This one has gone, or its number belongs to somebody else now.
    fn forget(&mut self, who: u64) {
        if self.each.get(who as usize).is_none_or(|n| *n == 0) { return; }
        let mut i = 0;
        while i < self.count {
            if self.list[i].who as u64 == who {
                let _ = give_up(self.list[i].slot as u64);
                self.count -= 1;
                self.swap(i, self.count);
            } else {
                i += 1;
            }
        }
        (self.each[who as usize], self.only[who as usize]) = (0, 0);
        self.order();
    }

    /// Put them in order again.
    fn order(&mut self) { for i in (0..self.count / 2).rev() { self.sink(i); } }

    /// Move the one at this place in front of those that are later.
    fn rise(&mut self, mut i: usize) {
        while i > 0 && self.list[i].until < self.list[(i - 1) / 2].until {
            self.swap(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    }

    /// Move it behind those that are earlier.
    fn sink(&mut self, mut i: usize) {
        loop {
            let earlier = (2 * i + 1..(2 * i + 3).min(self.count)).min_by_key(|c| self.list[*c].until);
            match earlier {
                Some(c) if self.list[c].until < self.list[i].until => {
                    self.swap(i, c);
                    i = c;
                }
                _ => return,
            }
        }
    }
}

/// See restart.rs for this section.
#[link_section = ".keep"]
static mut SLEEPERS: Sleepers = Sleepers {
    list: [Sleeper { until: 0, slot: 0, who: 0 }; MOST], count: 0, room: 0, places: [0; MOST], each: [0; BADGES], only: [0; BADGES],
};

#[no_mangle]
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, our_slots: usize) -> ! {
    let sleepers = unsafe { &mut *(&raw mut SLEEPERS) };
    let room = our_slots.saturating_sub(FIRST + 1).min(MOST);
    // If there is no room for somebody, we use this slot to say so.
    let last_slot = (FIRST + room) as u64;
    if !restart::has_happened() {
        sleepers.begin(room);
    } else {
        if !sleepers.is_complete() {
            // Then all of them wake up now, and have to look at the time themselves.
            (sleepers.count, sleepers.each, sleepers.only) = (0, [0; BADGES], [0; BADGES]);
            sleepers.begin(room);
        }
        sleepers.order();
        // Whoever has just asked for something gets no answer, only a signal.
        let used = sleepers.count;
        for slot in sleepers.list[used..room].iter().map(|s| s.slot as u64).chain([last_slot]) {
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
        }
    }
    restart::is_possible("clock", our_slots, NOWHERE, restart::SIGNAL);
    // Its first register counts seconds since 1970.
    let calendar = CALENDAR.constant_registers(0).ok();
    // Time goes on, also after a restart.
    if !restart::has_happened() { restart::keep(0, clock()); }
    let (start, per_second) = (restart::kept(0), ticks_per_second());
    let mut alarm = u64::MAX;
    loop {
        // Wake up everybody whose time has come. A signal cannot get lost, and we never wait.
        while let Some((until, slot)) = sleepers.first() {
            if until > clock() {
                break;
            }
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
            sleepers.remove(0);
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
        } else if message.value >= CLOCK_NOW || slot == last_slot || !sleepers.may_add(message.badge, message.value & CLOCK_ONLY != 0) {
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
        } else {
            // One tick more, as the current one has begun already.
            let ticks = scale(message.value & !CLOCK_ONLY, per_second, 1_000_000_000) + 1;
            sleepers.add(clock().saturating_add(ticks), message.badge, message.value & CLOCK_ONLY != 0);
        }
    }
}
