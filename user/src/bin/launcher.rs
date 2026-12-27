//! The launcher. It starts programs from the disk, any number at a time, and manages them: it gives
//! them threads, memory, and capabilities, and takes everything back when they end. See `session`
//! in the library for what they can ask for.
//!
//! It alone decides what programs may use: what the command line names, and a folder of their own. The
//! shell tells us the command line, but has no way to give a program anything. See user/SHELL.md.
//!
//! The verified library decides all of that: see files/src/launch.rs. Only the system calls are left
//! for us. What each has to do is in the library, at `Hands`.
//!
//! We wait at one endpoint for everything: the shell, requests from programs, and news that some
//! thread has ended. Badges say who it is.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use core::str::from_utf8;
use files::launch::{self, Event, Hands};
use user::launcher::{RunError, FAILED};
use user::network::Network;
use user::session::{self, network_argument, Heap, ALL_SLOTS, GIVEN, INPUT_SLOT, LAST_PART, MOST_GIVEN};
use user::{give_up, println, revoke, stop, Endpoints, FileError, Files, Gift};
use user::{Loaded, Memory, Receiver, Sender, Slots, Thread, Threads};
use user::{GRANT, LAST_WORDS, NEWS, PAGE_SIZE, RECEIVE, SEND};

// Our slots:
const CONSOLE: u64 = 0;
const EVENTS: Receiver = Receiver(1);
const THREADS: u64 = 2;
const OUR_MEMORY: u64 = 3;
const ENDPOINTS: u64 = 4;
const SPARE_SLOTS: u64 = 5;
/// The shell receives here: what programs want to read, and our signal that one has ended.
const INPUT: u64 = 6;
const FILE_SERVER: Sender = Sender(8);
const FILE_REPLY: Receiver = Receiver(9);
const CLOCK: u64 = 10;
const FILE_BUFFER: u64 = 11;
const NETWORK: Sender = Sender(12);
/// We only ask one server at a time, so the answers can all come to the same place.
const NETWORK_REPLY: Receiver = FILE_REPLY;
/// The second disk, for exchanging files with other computers.
const EXCHANGE_SERVER: Sender = Sender(13);
const RANDOMNESS: u64 = 14;
// (Slot 15 is special: see `LAST_WORDS`.)
const NETWORK_BUFFER: u64 = 16;
const EXCHANGE_BUFFER: u64 = 17;
/// What the shell may use on the two disks.
const FOR_SHELL: [u64; 2] = [18, 19];
/// From here on, `FOR_EACH` for every thread: see `slot_of`. The others come after that.
const FIRST: u64 = 20;
const FOR_EACH: u64 = 12;

// Which of these for what:
const ITS_SLOTS: u64 = 0;
const ITS_ENDPOINT: u64 = 1;
const ITS_PIECES: u64 = 2; // and 8 more
/// For the capability to answer it later.
const ITS_REPLY: u64 = 11;

// Who sends us something, by badge.
const FROM_SHELL: u64 = 1;
const FROM_PROGRAMS: u64 = 100;

/// The programs' own folders are in this one.
const DATA: &str = "data";

// These are the sizes of our tables. What we really have depends on the machine.
const MOST_THREADS: usize = 256;
const MOST_PIECES: usize = 512;
/// What nobody has can lie between all others.
const MOST_FREE: usize = MOST_PIECES + 2 * MOST_THREADS + 2;
const MOST_SPARE: usize = 1024;

// Where we map things, as page numbers.
const FILE_BUFFER_AT: usize = 0;
const NETWORK_BUFFER_AT: usize = 0x100;
const EXCHANGE_BUFFER_AT: usize = 0x180;
const IMAGE_AT: usize = 0x10_0000;
const LOADING_AT: usize = 0x20_0000;
const HEAP_AT: usize = 0x40_0000;

/// From a small part of our memory. We need it only for a moment now and then.
#[global_allocator]
static HEAP: Heap = Heap::new(0, 0);
const HEAP_PAGES: usize = 64;

// The library, and those who ask us, have to mean the same with these numbers.
const _: () = {
    use user::launcher as l;
    assert!(session::MEMORY == launch::MEMORY && session::ENTRY == launch::ENTRY && session::HELPER == launch::HELPER);
    assert!(session::WAIT == launch::WAIT && session::ARGUMENTS == launch::ARGUMENTS && session::FAILED == launch::NO_ANSWER);
    assert!(l::TEXT == launch::TEXT && l::RUN == launch::RUN && l::NEXT == launch::NEXT && l::STOP == launch::STOP);
    assert!(l::ENDED == launch::ENDED && l::SIZE == launch::SIZE && l::FREE == launch::FREE && l::DISK == launch::DISK);
    assert!(l::FAILED == launch::FIRST_ERROR && l::TOO_MANY == launch::TOO_MANY && MOST_GIVEN as usize == files::whole::MOST_NAMED);
};

// ------------------------------------------------------------------- Supplies

/// Slots of ours that are empty.
struct Spare {
    list: [u64; MOST_SPARE],
    count: usize,
}

impl Spare {
    fn take(&mut self) -> Option<u64> {
        self.count = self.count.checked_sub(1)?;
        Some(self.list[self.count])
    }

    fn put_back(&mut self, slot: u64) {
        self.list[self.count] = slot;
        self.count += 1;
    }
}

/// The memory that no program has: pieces in the order of their addresses. No two of them
/// touch, as we join those.
struct FreeMemory {
    pieces: [Memory; MOST_FREE],
    count: usize,
}

impl FreeMemory {
    fn take(&mut self, pages: usize, spare: &mut Spare) -> Option<Memory> {
        let i = self.pieces[..self.count].iter().position(|p| p.pages >= pages && pages > 0)?;
        let piece = self.pieces[i];
        if piece.pages == pages {
            self.pieces.copy_within(i + 1..self.count, i);
            self.count -= 1;
            return Some(piece);
        }
        let slot = spare.take()?;
        let (taken, rest) = piece.split(pages, slot).expect("memory that we cannot divide");
        self.pieces[i] = rest;
        Some(taken)
    }

    fn put_back(&mut self, memory: Memory, spare: &mut Spare) {
        let i = self.pieces[..self.count].iter().position(|p| p.first > memory.first)
            .unwrap_or(self.count);
        assert!(self.count < MOST_FREE, "too many pieces of memory");
        self.pieces.copy_within(i..self.count, i + 1);
        self.pieces[i] = memory;
        self.count += 1;
        // Join it with the next one, and with the one before.
        for i in [i + 1, i] {
            if i > 0 && i < self.count {
                let (a, b) = (self.pieces[i - 1], self.pieces[i]);
                if a.first + a.pages == b.first {
                    self.pieces[i - 1] = a.merge(b).expect("memory that we cannot join");
                    self.pieces.copy_within(i + 1..self.count, i);
                    self.count -= 1;
                    spare.put_back(b.slot);
                }
            }
        }
    }

    fn pages(&self) -> usize {
        self.pieces[..self.count].iter().map(|p| p.pages).sum()
    }
}

// ------------------------------------------------------------------- Programs

/// A program that we have read, and where it will be.
struct Prepared {
    file: Memory,
    size: usize,
    memory: Memory,
}

struct Launcher {
    threads: Threads,
    spare: Spare,
    free: FreeMemory,
    /// So many pages are only for starting programs. Nobody can borrow them.
    reserve: usize,
    prepared: Option<Prepared>,
    /// The programs' own memory.
    loaded: [Option<Loaded>; MOST_THREADS],
    pages: [usize; MOST_THREADS],
    /// What programs have borrowed: who, and what.
    borrowed: [Option<(usize, Memory)>; MOST_PIECES],
    /// Where the next capability that comes with a message goes.
    incoming: u64,
    /// Our slots for the capabilities to answer programs later. Are they in use?
    replies: [(u64, bool); MOST_THREADS],
    files: Option<Files>,
    exchange: Option<Files>,
    network: Option<Network>,
    /// Which of `FOR_SHELL` are there?
    has_disk: [bool; 2],
}

/// Our slots for thread `t`: which of them.
fn slot_of(t: usize, which: u64) -> u64 { FIRST + t as u64 * FOR_EACH + which }

/// Paths come from what somebody has typed. The servers know no others.
fn text(path: &[u8]) -> &str { from_utf8(path).unwrap_or("?") }

impl Launcher {
    fn thread(&self, t: usize) -> Thread { self.threads.get(t) }

    fn equip(&self, t: usize) {
        let thread = self.thread(t);
        thread.equip(Slots { slot: slot_of(t, ITS_SLOTS), count: ALL_SLOTS as usize }).unwrap();
        // Whatever ends, we look at all threads. So this badge does not matter.
        thread.give(Gift { slot: EVENTS.0, rights: SEND }, LAST_WORDS).unwrap();
    }

    /// The file server for one of the disks.
    fn disk(&mut self, exchange: bool) -> Result<&mut Files, FileError> {
        let (files, server, slot, place) = if exchange {
            (&mut self.exchange, EXCHANGE_SERVER, EXCHANGE_BUFFER, EXCHANGE_BUFFER_AT)
        } else {
            (&mut self.files, FILE_SERVER, FILE_BUFFER, FILE_BUFFER_AT)
        };
        if files.is_none() {
            *files = Some(Files::connect(server, FILE_REPLY, slot, place)?);
        }
        files.as_mut().ok_or(FileError::NoServer)
    }

    fn read_program(&mut self, path: &Vec<u8>) -> Result<Prepared, RunError> {
        let (exchange, inner) = launch::on_which_disk(path);
        let size = self.disk(exchange)?.size(text(&inner))?.ok_or(FileError::WrongKind)?;
        let file = self.free.take(size.div_ceil(PAGE_SIZE), &mut self.spare).ok_or(RunError::NoProgram)?;
        let pages = {
            let mut view = file.write(file.good_place(IMAGE_AT)).unwrap();
            match self.disk(exchange).and_then(|files| files.read(text(&inner), 0, &mut view[..size])) {
                Ok(n) if n == size => user::pages_for(&view[..size]).ok_or(RunError::NoProgram),
                Ok(_) => Err(FileError::Disk.into()),
                Err(e) => Err(e.into()),
            }
        };
        let memory = pages.and_then(|pages| self.free.take(pages, &mut self.spare).ok_or(RunError::NoMemory));
        match memory {
            Ok(memory) => Ok(Prepared { file, size, memory }),
            Err(e) => {
                self.free.put_back(file, &mut self.spare);
                Err(e)
            }
        }
    }

    fn try_disk_for_shell(&mut self, which: usize) -> Result<Gift, FileError> {
        let slot = FOR_SHELL[which];
        // We keep a copy, in case that it asks again.
        if !self.has_disk[which] {
            self.disk(which == 1)?.narrow("", true, false, slot)?;
            self.has_disk[which] = true;
        }
        Ok(Gift { slot, rights: SEND })
    }

    fn answer_with(&mut self, value: u64, gift: Option<Gift>) { reply(self.incoming, value, gift); }
}

/// Answer whoever has given us this capability, and give that up.
fn reply(slot: u64, value: u64, gift: Option<Gift>) {
    // If nobody waits for that, contrary to what they should, then that is their problem.
    let _ = match gift {
        Some(gift) => Sender(slot).try_send_with(value, gift),
        None => Sender(slot).try_send(value),
    };
    let _ = give_up(slot);
}

impl Hands for Launcher {
    fn threads(&self) -> usize { self.threads.count }

    fn prepare(&mut self, path: &Vec<u8>) -> u64 {
        match self.read_program(path) {
            Ok(prepared) => {
                self.prepared = Some(prepared);
                0
            }
            Err(e) => e.number(),
        }
    }

    fn is_not_found(&self, error: u64) -> bool { error == FAILED + FileError::NotFound as u64 }

    fn set_up(&mut self, t: usize) {
        self.equip(t);
        let (thread, badge) = (self.thread(t), FROM_PROGRAMS + t as u64);
        let to_send = |slot| Gift { slot, rights: SEND };
        thread.give_with_badge(to_send(CONSOLE), badge, 0).unwrap();
        thread.give_with_badge(to_send(CLOCK), badge, 1).unwrap();
        thread.give_with_badge(to_send(RANDOMNESS), badge, 6).unwrap();
        thread.give_with_badge(to_send(EVENTS.0), badge, 4).unwrap();
        thread.give_with_badge(to_send(INPUT), badge, INPUT_SLOT).unwrap();
        let everything = SEND | RECEIVE | GRANT;
        thread.give(Gift { slot: slot_of(t, ITS_ENDPOINT), rights: everything }, 2).unwrap();
    }

    fn is_for_network(&self, word: &Vec<u8>) -> bool { from_utf8(word).is_ok_and(|w| network_argument(w).is_some()) }

    /// As in `http://HOST/PATH` or `HOST:PORT`. Or it lets others connect to a port, as in `:80`.
    fn give_network(&mut self, t: usize, word: &Vec<u8>, i: usize) -> Option<u64> {
        let (host, port) = network_argument(from_utf8(word).ok()?)?;
        let mut path = if host == "" { alloc::format!("listen/{port}") } else { alloc::format!("connect/{host}/{port}") };
        path.make_ascii_lowercase();
        if self.network.is_none() {
            self.network = Network::meet(NETWORK, NETWORK_REPLY, NETWORK_BUFFER, NETWORK_BUFFER_AT).ok();
        }
        let slot = self.spare.take()?;
        let number = self.network.as_mut().and_then(|network| network.narrow(&path, slot).ok());
        if number.is_some() {
            self.thread(t).give(Gift { slot, rights: SEND }, GIVEN + i as u64).unwrap();
            let _ = give_up(slot);
        }
        self.spare.put_back(slot);
        number
    }

    fn make_folder(&mut self, path: &Vec<u8>) {
        // If this fails, then the program has none.
        let Ok(files) = self.disk(false) else { return };
        if files.size(text(path)) == Err(FileError::NotFound) {
            let _ = files.make_folder(DATA);
            let _ = files.make_folder(text(path));
        }
    }

    fn give_file(&mut self, t: usize, exchange: bool, path: &Vec<u8>, may_change: bool, word: Option<usize>) -> Option<u64> {
        let path = from_utf8(path).ok()?;
        let slot = self.spare.take()?;
        let number = self.disk(exchange).and_then(|files| files.narrow(path, may_change, false, slot)).ok();
        if number.is_some() {
            let to = word.map_or(session::FILE_SERVER.0, |i| GIVEN + i as u64);
            self.thread(t).give(Gift { slot, rights: SEND }, to).unwrap();
            let _ = give_up(slot);
        }
        self.spare.put_back(slot);
        number
    }

    fn start(&mut self, t: usize) {
        let Prepared { file, size, memory } = self.prepared.take().unwrap();
        let pieces: [u64; 9] = core::array::from_fn(|i| slot_of(t, ITS_PIECES + i as u64));
        {
            let view = file.read(file.good_place(IMAGE_AT)).unwrap();
            // `pages_for` has checked everything that can go wrong.
            let loaded = self.thread(t).load(&view[..size], memory, &pieces, LOADING_AT, 0, 1);
            self.loaded[t] = Some(loaded.expect("cannot load a program"));
        }
        self.pages[t] = memory.pages;
        self.free.put_back(file, &mut self.spare);
    }

    fn start_helper(&mut self, h: usize, of: usize, entry: u64, argument: u64) -> bool {
        let helper = self.thread(h);
        if helper.join(self.thread(of)).is_err() {
            return false;
        }
        self.equip(h);
        helper.start(entry, argument, 1).unwrap();
        true
    }

    fn has_ended(&mut self, t: usize) -> bool { self.thread(t).has_ended() }

    fn end_helper(&mut self, h: usize) {
        let thread = self.thread(h);
        thread.stop().unwrap();
        let _ = thread.drop_slot(LAST_WORDS);
        thread.unequip().unwrap();
        thread.go_back().unwrap();
    }

    fn end(&mut self, t: usize) {
        let thread = self.thread(t);
        thread.stop().unwrap();
        for place in 0..self.borrowed.len() {
            if let Some((_, memory)) = self.borrowed[place].filter(|(who, _)| *who == t) {
                memory.take_back(true).unwrap();
                self.free.put_back(memory, &mut self.spare);
                self.borrowed[place] = None;
            }
        }
        for slot in user::SLOTS..ALL_SLOTS {
            let _ = thread.drop_slot(slot);
        }
        // This fails if there is still anything in its slots.
        let memory = thread.clean_up(self.loaded[t].take().unwrap()).unwrap();
        self.free.put_back(memory, &mut self.spare);
        self.pages[t] = 0;
        // Nobody else may still send there, when the next program uses it.
        revoke(slot_of(t, ITS_ENDPOINT)).unwrap();
    }

    fn withdraw_file(&mut self, exchange: bool, number: u64) {
        if let Err(e) = self.disk(exchange).and_then(|files| files.withdraw(number)) {
            println!("taking back files: {e}");
        }
    }

    fn withdraw_network(&mut self, number: u64) {
        if let Some(Err(e)) = self.network.as_mut().map(|network| network.withdraw(number)) {
            println!("taking back connections: {e}");
        }
    }

    fn receive(&mut self) -> Option<Event> {
        loop {
            let message = EVENTS.receive_into(Sender(self.incoming)).ok()?;
            let (kind, value) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
            match message.badge {
                NEWS => return Some(Event::News),
                // Without a capability, we cannot answer.
                _ if !message.gift => {}
                FROM_SHELL => return Some(Event::Shell { kind, value }),
                badge if badge >= FROM_PROGRAMS => return Some(Event::Program { thread: (badge - FROM_PROGRAMS) as usize, kind, value }),
                _ => {}
            }
        }
    }

    fn answer(&mut self, value: u64) { self.answer_with(value, None); }

    /// Up to 7 characters, how many there are, and whether these are the last.
    fn answer_text(&mut self, text: &Vec<u8>, from: u64) {
        let rest = text.get(from as usize..).unwrap_or(&[]);
        let n = rest.len().min(7);
        let mut word = [0; 8];
        word[..n].copy_from_slice(&rest[..n]);
        word[7] = n as u8;
        self.answer_with(u64::from_le_bytes(word) | if n == rest.len() { LAST_PART } else { 0 }, None);
    }

    fn answer_with_memory(&mut self, t: usize, pages: u64) {
        let place = self.borrowed.iter().position(|b| b.is_none());
        // No program can take so much that one could start no others.
        let has = self.borrowed.iter().flatten().filter(|b| b.0 == t).count();
        let is_fair = has < MOST_PIECES / 4 && pages <= (self.free.pages().saturating_sub(self.reserve)) as u64;
        let memory = place.filter(|_| is_fair).and_then(|_| self.free.take(pages as usize, &mut self.spare));
        let (Some(place), Some(memory)) = (place, memory) else {
            return self.answer(session::FAILED);
        };
        // Nobody may see what others have left there.
        memory.write(memory.good_place(IMAGE_AT)).unwrap().fill(0);
        self.borrowed[place] = Some((t, memory));
        self.answer_with(memory.first as u64, Some(memory.lend_to_write()));
    }

    fn answer_with_disk(&mut self, which: u64) {
        match if which < 2 { self.try_disk_for_shell(which as usize) } else { Err(FileError::BadRequest) } {
            Ok(gift) => self.answer_with(0, Some(gift)),
            Err(e) => self.answer_with(RunError::File(e).number(), None),
        }
    }

    fn answer_later(&mut self, t: usize) -> bool {
        // It stays there until we answer, so the next one needs another slot.
        core::mem::swap(&mut self.replies[t].0, &mut self.incoming);
        self.replies[t].1 = true;
        true
    }

    fn answer_now(&mut self, t: usize, value: u64) {
        reply(self.replies[t].0, value, None);
        self.replies[t].1 = false;
    }

    fn forget_answer(&mut self, t: usize) {
        if core::mem::take(&mut self.replies[t].1) {
            let _ = give_up(self.replies[t].0);
        }
    }

    fn tell_shell(&mut self) { let _ = Sender(INPUT).signal(); }

    fn pages_of(&self, t: usize) -> u64 {
        let borrowed: usize = self.borrowed.iter().flatten().filter(|b| b.0 == t).map(|b| b.1.pages).sum();
        (self.pages[t] + borrowed) as u64
    }

    fn free_pages(&self) -> u64 { self.free.pages() as u64 }
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, threads: usize, endpoints: usize, slots: usize,
    our_slots: usize) -> ! {
    static mut LAUNCHER: Launcher = Launcher {
        threads: Threads { slot: THREADS, count: 0 },
        spare: Spare { list: [0; MOST_SPARE], count: 0 },
        free: FreeMemory { pieces: [Memory { slot: 0, pages: 0, first: 0 }; MOST_FREE], count: 1 },
        reserve: 0,
        prepared: None,
        loaded: [const { None }; MOST_THREADS],
        pages: [0; MOST_THREADS],
        borrowed: [None; MOST_PIECES],
        incoming: 0,
        replies: [(0, false); MOST_THREADS],
        files: None, exchange: None, network: None, has_disk: [false; 2],
    };
    let launcher = unsafe { &mut *(&raw mut LAUNCHER) };
    let ours = Memory { slot: OUR_MEMORY, pages, first };
    // Each thread needs slots, both of its own and of ours, and an endpoint.
    let count = threads.min(MOST_THREADS).min((slots - 1) / ALL_SLOTS as usize).min(endpoints - 1)
        .min((our_slots - FIRST as usize) / 2 / FOR_EACH as usize);
    launcher.threads.count = count;
    launcher.free.pieces[0] = ours;
    launcher.reserve = pages / 16;
    let mut supply = Slots { slot: SPARE_SLOTS, count: slots };
    let mut endpoints = Endpoints { slot: ENDPOINTS, count: endpoints };
    for t in 0..count {
        supply.take(ALL_SLOTS as usize, slot_of(t, ITS_SLOTS)).unwrap();
        endpoints.open(slot_of(t, ITS_ENDPOINT), 0).unwrap();
        launcher.replies[t].0 = slot_of(t, ITS_REPLY);
    }
    for slot in (slot_of(count, 0)..our_slots as u64).take(MOST_SPARE) {
        launcher.spare.put_back(slot);
    }
    launcher.incoming = launcher.spare.take().unwrap();
    let heap = launcher.free.take(HEAP_PAGES, &mut launcher.spare).unwrap();
    HEAP.give(heap, HEAP_AT).unwrap();

    launch::run(launcher);
    stop()
}
