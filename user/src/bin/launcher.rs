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
use core::net::Ipv4Addr;
use core::str::from_utf8;
use files::launch::{self, Event, Hands};
use user::launcher::{RunError, FAILED};
use user::network::{BUFFER_PAGES, MOST_CONNECTIONS, ROOM_PAGES, STACK_BUFFER, STACK_ROOMS, STACK_EVENTS, STACK_GATE, STACK_LEAVE, STACK_NAMES};
use user::{gate, names};
use user::session::{self, network_argument, Heap, ALL_SLOTS, GIVEN, INPUT_SLOT, LAST_PART, MOST_GIVEN};
use user::{give_up, println, Clock, Doubtful, revoke, stop, Endpoints, FileError, Files, Gift};
use user::{Loaded, Memory, Receiver, Sender, Slots, Thread, Threads};
use user::{CLOCK_FORGET, GRANT, LAST_WORDS, NEWS, PAGE_SIZE, RECEIVE, SEND};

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
/// Whoever has the network card, and whoever finds addresses: see gate/DESIGN.md.
const GATE: Sender = Sender(12);
const NAMES: Sender = Sender(7);
/// We only ask one of the others at a time, so the answers can all come to the same place.
const NETWORK_REPLY: Receiver = FILE_REPLY;
const OUR_CLOCK: Clock = Clock { server: Sender(CLOCK), reply: FILE_REPLY };
/// The second disk, for exchanging files with other computers.
const EXCHANGE_SERVER: Sender = Sender(13);
const RANDOMNESS: u64 = 14;
/// For answers from `names`. (Slot 15 is special: see `LAST_WORDS`. So when we end, we signal ourselves, which does no harm.)
const NAMES_REPLY: Receiver = Receiver(15);
/// A right from the gate, on its way to a stack.
const NEW_RIGHT: u64 = 16;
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
/// Or, if it is a stack: where it hears from its program and the gate.
const STACK_EVENTS_OF: u64 = 11;

// Who sends us something, by badge.
const FROM_SHELL: u64 = 1;
const FROM_PROGRAMS: u64 = 100;

/// The programs' own folders are in this one.
const DATA: &str = "data";

// These are the sizes of our tables. What we really have depends on the machine.
const MOST_THREADS: usize = 1024;
/// Threads for TCP/IP, one for each right to connect. Their numbers come after those of programs.
const MOST_STACKS: usize = 255; // the gate has 256 places, and one is for `names`
const MOST_PIECES: usize = 4096;
/// What nobody has can lie between all others.
const MOST_FREE: usize = MOST_PIECES + 2 * (MOST_THREADS + MOST_STACKS) + 2;
const MOST_SPARE: usize = MOST_FREE + 64;

// Where we map things, as page numbers.
const FILE_BUFFER_AT: usize = 0;
const EXCHANGE_BUFFER_AT: usize = 0x180;
const IMAGE_AT: usize = 0x10_0000;
const LOADING_AT: usize = 0x20_0000;
const HEAP_AT: usize = 0x40_0000;

/// From a small part of our memory. We need it only for a moment now and then.
#[global_allocator]
static HEAP: Heap = Heap::new(0, 0);
const HEAP_PAGES: usize = 1024;

// The library, and those who ask us, have to mean the same with these numbers.
const _: () = {
    // Our own signals to stacks have the badge 1: see `endpoints.open` below.
    assert!(STACK_LEAVE == 1 << 1);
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

/// It comes with us, not from the disk. So nobody can replace it.
static STACK: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/target/images/stack"));

/// A stack that runs, for one right to connect.
struct Stack {
    /// The number of this right at the gate.
    number: u64,
    /// Where it lets others connect, if it does.
    listens: Option<u16>,
    loaded: Loaded,
    /// For its program and itself.
    buffer: Memory,
    /// For its connections.
    rooms: Memory,
    /// Its program has ended. It still sends what it has.
    is_leaving: bool,
}

/// A program that we have read, and where it will be.
struct Prepared {
    file: Memory,
    size: usize,
    memory: Memory,
}

struct Launcher {
    threads: Threads,
    /// How many of them are for programs. The others are for stacks.
    programs: usize,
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
    stacks: [Option<Stack>; MOST_STACKS],
    /// This one reads what strangers send us. If it crashes, then only the network is gone.
    names: Doubtful,
    /// How many of these there can be.
    room_for_stacks: usize,
    /// Which of `FOR_SHELL` are there, with their numbers at the file servers?
    for_shell: [Option<u64>; 2],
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
        // It asks again if the file server has started again. Then the old one is worth nothing.
        if let Some(old) = self.for_shell[which].take() {
            let _ = self.disk(which == 1)?.withdraw(old);
            let _ = give_up(slot);
        }
        self.for_shell[which] = Some(self.disk(which == 1)?.narrow("", true, false, slot)?);
        Ok(Gift { slot, rights: SEND })
    }

    // ---------------------------------------------------------------- Network

    /// Ask the gate for a right. It comes into `NEW_RIGHT`. Returns its number.
    fn new_right(&mut self, host: &str, port: u16) -> Option<u64> {
        let (kind, address) = match host {
            "" => (gate::LISTEN, 0),
            // If this is a name, then somebody else will find the address.
            _ => (gate::CONNECT, host.parse::<Ipv4Addr>().map_or(0, u32::from)),
        };
        let message = kind << 56 | (address as u64) << 16 | port as u64;
        let ask = || GATE.call_into(message, NETWORK_REPLY, NEW_RIGHT).ok().filter(|m| m.gift).map(|m| m.value);
        ask().or_else(|| {
            // Perhaps somebody who listened there has just ended, but not quite.
            let old = (0..MOST_STACKS).find(|i| self.stacks[*i].as_ref().is_some_and(|s| s.is_leaving && s.listens == Some(port) && host == ""))?;
            self.end_stack(old);
            ask()
        })
    }

    fn end_right(&mut self, number: u64) {
        self.names.ask(names::FORGET << 56 | number);
        let _ = GATE.call(gate::REMOVE << 56 | number, NETWORK_REPLY);
    }

    /// The stack with this number may connect to where this name leads.
    fn tell_name(&mut self, number: u64, host: &str) -> bool {
        host.as_bytes().chunks(names::PART).enumerate().all(|(i, part)| {
            let mut word = [0; 8];
            word[0] = i as u8;
            word[1..][..part.len()].copy_from_slice(part);
            self.names.ask(names::TEXT << 56 | u64::from_le_bytes(word))
        }) && self.names.ask(names::BIND << 56 | number)
    }

    fn start_stack(&mut self, place: usize, number: u64, host: &str, port: u16) -> Option<()> {
        // Twice: if it has to start again in the middle, then it has forgotten the beginning.
        if host != "" && !self.tell_name(number, host) && !self.tell_name(number, host) { return None; }
        // Whoever listens needs more connections, but not most of the memory.
        let places = if host != "" { 16 } else { (self.free.pages() / 16 / ROOM_PAGES).clamp(16, MOST_CONNECTIONS) };
        let sizes = [user::pages_for(STACK)?, BUFFER_PAGES, places * ROOM_PAGES];
        let [memory, buffer, rooms] = sizes.map(|n| self.free.take(n, &mut self.spare));
        let (Some(memory), Some(buffer), Some(rooms)) = (memory, buffer, rooms) else {
            for piece in [memory, buffer, rooms].into_iter().flatten() { self.free.put_back(piece, &mut self.spare); }
            return None;
        };
        // (What others have left there, it could only send to where it may connect,
        // but it should not have that either.)
        for piece in [buffer, rooms] { piece.write(piece.good_place(IMAGE_AT)).unwrap().fill(0); }
        let t = self.programs + place;
        self.equip(t);
        let (thread, badge) = (self.thread(t), FROM_PROGRAMS + t as u64);
        let to_send = |slot| Gift { slot, rights: SEND };
        let everything = SEND | RECEIVE | GRANT;
        thread.give_with_badge(to_send(CONSOLE), badge, 0).unwrap();
        thread.give_with_badge(to_send(CLOCK), badge, 1).unwrap();
        thread.give(Gift { slot: slot_of(t, ITS_ENDPOINT), rights: everything }, 2).unwrap();
        // Our own signals there have another badge: see `STACK_LEAVE`.
        thread.give_with_badge(Gift { slot: slot_of(t, STACK_EVENTS_OF), rights: everything }, 0, STACK_EVENTS.0).unwrap();
        thread.give(to_send(NEW_RIGHT), STACK_GATE).unwrap();
        thread.give_with_badge(to_send(RANDOMNESS), badge, 6).unwrap();
        thread.give_with_badge(to_send(NAMES.0), number, STACK_NAMES).unwrap();
        thread.give(buffer.move_away(), STACK_BUFFER).unwrap();
        thread.give(rooms.lend_to_write(), STACK_ROOMS).unwrap();
        let _ = give_up(NEW_RIGHT);
        let pieces: [u64; 9] = core::array::from_fn(|i| slot_of(t, ITS_PIECES + i as u64));
        let loaded = thread.load(STACK, memory, &pieces, LOADING_AT, (places | rooms.first << 16) as u64, 1).expect("cannot load a stack");
        let listens = if host == "" { Some(port) } else { None };
        self.stacks[place] = Some(Stack { number, listens, loaded, buffer, rooms, is_leaving: false });
        Some(())
    }

    fn end_stack(&mut self, place: usize) {
        let Some(stack) = self.stacks[place].take() else { return };
        let t = self.programs + place;
        let thread = self.thread(t);
        thread.stop().unwrap();
        self.end_right(stack.number);
        // The program may still have the buffer, or wait for an answer.
        // (If somebody has taken over the stack, then it may have given the buffer away. Then that is lost.)
        let _ = thread.unmap(STACK_BUFFER);
        if thread.take(STACK_BUFFER, stack.buffer.slot).is_ok() {
            stack.buffer.take_back(true).unwrap();
            self.free.put_back(stack.buffer, &mut self.spare);
        } else {
            self.spare.put_back(stack.buffer.slot);
        }
        stack.rooms.take_back(true).unwrap();
        self.free.put_back(stack.rooms, &mut self.spare);
        self.empty_slots(thread);
        // Its alarms, too, before somebody else gets its number.
        let _ = Sender(CLOCK).send(CLOCK_FORGET | (FROM_PROGRAMS + t as u64));
        let memory = thread.clean_up(stack.loaded).unwrap();
        self.free.put_back(memory, &mut self.spare);
        revoke(slot_of(t, ITS_ENDPOINT)).unwrap();
        revoke(slot_of(t, STACK_EVENTS_OF)).unwrap();
    }

    /// Some thread has ended. If it was a stack, then it has finished, or failed.
    fn look_after_stacks(&mut self) {
        for i in 0..self.room_for_stacks {
            if self.stacks[i].is_some() && self.thread(self.programs + i).has_ended() {
                self.end_stack(i);
            }
        }
    }

    /// Before `clean_up`: it must own nothing. We never give it anything to own, but a stack that somebody has taken
    /// over can give its program its own buffer. We do not know what it is, so we cannot use it again. But it
    /// must not stop us.
    fn empty_slots(&mut self, thread: Thread) {
        for slot in 0..ALL_SLOTS {
            if thread.drop_slot(slot) == Err(user::Error::InUse) {
                let _ = thread.unmap(slot);
                if let Some(ours) = self.spare.take() {
                    thread.take(slot, ours).expect("something that nobody can take back");
                }
            }
        }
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
    fn threads(&self) -> usize { self.programs }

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

    /// As in `http://HOST/PATH` or `HOST:PORT`. Or it lets others connect to a port, as in `:80`. What the program
    /// gets is the right to ask a stack, which has the right to go there, and no other.
    fn give_network(&mut self, t: usize, word: &Vec<u8>, i: usize) -> Option<u64> {
        let (host, port) = network_argument(from_utf8(word).ok()?)?;
        let place = (0..self.room_for_stacks).find(|i| self.stacks[*i].is_none())?;
        let number = self.new_right(host, port)?;
        if self.start_stack(place, number, host, port).is_none() {
            self.end_right(number);
            return None;
        }
        let events = slot_of(self.programs + place, STACK_EVENTS_OF);
        self.thread(t).give(Gift { slot: events, rights: SEND }, GIVEN + i as u64).unwrap();
        Some(number)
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
        self.empty_slots(thread);
        // Its alarms, too, before somebody else gets its number.
        let _ = Sender(CLOCK).send(CLOCK_FORGET | (FROM_PROGRAMS + t as u64));
        // This fails if there is still anything in its slots.
        let memory = thread.clean_up(self.loaded[t].take().unwrap()).unwrap();
        self.free.put_back(memory, &mut self.spare);
        self.pages[t] = 0;
        // Nobody else may still send there, when the next program uses it.
        revoke(slot_of(t, ITS_ENDPOINT)).unwrap();
    }

    fn withdraw_file(&mut self, exchange: bool, number: u64) {
        match self.disk(exchange).and_then(|files| files.withdraw(number)) {
            // (If the server has started again, then it does not know this any more. That is as good.)
            Ok(()) | Err(FileError::NotAllowed) => {}
            Err(e) => println!("taking back files: {e}"),
        }
    }

    /// The program is gone. Its stack ends as soon as it has sent everything.
    fn withdraw_network(&mut self, number: u64) {
        for (i, stack) in self.stacks.iter_mut().enumerate() {
            if let Some(s) = stack.as_mut().filter(|s| s.number == number) {
                s.is_leaving = true;
                let _ = Sender(slot_of(self.programs + i, STACK_EVENTS_OF)).signal();
            }
        }
    }

    fn receive(&mut self) -> Option<Event> {
        loop {
            let message = EVENTS.receive_into(Sender(self.incoming)).ok()?;
            let (kind, value) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
            match message.badge {
                NEWS => {
                    self.look_after_stacks();
                    return Some(Event::News);
                }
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
        programs: 0,
        spare: Spare { list: [0; MOST_SPARE], count: 0 },
        free: FreeMemory { pieces: [Memory { slot: 0, pages: 0, first: 0 }; MOST_FREE], count: 1 },
        reserve: 0,
        prepared: None,
        loaded: [const { None }; MOST_THREADS],
        pages: [0; MOST_THREADS],
        borrowed: [None; MOST_PIECES],
        incoming: 0,
        replies: [(0, false); MOST_THREADS],
        files: None, exchange: None, names: Doubtful { server: NAMES, reply: NAMES_REPLY, clock: OUR_CLOCK, is_lost: false }, stacks: [const { None }; MOST_STACKS], room_for_stacks: 0, for_shell: [None; 2],
    };
    let launcher = unsafe { &mut *(&raw mut LAUNCHER) };
    let ours = Memory { slot: OUR_MEMORY, pages, first };
    // Each thread needs slots, both of its own and of ours, and an endpoint.
    let all = threads.min(MOST_THREADS + MOST_STACKS).min((slots - 1) / ALL_SLOTS as usize).min(endpoints - MOST_STACKS - 1)
        .min((our_slots - FIRST as usize) / 2 / FOR_EACH as usize);
    // Some of them are for TCP/IP.
    let stacks = MOST_STACKS.min(all / 4);
    let count = all - stacks;
    launcher.threads.count = all;
    (launcher.programs, launcher.room_for_stacks) = (count, stacks);
    launcher.free.pieces[0] = ours;
    launcher.reserve = pages / 16;
    let mut supply = Slots { slot: SPARE_SLOTS, count: slots };
    let mut endpoints = Endpoints { slot: ENDPOINTS, count: endpoints };
    for t in 0..all {
        supply.take(ALL_SLOTS as usize, slot_of(t, ITS_SLOTS)).unwrap();
        endpoints.open(slot_of(t, ITS_ENDPOINT), 0).unwrap();
        if t < count {
            launcher.replies[t].0 = slot_of(t, ITS_REPLY);
        } else {
            endpoints.open(slot_of(t, STACK_EVENTS_OF), 1).unwrap();
        }
    }
    for slot in (slot_of(all, 0)..our_slots as u64).take(MOST_SPARE) {
        launcher.spare.put_back(slot);
    }
    launcher.incoming = launcher.spare.take().unwrap();
    let heap = launcher.free.take(HEAP_PAGES, &mut launcher.spare).unwrap();
    HEAP.give(heap, HEAP_AT).unwrap();

    launch::run(launcher);
    stop()
}
