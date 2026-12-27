//! The shell. It knows a few commands, and runs programs from the disk, any number at a time.
//!
//! It also manages these programs: it gives them threads, memory, and capabilities, and takes
//! everything back when they end. See `session` in the library for what they can ask for.
//!
//! We wait at one endpoint for everything: keys, requests from programs, and news that some
//! thread has ended. Badges say who it is.
#![no_std]
#![no_main]

extern crate alloc;

use core::str::from_utf8;
use files::whole::grants;
use user::network::Network;
use user::session::{
    network_argument, Heap,
    ALL_SLOTS, ARGUMENTS, END_OF_INPUT, ENTRY, FAILED, GIVEN, HELPER, KEY, LAST_PART, LINE, MEMORY,
    MOST_GIVEN, WAIT,
};
use user::{exit, give_up, print, println, revoke, share_lines_with, stop, Endpoints, Error, FileError, Files, Gift};
use user::{Loaded, Memory, Message, Receiver, Sender, Slots, Thread, Threads};
use user::{GRANT, LAST_WORDS, NEWS, PAGE_SIZE, RECEIVE, SEND};

// Our slots:
const CONSOLE: u64 = 0;
const EVENTS: Receiver = Receiver(1);
const THREADS: u64 = 2;
const OUR_MEMORY: u64 = 3;
const ENDPOINTS: u64 = 4;
const SPARE_SLOTS: u64 = 5;
const SQUARE: Sender = Sender(6);
const SQUARE_REPLY: Receiver = Receiver(7);
const FILE_SERVER: Sender = Sender(8);
const FILE_REPLY: Receiver = Receiver(9);
const CLOCK: u64 = 10;
const FILE_BUFFER: u64 = 11;
const NETWORK: Sender = Sender(12);
/// We only ask one server at a time, so the answers can all come to the same place.
const NETWORK_REPLY: Receiver = FILE_REPLY;
/// The second disk, for exchanging files with other computers.
const EXCHANGE_SERVER: Sender = Sender(13);
/// Acknowledging this "device" switches the machine off.
const POWER: Receiver = Receiver(14);
const RANDOMNESS: u64 = 15;
/// From here on, `FOR_EACH` for every thread: see `Shell::slot`. The others come after that.
const NETWORK_BUFFER: u64 = 16;
const EXCHANGE_BUFFER: u64 = 17;
const FIRST: u64 = 18;
const FOR_EACH: u64 = 12;

// Who sends us something, by badge.
const FROM_KEYBOARD: u64 = 1;
const FROM_BUSY: u64 = 2;
const FROM_PROGRAMS: u64 = 100;

/// The programs' own folders are in this one.
const DATA: &str = "data";

// These are the sizes of our tables. What we really have depends on the machine.
const MOST_THREADS: usize = 256;
const MOST_PIECES: usize = 512;
const MOST_SPARE: usize = 1024;

// Where we map things, as page numbers.
const FILE_BUFFER_AT: usize = 0;
const NETWORK_BUFFER_AT: usize = 0x100;
const EXCHANGE_BUFFER_AT: usize = 0x180;
const IMAGE_AT: usize = 0x10_0000;
const LOADING_AT: usize = 0x20_0000;
const HEAP_AT: usize = 0x40_0000;

/// How the names of files on the second disk begin.
const EXCHANGE: &str = "fat:";

/// From a small part of our memory. We need it only for a moment now and then.
#[global_allocator]
static HEAP: Heap = Heap::new(0, 0);
const HEAP_PAGES: usize = 64;

const CTRL_C: u8 = 3;
const CTRL_D: u8 = 4;
const CTRL_Z: u8 = 26;
const BACKSPACE: u8 = 8;
const DELETE: u8 = 127; // what a Mac sends for backspace

const MAX_DIGITS: usize = 9; // so that the square fits in 64 bits

// ------------------------------------------------------------ Lines and keys

#[derive(Clone, Copy)]
struct Text {
    bytes: [u8; 100],
    length: usize,
}

impl Text {
    const EMPTY: Text = Text { bytes: [0; 100], length: 0 };

    fn new(s: &str) -> Text {
        let mut t = Self::EMPTY;
        t.length = s.len().min(t.bytes.len());
        t.bytes[..t.length].copy_from_slice(&s.as_bytes()[..t.length]);
        t
    }

    fn number(n: u16) -> Text {
        let mut t = Self::EMPTY;
        let _ = core::fmt::Write::write_fmt(&mut t, format_args!("{n}"));
        t
    }

    /// What does not fit is lost.
    fn add(&mut self, s: &str) {
        let n = s.len().min(self.bytes.len() - self.length);
        self.bytes[self.length..][..n].copy_from_slice(&s.as_bytes()[..n]);
        self.length += n;
    }

    fn as_str(&self) -> &str {
        from_utf8(&self.bytes[..self.length]).unwrap_or("")
    }

    fn is_number(&self) -> bool {
        self.length > 0 && self.bytes[..self.length].iter().all(u8::is_ascii_digit)
    }

    /// Change the line that the user types, and what is on the screen. Returns whether it is
    /// complete. Keys that mean nothing are ignored.
    fn edit(&mut self, key: u8) -> bool {
        match key {
            b'\r' => {
                println!();
                return true;
            }
            BACKSPACE | DELETE if self.length > 0 => {
                self.length -= 1;
                print!("\x08 \x08"); // back, overwrite, back
            }
            b' '..=b'~' if self.length < self.bytes.len() => {
                self.bytes[self.length] = key;
                self.length += 1;
                print!("{}", key as char);
            }
            _ => {}
        }
        false
    }

    /// Up to 7 characters from here on, as an answer to a program.
    fn part(&self, from: usize) -> u64 {
        let rest = &self.bytes[from.min(self.length)..self.length];
        let mut word = [0; 8];
        let n = rest.len().min(7);
        word[..n].copy_from_slice(&rest[..n]);
        word[7] = n as u8;
        u64::from_le_bytes(word) | if n == rest.len() { LAST_PART } else { 0 }
    }
}

impl core::fmt::Write for Text {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.add(s);
        Ok(())
    }
}

/// Keys that nobody has read yet.
struct Typed {
    keys: [u8; 256],
    first: usize,
    count: usize,
    /// There was a Ctrl-D: nothing more will come.
    has_ended: bool,
}

impl Typed {
    fn add(&mut self, key: u8) {
        if key == CTRL_D {
            self.has_ended = true;
        } else if self.count < self.keys.len() {
            self.keys[(self.first + self.count) % self.keys.len()] = key;
            self.count += 1;
        }
    }

    fn take(&mut self) -> Option<u8> {
        if self.count == 0 {
            return None;
        }
        let key = self.keys[self.first];
        self.first = (self.first + 1) % self.keys.len();
        self.count -= 1;
        Some(key)
    }

    fn is_at_end(&self) -> bool {
        self.count == 0 && self.has_ended
    }
}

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
    pieces: [Memory; MOST_PIECES],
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
        assert!(self.count < MOST_PIECES, "too many pieces of memory");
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

/// What one of our threads does.
enum Job {
    Nothing,
    Program(Program),
    /// It helps the program on this thread.
    Helper { of: usize },
}

struct Program {
    name: Text,
    arguments: Text,
    /// What it may use on the disk: numbers to withdraw that.
    folders: [Option<(bool, u64)>; 1 + MOST_GIVEN as usize],
    /// And in the network.
    connections: [Option<u64>; MOST_GIVEN as usize],
    memory: Memory,
    loaded: Loaded,
    /// Where helpers begin.
    entry: u64,
    wants: Want,
    /// If it wants something: our slot with the capability to answer.
    reply: u64,
    /// The line that it is reading, and how much of it the program has.
    line: Text,
    line_is_complete: bool,
    sent: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Want {
    Nothing,
    Line,
    Key,
    /// That this helper ends.
    End(usize),
}

struct Shell {
    threads: Threads,
    jobs: [Job; MOST_THREADS],
    spare: Spare,
    free: FreeMemory,
    /// What programs have borrowed: who, and what.
    borrowed: [Option<(usize, Memory)>; MOST_PIECES],
    typed: Typed,
    /// The program that gets the keys. If there is none, then we do.
    front: Option<usize>,
    /// Where the next capability that comes with a message goes.
    incoming: u64,
    files: Option<Files>,
    exchange: Option<Files>,
    network: Option<Network>,
}

impl Shell {
    /// Our slots for thread `t`: which of them.
    fn slot(t: usize, which: u64) -> u64 {
        FIRST + t as u64 * FOR_EACH + which
    }
    const ITS_SLOTS: u64 = 0;
    const ITS_ENDPOINT: u64 = 1;
    const ITS_PIECES: u64 = 2; // and 8 more

    fn thread(&self, t: usize) -> Thread {
        self.threads.get(t)
    }

    /// Give a thread its slots, and the last words.
    fn equip(&self, t: usize) -> Result<(), Error> {
        let thread = self.thread(t);
        thread.equip(Slots { slot: Self::slot(t, Self::ITS_SLOTS), count: ALL_SLOTS as usize })?;
        // Whatever ends, we look at all threads. So this badge does not matter.
        thread.give(Gift { slot: EVENTS.0, rights: SEND }, LAST_WORDS)
    }

    /// Start a program from this file.
    fn run(&mut self, path: &str, arguments: &str, in_front: bool) -> Result<(), FileError> {
        let Some(t) = (0..self.threads.count).find(|t| matches!(self.jobs[*t], Job::Nothing)) else {
            println!("there are too many programs already");
            return Ok(());
        };
        let (files, inner) = self.at(path)?;
        let size = files.size(inner)?.ok_or(FileError::WrongKind)?;
        let Some(file) = self.free.take(size.div_ceil(PAGE_SIZE), &mut self.spare) else {
            println!("this cannot be a program");
            return Ok(());
        };
        let result = {
            let mut view = file.write(file.good_place(IMAGE_AT)).unwrap();
            let (files, inner) = self.at(path)?;
            match files.read(inner, 0, &mut view[..size]) {
                Ok(n) if n == size => self.start(t, path, arguments, &view[..size], in_front),
                Ok(_) => Err(FileError::Disk),
                Err(e) => Err(e),
            }
        };
        self.free.put_back(file, &mut self.spare);
        result.map(|_| ())
    }

    fn start(&mut self, t: usize, path: &str, arguments: &str, image: &[u8],
        in_front: bool) -> Result<(), FileError> {
        let Some(pages) = user::pages_for(image) else {
            println!("this is not a program");
            return Ok(());
        };
        let Some(memory) = self.free.take(pages, &mut self.spare) else {
            println!("there is not enough memory: it needs {} KB", pages * 4);
            return Ok(());
        };
        let thread = self.thread(t);
        self.equip(t).unwrap();
        let badge = FROM_PROGRAMS + t as u64;
        let to_send = |slot| Gift { slot, rights: SEND };
        thread.give_with_badge(to_send(CONSOLE), badge, 0).unwrap();
        thread.give_with_badge(to_send(CLOCK), badge, 1).unwrap();
        thread.give_with_badge(to_send(RANDOMNESS), badge, 6).unwrap();
        let everything = SEND | RECEIVE | GRANT;
        thread.give(Gift { slot: Self::slot(t, Self::ITS_ENDPOINT), rights: everything }, 2).unwrap();
        let connections = self.give_network(thread, arguments);
        let folders = self.give_files(thread, path, arguments);
        // The program does not need to know about these.
        let mut shown = Text::EMPTY;
        for (i, word) in words(arguments).enumerate() {
            shown.add(if i > 0 { " " } else { "" });
            shown.add(word.strip_prefix('+').filter(|w| *w != "").unwrap_or(word));
        }
        thread.give_with_badge(to_send(EVENTS.0), badge, 4).unwrap();
        let pieces: [u64; 9] = core::array::from_fn(|i| Self::slot(t, Self::ITS_PIECES + i as u64));
        // It may print something at once.
        if in_front {
            self.set_front(Some(t));
        }
        match thread.load(image, memory, &pieces, LOADING_AT, 0, 1) {
            Ok(loaded) => {
                let name = Text::new(path.rsplit('/').next().unwrap_or(path));
                self.jobs[t] = Job::Program(Program {
                    name, arguments: shown, folders, connections, memory, loaded, entry: 0,
                    wants: Want::Nothing, reply: 0, line: Text::EMPTY, line_is_complete: false,
                    sent: 0,
                });
                Ok(())
            }
            // `pages_for` has checked everything that can go wrong.
            Err(e) => panic!("cannot load a program: {e:?}"),
        }
    }

    /// The same policy for the network: a program may only connect to what the user names, as in
    /// `http://HOST/PATH` or `HOST:PORT`, or let others connect to a port, as in `:80`.
    fn give_network(&mut self, thread: Thread, arguments: &str) -> [Option<u64>; MOST_GIVEN as usize] {
        let mut connections = [None; MOST_GIVEN as usize];
        let first = words(arguments).take(MOST_GIVEN as usize);
        for (i, (host, port)) in first.map(network_argument).enumerate().filter_map(|(i, n)| Some((i, n?))) {
            if self.network.is_none() {
                self.network = Network::meet(NETWORK, NETWORK_REPLY, NETWORK_BUFFER, NETWORK_BUFFER_AT).ok();
            }
            let (Some(network), Some(slot)) = (&mut self.network, self.spare.take()) else { break };
            let mut path = Text::EMPTY;
            let digits = Text::number(port);
            for part in if host == "" { ["listen", "", ""] } else { ["connect/", host, ""] } {
                path.add(part);
            }
            path.add("/");
            path.add(digits.as_str());
            path.bytes.make_ascii_lowercase();
            // If the name is too long for us, then it is cut, and allows nothing useful.
            if let Ok(number) = network.narrow(path.as_str(), slot) {
                thread.give(Gift { slot, rights: SEND }, GIVEN + i as u64).unwrap();
                let _ = give_up(slot);
                connections[i] = Some(number);
            }
            self.spare.put_back(slot);
        }
        connections
    }

    /// This is our policy about files. A program may use a folder of its own, and what the user
    /// names on the command line, and nothing else. The verified library `files` says what that is.
    fn give_files(&mut self, thread: Thread, program: &str, arguments: &str) -> [Option<(bool, u64)>; 1 + MOST_GIVEN as usize] {
        let mut folders = [None; 1 + MOST_GIVEN as usize];
        let Some(slot) = self.spare.take() else { return folders };
        for grant in grants(program.as_bytes(), arguments.as_bytes()) {
            let path = from_utf8(&grant.path).unwrap_or("");
            // Most words are no files. Those for the network are not meant to be.
            if path == "" || grant.word.is_some() && network_argument(path).is_some() {
                continue;
            }
            let (which, to) = match grant.word {
                Some(i) => (1 + i, GIVEN + i as u64),
                None => (0, 3),
            };
            let Ok((files, inner)) = self.at(path) else { continue };
            if grant.word.is_none() && files.size(inner) == Err(FileError::NotFound) {
                // Its own folder. If this fails, then the program has none.
                let _ = files.make_folder(DATA);
                let _ = files.make_folder(inner);
            }
            if let Ok(number) = files.narrow(inner, grant.may_change, false, slot) {
                // It cannot pass this on, or have another one made from it.
                thread.give(Gift { slot, rights: SEND }, to).unwrap();
                let _ = give_up(slot);
                folders[which] = Some((path.starts_with(EXCHANGE), number));
            }
        }
        self.spare.put_back(slot);
        folders
    }

    /// Take everything back from the program on thread `t`, and from its helpers.
    fn clean_up(&mut self, t: usize) {
        for h in 0..self.threads.count {
            if matches!(self.jobs[h], Job::Helper { of } if of == t) {
                self.end_helper(h);
            }
        }
        let Job::Program(p) = core::mem::replace(&mut self.jobs[t], Job::Nothing) else { return };
        let thread = self.thread(t);
        thread.stop().unwrap();
        if p.wants != Want::Nothing {
            let _ = give_up(p.reply);
            self.spare.put_back(p.reply);
        }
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
        let memory = thread.clean_up(p.loaded).unwrap();
        assert!(memory.pages == p.memory.pages);
        self.free.put_back(memory, &mut self.spare);
        // What it was allowed to do with files ends now, even if somebody kept a copy.
        for (is_exchange, number) in p.folders.into_iter().flatten() {
            let files = if is_exchange { &mut self.exchange } else { &mut self.files };
            if let Some(Err(e)) = files.as_mut().map(|f| f.withdraw(number)) {
                println!("taking back files: {e}");
            }
        }
        // Its connections end too.
        if let Some(network) = &mut self.network {
            for number in p.connections.into_iter().flatten() {
                if let Err(e) = network.withdraw(number) {
                    println!("taking back connections: {e}");
                }
            }
        }
        // Nobody else may still send there, when the next program uses it.
        revoke(Self::slot(t, Self::ITS_ENDPOINT)).unwrap();
        if self.front == Some(t) {
            self.set_front(None);
        }
    }

    fn set_front(&mut self, front: Option<usize>) {
        self.front = front;
        share_lines_with(front.map_or(0, |t| FROM_PROGRAMS + t as u64));
    }

    fn end_helper(&mut self, h: usize) {
        let thread = self.thread(h);
        thread.stop().unwrap();
        let _ = thread.drop_slot(LAST_WORDS);
        thread.unequip().unwrap();
        thread.go_back().unwrap();
        self.jobs[h] = Job::Nothing;
    }

    /// Some thread has ended, or several. The news does not say which.
    fn look_for_ends(&mut self) {
        for t in 0..self.threads.count {
            match self.jobs[t] {
                Job::Nothing => {}
                _ if !self.thread(t).has_ended() => {}
                Job::Helper { of } => {
                    self.end_helper(t);
                    if let Job::Program(p) = &self.jobs[of] {
                        if p.wants == Want::End(t) {
                            self.answer(of, 0, None);
                        }
                    }
                }
                Job::Program(ref p) => {
                    if self.front != Some(t) {
                        println!("[{t}] {} has ended", p.name.as_str());
                    }
                    self.clean_up(t);
                }
            }
        }
    }

    // --------------------------------------------- What programs ask for

    /// Answer the program on thread `t`, which waits for that.
    fn answer(&mut self, t: usize, value: u64, gift: Option<Gift>) {
        if let Job::Program(p) = &mut self.jobs[t] {
            let reply = Sender(p.reply);
            // If it does not wait, contrary to what it should, then that is its problem.
            let _ = match gift {
                Some(gift) => reply.try_send_with(value, gift),
                None => reply.try_send(value),
            };
            let _ = give_up(p.reply);
            self.spare.put_back(p.reply);
            p.wants = Want::Nothing;
        }
    }

    fn request(&mut self, t: usize, message: Message) {
        // The capability to answer is in the slot for incoming ones. It stays there until we
        // answer, so the next one needs another slot.
        let (kind, value) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
        let is_new = matches!(&self.jobs[t], Job::Program(p) if p.wants == Want::Nothing);
        if !message.gift || !is_new {
            return;
        }
        let Some(next) = self.spare.take() else { return };
        let Job::Program(p) = &mut self.jobs[t] else { return };
        p.reply = core::mem::replace(&mut self.incoming, next);
        p.wants = Want::Line; // or anything else: we wait for nothing only without a reply
        match kind {
            LINE => self.serve_keys(),
            KEY => {
                p.wants = Want::Key;
                self.serve_keys();
            }
            ARGUMENTS => {
                let part = p.arguments.part(value as usize);
                self.answer(t, part, None);
            }
            ENTRY => {
                p.entry = value;
                self.answer(t, 0, None);
            }
            MEMORY => self.lend_memory(t, value as usize),
            HELPER => {
                let entry = p.entry;
                let answer = self.start_helper(t, entry, value).map_or(FAILED, |h| h as u64);
                self.answer(t, answer, None);
            }
            WAIT => {
                let h = value as usize;
                match self.jobs.get(h) {
                    Some(Job::Helper { of }) if *of == t => {
                        if let Job::Program(p) = &mut self.jobs[t] {
                            p.wants = Want::End(h);
                        }
                    }
                    // It has ended already.
                    _ => self.answer(t, 0, None),
                }
            }
            _ => self.answer(t, FAILED, None),
        }
    }

    fn lend_memory(&mut self, t: usize, pages: usize) {
        let place = self.borrowed.iter().position(|b| b.is_none());
        let memory = place.and_then(|_| self.free.take(pages, &mut self.spare));
        let (Some(place), Some(memory)) = (place, memory) else {
            return self.answer(t, FAILED, None);
        };
        // Nobody may see what others have left there.
        memory.write(memory.good_place(IMAGE_AT)).unwrap().fill(0);
        self.borrowed[place] = Some((t, memory));
        self.answer(t, memory.first as u64, Some(memory.lend_to_write()));
    }

    fn start_helper(&mut self, t: usize, entry: u64, argument: u64) -> Option<usize> {
        // From the end, as only the first threads can have files.
        let h = (0..self.threads.count).rev().find(|h| matches!(self.jobs[*h], Job::Nothing))?;
        let helper = self.thread(h);
        helper.join(self.thread(t)).ok()?;
        self.equip(h).unwrap();
        helper.start(entry, argument, 1).unwrap();
        self.jobs[h] = Job::Helper { of: t };
        Some(h)
    }

    // -------------------------------------------------------------- Keys

    /// If the program in front waits for keys, and there are some, give them to it.
    fn serve_keys(&mut self) {
        let Some(t) = self.front else { return };
        loop {
            let Job::Program(p) = &mut self.jobs[t] else { return };
            let answer = match p.wants {
                Want::Key => match self.typed.take() {
                    Some(key) => key as u64,
                    None if self.typed.is_at_end() => END_OF_INPUT,
                    None => return,
                },
                Want::Line if p.line_is_complete => {
                    let part = p.line.part(p.sent);
                    p.sent += 7;
                    if part & LAST_PART != 0 {
                        (p.line, p.line_is_complete, p.sent) = (Text::EMPTY, false, 0);
                    }
                    part
                }
                Want::Line => match self.typed.take() {
                    Some(key) => {
                        p.line_is_complete = p.line.edit(key);
                        continue;
                    }
                    None if self.typed.is_at_end() => END_OF_INPUT,
                    None => return,
                },
                _ => return,
            };
            return self.answer(t, answer, None);
        }
    }

    /// Wait until something happens, and deal with it.
    fn next_event(&mut self) {
        let Ok(message) = EVENTS.receive_into(Sender(self.incoming)) else { stop() };
        match (message.badge, message.value as u8, self.front) {
            (NEWS, _, _) => self.look_for_ends(),
            (FROM_KEYBOARD, CTRL_C, Some(t)) => {
                self.clean_up(t);
                println!("\nstopped");
            }
            (FROM_KEYBOARD, CTRL_Z, Some(t)) => {
                if let Job::Program(p) = &self.jobs[t] {
                    println!("\n[{t}] {} continues in the background", p.name.as_str());
                }
                self.set_front(None);
            }
            (FROM_KEYBOARD, key, _) => {
                self.typed.add(key);
                self.serve_keys();
            }
            (badge, _, _) if badge >= FROM_PROGRAMS && badge < FROM_PROGRAMS + MOST_THREADS as u64 => {
                self.request((badge - FROM_PROGRAMS) as usize, message);
            }
            _ => {}
        }
    }

    /// Wait for a line for ourselves. `None` at the end of the input.
    fn read_line(&mut self) -> Option<Text> {
        let mut line = Text::EMPTY;
        loop {
            match self.typed.take() {
                Some(CTRL_C) => {
                    println!();
                    return Some(Text::EMPTY);
                }
                // Numbers have to stay small enough.
                Some(b'0'..=b'9') if line.is_number() && line.length == MAX_DIGITS => {}
                Some(key) => {
                    if line.edit(key) {
                        return Some(line);
                    }
                }
                None if self.typed.is_at_end() => return None,
                None => self.next_event(),
            }
        }
    }

    // ---------------------------------------------------------- Commands

    fn command(&mut self, line: &str) -> Result<(), FileError> {
        let (command, argument) = line.split_once(' ').unwrap_or((line, ""));
        let argument = argument.trim();
        match (command, argument) {
            ("", _) => Ok(()),
            ("help", _) => Ok(help()),
            ("programs", _) => Ok(self.show_programs()),
            ("stop", n) => Ok(match self.program(n) {
                Some(t) => self.clean_up(t),
                None => println!("there is no such program: see `programs`"),
            }),
            ("front", n) => {
                match self.program(n) {
                    Some(t) => {
                        self.set_front(Some(t));
                        self.serve_keys();
                    }
                    None => println!("there is no such program: see `programs`"),
                }
                Ok(())
            }
            ("list", path) => self.at(path).and_then(|(files, path)| files.list(path, |name, size| match size {
                // macOS puts many files there that say things about others.
                _ if name.starts_with('.') => {}
                Some(size) => println!("{size:>10}  {name}"),
                None => println!("            {name}/"),
            })),
            ("show", path) if path != "" => self.at(path).and_then(|(files, path)| show(files, path)),
            ("write", rest) if rest != "" => self.write(rest),
            ("copy", rest) if rest != "" => self.copy(rest),
            ("folder", path) if path != "" => self.at(path).and_then(|(files, path)| files.make_folder(path)),
            ("remove", path) if path != "" => self.at(path).and_then(|(files, path)| files.remove(path)),
            ("run", rest) if rest != "" => self.run_line(rest),
            // Everything else may be the name of a program.
            _ => match self.run_line(line) {
                Err(FileError::NotFound) => {
                    println!("I do not know this. Try `help`, or `list programs`");
                    Ok(())
                }
                other => other,
            },
        }
    }

    /// `PROGRAM ARGUMENTS`, and perhaps `&` at the end, to go on while it runs.
    fn run_line(&mut self, line: &str) -> Result<(), FileError> {
        let (line, in_front) = match line.strip_suffix('&') {
            Some(rest) => (rest.trim_end(), false),
            None => (line, true),
        };
        let (name, arguments) = line.split_once(' ').unwrap_or((line, ""));
        // Without a folder, it is in the usual one.
        if !name.contains('/') {
            let mut path = Text::new("programs/");
            path.add(name);
            match self.run(path.as_str(), arguments, in_front) {
                Err(FileError::NotFound) => {}
                other => return other,
            }
        }
        self.run(name, arguments, in_front)
    }

    /// Which file server knows this file, and by what name? The buffer is for data.
    fn at<'a, 'b>(&'a mut self, path: &'b str) -> Result<(&'a mut Files, &'b str), FileError> {
        let (files, server, slot, place, path) = match path.strip_prefix(EXCHANGE) {
            Some(rest) => (&mut self.exchange, EXCHANGE_SERVER, EXCHANGE_BUFFER, EXCHANGE_BUFFER_AT, rest),
            None => (&mut self.files, FILE_SERVER, FILE_BUFFER, FILE_BUFFER_AT, path),
        };
        if files.is_none() {
            *files = Some(Files::connect(server, FILE_REPLY, slot, place)?);
        }
        files.as_mut().map(|f| (f, path)).ok_or(FileError::NoServer)
    }

    /// `write FILE TEXT`
    fn write(&mut self, argument: &str) -> Result<(), FileError> {
        let (path, text) = argument.split_once(' ').unwrap_or((argument, ""));
        let (files, path) = self.at(path)?;
        files.begin()?;
        files.append(text.trim().as_bytes())?;
        files.append(b"\n")?;
        files.commit(path)
    }

    /// `copy FROM TO`, also from one disk to the other.
    fn copy(&mut self, argument: &str) -> Result<(), FileError> {
        let Some((from, to)) = argument.split_once(' ') else { return Err(FileError::NotFound) };
        let to = to.trim();
        let mut buffer = [0; 4 * PAGE_SIZE];
        let mut at = 0;
        self.at(to)?.0.begin()?;
        loop {
            let (files, path) = self.at(from)?;
            let n = files.read(path, at, &mut buffer)?;
            let (files, path) = self.at(to)?;
            files.append(&buffer[..n])?;
            at += n;
            if n < buffer.len() {
                return files.commit(path);
            }
        }
    }

    /// The program with this number, or the only one there is.
    fn program(&self, number: &str) -> Option<usize> {
        let mut all = (0..self.threads.count).filter(|t| matches!(self.jobs[*t], Job::Program(_)));
        if number != "" {
            return all.find(|t| number.parse() == Ok(*t));
        }
        all.next().filter(|_| all.next().is_none())
    }

    fn show_programs(&self) {
        for t in 0..self.threads.count {
            if let Job::Program(p) = &self.jobs[t] {
                let borrowed: usize = self.borrowed.iter().flatten().filter(|b| b.0 == t)
                    .map(|b| b.1.pages).sum();
                let helpers = self.jobs.iter().filter(|j| matches!(j, Job::Helper { of } if *of == t))
                    .count();
                println!("[{t}] {:<12} {:>8} KB {:>3} threads", p.name.as_str(),
                    (p.memory.pages + borrowed) * 4, 1 + helpers);
            }
        }
        println!("{} MB of memory are free", self.free.pages() / 256);
    }
}

fn show(files: &mut Files, path: &str) -> Result<(), FileError> {
    let mut buffer = [0; 512];
    let mut at = 0;
    loop {
        let n = files.read(path, at, &mut buffer)?;
        for part in buffer[..n].utf8_chunks() {
            print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" });
        }
        at += n;
        if n < buffer.len() {
            return Ok(());
        }
    }
}

/// The words of a command. Only spaces divide them: see `words_of` in the library `files`.
fn words(line: &str) -> impl Iterator<Item = &str> { line.split(' ').filter(|w| *w != "") }

fn help() {
    println!("NAME ...        runs this program. With & at the end, in the background");
    println!("                Ctrl-C stops it, and Ctrl-Z puts it in the background");
    println!("                It may read files and folders that you name after it. With + before");
    println!("                a name, it may change that. Its own folder is data/NAME");
    println!("                HOST:PORT or http://HOST/ lets it connect to there, and");
    println!("                :PORT lets others connect to it");
    println!("programs        shows which programs are running");
    println!("front [NUMBER]  brings one of them to the front, so that it gets the keys");
    println!("stop [NUMBER]   stops one of them");
    println!("list [FOLDER]   shows what is on the disk: programs are in `programs`");
    println!("show FILE       shows a text");
    println!("write FILE TEXT makes a file with this line");
    println!("copy FILE NEW   copies a file");
    println!("folder NAME     makes a folder");
    println!("remove FILE     deletes a file or an empty folder");
    println!("fat:FILE        is on the second disk, for exchanging files with other computers");
    println!("a number        shows its square");
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, threads: usize, endpoints: usize, slots: usize,
    our_slots: usize, _cores: usize, demo: u64) -> ! {
    // In the hostile tests, there is nothing for us.
    if threads == 0 {
        EVENTS.wait_forever();
    }
    static mut SHELL: Shell = Shell {
        threads: Threads { slot: THREADS, count: 0 },
        jobs: [const { Job::Nothing }; MOST_THREADS],
        spare: Spare { list: [0; MOST_SPARE], count: 0 },
        free: FreeMemory { pieces: [Memory { slot: 0, pages: 0, first: 0 }; MOST_PIECES], count: 1 },
        borrowed: [None; MOST_PIECES],
        typed: Typed { keys: [0; 256], first: 0, count: 0, has_ended: false },
        front: None, incoming: 0, files: None, exchange: None, network: None,
    };
    let shell = unsafe { &mut *(&raw mut SHELL) };
    let ours = Memory { slot: OUR_MEMORY, pages, first };
    // Each thread needs slots, both of its own and of ours, and an endpoint.
    let count = threads.min(MOST_THREADS).min((slots - 1) / ALL_SLOTS as usize).min(endpoints - 1)
        .min((our_slots - FIRST as usize) / 2 / FOR_EACH as usize);
    shell.threads.count = count;
    shell.free.pieces[0] = ours;
    let mut supply = Slots { slot: SPARE_SLOTS, count: slots };
    let mut endpoints = Endpoints { slot: ENDPOINTS, count: endpoints };
    for t in 0..count {
        supply.take(ALL_SLOTS as usize, Shell::slot(t, Shell::ITS_SLOTS)).unwrap();
        endpoints.open(Shell::slot(t, Shell::ITS_ENDPOINT), 0).unwrap();
    }
    for slot in (Shell::slot(count, 0)..our_slots as u64).take(MOST_SPARE) {
        shell.spare.put_back(slot);
    }
    shell.incoming = shell.spare.take().unwrap();
    let heap = shell.free.take(HEAP_PAGES, &mut shell.spare).unwrap();
    HEAP.give(heap, HEAP_AT).unwrap();

    if demo != 0 {
        // The busy program sends us a 0 when it is done, so that its output comes first.
        while EVENTS.receive().unwrap().badge != FROM_BUSY {}
    } else {
        println!("Welcome! `help` shows what you can do.");
    }
    println!("Type a number and press Enter to get its square, or help. Ctrl-D ends.");
    loop {
        while shell.front.is_some() {
            shell.next_event();
        }
        print!("> ");
        let Some(line) = shell.read_line() else { break };
        let text = line.as_str().trim();
        if line.is_number() {
            match SQUARE.call(text.parse().unwrap_or(0), SQUARE_REPLY) {
                Ok(square) => println!("its square is {square}"),
                Err(e) => println!("the square server did not answer: {e:?}"),
            }
        } else if let Err(e) = shell.command(text) {
            println!("{e}");
        }
    }
    // Programs in the background would go on, with nobody to stop them.
    for t in 0..count {
        shell.clean_up(t);
    }
    println!("\ngoodbye");
    let _ = POWER.acknowledge();
    exit()
}
