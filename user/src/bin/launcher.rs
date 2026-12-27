//! The launcher. It starts programs from the disk, any number at a time, and manages them: it gives
//! them threads, memory, and capabilities, and takes everything back when they end. See `session`
//! in the library for what they can ask for.
//!
//! It alone decides what programs may use: what the command line names, and a folder of their own. The
//! shell tells us the command line, but has no way to give a program anything. So this part has to be
//! right, and should stay small: see user/SHELL.md.
//!
//! We wait at one endpoint for everything: the shell, requests from programs, and news that some
//! thread has ended. Badges say who it is.
#![no_std]
#![no_main]

extern crate alloc;

use core::str::from_utf8;
use files::whole::grants;
use user::launcher::{RunError, DISK, ENDED, FREE, NEXT, RUN, SIZE, STOP, TEXT};
use user::network::Network;
use user::session::{
    network_argument, Heap, ALL_SLOTS, ARGUMENTS, ENTRY, FAILED, GIVEN, HELPER, INPUT_SLOT, MEMORY, MOST_GIVEN, WAIT,
};
use user::text::Text;
use user::{give_up, println, revoke, stop, Endpoints, Error, FileError, Files, Gift};
use user::{Loaded, Memory, Message, Receiver, Sender, Slots, Thread, Threads};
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
/// From here on, `FOR_EACH` for every thread: see `Launcher::slot`. The others come after that.
const FIRST: u64 = 20;
const FOR_EACH: u64 = 12;

// Who sends us something, by badge.
const FROM_SHELL: u64 = 1;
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
    /// The program that was here has ended, but the shell does not know that yet.
    Ended,
}

struct Program {
    arguments: Text,
    /// What it may use on the disk: numbers to withdraw that.
    folders: [Option<(bool, u64)>; 1 + MOST_GIVEN as usize],
    /// And in the network.
    connections: [Option<u64>; MOST_GIVEN as usize],
    memory: Memory,
    loaded: Loaded,
    /// Where helpers begin.
    entry: u64,
    /// It waits until this helper has ended. Then `reply` is our slot with the capability to answer.
    wants_end_of: Option<usize>,
    reply: u64,
}

struct Launcher {
    threads: Threads,
    jobs: [Job; MOST_THREADS],
    spare: Spare,
    free: FreeMemory,
    /// What programs have borrowed: who, and what.
    borrowed: [Option<(usize, Memory)>; MOST_PIECES],
    /// Where the next capability that comes with a message goes.
    incoming: u64,
    /// The line that the shell is telling us.
    line: Text,
    files: Option<Files>,
    exchange: Option<Files>,
    network: Option<Network>,
    /// Which of `FOR_SHELL` are there?
    has_disk: [bool; 2],
}

impl Launcher {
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

    /// The thread for the next program.
    fn next(&self) -> Option<usize> { (0..self.threads.count).find(|t| matches!(self.jobs[*t], Job::Nothing)) }

    /// `PROGRAM ARGUMENTS`. Returns the program's number.
    fn run_line(&mut self, line: &str) -> Result<usize, RunError> {
        let (name, arguments) = line.split_once(' ').unwrap_or((line, ""));
        // Without a folder, it is in the usual one.
        if !name.contains('/') {
            let mut path = Text::new("programs/");
            path.add(name);
            match self.run(path.as_str(), arguments) {
                Err(RunError::File(FileError::NotFound)) => {}
                other => return other,
            }
        }
        self.run(name, arguments)
    }

    /// Start a program from this file.
    fn run(&mut self, path: &str, arguments: &str) -> Result<usize, RunError> {
        let t = self.next().ok_or(RunError::TooMany)?;
        let (files, inner) = self.at(path)?;
        let size = files.size(inner)?.ok_or(FileError::WrongKind)?;
        let file = self.free.take(size.div_ceil(PAGE_SIZE), &mut self.spare).ok_or(RunError::NoProgram)?;
        let result = {
            let mut view = file.write(file.good_place(IMAGE_AT)).unwrap();
            let (files, inner) = self.at(path)?;
            match files.read(inner, 0, &mut view[..size]) {
                Ok(n) if n == size => self.start(t, path, arguments, &view[..size]),
                Ok(_) => Err(FileError::Disk.into()),
                Err(e) => Err(e.into()),
            }
        };
        self.free.put_back(file, &mut self.spare);
        result.map(|_| t)
    }

    fn start(&mut self, t: usize, path: &str, arguments: &str, image: &[u8]) -> Result<(), RunError> {
        let pages = user::pages_for(image).ok_or(RunError::NoProgram)?;
        let memory = self.free.take(pages, &mut self.spare).ok_or(RunError::NoMemory)?;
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
        thread.give_with_badge(to_send(INPUT), badge, INPUT_SLOT).unwrap();
        let pieces: [u64; 9] = core::array::from_fn(|i| Self::slot(t, Self::ITS_PIECES + i as u64));
        // `pages_for` has checked everything that can go wrong.
        let loaded = thread.load(image, memory, &pieces, LOADING_AT, 0, 1).expect("cannot load a program");
        self.jobs[t] = Job::Program(Program {
            arguments: shown, folders, connections, memory, loaded, entry: 0, wants_end_of: None, reply: 0,
        });
        Ok(())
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
        if p.wants_end_of.is_some() {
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
                Job::Nothing | Job::Ended => {}
                _ if !self.thread(t).has_ended() => {}
                Job::Helper { of } => {
                    self.end_helper(t);
                    if let Job::Program(p) = &mut self.jobs[of] {
                        if p.wants_end_of == Some(t) {
                            p.wants_end_of = None;
                            let reply = p.reply;
                            self.answer(reply, 0, None);
                            self.spare.put_back(reply);
                        }
                    }
                }
                Job::Program(_) => {
                    self.clean_up(t);
                    self.jobs[t] = Job::Ended;
                    let _ = Sender(INPUT).signal();
                }
            }
        }
    }

    // --------------------------------------------- What others ask for

    /// Answer whoever has given us this capability, and give that up.
    fn answer(&mut self, reply: u64, value: u64, gift: Option<Gift>) {
        // If nobody waits for that, contrary to what they should, then that is their problem.
        let _ = match gift {
            Some(gift) => Sender(reply).try_send_with(value, gift),
            None => Sender(reply).try_send(value),
        };
        let _ = give_up(reply);
    }

    /// A request from the program on thread `t`. The capability to answer is in `incoming`.
    fn request(&mut self, t: usize, message: Message) {
        let (kind, value) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
        let Some(Job::Program(p)) = self.jobs.get_mut(t) else { return };
        if !message.gift || p.wants_end_of.is_some() {
            return;
        }
        let answer = match kind {
            ARGUMENTS => p.arguments.part(value as usize),
            ENTRY => {
                p.entry = value;
                0
            }
            MEMORY => return self.lend_memory(t, value as usize),
            HELPER => {
                let entry = p.entry;
                self.start_helper(t, entry, value).map_or(FAILED, |h| h as u64)
            }
            WAIT => {
                let h = value as usize;
                match (self.jobs.get(h), self.spare.take()) {
                    (Some(Job::Helper { of }), Some(next)) if *of == t => {
                        // We answer later, so the next capability needs another slot.
                        let reply = core::mem::replace(&mut self.incoming, next);
                        if let Job::Program(p) = &mut self.jobs[t] {
                            (p.wants_end_of, p.reply) = (Some(h), reply);
                        }
                        return;
                    }
                    // It has ended already, or was never there.
                    (_, slot) => {
                        if let Some(slot) = slot { self.spare.put_back(slot); }
                        0
                    }
                }
            }
            _ => FAILED,
        };
        self.answer(self.incoming, answer, None);
    }

    /// A request from the shell: see `launcher` in the library.
    fn serve_shell(&mut self, message: Message) {
        let (kind, value) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
        if !message.gift {
            return;
        }
        let t = value as usize;
        let answer = match kind {
            TEXT => {
                let bytes = value.to_le_bytes();
                let n = bytes.iter().position(|b| *b == 0).unwrap_or(0);
                self.line.add(from_utf8(&bytes[..n]).unwrap_or("?"));
                0
            }
            RUN => {
                let line = core::mem::replace(&mut self.line, Text::EMPTY);
                self.run_line(line.as_str()).map_or_else(|e| e.number(), |t| t as u64)
            }
            NEXT => self.next().map_or(FAILED, |t| t as u64),
            STOP => {
                match self.jobs.get(t) {
                    Some(Job::Program(_)) => self.clean_up(t),
                    Some(Job::Ended) => self.jobs[t] = Job::Nothing,
                    _ => {}
                }
                0
            }
            ENDED => match self.jobs.iter().position(|j| matches!(j, Job::Ended)) {
                Some(t) => {
                    self.jobs[t] = Job::Nothing;
                    t as u64
                }
                None => FAILED,
            },
            SIZE => self.size(t).map_or(FAILED, |(pages, threads)| (pages << 16 | threads) as u64),
            FREE => self.free.pages() as u64,
            DISK if t < 2 => match self.disk_for_shell(t) {
                Ok(gift) => return self.answer(self.incoming, 0, Some(gift)),
                Err(e) => RunError::File(e).number(),
            },
            _ => FAILED,
        };
        self.answer(self.incoming, answer, None);
    }

    /// The shell may do everything there. But this handle is final, and we do not give it the right to pass
    /// that on. So it cannot give anything to a program.
    fn disk_for_shell(&mut self, which: usize) -> Result<Gift, FileError> {
        let slot = FOR_SHELL[which];
        let gift = Gift { slot, rights: SEND };
        // We keep a copy, in case that it asks again.
        if !self.has_disk[which] {
            self.at(["", EXCHANGE][which])?.0.narrow("", true, false, slot)?;
            self.has_disk[which] = true;
        }
        Ok(gift)
    }

    /// How many pages and threads this program has.
    fn size(&self, t: usize) -> Option<(usize, usize)> {
        let Some(Job::Program(p)) = self.jobs.get(t) else { return None };
        let borrowed: usize = self.borrowed.iter().flatten().filter(|b| b.0 == t).map(|b| b.1.pages).sum();
        let helpers = self.jobs.iter().filter(|j| matches!(j, Job::Helper { of } if *of == t)).count();
        Some((p.memory.pages + borrowed, 1 + helpers))
    }

    fn lend_memory(&mut self, t: usize, pages: usize) {
        let place = self.borrowed.iter().position(|b| b.is_none());
        let memory = place.and_then(|_| self.free.take(pages, &mut self.spare));
        let (Some(place), Some(memory)) = (place, memory) else {
            return self.answer(self.incoming, FAILED, None);
        };
        // Nobody may see what others have left there.
        memory.write(memory.good_place(IMAGE_AT)).unwrap().fill(0);
        self.borrowed[place] = Some((t, memory));
        self.answer(self.incoming, memory.first as u64, Some(memory.lend_to_write()));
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
}

/// The words of a command. Only spaces divide them: see `words_of` in the library `files`.
fn words(line: &str) -> impl Iterator<Item = &str> { line.split(' ').filter(|w| *w != "") }

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, threads: usize, endpoints: usize, slots: usize,
    our_slots: usize) -> ! {
    static mut LAUNCHER: Launcher = Launcher {
        threads: Threads { slot: THREADS, count: 0 },
        jobs: [const { Job::Nothing }; MOST_THREADS],
        spare: Spare { list: [0; MOST_SPARE], count: 0 },
        free: FreeMemory { pieces: [Memory { slot: 0, pages: 0, first: 0 }; MOST_PIECES], count: 1 },
        borrowed: [None; MOST_PIECES],
        incoming: 0, line: Text::EMPTY, files: None, exchange: None, network: None, has_disk: [false; 2],
    };
    let launcher = unsafe { &mut *(&raw mut LAUNCHER) };
    let ours = Memory { slot: OUR_MEMORY, pages, first };
    // Each thread needs slots, both of its own and of ours, and an endpoint.
    let count = threads.min(MOST_THREADS).min((slots - 1) / ALL_SLOTS as usize).min(endpoints - 1)
        .min((our_slots - FIRST as usize) / 2 / FOR_EACH as usize);
    launcher.threads.count = count;
    launcher.free.pieces[0] = ours;
    let mut supply = Slots { slot: SPARE_SLOTS, count: slots };
    let mut endpoints = Endpoints { slot: ENDPOINTS, count: endpoints };
    for t in 0..count {
        supply.take(ALL_SLOTS as usize, Launcher::slot(t, Launcher::ITS_SLOTS)).unwrap();
        endpoints.open(Launcher::slot(t, Launcher::ITS_ENDPOINT), 0).unwrap();
    }
    for slot in (Launcher::slot(count, 0)..our_slots as u64).take(MOST_SPARE) {
        launcher.spare.put_back(slot);
    }
    launcher.incoming = launcher.spare.take().unwrap();
    let heap = launcher.free.take(HEAP_PAGES, &mut launcher.spare).unwrap();
    HEAP.give(heap, HEAP_AT).unwrap();

    loop {
        let Ok(message) = EVENTS.receive_into(Sender(launcher.incoming)) else { stop() };
        match message.badge {
            NEWS => launcher.look_for_ends(),
            FROM_SHELL => launcher.serve_shell(message),
            badge if badge >= FROM_PROGRAMS => launcher.request((badge - FROM_PROGRAMS) as usize, message),
            _ => {}
        }
    }
}
