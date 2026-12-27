//! The file server. It serves the files on our own disk, for all other programs: see `Files` in
//! the library. The verified library `files` decides what the answers are, and what happens on the
//! disk. We only receive requests, and send the answers.
//!
//! The badge on a message says by which handle somebody asks. The kernel guarantees that nobody
//! can use a badge that they have not been given.
//!
//! Each client that has met us has a buffer, which belongs to us. We take it back before we
//! look at a request. So no client can change it, or make it go away, while we use it.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec::Vec;
use files::cache::{Cached, Slot};
use files::disk::{Device, Runs, BLOCK};
use files::handles::{Handle, Table, SIZE};
use files::server::{Ask, Server};
use files::store::Problem;
use files::volume::{Reply, Volume};
use user::file_request::*;
use user::session::Heap;
use user::{println, stop, Disk, FileError, Gift, Memory, Receiver, Sender};
use user::{FILE_BUFFER_PAGES, GRANT, PAGE_SIZE, SEND};
use files::Ghost;

// Our slots:
/// We own this endpoint.
const CLIENTS: Receiver = Receiver(1);
const DRIVER: Sender = Sender(2);
const MEMORY: u64 = 3;
const DRIVER_REPLY: Receiver = Receiver(4);
const DISK_BUFFERS: [u64; 2] = [5, 6];
const CLIENT: Sender = Sender(7);
/// From here on, the buffers. (Slot 15 is special: see `LAST_WORDS`.)
const FIRST_BUFFER: u64 = 16;
const MOST_CLIENTS: usize = 64;

// Where we map things, as page numbers.
const BUFFER_AT: usize = 1000;
const HEAP_AT: usize = 1 << 20;

/// We have a part of our memory for this, as we cannot borrow any.
#[global_allocator]
static HEAP: Heap = Heap::new(0, 0);

/// The disk, in blocks of 8 sectors. That it does what the library relies on is up to the driver,
/// and to the disk itself.
struct Blocks(Disk);

impl Device for Blocks {
    fn size(&self) -> u64 { self.0.sectors / 8 }
    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> bool { self.0.read(8 * b, to) }
    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> bool { self.0.write(8 * b, data) }
    fn flush(&mut self) -> bool { self.0.flush() }
}

impl Runs for Blocks {
    fn write_run(&mut self, b: u64, data: &Vec<u8>) -> bool { self.0.write(8 * b, data) }
}

/// What we know about a client that has met us.
struct Client {
    /// The badge of its handle, or `None` if nobody uses this.
    badge: Option<u64>,
    buffer: Memory,
    /// The badge for the handle that it has just made.
    made: Option<u64>,
}

struct Front {
    server: Server<Cached<Blocks>>,
    clients: Vec<Client>,
}

fn failed(e: FileError) -> u64 { FAILED + e as u64 }

fn problem(p: Problem) -> u64 {
    failed(match p { Problem::Full => FileError::Full, _ => FileError::Disk })
}

/// The number that stands for this answer. Data goes into the buffer.
fn number(reply: Reply, buffer: &mut [u8]) -> u64 {
    match reply {
        Reply::Done => 0,
        Reply::Is(None) => 1,
        Reply::Is(Some(size)) => {
            buffer[..8].copy_from_slice(&size.to_le_bytes());
            0
        }
        Reply::Data(data) => {
            buffer[..data.len()].copy_from_slice(&data);
            data.len() as u64
        }
        Reply::NotFound => failed(FileError::NotFound),
        Reply::BadName => failed(FileError::BadName),
        Reply::WrongKind => failed(FileError::WrongKind),
        Reply::NotAllowed => failed(FileError::NotAllowed),
    }
}

impl Front {
    /// Do what the request in this buffer says. It came by the handle with this badge.
    fn request(&mut self, c: usize, badge: u64, buffer: &mut [u8]) -> Result<u64, Problem> {
        let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
        let (what, a, b, length) = (word(0), word(1), word(2), word(3) as usize);
        let bad = Ok(failed(FileError::BadRequest));
        let Some(rest) = buffer.get(PATH_AT..) else { return bad };
        let Some((path, after)) = rest.split_at_checked(length) else { return bad };
        let server = &mut self.server;
        let ask = match what {
            LOOK => Ask::Look,
            READ => Ask::Read { from: a, count: b.min(buffer.len() as u64) as usize },
            REMOVE => Ask::Remove,
            MAKE_FOLDER => Ask::MakeFolder,
            BEGIN => return server.begin(c, badge).map(|r| number(r, &mut [])),
            APPEND => return server.append(c, path).map(|r| number(r, &mut [])),
            COMMIT => return server.finish(c, badge, path).map(|r| number(r, &mut [])),
            LIST => {
                let after = if a == 1 { after.get(..b as usize) } else { None };
                let (path, mut after) = (path.to_vec(), after.map(|a| a.to_vec()));
                return self.list(badge, &path, &mut after, buffer);
            }
            NARROW => return self.narrow(c, badge, &path.to_vec(), a == 1),
            WITHDRAW => return self.withdraw(badge, a),
            _ => return bad,
        };
        let reply = server.ask(badge, path, &ask)?;
        Ok(number(reply, buffer))
    }

    /// As many entries as there is room for.
    fn list(&mut self, badge: u64, path: &[u8], after: &mut Option<Vec<u8>>, buffer: &mut [u8]) -> Result<u64, Problem> {
        let (mut count, mut used) = (0, 0);
        // That is enough for one answer. A long name always fits.
        while used + 300 < buffer.len() && count < 200 {
            let found = match self.server.next(badge, path, after)? {
                Ok(Some(found)) => found,
                Ok(None) => break,
                Err(reply) => return Ok(number(reply, buffer)),
            };
            let place = &mut buffer[used..][..12 + found.name.len()];
            place[0] = found.size.is_none() as u8;
            place[1..3].copy_from_slice(&(found.name.len() as u16).to_le_bytes());
            place[3] = 0;
            place[4..12].copy_from_slice(&found.size.unwrap_or(0).to_le_bytes());
            place[12..].copy_from_slice(&found.name);
            used += place.len();
            count += 1;
            *after = Some(found.name);
        }
        Ok(count)
    }

    /// Make a handle that allows less. The library makes sure of that. We only check that there is
    /// something, or could be: this is for the user, who may have made a mistake.
    fn narrow(&mut self, c: usize, badge: u64, path: &[u8], may_change: bool) -> Result<u64, Problem> {
        match self.server.ask(badge, path, &Ask::Look)? {
            Reply::Is(_) => {}
            // One can also give somebody the right to make a new file.
            Reply::NotFound if may_change => {
                let end = files::volume::split(path).map_or(0, |(start, _)| start);
                if !matches!(self.server.ask(badge, &path[..end], &Ask::Look)?, Reply::Is(None)) {
                    return Ok(failed(FileError::NotFound));
                }
            }
            other => return Ok(number(other, &mut [])),
        }
        let table = &mut self.server.table;
        let Some(handle) = table.find(badge) else { return Ok(failed(FileError::NotAllowed)) };
        if may_change && !table.may_change(handle) { return Ok(failed(FileError::NotAllowed)); }
        Ok(match table.derive(handle, path, may_change) {
            Some(new) => {
                self.clients[c].made = Some(new);
                new
            }
            None => failed(FileError::TooMany),
        })
    }

    fn withdraw(&mut self, by: u64, badge: u64) -> Result<u64, Problem> {
        let table = &mut self.server.table;
        let mut gone = [false; SIZE];
        let (Some(by), Some(place)) = (table.find(by), table.find(badge)) else { return Ok(failed(FileError::NotAllowed)) };
        if !table.withdraw(by, place, &mut gone) { return Ok(failed(FileError::NotAllowed)); }
        for c in 0..self.clients.len() {
            let client = &mut self.clients[c];
            if client.badge.is_some_and(|b| self.server.table.find(b).is_none()) {
                client.buffer.take_back(true).unwrap();
                (client.badge, client.made) = (None, None);
                self.server.forget(c)?;
            }
        }
        Ok(0)
    }

    /// Whoever has this handle meets us, perhaps not for the first time.
    fn meet(&mut self, badge: u64) -> Option<usize> {
        let c = self.clients.iter().position(|c| c.badge == Some(badge))
            .or_else(|| self.clients.iter().position(|c| c.badge.is_none()))?;
        let client = &mut self.clients[c];
        (client.badge, client.made) = (Some(badge), None);
        client.buffer.take_back(true).unwrap();
        // A new client must not see what an older one left there.
        client.buffer.write(BUFFER_AT).unwrap().fill(0);
        Some(c)
    }
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, _: u64, _: u64, _: u64, _: u64, _: u64, demo: u64) -> ! {
    // With the demo, there is less memory left for us: see kernel/src/programs.rs.
    let count = if demo != 0 { 8 } else { MOST_CLIENTS };
    let for_heap = pages - count * FILE_BUFFER_PAGES;
    let memory = Memory { slot: MEMORY, pages, first };
    let (heap, mut memory) = memory.split(for_heap, FIRST_BUFFER + MOST_CLIENTS as u64).unwrap();
    heap_from(heap);
    let mut clients = Vec::new();
    for i in 0..count {
        let buffer;
        // The last piece needs no cut.
        (buffer, memory) = if i + 1 < count { memory.split(FILE_BUFFER_PAGES, FIRST_BUFFER + i as u64).unwrap() } else { (memory, memory) };
        clients.push(Client { badge: None, buffer, made: None });
    }
    // For the proof, this says what is on the disk: something of ours, or nothing that looks like it.
    let promise = Ghost::assume_new_fallback(|| unreachable!());
    // Half of our memory is for blocks of the disk. The heap likes powers of 2.
    let slots = (1 << (for_heap * PAGE_SIZE / 2).ilog2()) / size_of::<Slot>();
    let volume = Disk::connect(DRIVER, DRIVER_REPLY, DISK_BUFFERS, 0).ok()
        .and_then(|disk| Cached::new(Blocks(disk), slots)).ok_or(Problem::Disk)
        .and_then(|disk| Volume::open(disk, promise));
    let volume = match volume {
        Ok(volume) => volume,
        Err(p) => {
            println!("{}", match p {
                Problem::Format => "there is no file system of ours on the disk",
                _ => "there is no disk",
            });
            refuse_all()
        }
    };
    let table = Table::new(Box::leak((0..SIZE).map(|_| Handle::nothing()).collect::<Vec<_>>().into_boxed_slice()));
    let mut front = Front { server: Server::new(table, volume, count), clients };

    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        if !request.gift {
            next = CLIENTS.receive_into(CLIENT);
            continue;
        }
        let refuse = |e: FileError| CLIENTS.answer(CLIENT, failed(e), CLIENT);
        // Without a valid handle, there is nothing to talk about.
        if front.server.table.find(request.badge).is_none() {
            next = refuse(FileError::NotAllowed);
            continue;
        }
        if request.value == CONNECT {
            next = match front.meet(request.badge) {
                Some(c) => CLIENTS.answer_with(CLIENT, 0, Some(front.clients[c].buffer.lend_to_write()), CLIENT),
                None => refuse(FileError::TooMany),
            };
            continue;
        }
        let Some(c) = front.clients.iter().position(|c| c.badge == Some(request.badge)) else {
            next = refuse(FileError::BadRequest);
            continue;
        };
        if request.value == COLLECT {
            next = match front.clients[c].made.take() {
                // Whoever gets this may pass it on.
                Some(badge) => {
                    let gift = Gift { slot: CLIENTS.0, rights: SEND | GRANT };
                    CLIENTS.answer_with_badge(CLIENT, 0, Some(gift), Some(badge), CLIENT)
                }
                None => refuse(FileError::BadRequest),
            };
            continue;
        }
        let ours = front.clients[c].buffer;
        ours.take_back(true).unwrap();
        let answer = {
            let mut view = ours.write(BUFFER_AT).unwrap();
            front.request(c, request.badge, &mut view).unwrap_or_else(problem)
        };
        next = CLIENTS.answer_with(CLIENT, answer, Some(ours.lend_to_write()), CLIENT);
    }
}

fn heap_from(memory: Memory) { HEAP.give(memory, HEAP_AT).unwrap(); }

/// Without files, we still have to answer.
fn refuse_all() -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        next = if request.gift { CLIENTS.answer(CLIENT, failed(FileError::Disk), CLIENT) } else { CLIENTS.receive_into(CLIENT) };
    }
}
