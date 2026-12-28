//! The file server. It serves the files on our own disk, for all other programs: see `Files` in
//! the library. The verified library `files` does all of it: for every message, it decides what the
//! answer is, and what happens on the disk. Only the system calls are left for us: see `System`,
//! and `ToDriver` for the disk.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use files::cache::{Cached, Slot};
use files::disk::BLOCK;
use files::driver::{Client, Line};
use files::calls::{self, Calls, Got};
use files::front::{self, Front, BUFFER};
use files::handles::{Handle, Table, SIZE};
use files::mail::{self, Mail, FIRST_BUFFER};
use files::server::Server;
use files::store::Problem;
use files::volume::Volume;
use user::session::Heap;
use user::{println, restart, Disk, Gift, Memory, Receiver, Sender, WriteView, NEWS};
use user::{table_in, FILE_BUFFER_PAGES, GRANT, PAGE_SIZE, RECEIVE, SEND, TABLE_PAGES};
use files::Ghost;

// Our slots:
/// We own this endpoint.
const CLIENTS: Receiver = Receiver(1);
const DRIVER: Sender = Sender(2);
const MEMORY: u64 = 3;
const DRIVER_REPLY: Receiver = Receiver(4);
const DISK_BUFFERS: [u64; 2] = [5, 6];
const CLIENT: Sender = Sender(7);
// From `FIRST_BUFFER` on, the buffers. (Slot 15 is special: see `LAST_WORDS`.)

/// Where we map the heap, as a page number. The buffers are at `mail::BUFFER_AT`.
const HEAP_AT: usize = 1 << 20;
const TABLE_AT: usize = 1 << 19;

/// We have a part of our memory for this, as we cannot borrow any.
#[global_allocator]
static HEAP: Heap = Heap::new(0, 0);

/// Our connection to the disk driver. The library makes a disk of blocks from that: see `Client` there. What
/// the driver and the disk do with our messages is up to them.
struct ToDriver(Disk);

impl Line for ToDriver {
    fn ask(&mut self, message: u64) -> u64 { self.0.request(message) }
    fn get(&self, to: &mut [u8; BLOCK]) { self.0.get(to) }
    fn put(&mut self, data: &[u8]) { self.0.put(data) }
}

// Clients have to mean the same with these numbers.
const _: () = {
    use user::{file_request as r, FileError as e};
    assert!(r::CONNECT == front::CONNECT && r::REQUEST == front::REQUEST && r::COLLECT == front::COLLECT);
    assert!(r::LOOK == front::LOOK && r::READ == front::READ && r::LIST == front::LIST && r::BEGIN == front::BEGIN);
    assert!(r::APPEND == front::APPEND && r::COMMIT == front::COMMIT && r::REMOVE == front::REMOVE);
    assert!(r::MAKE_FOLDER == front::MAKE_FOLDER && r::NARROW == front::NARROW && r::WITHDRAW == front::WITHDRAW && r::MOVE == front::MOVE);
    assert!(r::PATH_AT == front::PATH_AT && FILE_BUFFER_PAGES * PAGE_SIZE == BUFFER && r::FAILED == front::FAILED);
    assert!(r::FAILED + e::Disk as u64 == front::DISK && r::FAILED + e::NotFound as u64 == front::NOT_FOUND);
    assert!(r::FAILED + e::WrongKind as u64 == front::WRONG_KIND && r::FAILED + e::BadRequest as u64 == front::BAD_REQUEST);
    assert!(r::FAILED + e::Full as u64 == front::FULL && r::FAILED + e::BadName as u64 == front::BAD_NAME);
    assert!(r::FAILED + e::NotAllowed as u64 == front::NOT_ALLOWED && r::FAILED + e::TooMany as u64 == front::TOO_MANY);
};

/// The system calls for `Mail`, and nothing else. What each of these promises is in the library, at `Calls`.
struct System {
    /// Our buffers: the first is in slot `FIRST_BUFFER`.
    buffers: Vec<Memory>,
    /// Those that we see.
    views: Vec<Option<WriteView>>,
}

fn index(slot: u64) -> usize { (slot - FIRST_BUFFER) as usize }

fn got(m: Result<user::Message, user::Error>) -> Option<Got> {
    m.ok().map(|m| Got { value: m.value, badge: m.badge, gift: m.gift })
}

impl System {
    fn view(&self, slot: u64) -> &[u8] { self.views[index(slot)].as_ref().expect("we do not see this buffer") }

    fn view_mut(&mut self, slot: u64) -> &mut [u8] { self.views[index(slot)].as_mut().expect("we do not see this buffer") }
}

impl Calls for System {
    fn receive(&mut self, at: u64, into: u64) -> Option<Got> { got(Receiver(at).receive_into(Sender(into))) }

    fn answer(&mut self, at: u64, to: u64, value: u64, gift: Option<calls::Gift>) -> Option<Got> {
        let with = gift.map(|g| Gift { slot: g.slot, rights: g.rights });
        // Nobody may ever get this number again, also after a restart.
        if let Some(badge) = gift.and_then(|g| g.badge) { restart::keep(0, Table::after(badge)); }
        // The last request has gone well.
        restart::there_is_hope();
        got(Receiver(at).answer_with_badge(Sender(to), value, with, gift.and_then(|g| g.badge), Sender(to)))
    }

    fn take_back(&mut self, slot: u64) { self.buffers[index(slot)].take_back(true).unwrap() }

    fn map(&mut self, slot: u64, place: usize) { self.views[index(slot)] = Some(self.buffers[index(slot)].write(place).unwrap()); }

    fn unmap(&mut self, slot: u64) { self.views[index(slot)] = None; }

    fn read(&self, slot: u64, from: usize, to: usize) -> Vec<u8> { self.view(slot)[from..to].to_vec() }

    fn write(&mut self, slot: u64, data: &Vec<u8>) { self.view_mut(slot)[..data.len()].copy_from_slice(data); }

    fn clear(&mut self, slot: u64) { self.view_mut(slot).fill(0); }
}

const _: () = {
    assert!(mail::CLIENTS == CLIENTS.0 && mail::CLIENT == CLIENT.0 && mail::BUFFER_PAGES == FILE_BUFFER_PAGES);
    assert!(mail::BUFFER_AT + mail::MOST * FILE_BUFFER_PAGES <= TABLE_AT);
    assert!(calls::SEND == SEND && calls::RECEIVE == RECEIVE && calls::GRANT == GRANT && calls::NEWS == NEWS && calls::PAGE == PAGE_SIZE);
};

#[no_mangle]
extern "C" fn main(pages: usize, first: usize, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64) -> ! {
    // One half is for the buffers of clients: see kernel/src/programs.rs.
    let memory = Memory { slot: MEMORY, pages, first };
    let pages = pages - TABLE_PAGES;
    let count = (pages / 2 / FILE_BUFFER_PAGES).min(mail::MOST);
    let for_heap = pages - count * FILE_BUFFER_PAGES;
    let (table, memory) = memory.split_once(TABLE_PAGES, FIRST_BUFFER + count as u64).unwrap();
    let table = Table::new(table_in(table, table.good_place(TABLE_AT), SIZE, Handle::nothing()).unwrap(), restart::kept(0));
    let (heap, mut memory) = memory.split_once(for_heap, FIRST_BUFFER).unwrap();
    heap_from(heap);
    let mut buffers = Vec::new();
    for i in 0..count {
        let buffer;
        // Buffer `i` stays in slot `FIRST_BUFFER + i`, and the rest goes to the next one. The last needs no cut.
        (buffer, memory) = if i + 1 < count { memory.split_once(FILE_BUFFER_PAGES, FIRST_BUFFER + i as u64 + 1).unwrap() } else { (memory, memory) };
        // `Mail::new` relies on this. Otherwise, clients would get the buffers of others.
        assert!(buffer.slot == FIRST_BUFFER + i as u64 && buffer.pages == FILE_BUFFER_PAGES);
        buffers.push(buffer);
    }
    restart::is_possible("file server", FIRST_BUFFER as usize + count + 1, CLIENT, front::FAILED + user::FileError::Restarted as u64);
    if restart::is_hopeless() { refuse_all(); }
    // For the proof, this says what is on the disk: something of ours, or nothing that looks like it.
    let promise = Ghost::assume_new_fallback(|| unreachable!());
    // Half of our memory is for blocks of the disk. The heap likes powers of 2.
    let slots = (1 << (for_heap * PAGE_SIZE / 2).ilog2()) / size_of::<Slot>();
    let volume = Disk::connect(DRIVER, DRIVER_REPLY, DISK_BUFFERS, 0).ok()
        .and_then(|disk| Cached::new(Client::new(ToDriver(disk))?, slots)).ok_or(Problem::Disk)
        .and_then(|disk| Volume::open(disk, promise));
    let volume = match volume {
        Ok(volume) => volume,
        // Perhaps only the driver has had to start again.
        Err(Problem::Disk) if restart::tries() == 0 => restart::now(),
        Err(p) => {
            println!("{}", match p {
                Problem::Format => "there is no file system of ours on the disk",
                _ => "there is no disk",
            });
            refuse_all()
        }
    };
    let mut front = Front::new(Server::new(table, volume, count), count);
    front::run(&mut front, &mut Mail::new(System { buffers, views: (0..count).map(|_| None).collect() }, count));
    // The disk has reported an error, and `run` has not answered yet. Look at the disk again, from the beginning. What we
    // have written since the last commit is lost, as if the power had failed.
    println!("the disk has reported an error: looking at it again");
    restart::now()
}

fn heap_from(memory: Memory) { HEAP.give(memory, HEAP_AT).unwrap(); }

/// Without files, we still have to answer. Whoever comes to meet us makes us try again, and we know nobody else.
fn refuse_all() -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { user::stop() };
        if request.gift && request.value == front::CONNECT {
            let _ = CLIENT.try_send(front::DISK);
            restart::there_is_hope();
            restart::now();
        }
        next = if request.gift { CLIENTS.answer(CLIENT, front::BAD_REQUEST, CLIENT) } else { CLIENTS.receive_into(CLIENT) };
    }
}
