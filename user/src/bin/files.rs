//! The file server. It serves the files on our own disk, for all other programs: see `Files` in
//! the library. The verified library `files` does all of it: for every message, it decides what the
//! answer is, and what happens on the disk. Only the system calls are left for us: see `Mail`, and
//! `Blocks` for the disk.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec::Vec;
use files::cache::{Cached, Slot};
use files::disk::{Device, Runs, BLOCK};
use files::front::{self, Front, Message, Post, BUFFER};
use files::handles::{Handle, Table, SIZE};
use files::server::Server;
use files::store::Problem;
use files::volume::Volume;
use user::session::Heap;
use user::{println, stop, Disk, Gift, Memory, Receiver, Sender, WriteView, NEWS};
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
const BUFFER_AT: usize = 1 << 12;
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

// Clients have to mean the same with these numbers.
const _: () = {
    use user::{file_request as r, FileError as e};
    assert!(r::CONNECT == front::CONNECT && r::REQUEST == front::REQUEST && r::COLLECT == front::COLLECT);
    assert!(r::LOOK == front::LOOK && r::READ == front::READ && r::LIST == front::LIST && r::BEGIN == front::BEGIN);
    assert!(r::APPEND == front::APPEND && r::COMMIT == front::COMMIT && r::REMOVE == front::REMOVE);
    assert!(r::MAKE_FOLDER == front::MAKE_FOLDER && r::NARROW == front::NARROW && r::WITHDRAW == front::WITHDRAW);
    assert!(r::PATH_AT == front::PATH_AT && FILE_BUFFER_PAGES * PAGE_SIZE == BUFFER && r::FAILED == front::FAILED);
    assert!(r::FAILED + e::Disk as u64 == front::DISK && r::FAILED + e::NotFound as u64 == front::NOT_FOUND);
    assert!(r::FAILED + e::WrongKind as u64 == front::WRONG_KIND && r::FAILED + e::BadRequest as u64 == front::BAD_REQUEST);
    assert!(r::FAILED + e::Full as u64 == front::FULL && r::FAILED + e::BadName as u64 == front::BAD_NAME);
    assert!(r::FAILED + e::NotAllowed as u64 == front::NOT_ALLOWED && r::FAILED + e::TooMany as u64 == front::TOO_MANY);
};

/// Our connection to all clients: system calls, and nothing else. What each of these promises is in
/// the library, at `Post`.
struct Mail {
    buffers: Vec<Memory>,
    /// Those that we have taken back, and can see. Each has a place of its own.
    ours: Vec<Option<WriteView>>,
}

impl Mail {
    fn view(&self, c: usize) -> &[u8] { self.ours[c].as_ref().expect("this buffer is not ours") }

    fn view_mut(&mut self, c: usize) -> &mut [u8] { self.ours[c].as_mut().expect("this buffer is not ours") }

    fn message(&self, mut next: Result<user::Message, user::Error>) -> Option<Message> {
        loop {
            let m = next.ok()?;
            // Without a capability, we cannot answer. And news are for nobody.
            if m.gift && m.badge != NEWS { return Some(Message { value: m.value, badge: m.badge }); }
            next = CLIENTS.receive_into(CLIENT);
        }
    }
}

impl Post for Mail {
    fn take(&mut self, c: usize) {
        // We have it already if nobody has got it since then.
        if self.ours[c].is_none() {
            self.buffers[c].take_back(true).unwrap();
            self.ours[c] = Some(self.buffers[c].write(BUFFER_AT + c * FILE_BUFFER_PAGES).unwrap());
        }
    }

    fn read(&self, c: usize, from: usize, to: usize) -> Vec<u8> { self.view(c)[from..to].to_vec() }

    fn write(&mut self, c: usize, data: &Vec<u8>) { self.view_mut(c)[..data.len()].copy_from_slice(data); }

    fn clear(&mut self, c: usize) { self.view_mut(c).fill(0); }

    fn receive(&mut self) -> Option<Message> {
        let next = CLIENTS.receive_into(CLIENT);
        self.message(next)
    }

    fn answer(&mut self, value: u64, gift: front::Gift) -> Option<Message> {
        let next = match gift {
            front::Gift::Nothing => CLIENTS.answer(CLIENT, value, CLIENT),
            front::Gift::Buffer(c) => {
                self.ours[c] = None; // to lend it, it must not be mapped
                CLIENTS.answer_with(CLIENT, value, Some(self.buffers[c].lend_to_write()), CLIENT)
            }
            // Whoever gets this may pass it on.
            front::Gift::Badge(badge) => {
                let gift = Gift { slot: CLIENTS.0, rights: SEND | GRANT };
                CLIENTS.answer_with_badge(CLIENT, value, Some(gift), Some(badge), CLIENT)
            }
        };
        self.message(next)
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
    let mut buffers = Vec::new();
    for i in 0..count {
        let buffer;
        // The last piece needs no cut.
        (buffer, memory) = if i + 1 < count { memory.split(FILE_BUFFER_PAGES, FIRST_BUFFER + i as u64).unwrap() } else { (memory, memory) };
        buffers.push(buffer);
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
    let mut front = Front::new(Server::new(table, volume, count), count);
    front::run(&mut front, &mut Mail { buffers, ours: (0..count).map(|_| None).collect() });
    stop()
}

fn heap_from(memory: Memory) { HEAP.give(memory, HEAP_AT).unwrap(); }

/// Without files, we still have to answer.
fn refuse_all() -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        next = if request.gift { CLIENTS.answer(CLIENT, front::DISK, CLIENT) } else { CLIENTS.receive_into(CLIENT) };
    }
}
