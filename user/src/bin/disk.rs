//! The disk driver. It reads and writes sectors for its only client, the file server: see
//! `Disk` in the library. Before that, it checks that the disk can access nothing but the
//! memory that we lend it.
//!
//! The disk accesses memory by itself, through an address space of its own. For the
//! kernel, that is the address space of a thread, which we control. So we prepare it as if
//! we wanted to start a program there: we give it slots and page tables, lend it memory,
//! and map that. We just never start anything.
#![no_std]
#![no_main]

use core::sync::atomic::Ordering::SeqCst;
use user::disk_request::*;
use user::{println, stop, Error, LiveView, Memory, Receiver, Registers, Sender, Slots};
use user::{Thread, Threads, DISK_BUFFER_PAGES, PAGE_SIZE, SLOTS};

// Our slots:
const DISK: Threads = Threads { slot: 1, count: 1 };
const FOR_DISK: Slots = Slots { slot: 2, count: SLOTS as usize };
const MEMORY: u64 = 3;
/// A page that we write and the disk reads, and one for the other direction.
const REQUESTS: Memory = Memory::page(4);
const ANSWERS: Memory = Memory::page(5);
const REGISTERS: Memory = Memory { slot: 6, pages: 4, first: 0 };
const INTERRUPT: Receiver = Receiver(7);
const CLIENTS: Receiver = Receiver(8);
/// What the disk writes and the client reads, and the other way round.
const INPUT: Memory = Memory { slot: 9, pages: DISK_BUFFER_PAGES, first: 0 };
const OUTPUT: Memory = Memory { slot: 10, pages: DISK_BUFFER_PAGES, first: 0 };
const CLIENT: Sender = Sender(11);
// Slot 15 is special, see `LAST_WORDS`. For the test:
const DATA: u64 = 16;
const SECRET: u64 = 17;
const REST: u64 = 18;
const LAST: u64 = 19;

// Where the disk sees them. These addresses mean nothing to us.
const REQUESTS_AT: u64 = 0x1_0000_0000;
const ANSWERS_AT: u64 = 0x2_0000_0000;
const DATA_AT: u64 = 0x3_0000_0000;
const INPUT_AT: u64 = 0x4_0000_0000;
const OUTPUT_AT: u64 = 0x5_0000_0000;

const SECTOR: usize = 512;

/// A ring of requests, as the virtio standard describes it. We use one at a time, so a
/// request always consists of the first three descriptors.
struct Queue<'a> {
    registers: &'a Registers,
    requests: LiveView,
    answers: LiveView,
    /// Where to tell the disk that there is something new.
    bell: u64,
    /// Where the disk says why it interrupts.
    reason: u64,
    /// How many requests we have made.
    made: u16,
}

// In both pages, in units of 8 bytes. Descriptors are at the start.
const AVAILABLE: usize = 0x100 / 8;
const HEADER: usize = 0x200 / 8;
const USED: usize = 0;
const STATUS: usize = 0x100 / 8;

// The kinds of requests in the virtio standard.
const READING: u64 = 0;
const WRITING: u64 = 1;
const FLUSHING: u64 = 4;

impl<'a> Queue<'a> {
    /// Reset the disk, and tell it where the queue is.
    fn new(r: &'a Registers, common: u64, notify: u64, notify_step: u64,
        reason: u64) -> Queue<'a> {
        let requests = REQUESTS.live(0, true).unwrap();
        let answers = ANSWERS.live(1, false).unwrap();
        r.write8(common + 20, 0);
        while r.read8(common + 20) != 0 {}
        r.write8(common + 20, 1 | 2); // we have seen it, and can drive it
        r.write32(common + 8, 0);
        r.write32(common + 12, 1 << 9); // feature 9: it knows how to flush
        r.write32(common + 8, 1); // features 32 and 33:
        r.write32(common + 12, 1 | 2); // the current standard, and an IOMMU
        r.write8(common + 20, 1 | 2 | 8);
        assert!(r.read8(common + 20) & 8 != 0, "the disk wants something else");
        r.write16(common + 22, 0); // about queue 0:
        r.write16(common + 24, 4);
        r.write64(common + 32, REQUESTS_AT);
        r.write64(common + 40, REQUESTS_AT + 8 * AVAILABLE as u64);
        r.write64(common + 48, ANSWERS_AT + 8 * USED as u64);
        let bell = notify + (r.read32(common + 28) >> 16) as u64 * notify_step;
        r.write16(common + 28, 1);
        r.write8(common + 20, 1 | 2 | 4 | 8);
        Queue { registers: r, requests, answers, bell, reason, made: 0 }
    }

    /// Have the disk write this sector to the address `to`, in its address space. Returns
    /// its answer, or `None` if it does not answer.
    fn read(&mut self, sector: u64, to: u64) -> Option<u8> {
        self.make_request(READING, sector, to, SECTOR)
    }

    /// Have the disk do something with so many bytes at this address in its address space.
    /// The answer is 0 if it worked.
    fn make_request(&mut self, kind: u64, sector: u64, address: u64, length: usize) -> Option<u8> {
        const MORE: u64 = 1 << 32; // another descriptor follows
        const WRITE: u64 = 2 << 32; // the disk writes there
        const HEADER_AT: u64 = REQUESTS_AT + 8 * HEADER as u64;
        const STATUS_AT: u64 = ANSWERS_AT + 8 * STATUS as u64;
        let data = length as u64 | MORE | 2 << 48 | if kind == READING { WRITE } else { 0 };
        let descriptors = [
            // Without data, the status follows at once.
            (HEADER_AT, 16 | MORE | if length == 0 { 2 << 48 } else { 1 << 48 }),
            (address, data),
            (STATUS_AT, 1 | WRITE),
        ];
        for (i, (address, rest)) in descriptors.into_iter().enumerate() {
            self.requests[2 * i].store(address, SeqCst);
            self.requests[2 * i + 1].store(rest, SeqCst);
        }
        self.requests[HEADER].store(kind, SeqCst);
        self.requests[HEADER + 1].store(sector, SeqCst);
        self.made = self.made.wrapping_add(1);
        // The count is in bits 16 to 31. Behind it are the numbers of first descriptors: 0.
        self.requests[AVAILABLE].store((self.made as u64) << 16, SeqCst);
        self.registers.write16(self.bell, 0);
        // Sleep until it interrupts. It may do so for other reasons too.
        while (self.answers[USED].load(SeqCst) >> 16) as u16 != self.made {
            INTERRUPT.receive().ok()?;
            // Reading this register makes the disk stop interrupting.
            self.registers.read8(self.reason);
            INTERRUPT.acknowledge().ok()?;
        }
        Some(self.answers[STATUS].load(SeqCst) as u8)
    }
}

/// Lend memory to the disk, and map it for the disk.
fn lend(disk: Thread, memory: Memory, slot: u64, at: u64, write: bool, live: bool) {
    let gift = if write { memory.lend_to_write() } else { memory.lend_to_read() };
    disk.give(gift, slot).unwrap();
    disk.map(slot, at, write as u64 | (live as u64) << 1).unwrap();
}

/// Both pages of a new queue. Nothing of an older one may be left there.
fn lend_queue(disk: Thread) {
    for page in [REQUESTS, ANSWERS] {
        for word in page.live(0, true).unwrap().iter() {
            word.store(0, SeqCst);
        }
    }
    lend(disk, REQUESTS, 0, REQUESTS_AT, false, true);
    lend(disk, ANSWERS, 1, ANSWERS_AT, true, true);
}

fn fill(memory: Memory, byte: u8) {
    memory.write(8).unwrap().fill(byte);
}

fn is_full_of(memory: Memory, byte: u8) -> bool {
    memory.read(8).unwrap().iter().all(|b| *b == byte)
}

fn check_reading(disk: Thread, queue: &mut Queue, data: Memory, expected: &[u8]) {
    fill(data, 0xdd);
    lend(disk, data, 2, DATA_AT, true, false);
    assert_eq!(queue.read(0, DATA_AT), Some(0));
    data.take_back(true).unwrap();
    assert!(data.read(8).unwrap().starts_with(expected));
}

#[no_mangle]
extern "C" fn main(is_there: u64, common: u64, notify: u64, notify_step: u64, device: u64,
    first: usize, reason: u64, demo: u64) -> ! {
    if is_there == 0 {
        // Tell everybody who asks.
        let mut next = CLIENTS.receive_into(CLIENT);
        while next.is_ok() {
            next = CLIENTS.answer(CLIENT, FAILED, CLIENT);
        }
        stop();
    }
    let r = REGISTERS.registers(64).unwrap();
    let sectors = r.read32(device) as u64 | (r.read32(device + 4) as u64) << 32;
    let disk = DISK.get(0);
    let memory = Memory { slot: MEMORY, pages: 64, first };
    let (tables, rest) = memory.split(16, DATA).unwrap();
    let (data, rest) = rest.split(1, SECRET).unwrap();
    let (secret, rest) = rest.split(1, REST).unwrap();
    disk.equip(FOR_DISK).unwrap();
    disk.furnish(tables).unwrap();
    lend_queue(disk);

    fill(data, 0xaa);
    lend(disk, data, 2, DATA_AT, true, false);
    // While the disk may write there, we cannot even read it.
    assert!(data.read(8).is_err());
    let mut queue = Queue::new(&r, common, notify, notify_step, reason);
    assert_eq!(queue.read(0, DATA_AT), Some(0));
    data.take_back(true).unwrap();
    let mut start = [0; SECTOR];
    {
        let view = data.read(8).unwrap();
        start.copy_from_slice(&view[..SECTOR]);
        assert!(view[SECTOR..].iter().all(|b| *b == 0xaa));
    }

    // From here on, the disk must not reach it any more.
    fill(data, 0xbb);
    fill(secret, 0xcc);
    queue.read(0, DATA_AT);
    assert!(is_full_of(data, 0xbb));
    // It could never reach this one, under no address: not the one where we see it...
    let ours = {
        let view = secret.write(8).unwrap();
        view.as_ptr() as u64
    };
    queue.read(0, ours);
    // ...and not where it is in physical memory. Without an IOMMU, this would work.
    queue.read(0, (secret.first * PAGE_SIZE) as u64);
    assert!(is_full_of(secret, 0xcc));

    // It cannot write where it may only read.
    lend(disk, secret, 2, DATA_AT, false, false);
    queue.read(0, DATA_AT);
    assert!(is_full_of(secret, 0xcc));
    secret.take_back(true).unwrap();

    // After all that, it still works. So it was not just broken.
    check_reading(disk, &mut queue, data, &start);

    // Its page tables are in use as long as anything is mapped or it has slots.
    assert_eq!(disk.strip(tables), Err(Error::InUse));
    // Once we have everything back, we may write to all of it again, so we can lend it again.
    drop(queue);
    REQUESTS.take_back(true).unwrap();
    ANSWERS.take_back(true).unwrap();
    disk.unequip().unwrap();
    disk.strip(tables).unwrap();
    // Now it gets others, elsewhere. It must not look at the old ones any more.
    let (new_tables, _) = rest.split(16, LAST).unwrap();
    disk.equip(FOR_DISK).unwrap();
    disk.furnish(new_tables).unwrap();
    fill(tables, 0xff);
    lend_queue(disk);
    let mut queue = Queue::new(&r, common, notify, notify_step, reason);
    check_reading(disk, &mut queue, data, &start);
    if demo != 0 {
        println!("the disk has {} MB, and can only access what I lend it", sectors >> 11);
    }
    data.take_back(true).unwrap();

    lend(disk, INPUT, 2, INPUT_AT, true, true);
    lend(disk, OUTPUT, 3, OUTPUT_AT, false, true);
    serve(&mut queue, sectors)
}

/// Do what the client wants, for ever.
fn serve(queue: &mut Queue, sectors: u64) -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        let count = request.value >> 48 & 0xfff;
        let first = request.value & 0xffff_ffff_ffff;
        let length = count as usize * SECTOR;
        let is_good = count > 0 && length <= DISK_BUFFER_PAGES * PAGE_SIZE
            && first < sectors && count <= sectors - first;
        let mut gift = None;
        let result = |done: Option<u8>| if done == Some(0) { 0 } else { FAILED };
        let answer = match request.value >> 60 {
            SIZE => sectors,
            INPUT_BUFFER => {
                gift = Some(INPUT.lend_to_read());
                0
            }
            // The client can write there. So can we no longer, but we do not need to.
            OUTPUT_BUFFER => {
                gift = Some(OUTPUT.lend_to_write());
                0
            }
            READ if is_good => result(queue.make_request(READING, first, INPUT_AT, length)),
            WRITE if is_good => result(queue.make_request(WRITING, first, OUTPUT_AT, length)),
            FLUSH => result(queue.make_request(FLUSHING, 0, 0, 0)),
            _ => FAILED,
        };
        next = CLIENTS.answer_with(CLIENT, answer, gift, CLIENT);
    }
}
