//! The disk driver. It reads and writes sectors for its only client, the file server: see
//! `Disk` in the library. Before that, it checks that the disk can access nothing but the
//! memory that we lend it.
//!
//! The disk accesses memory by itself, through an address space of its own. For the
//! kernel, that is the address space of a thread, which we control. So we prepare it as if
//! we wanted to start a program there: we give it slots and page tables, lend it memory,
//! and map that. We just never start anything.
//!
//! What we tell the disk for each request is up to the verified library: see files/src/driver.rs.
//! Only the registers and the shared memory are left for us, and the messages.
#![no_std]
#![no_main]

use core::sync::atomic::Ordering::SeqCst;
use files::driver::{Driver, Wires, ANSWERS_AT, AVAILABLE, INPUT_AT, OUTPUT_AT, READING, REQUESTS_AT, STATUS_AT};
use files::driver::{FAILED, MOST_BYTES};
use user::disk_request::{INPUT_BUFFER, OUTPUT_BUFFER};
use user::{println, restart, stop, Error, LiveView, Memory, Receiver, Registers, Sender, Slots};
use user::{Thread, Threads, DISK_BUFFER_PAGES, PAGE_SIZE, SLOTS};

/// The library wants one for other parts of it. We allocate nothing, and this one has nothing.
#[global_allocator]
static HEAP: user::session::Heap = user::session::Heap::new(0, 0);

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

// Where the disk sees them: see `driver`. These addresses mean nothing to us. This one is for the test:
const DATA_AT: u64 = 0x3_0000_0000;

// The library, and those who ask us, have to mean the same with these numbers.
const _: () = {
    use files::driver as d;
    use user::disk_request as r;
    assert!(r::SIZE == d::SIZE && r::READ == d::READ && r::WRITE == d::WRITE && r::FLUSH == d::FLUSH && r::FAILED == d::FAILED);
    assert!(MOST_BYTES == DISK_BUFFER_PAGES * PAGE_SIZE);
};

const SECTOR: usize = 512;

/// A ring of requests, as the virtio standard describes it. We use one at a time: see `driver`.
struct Queue<'a> {
    registers: &'a Registers,
    requests: LiveView,
    answers: LiveView,
    /// Where to tell the disk that there is something new.
    bell: u64,
    /// Where the disk says why it interrupts.
    reason: u64,
    sectors: u64,
}

// In the page that the disk writes, in units of 8 bytes.
const USED: usize = 0;
const STATUS: usize = (STATUS_AT - ANSWERS_AT) as usize / 8;

impl<'a> Queue<'a> {
    /// Reset the disk, and tell it where the queue is.
    fn new(r: &'a Registers, common: u64, notify: u64, notify_step: u64,
        reason: u64, sectors: u64) -> Queue<'a> {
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
        Queue { registers: r, requests, answers, bell, reason, sectors }
    }

}

impl Wires for Queue<'_> {
    fn sectors(&self) -> u64 { self.sectors }

    fn store(&mut self, i: usize, word: u64) { self.requests[i].store(word, SeqCst); }

    fn go(&mut self) -> Option<u8> {
        let made = (self.requests[AVAILABLE].load(SeqCst) >> 16) as u16;
        self.registers.write16(self.bell, 0);
        // Sleep until it interrupts. It may do so for other reasons too.
        while (self.answers[USED].load(SeqCst) >> 16) as u16 != made {
            INTERRUPT.receive().ok()?;
            // Reading this register makes the disk stop interrupting.
            self.registers.read8(self.reason);
            INTERRUPT.acknowledge().ok()?;
        }
        Some(self.answers[STATUS].load(SeqCst) as u8)
    }
}

/// For the tests: have the disk write this sector to the address `to`, in its address space. Returns its
/// answer, or `None` if it does not answer.
fn read(driver: &mut Driver, queue: &mut Queue, sector: u64, to: u64) -> Option<u8> {
    driver.order(queue, READING, sector, to, SECTOR as u64)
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

fn check_reading(disk: Thread, driver: &mut Driver, queue: &mut Queue, data: Memory, expected: &[u8]) {
    fill(data, 0xdd);
    lend(disk, data, 2, DATA_AT, true, false);
    assert_eq!(read(driver, queue, 0, DATA_AT), Some(0));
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
    if restart::has_happened() {
        // The disk still has its address space, and in there nothing but what the client may see, and the queue. We have
        // checked that before: see below. So only the queue has to begin again. First the disk has to forget the old one.
        r.write8(common + 20, 0);
        while r.read8(common + 20) != 0 {}
        REQUESTS.take_back(true).unwrap();
        ANSWERS.take_back(true).unwrap();
        lend_queue(disk);
        // Perhaps it had just interrupted us. It cannot do that again before we say so.
        r.read8(reason);
        let _ = INTERRUPT.acknowledge();
        serve(&mut Driver { made: 0 }, &mut Queue::new(&r, common, notify, notify_step, reason, sectors));
    }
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
    let mut queue = Queue::new(&r, common, notify, notify_step, reason, sectors);
    let driver = &mut Driver { made: 0 };
    assert_eq!(read(driver, &mut queue, 0, DATA_AT), Some(0));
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
    read(driver, &mut queue, 0, DATA_AT);
    assert!(is_full_of(data, 0xbb));
    // It could never reach this one, under no address: not the one where we see it...
    let ours = {
        let view = secret.write(8).unwrap();
        view.as_ptr() as u64
    };
    read(driver, &mut queue, 0, ours);
    // ...and not where it is in physical memory. Without an IOMMU, this would work.
    read(driver, &mut queue, 0, (secret.first * PAGE_SIZE) as u64);
    assert!(is_full_of(secret, 0xcc));

    // It cannot write where it may only read.
    lend(disk, secret, 2, DATA_AT, false, false);
    read(driver, &mut queue, 0, DATA_AT);
    assert!(is_full_of(secret, 0xcc));
    secret.take_back(true).unwrap();

    // After all that, it still works. So it was not just broken.
    check_reading(disk, driver, &mut queue, data, &start);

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
    let mut queue = Queue::new(&r, common, notify, notify_step, reason, sectors);
    let driver = &mut Driver { made: 0 };
    check_reading(disk, driver, &mut queue, data, &start);
    if demo != 0 {
        println!("the disk has {} MB, and can only access what I lend it", sectors >> 11);
    }
    data.take_back(true).unwrap();

    lend(disk, INPUT, 2, INPUT_AT, true, true);
    lend(disk, OUTPUT, 3, OUTPUT_AT, false, true);
    // If one of the checks above fails, then we must not try again.
    restart::is_possible("disk driver", LAST as usize + 1, CLIENT, FAILED);
    serve(driver, &mut queue)
}

/// Do what the client wants, for ever.
fn serve(driver: &mut Driver, queue: &mut Queue) -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        next = match request.value >> 60 {
            INPUT_BUFFER => CLIENTS.answer_with(CLIENT, 0, Some(INPUT.lend_to_read()), CLIENT),
            // The client can write there. So can we no longer, but we do not need to.
            OUTPUT_BUFFER => CLIENTS.answer_with(CLIENT, 0, Some(OUTPUT.lend_to_write()), CLIENT),
            _ => CLIENTS.answer(CLIENT, driver.serve(queue, request.value), CLIENT),
        };
    }
}
