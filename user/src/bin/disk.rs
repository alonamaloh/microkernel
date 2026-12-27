//! The disk driver. So far, it only reads one sector, and checks that the disk can access
//! nothing but the memory that we lend it.
//!
//! The disk accesses memory by itself, through an address space of its own. For the
//! kernel, that is the address space of a thread, which we control. So we prepare it as if
//! we wanted to start a program there: we give it slots and page tables, lend it memory,
//! and map that. We just never start anything.
#![no_std]
#![no_main]

use core::sync::atomic::Ordering::SeqCst;
use user::{exit, println, yield_now, Error, LiveView, Memory, Slots, Thread, Threads, PAGE_SIZE, SLOTS};

// Our slots:
const DISK: Threads = Threads { slot: 1, count: 1 };
const FOR_DISK: Slots = Slots { slot: 2, count: SLOTS as usize };
const MEMORY: u64 = 3;
/// A page that we write and the disk reads, and one for the other direction.
const REQUESTS: Memory = Memory::page(4);
const ANSWERS: Memory = Memory::page(5);
const DATA: u64 = 6;
const SECRET: u64 = 7;
const REST: u64 = 8;
const LAST: u64 = 9;

// Where the disk sees them. These addresses mean nothing to us.
const REQUESTS_AT: u64 = 0x1_0000_0000;
const ANSWERS_AT: u64 = 0x2_0000_0000;
const DATA_AT: u64 = 0x3_0000_0000;

const SECTOR: usize = 512;

/// The disk's registers.
mod registers {
    use core::arch::asm;
    const ADDRESS: u64 = 0x1e_0000; // USER_DISK in kernel/src/mmu.rs

    // Plain loads and stores: the only kinds a virtual device can decode. The barriers make
    // sure that what we wrote to memory before is there.
    pub fn read8(at: u64) -> u8 {
        let v: u32;
        unsafe { asm!("dsb sy", "ldrb {:w}, [{}]", out(reg) v, in(reg) ADDRESS + at) };
        v as u8
    }
    pub fn write8(at: u64, v: u8) {
        unsafe { asm!("dsb sy", "strb {:w}, [{}]", in(reg) v as u32, in(reg) ADDRESS + at) };
    }
    pub fn write16(at: u64, v: u16) {
        unsafe { asm!("dsb sy", "strh {:w}, [{}]", in(reg) v as u32, in(reg) ADDRESS + at) };
    }
    pub fn read32(at: u64) -> u32 {
        let v: u32;
        unsafe { asm!("dsb sy", "ldr {:w}, [{}]", out(reg) v, in(reg) ADDRESS + at) };
        v
    }
    pub fn write32(at: u64, v: u32) {
        unsafe { asm!("dsb sy", "str {:w}, [{}]", in(reg) v, in(reg) ADDRESS + at) };
    }
    pub fn write64(at: u64, v: u64) {
        write32(at, v as u32);
        write32(at + 4, (v >> 32) as u32);
    }
}
use registers::*;

/// A ring of requests, as the virtio standard describes it. We use one at a time, so a
/// request always consists of the first three descriptors.
struct Queue {
    requests: LiveView,
    answers: LiveView,
    /// Where to tell the disk that there is something new.
    bell: u64,
    /// How many requests we have made.
    made: u16,
}

// In both pages, in units of 8 bytes. Descriptors are at the start.
const AVAILABLE: usize = 0x100 / 8;
const HEADER: usize = 0x200 / 8;
const USED: usize = 0;
const STATUS: usize = 0x100 / 8;

impl Queue {
    /// Reset the disk, and tell it where the queue is.
    fn new(common: u64, notify: u64, notify_step: u64) -> Queue {
        let requests = REQUESTS.live(0, true).unwrap();
        let answers = ANSWERS.live(1, false).unwrap();
        write8(common + 20, 0);
        while read8(common + 20) != 0 {}
        write8(common + 20, 1 | 2); // we have seen it, and can drive it
        write32(common + 8, 0);
        write32(common + 12, 0);
        write32(common + 8, 1); // features 32 and 33:
        write32(common + 12, 1 | 2); // the current standard, and an IOMMU
        write8(common + 20, 1 | 2 | 8);
        assert!(read8(common + 20) & 8 != 0, "the disk wants something else");
        write16(common + 22, 0); // about queue 0:
        write16(common + 24, 4);
        write64(common + 32, REQUESTS_AT);
        write64(common + 40, REQUESTS_AT + 8 * AVAILABLE as u64);
        write64(common + 48, ANSWERS_AT + 8 * USED as u64);
        let bell = notify + (read32(common + 28) >> 16) as u64 * notify_step;
        write16(common + 28, 1);
        write8(common + 20, 1 | 2 | 4 | 8);
        Queue { requests, answers, bell, made: 0 }
    }

    /// Have the disk write this sector to the address `to`, in its address space. Returns
    /// its answer, or `None` if it does not answer.
    fn read(&mut self, sector: u64, to: u64) -> Option<u8> {
        const MORE: u64 = 1 << 32; // another descriptor follows
        const WRITE: u64 = 2 << 32; // the disk writes there
        let descriptors = [
            (REQUESTS_AT + 8 * HEADER as u64, 16 | MORE | 1 << 48),
            (to, SECTOR as u64 | MORE | WRITE | 2 << 48),
            (ANSWERS_AT + 8 * STATUS as u64, 1 | WRITE),
        ];
        for (i, (address, rest)) in descriptors.into_iter().enumerate() {
            self.requests[2 * i].store(address, SeqCst);
            self.requests[2 * i + 1].store(rest, SeqCst);
        }
        self.requests[HEADER].store(0, SeqCst); // read
        self.requests[HEADER + 1].store(sector, SeqCst);
        self.made += 1;
        // The count is in bits 16 to 31. Behind it are the numbers of first descriptors: 0.
        self.requests[AVAILABLE].store((self.made as u64) << 16, SeqCst);
        write16(self.bell, 0);
        for _ in 0..100_000 {
            if (self.answers[USED].load(SeqCst) >> 16) as u16 == self.made {
                return Some(self.answers[STATUS].load(SeqCst) as u8);
            }
            yield_now();
        }
        None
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
    first: usize) -> ! {
    if is_there == 0 {
        exit();
    }
    let sectors = read32(device) as u64 | (read32(device + 4) as u64) << 32;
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
    let mut queue = Queue::new(common, notify, notify_step);
    assert_eq!(queue.read(0, DATA_AT), Some(0));
    data.take_back(true).unwrap();
    let mut start = [0; SECTOR];
    {
        let view = data.read(8).unwrap();
        let text = view[..SECTOR].split(|b| *b == b'\n').next().unwrap();
        println!("the disk has {sectors} sectors, and starts with \"{}\"",
            core::str::from_utf8(text).unwrap_or("?"));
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
    let mut queue = Queue::new(common, notify, notify_step);
    check_reading(disk, &mut queue, data, &start);
    println!("the disk can only access what I lend it");
    exit()
}
