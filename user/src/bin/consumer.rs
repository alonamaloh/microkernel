//! Checks the numbers that producer.rs sends.
#![no_std]
#![no_main]

use user::{exit, println, Memory, QueueReceiver, Receiver, Sender};

const PRODUCER: Receiver = Receiver(1);
const REPLY: Sender = Sender(2);
const ITEMS: Memory = Memory::page(3);
const COUNTS: Memory = Memory::page(4);

#[no_mangle]
extern "C" fn main() -> ! {
    let mut queue = QueueReceiver::accept(PRODUCER, REPLY, ITEMS, COUNTS, 0).unwrap();
    for n in 0..1_000_000u64 {
        assert_eq!(queue.receive(), Some(n * n));
    }
    println!("a million numbers came through the queue, all in order");
    exit()
}
