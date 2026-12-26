//! Sends a million numbers to consumer.rs, through a queue in shared memory.
#![no_std]
#![no_main]

use user::{QueueSender, Receiver, Sender};

const CONSUMER: Sender = Sender(1);
const SIGNALS: Receiver = Receiver(2);

#[no_mangle]
extern "C" fn main() -> ! {
    let mut queue = QueueSender::connect(CONSUMER, SIGNALS, [3, 4], 0).unwrap();
    for n in 0..1_000_000u64 {
        assert!(queue.send(n * n));
    }
    SIGNALS.wait_forever()
}
