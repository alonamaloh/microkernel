//! A small server that bench.rs starts: it answers every request with its own number.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1);

#[no_mangle]
extern "C" fn main() -> ! {
    let mut request = REQUESTS.receive_into(CLIENT);
    loop {
        let Ok(r) = request else { stop() };
        request = REQUESTS.answer(CLIENT, r.value, CLIENT);
    }
}
