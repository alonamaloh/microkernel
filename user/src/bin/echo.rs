//! A small server that bench.rs starts: it answers every request with its own number.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1);

#[no_mangle]
extern "C" fn main() -> ! {
    loop {
        let Ok(request) = REQUESTS.receive_into(CLIENT) else { stop() };
        let _ = CLIENT.try_send(request.value);
    }
}
