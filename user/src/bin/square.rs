//! The square server: receives a number and replies with its square. It does not
//! know its clients: each request brings a capability to reply with.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1); // whoever sent the latest request

#[no_mangle]
extern "C" fn main() -> ! {
    loop {
        let Ok(request) = REQUESTS.receive_into(CLIENT) else { stop() };
        if request.gift {
            // We never wait for a client, so no client can make us hang.
            let _ = CLIENT.try_send(request.value.wrapping_mul(request.value));
        }
    }
}
