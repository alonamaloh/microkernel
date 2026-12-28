//! The square server: receives a number and replies with its square. It does not
//! know its clients: each request brings a capability to reply with.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1); // whoever sent the latest request

#[no_mangle]
extern "C" fn main() -> ! {
    user::restart::is_possible("square server", 16, CLIENT, user::restart::SIGNAL);
    let mut next = REQUESTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        next = if request.gift {
            // We never wait for a client, so no client can make us hang.
            REQUESTS.answer(CLIENT, request.value.wrapping_mul(request.value), CLIENT)
        } else {
            REQUESTS.receive_into(CLIENT)
        };
    }
}
