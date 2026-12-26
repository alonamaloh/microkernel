//! The square server: receives a number and replies with its square.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);

#[no_mangle]
extern "C" fn main() -> ! {
    loop {
        let Ok(request) = REQUESTS.receive() else { stop() };
        // Our capability n sends replies to the client with badge n. We never
        // wait for a client, so no client can make us hang.
        let client = Sender(request.badge);
        let _ = client.try_send(request.value.wrapping_mul(request.value));
    }
}
