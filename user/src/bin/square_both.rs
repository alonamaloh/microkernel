//! Takes the place of the square server in the hostile tests. It answers odd numbers like
//! that one, and even ones with two system calls. Then the client usually continues on
//! another core, so this also tests that cores work together.
#![no_std]
#![no_main]

use user::{stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1);

#[no_mangle]
extern "C" fn main() -> ! {
    let mut next = REQUESTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        let square = request.value.wrapping_mul(request.value);
        next = if request.gift && request.value % 2 == 1 {
            REQUESTS.answer(CLIENT, square, CLIENT)
        } else {
            if request.gift {
                let _ = CLIENT.try_send(square);
            }
            REQUESTS.receive_into(CLIENT)
        };
    }
}
