//! Gives random numbers to others. The boot loader gave the kernel a secret seed, and we are
//! the only program that gets it. All else happens in the verified library `random`.
//!
//! Each answer has 8 bytes. That is enough: whoever needs many of them takes 32 bytes from
//! here as a seed, and then uses the same library. See `Randomness` in the library.
#![no_std]
#![no_main]

use random::Random;
use user::{give_up, restart, stop, Receiver, Sender};

const REQUESTS: Receiver = Receiver(0);
const CLIENT: Sender = Sender(1); // whoever sent the latest request

#[no_mangle]
extern "C" fn main(a: u64, b: u64, c: u64, d: u64, is_there: u64) -> ! {
    let mut random = (is_there == 1).then(|| {
        Random::new(core::array::from_fn(|i| ([a, b, c, d][i / 2] >> (32 * (i % 2))) as u32))
    });
    // If we have to start again, then with another seed, so that nobody gets the same numbers twice. And the first one is
    // gone.
    if let Some(random) = &mut random {
        restart::set_arguments(0, &core::array::from_fn::<u64, 4, _>(|_| random.next() as u64 | (random.next() as u64) << 32));
    }
    restart::is_possible("server for random numbers", 16, CLIENT, restart::SIGNAL);
    let mut next = REQUESTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        next = match &mut random {
            Some(random) if request.gift => {
                let number = random.next() as u64 | (random.next() as u64) << 32;
                // We never wait for a client, so no client can make us hang.
                REQUESTS.answer(CLIENT, number, CLIENT)
            }
            _ => {
                // Without a seed, anything that we said could be guessed. A signal is no number,
                // so nobody can take it for one.
                if request.gift {
                    let _ = CLIENT.signal();
                    let _ = give_up(CLIENT.0);
                }
                REQUESTS.receive_into(CLIENT)
            }
        };
    }
}
