//! The keyboard driver: sleeps until the serial port has received something,
//! and passes it on to the shell. The console server uses the same port, but
//! only to print.
#![no_std]
#![no_main]

use user::{serial_port, stop, Receiver, Sender};

const INTERRUPTS: Receiver = Receiver(0);
const SHELL: Sender = Sender(1);
const NEVER: Receiver = Receiver(2);

const NOTHING_TO_READ: u32 = 0x10; // a bit in the FLAGS register
const CTRL_D: u8 = 4;

#[no_mangle]
extern "C" fn main() -> ! {
    user::restart::is_possible("keyboard driver", 16, user::NOWHERE, user::restart::SIGNAL);
    serial_port::write(serial_port::CONTROL, 0x301); // on: send and receive
    serial_port::write(serial_port::INTERRUPTS, 0x10); // when there is a character
    // Perhaps we had just been interrupted. Then this has to come first.
    if user::restart::has_happened() { let _ = INTERRUPTS.acknowledge(); }
    loop {
        if INTERRUPTS.receive().is_err() {
            stop();
        }
        while serial_port::read(serial_port::FLAGS) & NOTHING_TO_READ == 0 {
            let key = serial_port::read(serial_port::DATA) as u8;
            let _ = SHELL.send(key as u64);
            if key == CTRL_D {
                NEVER.wait_forever(); // no more input
            }
        }
        let _ = INTERRUPTS.acknowledge();
    }
}
