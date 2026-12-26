//! The console server: prints what it receives. It starts each line with the
//! badge of the client that sent it.
//!
//! A message holds up to 8 characters, so a line takes several. We keep each
//! client's characters until it sends an empty message, so that clients that
//! print at the same time do not mix.
#![no_std]
#![no_main]

use user::{serial_port, stop, Receiver};

const CLIENTS: Receiver = Receiver(0);
const MAX_BADGE: usize = 3;

/// What a client has sent, but we have not printed yet.
#[derive(Clone, Copy)]
struct Text {
    bytes: [u8; 128],
    length: usize,
}

/// The serial port, and what is on the current line.
struct Screen {
    at_line_start: bool,
    last_client: usize,
}

fn put(byte: u8) {
    serial_port::write(serial_port::DATA, byte as u32);
}

impl Screen {
    fn print(&mut self, client: usize, text: &mut Text) {
        for &byte in &text.bytes[..text.length] {
            if client != self.last_client && !self.at_line_start {
                put(b'\n'); // somebody else's line is unfinished
                self.at_line_start = true;
            }
            self.last_client = client;
            if self.at_line_start {
                for b in [b'[', b'0' + client as u8, b']', b' '] {
                    put(b);
                }
            }
            put(byte);
            self.at_line_start = byte == b'\n';
        }
        text.length = 0;
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut screen = Screen { at_line_start: true, last_client: 0 };
    let mut texts = [Text { bytes: [0; 128], length: 0 }; MAX_BADGE + 1];
    loop {
        // We do not need this register. But if the kernel mixed up ours and a
        // client's, the tests in hostile.s would notice.
        unsafe { core::arch::asm!("msr tpidr_el0, {}", in(reg) 0xc0501eu64) };

        let Ok(message) = CLIENTS.receive() else { stop() };
        let client = message.badge as usize;
        let text = &mut texts[client];
        for byte in message.value.to_le_bytes() {
            if byte != 0 {
                text.bytes[text.length] = byte;
                text.length += 1;
                if text.length == text.bytes.len() {
                    screen.print(client, text);
                }
            }
        }
        if message.value == 0 {
            screen.print(client, text);
        }
    }
}
