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

/// Change registers that we do not need. If the kernel mixed up ours and a
/// client's, the tests in hostile.s would notice.
///
/// Changing how floating-point numbers are rounded is against Rust's rules. We
/// get away with it because this program does not use any.
fn dirty_registers() {
    unsafe {
        core::arch::asm!(
            "msr tpidr_el0, {x}",
            "msr fpcr, {rounding}",
            "msr fpsr, xzr",
            ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,\
                     16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
            "movi v\\n\\().16b, #0xc0",
            ".endr",
            x = in(reg) 0xc0501eu64,
            rounding = in(reg) 0x40_0000u64,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _,
            out("v12") _, out("v13") _, out("v14") _, out("v15") _,
            clobber_abi("C"),
        );
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut screen = Screen { at_line_start: true, last_client: 0 };
    let mut texts = [Text { bytes: [0; 128], length: 0 }; MAX_BADGE + 1];
    loop {
        dirty_registers();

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
