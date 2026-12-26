//! The console server: prints what it receives. It starts each line with the
//! badge of the client that sent it.
//!
//! A message holds up to 8 characters, so a line takes several. We keep each
//! client's characters until it sends an empty message, so that clients that
//! print at the same time do not mix.
//!
//! A client can also share a page of memory with us, and have us print what is
//! in it. We only ever look at the first page that each client shares.
#![no_std]
#![no_main]

use user::{serial_port, stop, Message, Page, Receiver, Sender, PAGE_SIZE};

const CLIENTS: Receiver = Receiver(0);
const GIFT: u64 = 1; // the slot for a client's page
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
    fn print(&mut self, client: usize, bytes: impl Iterator<Item = u8>) {
        for byte in bytes {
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
    }

    fn print_text(&mut self, client: usize, text: &mut Text) {
        self.print(client, text.bytes[..text.length].iter().copied());
        text.length = 0;
    }
}

/// Print the first `message.value` bytes of the page in the slot for gifts.
/// `page` is where we have mapped the one that this client shared before.
fn print_page(screen: &mut Screen, client: usize, page: &mut Option<*mut u8>, message: Message) {
    if page.is_none() {
        // This fails if the client passed something other than a page.
        *page = Page(GIFT).map(client, false).ok();
    }
    let Some(start) = *page else { return };
    let length = PAGE_SIZE.min(message.value as usize);
    // The client can change the page at any time, so read each byte just once.
    screen.print(client, (0..length).map(|i| unsafe { start.add(i).read_volatile() }));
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
    let mut pages = [None; MAX_BADGE + 1];
    let mut texts = [Text { bytes: [0; 128], length: 0 }; MAX_BADGE + 1];
    loop {
        dirty_registers();

        let Ok(message) = CLIENTS.receive_into(Sender(GIFT)) else { stop() };
        let client = message.badge as usize;
        if message.gift {
            print_page(&mut screen, client, &mut pages[client], message);
            continue;
        }
        let text = &mut texts[client];
        for byte in message.value.to_le_bytes() {
            if byte != 0 {
                text.bytes[text.length] = byte;
                text.length += 1;
                if text.length == text.bytes.len() {
                    screen.print_text(client, text);
                }
            }
        }
        if message.value == 0 {
            screen.print_text(client, text);
        }
    }
}
