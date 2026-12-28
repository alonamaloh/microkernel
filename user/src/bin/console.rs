//! The console server: prints what it receives. It starts each line with the
//! badge of the client that sent it.
//!
//! A message holds up to 8 characters, so a line takes several. We keep each
//! client's characters until it sends an empty message, so that clients that
//! print at the same time do not mix.
//!
//! We also lend each client a page of memory, to print long texts. See
//! `PrintPage` in the library for the client's side.
#![no_std]
#![no_main]

use core::sync::atomic::Ordering::SeqCst;
use user::screen::Filter;
use user::{restart, serial_port, stop, LiveView, Memory, Receiver, Sender, NEWS, PAGE_SIZE};

const CLIENTS: Receiver = Receiver(0);
const REPLY: Sender = Sender(1); // to whoever wants to use its page
/// The clients from the boot table can print pages.
const PAGE_CLIENTS: usize = 5;
/// Up to here, badges are for servers. They all look like client 5, but each has its own lines.
const SERVERS: usize = 99;
/// The shell chooses all others, for the programs that it starts. See `session` in the library.
const MAX_BADGE: usize = 1400;
const SHELL: usize = 3;

/// The kernel's messages: see kernel/src/log.rs. We print them as client 0.
const KERNEL_LOG: Memory = Memory::page(7);
const KERNEL: usize = 0;
const DEVICE_BIT: u64 = 1 << 63;

/// The page that we lend to a client.
fn page_for(client: usize) -> Memory {
    Memory::page(1 + client as u64)
}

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
    /// The program that gets the keys. It shares its lines with the shell, which shows there
    /// what the user types.
    front: usize,
    /// Show who has printed what.
    shows_clients: bool,
    /// What each client may show: see there.
    filters: &'static mut [Filter; MAX_BADGE + 1],
}

fn put(byte: u8) {
    serial_port::write(serial_port::DATA, byte as u32);
}

impl Screen {
    fn print(&mut self, client: usize, bytes: impl Iterator<Item = u8>) {
        let mut filter = core::mem::replace(&mut self.filters[client], Filter::NEW);
        for byte in bytes { filter.add(byte, &mut |b| self.show(client, b)); }
        self.filters[client] = filter;
    }

    fn show(&mut self, client: usize, byte: u8) {
        let client = if client == self.front { SHELL } else { client };
        if client != self.last_client && !self.at_line_start {
            put(b'\n'); // somebody else's line is unfinished
            self.at_line_start = true;
        }
        self.last_client = client;
        if self.at_line_start && client != KERNEL && self.shows_clients {
            // Programs that the shell has started look like the shell.
            let shown = if client > SERVERS { SHELL } else { client.min(PAGE_CLIENTS) };
            for b in [b'[', b'0' + shown as u8, b']', b' '] {
                put(b);
            }
        }
        put(byte);
        self.at_line_start = byte == b'\n';
    }

    fn print_text(&mut self, client: usize, text: &mut Text) {
        self.print(client, text.bytes[..text.length].iter().copied());
        text.length = 0;
    }
}

/// Print the beginning of a client's page, and lend it to the client again.
fn print_page(screen: &mut Screen, client: usize, length: usize) {
    let page = page_for(client);
    // The client should have given it up. If not, then that is its problem.
    let _ = page.take_back(true);
    if let Ok(text) = page.read(0) {
        // From here on, nobody can change the text, or take it away.
        screen.print(client, text[..length.min(PAGE_SIZE)].iter().copied());
    }
    let _ = REPLY.try_send_with(0, page.lend_to_write());
}

/// Print what the kernel has written since we last looked, starting with word
/// number `printed`.
fn print_kernel_log(screen: &mut Screen, log: &LiveView, printed: &mut u64) {
    let first = 16;
    let words = log.len() as u64 - first;
    while *printed != log[0].load(SeqCst) {
        let word = log[(first + *printed % words) as usize].load(SeqCst);
        screen.print(KERNEL, word.to_le_bytes().into_iter().filter(|&byte| byte != 0));
        *printed += 1;
        restart::keep(0, *printed);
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
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64, demo: u64) -> ! {
    static mut FILTERS: [Filter; MAX_BADGE + 1] = [Filter::NEW; MAX_BADGE + 1];
    let filters = unsafe { &mut *(&raw mut FILTERS) };
    let mut screen = Screen { at_line_start: true, last_client: 0, front: SHELL, shows_clients: demo != 0, filters };
    let log = KERNEL_LOG.live(1, false).unwrap();
    let mut printed = restart::kept(0);
    if restart::has_happened() { screen.print(SHELL, b"\nthe console had to start again\n".iter().copied()); }
    restart::is_possible("console", 16, REPLY, restart::SIGNAL);
    static mut TEXTS: [Text; MAX_BADGE + 1] = [Text { bytes: [0; 128], length: 0 }; MAX_BADGE + 1];
    let texts = unsafe { &mut *(&raw mut TEXTS) };
    loop {
        dirty_registers();

        let Ok(message) = CLIENTS.receive_into(REPLY) else { stop() };
        if message.badge == NEWS {
            // Clients can signal us too, but have no reason to.
            if message.value & DEVICE_BIT != 0 {
                print_kernel_log(&mut screen, &log, &mut printed);
            }
            continue;
        }
        let client = message.badge as usize;
        if client == KERNEL || client > MAX_BADGE {
            continue; // the boot table gives nobody such a badge
        }
        if message.gift && client > PAGE_CLIENTS {
            continue;
        }
        if message.gift {
            print_page(&mut screen, client, message.value as usize);
            continue;
        }
        // No text has such a byte.
        if client == SHELL && message.value >> 56 == 0xff {
            screen.front = (message.value & 0xffff) as usize;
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
