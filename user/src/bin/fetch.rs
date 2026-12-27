//! A program on the disk that shows a web page: `fetch https://example.com/`.
//!
//! With `https`, nobody on the way can read or change the page, and the server has to show who
//! it is. Whom do we believe about that? The authorities on Mozilla's list, which is part of this
//! program, and those in a file that you name: `fetch https://example.com/ authority.pem`.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;
use tls::{Error, Tls, Transport};
use user::network::{Connection, NetError, Network};
use user::session::{self, Heap};
use user::{exit, print, println, FileError};

#[global_allocator]
static HEAP: Heap = Heap::new(16, 16);

/// One connection, as the library for encryption wants it.
struct Line {
    network: Network,
    connection: Connection,
}

impl Transport for Line {
    type Error = NetError;
    fn send(&mut self, data: &[u8]) -> Result<(), NetError> {
        self.network.send(self.connection, data)
    }
    fn receive(&mut self, buffer: &mut [u8]) -> Result<usize, NetError> {
        self.network.receive(self.connection, buffer)
    }
}

/// The file that the second argument names, if there is one.
fn authorities() -> Result<Option<Vec<u8>>, FileError> {
    let mut file = match session::given(1) {
        Err(FileError::NotAllowed) => return Ok(None),
        file => file?,
    };
    let size = file.size("")?.ok_or(FileError::WrongKind)?;
    let mut data = vec![0; size as usize];
    let mut at = 0;
    while at < data.len() {
        match file.read("", at, &mut data[at..])? {
            0 => break,
            n => at += n,
        }
    }
    Ok(Some(data))
}

/// Text that we put together. What does not fit is lost.
struct Text {
    bytes: [u8; 600],
    length: usize,
}

impl Write for Text {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let place = self.bytes.get_mut(self.length..self.length + s.len()).ok_or(core::fmt::Error)?;
        place.copy_from_slice(s.as_bytes());
        self.length += s.len();
        Ok(())
    }
}

fn encrypt(line: &mut Line, host: &str) -> Result<Tls, Error<NetError>> {
    // Without random numbers, there is no encryption: then the library says so.
    if let Ok(random) = session::RANDOMNESS.generator() {
        tls::use_random_numbers(random);
    }
    let more = match authorities() {
        Ok(more) => more,
        Err(e) => {
            println!("{e}");
            return Err(Error::BadAuthority);
        }
    };
    Tls::connect(line, host, session::CLOCK.date().ok(), more.as_deref())
}

fn fetch(host: &str, port: u16, path: &str, encrypted: bool) -> Result<(), Error<NetError>> {
    let mut network = session::given_network(0).map_err(Error::Transport)?;
    // Right after the start, we may not have an address yet.
    for _ in 0..50 {
        if network.address() != Err(NetError::NoNetwork) {
            break;
        }
        let _ = session::CLOCK.sleep(100_000_000);
    }
    let connection = network.connect(host, port).map_err(Error::Transport)?;
    let mut line = Line { network, connection };
    let mut tls = if encrypted { Some(encrypt(&mut line, host)?) } else { None };
    let mut request = Text { bytes: [0; 600], length: 0 };
    let ok = write!(request, "GET /{path} HTTP/1.0\r\nHost: {host}\r\nConnection: close\r\n\r\n");
    if ok.is_err() {
        println!("this address is too long");
        return Ok(());
    }
    let request = &request.bytes[..request.length];
    match &mut tls {
        Some(tls) => tls.send(&mut line, request)?,
        None => line.send(request).map_err(Error::Transport)?,
    }
    let mut buffer = [0; 4096];
    let mut total = 0;
    let result = loop {
        let received = match &mut tls {
            Some(tls) => tls.receive(&mut line, &mut buffer),
            None => line.receive(&mut buffer).map_err(Error::Transport),
        };
        let n = match received {
            Ok(0) => break Ok(()),
            Ok(n) => n,
            Err(e) => break Err(e),
        };
        total += n;
        for part in buffer[..n].utf8_chunks() {
            print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" });
        }
    };
    println!("\n({total} bytes from {host}{})", if encrypted { ", encrypted" } else { "" });
    let _ = line.network.close(connection);
    result
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 300];
    let address = session::arguments(&mut buffer).split_whitespace().next().unwrap_or("");
    let encrypted = address.starts_with("https://");
    let path = address.split_once("://").and_then(|a| a.1.split_once('/')).map_or("", |a| a.1);
    match session::network_argument(address) {
        Some((host, port)) if host != "" => {
            if let Err(e) = fetch(host, port, path, encrypted) {
                println!("{e}");
            }
        }
        _ => println!("usage: fetch https://HOST[:PORT]/PATH [FILE with more authorities]"),
    }
    exit()
}
