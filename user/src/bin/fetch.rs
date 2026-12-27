//! A program on the disk that shows a web page: `fetch http://example.com/`. It does not know
//! about encryption, so it cannot fetch what begins with `https`.
#![no_std]
#![no_main]

use core::fmt::Write;
use user::network::NetError;
use user::{exit, print, println, session};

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

fn fetch(host: &str, port: u16, path: &str) -> Result<(), NetError> {
    let mut network = session::network()?;
    // Right after the start, we may not have an address yet.
    for _ in 0..50 {
        if network.address() != Err(NetError::NoNetwork) {
            break;
        }
        let _ = session::CLOCK.sleep(100_000_000);
    }
    let c = network.connect(host, port)?;
    let mut request = Text { bytes: [0; 600], length: 0 };
    let ok = write!(request, "GET /{path} HTTP/1.0\r\nHost: {host}\r\nConnection: close\r\n\r\n");
    if ok.is_err() {
        println!("this address is too long");
        return Ok(());
    }
    network.send(c, &request.bytes[..request.length])?;
    let mut buffer = [0; 4096];
    let mut total = 0;
    loop {
        let n = network.receive(c, &mut buffer)?;
        if n == 0 {
            break;
        }
        total += n;
        for part in buffer[..n].utf8_chunks() {
            print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" });
        }
    }
    println!("\n({total} bytes from {host})");
    network.close(c)
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 300];
    let address = session::arguments(&mut buffer);
    let rest = address.strip_prefix("http://").unwrap_or(address);
    let (host, path) = rest.split_once('/').unwrap_or((rest, ""));
    let (name, port) = match host.split_once(':') {
        Some((name, port)) => (name, port.parse().unwrap_or(0)),
        None => (host, 80),
    };
    if name == "" || name == "https" || port == 0 {
        println!("usage: fetch http://HOST[:PORT]/PATH");
    } else if let Err(e) = fetch(name, port, path) {
        println!("{e}");
    }
    exit()
}
