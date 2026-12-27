//! A program on the disk that is a small web server: `serve FOLDER :80`, or `serve / :80 &` for
//! the whole disk. It can show nothing but the folder that you name. With `PORT=8080 ./boot.sh`, a browser on the Mac finds it at
//! http://localhost:8080.
#![no_std]
#![no_main]

use core::fmt::Write;
use user::network::{Connection, NetError, Network};
use user::{exit, println, session, FileError, Files};

/// What we send, in pieces of a useful size.
struct Page<'a> {
    network: &'a mut Network,
    to: Connection,
    bytes: [u8; 4096],
    length: usize,
    result: Result<(), NetError>,
}

impl Page<'_> {
    fn add(&mut self, data: &[u8]) {
        for part in data.chunks(1024) {
            if self.length + part.len() > self.bytes.len() {
                self.flush();
            }
            self.bytes[self.length..][..part.len()].copy_from_slice(part);
            self.length += part.len();
        }
    }

    fn flush(&mut self) {
        if self.result.is_ok() {
            self.result = self.network.send(self.to, &self.bytes[..self.length]);
        }
        self.length = 0;
    }
}

impl Write for Page<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.add(s.as_bytes());
        Ok(())
    }
}

/// Text that may contain characters with a meaning in HTML.
struct Escaped<'a>(&'a str);

impl core::fmt::Display for Escaped<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        for c in self.0.chars() {
            match c {
                '<' => f.write_str("&lt;")?,
                '>' => f.write_str("&gt;")?,
                '&' => f.write_str("&amp;")?,
                '"' => f.write_str("&quot;")?,
                _ => f.write_char(c)?,
            }
        }
        Ok(())
    }
}

/// Addresses on the web have some characters as `%` and two digits.
fn decode<'a>(path: &str, buffer: &'a mut [u8; 512]) -> Option<&'a str> {
    let mut length = 0;
    let mut rest = path.as_bytes();
    while let [first, others @ ..] = rest {
        let (byte, after) = match (first, others) {
            (b'%', [a, b, after @ ..]) => {
                let digits = [*a, *b];
                (u8::from_str_radix(core::str::from_utf8(&digits).ok()?, 16).ok()?, after)
            }
            _ => (*first, others),
        };
        *buffer.get_mut(length)? = byte;
        length += 1;
        rest = after;
    }
    core::str::from_utf8(&buffer[..length]).ok()
}

fn send_folder(page: &mut Page, files: &mut Files, path: &str) -> Result<(), FileError> {
    let _ = write!(page, "HTTP/1.0 200 OK\r\nContent-Type: text/html; charset=utf-8\r\n\r\n\
        <!DOCTYPE html><title>microkernel</title><h1>/{}</h1><ul>\n", Escaped(path));
    files.list(path, |name, size| {
        if name.starts_with('.') {
            return;
        }
        let _ = write!(page, "<li><a href=\"/{}{}{}\">{}</a>", Escaped(path),
            if path == "" { "" } else { "/" }, Escaped(name), Escaped(name));
        let _ = match size {
            Some(size) => write!(page, " ({size} bytes)\n"),
            None => write!(page, "/\n"),
        };
    })?;
    let _ = write!(page, "</ul>\n");
    Ok(())
}

fn send_file(page: &mut Page, files: &mut Files, path: &str, size: usize) -> Result<(), FileError> {
    let kind = match path.rsplit_once('.').map(|(_, end)| end) {
        Some("txt" | "text" | "md") => "text/plain; charset=utf-8",
        Some("html" | "htm") => "text/html; charset=utf-8",
        Some("png") => "image/png",
        Some("jpg" | "jpeg") => "image/jpeg",
        _ => "application/octet-stream",
    };
    let _ = write!(page, "HTTP/1.0 200 OK\r\nContent-Type: {kind}\r\nContent-Length: {size}\r\n\r\n");
    let mut buffer = [0; 16 * 1024];
    let mut at = 0;
    while at < size && page.result.is_ok() {
        let n = files.read(path, at, &mut buffer)?;
        if n == 0 {
            break;
        }
        page.add(&buffer[..n]);
        at += n;
    }
    Ok(())
}

fn answer(network: &mut Network, files: &mut Files, c: Connection) -> Result<(), NetError> {
    // The request ends with an empty line. We only look at the first one.
    let mut request = [0; 2048];
    let mut length = 0;
    while !request[..length].windows(4).any(|w| w == b"\r\n\r\n") && length < request.len() {
        let n = network.receive(c, &mut request[length..])?;
        if n == 0 {
            return Ok(());
        }
        length += n;
    }
    let first = request[..length].split(|b| *b == b'\r').next().unwrap_or(&[]);
    let mut words = core::str::from_utf8(first).unwrap_or("").split(' ');
    let mut buffer = [0; 512];
    let mut page = Page { network, to: c, bytes: [0; 4096], length: 0, result: Ok(()) };
    let path = match (words.next(), words.next()) {
        (Some("GET"), Some(path)) => decode(path.trim_start_matches('/'), &mut buffer),
        _ => None,
    };
    let result = match path {
        None => Err(FileError::BadRequest),
        Some(path) => match files.size(path) {
            Ok(Some(size)) => send_file(&mut page, files, path, size),
            Ok(None) => send_folder(&mut page, files, path),
            Err(e) => Err(e),
        },
    };
    if let Err(e) = result {
        let _ = write!(page, "HTTP/1.0 404 Not Found\r\nContent-Type: text/plain\r\n\r\n{e}\n");
    }
    page.flush();
    page.result
}

const USAGE: &str = "which folder may others see, and on which port? For example: serve / :80";

fn serve(port: u16) -> Result<(), NetError> {
    let mut network = session::given_network(1)?;
    let mut files = match session::given(0) {
        Ok(files) => files,
        Err(FileError::NotAllowed) => {
            println!("{USAGE}");
            return Ok(());
        }
        Err(e) => {
            println!("{e}");
            return Ok(());
        }
    };
    network.listen(port)?;
    println!("waiting for browsers on port {port}. Ctrl-C ends this");
    loop {
        let c = network.accept(port)?;
        // If one connection fails, others may still work.
        let _ = answer(&mut network, &mut files, c);
        let _ = network.close(c);
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    let mut buffer = [0; 200];
    let port = session::arguments(&mut buffer).split_whitespace().nth(1).and_then(session::network_argument);
    match port {
        Some(("", port)) => {
            if let Err(e) = serve(port) {
                println!("{e}");
            }
        }
        _ => println!("{USAGE}"),
    }
    exit()
}
