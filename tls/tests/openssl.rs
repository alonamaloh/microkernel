//! Talk to OpenSSL on this Mac, with certificates that are good, and with others.
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tls::{Error, Tls, Transport};

struct Tcp {
    stream: TcpStream,
    /// Change one bit of the byte with this number that arrives.
    damage: Option<usize>,
    /// Pretend that the connection ends after so many bytes.
    end: usize,
    received: usize,
}

impl Transport for Tcp {
    type Error = String;
    fn send(&mut self, data: &[u8]) -> Result<(), String> {
        self.stream.write_all(data).map_err(|e| e.to_string())
    }
    fn receive(&mut self, buffer: &mut [u8]) -> Result<usize, String> {
        // Small pieces find more mistakes.
        let n = buffer.len().min(1000).min(self.end - self.received);
        let n = self.stream.read(&mut buffer[..n]).map_err(|e| e.to_string())?;
        if let Some(i) = self.damage.and_then(|d| d.checked_sub(self.received)).filter(|i| *i < n) {
            buffer[i] ^= 1;
        }
        self.received += n;
        Ok(n)
    }
}

fn openssl(folder: &Path, arguments: &str) {
    let r = Command::new("openssl").current_dir(folder).args(arguments.split('|')).output().unwrap();
    assert!(r.status.success(), "{arguments}: {}", String::from_utf8_lossy(&r.stderr));
}

/// Makes a certificate authority, and certificates for two servers.
fn make_certificates(name: &str) -> PathBuf {
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&folder).unwrap();
    let key = "-newkey|ec|-pkeyopt|ec_paramgen_curve:prime256v1|-nodes";
    openssl(&folder, &format!("req|-x509|{key}|-keyout|ca.key|-out|ca.pem|-days|30|-subj|/CN=test authority"));
    for (name, names) in [("good", "DNS:localhost,IP:127.0.0.1"), ("other", "DNS:other.example")] {
        openssl(&folder, &format!("req|-x509|{key}|-keyout|{name}.key|-out|{name}.pem|-days|10|-subj|/CN={name}|\
            -CA|ca.pem|-CAkey|ca.key|-addext|subjectAltName={names}|-addext|basicConstraints=critical,CA:FALSE"));
    }
    std::fs::write(folder.join("page"), "secret text ".repeat(20_000)).unwrap();
    folder
}

struct Server(Child, u16);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn server(folder: &Path, certificate: &str, more: &[&str]) -> Server {
    let port = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let child = Command::new("openssl").current_dir(folder)
        .args(["s_server", "-quiet", "-WWW", "-accept", &format!("127.0.0.1:{port}")])
        .args(["-cert", &format!("{certificate}.pem"), "-key", &format!("{certificate}.key")])
        .args(more).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    for _ in 0..100 {
        if TcpStream::connect(("127.0.0.1", port)).is_ok() {
            break;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    Server(child, port)
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()
}

fn tcp(server: &Server) -> Tcp {
    let stream = TcpStream::connect(("127.0.0.1", server.1)).unwrap();
    stream.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    Tcp { stream, damage: None, end: usize::MAX, received: 0 }
}

fn fetch(mut tcp: Tcp, host: &str, date: Option<u64>, more: Option<&[u8]>) -> Result<(String, usize), Error<String>> {
    let mut tls = Tls::connect(&mut tcp, host, date, more)?;
    let at_start = tcp.received;
    tls.send(&mut tcp, b"GET /page HTTP/1.0\r\n\r\n")?;
    let (mut all, mut buffer) = (Vec::new(), [0; 5000]);
    loop {
        match tls.receive(&mut tcp, &mut buffer)? {
            0 => return Ok((String::from_utf8(all).unwrap(), at_start)),
            n => all.extend_from_slice(&buffer[..n]),
        }
    }
}

const DAY: u64 = 24 * 60 * 60;

fn why(result: Result<(String, usize), Error<String>>) -> String {
    result.unwrap_err().to_string()
}

#[test]
fn good_and_bad_servers() {
    let folder = make_certificates("servers");
    let ca = std::fs::read(folder.join("ca.pem")).unwrap();
    let ca = Some(ca.as_slice());
    let text = "secret text ".repeat(20_000);
    for version in ["-tls1_3", "-tls1_2"] {
        let good = server(&folder, "good", &[version]);
        for host in ["localhost", "127.0.0.1"] {
            let (page, _) = fetch(tcp(&good), host, Some(now()), ca).unwrap();
            assert!(page.ends_with(&text), "{version}");
        }
        assert_eq!(why(fetch(tcp(&good), "localhost", Some(now()), None)),
            "nobody whom we trust vouches for this computer");
        assert_eq!(why(fetch(tcp(&good), "example.com", Some(now()), ca)), "its certificate is for another computer");
        assert_eq!(why(fetch(tcp(&good), "localhost", Some(now() + 20 * DAY), ca)), "its certificate has expired");
        assert_eq!(why(fetch(tcp(&good), "localhost", Some(now() - 2 * DAY), ca)), "its certificate is not valid yet");
        assert_eq!(why(fetch(tcp(&good), "localhost", None, ca)), "without knowing the date, we cannot check certificates");
        assert_eq!(fetch(tcp(&good), "not a name", Some(now()), ca), Err(Error::BadName));
        assert_eq!(fetch(tcp(&good), "localhost", Some(now()), Some(b"nonsense")), Err(Error::BadAuthority));
        let other = server(&folder, "other", &[version]);
        assert_eq!(why(fetch(tcp(&other), "localhost", Some(now()), ca)), "its certificate is for another computer");
    }
    // Too old to be safe.
    let old = server(&folder, "good", &["-tls1_1", "-cipher", "ALL:@SECLEVEL=0"]);
    assert!(fetch(tcp(&old), "localhost", Some(now()), ca).is_err());
}

/// Somebody on the way changes a single bit, or cuts the connection off.
#[test]
fn attacks_on_the_way() {
    let folder = make_certificates("attacks");
    let ca = std::fs::read(folder.join("ca.pem")).unwrap();
    for version in ["-tls1_3", "-tls1_2"] {
        let good = server(&folder, "good", &[version]);
        let mut normal = tcp(&good);
        normal.damage = None;
        let (page, at_start) = fetch(normal, "localhost", Some(now()), Some(&ca)).unwrap();
        for i in (0..at_start).step_by(7).chain((at_start..page.len()).step_by(9973)) {
            let mut t = tcp(&good);
            t.damage = Some(i);
            match fetch(t, "localhost", Some(now()), Some(&ca)) {
                // A few bits do not matter, such as the version in the header of a record.
                Ok((p, _)) => assert!(p == page, "{version}: a changed bit in byte {i} was not noticed"),
                Err(_) => {}
            }
        }
        for end in (0..at_start).step_by(101).chain((at_start..page.len()).step_by(9973)) {
            let mut t = tcp(&good);
            t.end = end;
            assert_eq!(fetch(t, "localhost", Some(now()), Some(&ca)), Err(Error::Truncated), "{version}, {end}");
        }
    }
}
