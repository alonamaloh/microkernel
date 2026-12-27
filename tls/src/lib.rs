//! Encrypted connections: nobody on the way can read or change what goes through them, and the
//! other side has to show that it is who we wanted.
//!
//! The library rustls does the work, with ciphers from `ring`. Here we only move bytes between
//! that and a connection of any kind. It runs in the program that wants to talk, so not even the
//! network server sees the text.
#![no_std]

extern crate alloc;

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::time::Duration;
use rustls::client::UnbufferedClientConnection;
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::time_provider::TimeProvider;
use rustls::unbuffered::{ConnectionState, EncodeError, EncryptError, UnbufferedStatus};
use rustls::{CertificateError, ClientConfig, RootCertStore};

/// What we need below us. It may do anything with our bytes: we notice.
pub trait Transport {
    type Error;
    fn send(&mut self, data: &[u8]) -> Result<(), Self::Error>;
    /// Wait for some data. 0 means that nothing more will come.
    fn receive(&mut self, buffer: &mut [u8]) -> Result<usize, Self::Error>;
}

#[derive(Debug, PartialEq)]
pub enum Error<E> {
    Transport(E),
    /// It ended without a goodbye. So perhaps somebody has cut off the rest.
    Truncated,
    /// This is no name for a computer.
    BadName,
    /// What should be a certificate authority is none.
    BadAuthority,
    Tls(rustls::Error),
}

impl<E: fmt::Display> fmt::Display for Error<E> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use CertificateError::*;
        f.write_str(match self {
            Error::Transport(e) => return e.fmt(f),
            Error::Truncated => "the connection was cut off: something may be missing",
            Error::BadName => "this is no name for a computer",
            Error::BadAuthority => "this file has no certificates",
            Error::Tls(rustls::Error::InvalidCertificate(e)) => match e {
                Expired | ExpiredContext { .. } => "its certificate has expired",
                NotValidYet | NotValidYetContext { .. } => "its certificate is not valid yet",
                UnknownIssuer => "nobody whom we trust vouches for this computer",
                NotValidForName | NotValidForNameContext { .. } => {
                    "its certificate is for another computer"
                }
                _ => return write!(f, "its certificate is not valid: {e:?}"),
            },
            Error::Tls(rustls::Error::FailedToGetCurrentTime) => {
                "without knowing the date, we cannot check certificates"
            }
            Error::Tls(e) => return write!(f, "no encrypted connection: {e}"),
        })
    }
}

/// The date does not change much while we connect.
#[derive(Debug)]
struct Date(Option<u64>);

impl TimeProvider for Date {
    fn current_time(&self) -> Option<UnixTime> {
        self.0.map(|s| UnixTime::since_unix_epoch(Duration::from_secs(s)))
    }
}

pub struct Tls {
    connection: UnbufferedClientConnection,
    /// The first `filled` bytes have come from the other side, and wait to be decrypted.
    incoming: Vec<u8>,
    filled: usize,
    /// The first `ready` bytes are for the other side.
    outgoing: Vec<u8>,
    ready: usize,
    /// Decrypted, from `taken` on.
    text: Vec<u8>,
    taken: usize,
    /// The other side has said goodbye.
    finished: bool,
}

/// What can happen next.
#[derive(PartialEq)]
enum Next {
    /// There is more to do at once.
    Continue,
    /// We need more from the other side.
    Wait,
    /// The same, but we could send something too: this connection is now safe.
    Ready,
}

/// Several things go into the same buffer, which grows if necessary.
fn put<E>(buffer: &mut Vec<u8>, ready: &mut usize, needed: impl Fn(&E) -> Option<usize>,
    mut write: impl FnMut(&mut [u8]) -> Result<usize, E>) -> Result<(), E>
{
    loop {
        match write(&mut buffer[*ready..]) {
            Ok(n) => {
                *ready += n;
                return Ok(());
            }
            Err(e) => match needed(&e) {
                Some(n) if n > buffer.len() - *ready => buffer.resize(*ready + n, 0),
                _ => return Err(e),
            },
        }
    }
}

/// The largest thing that a server may send in one piece while we connect, such as a long list
/// of certificates.
const MOST_INCOMING: usize = 1 << 20;

impl Tls {
    /// Connect to the computer with this name. `date` is in seconds since 1970. We believe the
    /// authorities on Mozilla's list, and `more` of them, in the format PEM.
    pub fn connect<T: Transport>(transport: &mut T, host: &str, date: Option<u64>, more: Option<&[u8]>)
        -> Result<Tls, Error<T::Error>>
    {
        let name = ServerName::try_from(host).map_err(|_| Error::BadName)?.to_owned();
        let mut roots = RootCertStore { roots: webpki_roots::TLS_SERVER_ROOTS.into() };
        if let Some(pem) = more {
            let mut count = 0;
            for certificate in CertificateDer::pem_slice_iter(pem) {
                let certificate = certificate.map_err(|_| Error::BadAuthority)?;
                roots.add(certificate).map_err(|_| Error::BadAuthority)?;
                count += 1;
            }
            if count == 0 {
                return Err(Error::BadAuthority);
            }
        }
        // It is called deprecated because `ring` has nothing yet against quantum computers. The
        // alternatives need an operating system, or processors that not everybody has.
        #[allow(deprecated)]
        let ciphers = Arc::new(rustls::crypto::ring::default_provider());
        let config = ClientConfig::builder_with_details(ciphers, Arc::new(Date(date)))
            .with_safe_default_protocol_versions()
            .map_err(Error::Tls)?
            .with_root_certificates(roots)
            .with_no_client_auth();
        let connection = UnbufferedClientConnection::new(Arc::new(config), name).map_err(Error::Tls)?;
        let mut tls = Tls {
            connection, incoming: alloc::vec![0; 20_000], filled: 0, outgoing: Vec::new(), ready: 0,
            text: Vec::new(), taken: 0, finished: false,
        };
        loop {
            match tls.step(transport, None)? {
                Next::Continue => {}
                Next::Wait => tls.wait(transport)?,
                Next::Ready => return Ok(tls),
            }
            if tls.finished {
                return Err(Error::Truncated);
            }
        }
    }

    pub fn send<T: Transport>(&mut self, transport: &mut T, data: &[u8]) -> Result<(), Error<T::Error>> {
        for part in data.chunks(1 << 14) {
            while self.step(transport, Some(part))? != Next::Ready {}
        }
        Ok(())
    }

    /// Wait for some data. 0 means that this was all, and that nobody has cut it off.
    pub fn receive<T: Transport>(&mut self, transport: &mut T, buffer: &mut [u8])
        -> Result<usize, Error<T::Error>>
    {
        while self.taken == self.text.len() {
            if self.finished {
                return Ok(0);
            }
            self.text.clear();
            self.taken = 0;
            if self.step(transport, None)? != Next::Continue && self.text.is_empty() && !self.finished {
                self.wait(transport)?;
            }
        }
        let n = buffer.len().min(self.text.len() - self.taken);
        buffer[..n].copy_from_slice(&self.text[self.taken..][..n]);
        self.taken += n;
        Ok(n)
    }

    /// Get more from the other side.
    fn wait<T: Transport>(&mut self, transport: &mut T) -> Result<(), Error<T::Error>> {
        if self.filled == self.incoming.len() {
            if self.filled >= MOST_INCOMING {
                return Err(Error::Tls(rustls::Error::General("this is too long".into())));
            }
            self.incoming.resize(2 * self.filled, 0);
        }
        match transport.receive(&mut self.incoming[self.filled..]).map_err(Error::Transport)? {
            0 => Err(Error::Truncated),
            n => {
                self.filled += n;
                Ok(())
            }
        }
    }

    /// Do one thing. If that is possible already, this also sends `data`: then the result is
    /// `Ready`.
    fn step<T: Transport>(&mut self, transport: &mut T, data: Option<&[u8]>) -> Result<Next, Error<T::Error>> {
        let result = self.try_step(transport, data);
        if let Err(Error::Tls(_)) = result {
            // Tell the other side what is wrong, if we can. This cannot take many steps.
            for _ in 0..10 {
                if self.try_step(transport, None).is_err() {
                    break;
                }
            }
        }
        result
    }

    fn try_step<T: Transport>(&mut self, transport: &mut T, data: Option<&[u8]>) -> Result<Next, Error<T::Error>> {
        let (outgoing, ready) = (&mut self.outgoing, &mut self.ready);
        let UnbufferedStatus { mut discard, state } =
            self.connection.process_tls_records(&mut self.incoming[..self.filled]);
        let result = match state {
            Err(e) => Err(Error::Tls(e)),
            Ok(ConnectionState::ReadTraffic(mut traffic)) => loop {
                match traffic.next_record() {
                    Some(Ok(record)) => {
                        discard += record.discard;
                        self.text.extend_from_slice(record.payload);
                    }
                    Some(Err(e)) => break Err(Error::Tls(e)),
                    None => break Ok(Next::Continue),
                }
            },
            Ok(ConnectionState::EncodeTlsData(mut piece)) => {
                let needed = |e: &EncodeError| match e {
                    EncodeError::InsufficientSize(e) => Some(e.required_size),
                    _ => None,
                };
                put(outgoing, ready, needed, |to| piece.encode(to))
                    .map(|_| Next::Continue)
                    .map_err(|_| Error::Tls(rustls::Error::General("cannot encode".into())))
            }
            Ok(ConnectionState::TransmitTlsData(transmit)) => {
                let sent = transport.send(&outgoing[..*ready]).map_err(Error::Transport);
                *ready = 0;
                transmit.done();
                sent.map(|_| Next::Continue)
            }
            Ok(ConnectionState::WriteTraffic(mut traffic)) => match data {
                None => Ok(Next::Ready),
                Some(data) => {
                    let needed = |e: &EncryptError| match e {
                        EncryptError::InsufficientSize(e) => Some(e.required_size),
                        _ => None,
                    };
                    let encrypted = put(outgoing, ready, needed, |to| traffic.encrypt(data, to))
                        .map_err(|_| Error::Tls(rustls::Error::EncryptError));
                    let sent = encrypted
                        .and_then(|_| transport.send(&outgoing[..*ready]).map_err(Error::Transport));
                    *ready = 0;
                    sent.map(|_| Next::Ready)
                }
            },
            Ok(ConnectionState::PeerClosed | ConnectionState::Closed) => {
                self.finished = true;
                Ok(Next::Continue)
            }
            Ok(ConnectionState::BlockedHandshake) => Ok(Next::Wait),
            Ok(_) => Err(Error::Tls(rustls::Error::General("unexpected state".into()))),
        };
        self.incoming.copy_within(discard..self.filled, 0);
        self.filled -= discard;
        result
    }
}

/// Random numbers for the keys, when no operating system has any.
#[cfg(target_os = "none")]
mod randomness {
    use core::cell::UnsafeCell;
    use core::num::NonZeroU32;
    use core::sync::atomic::{AtomicBool, Ordering::*};
    use random::Random;

    struct Source {
        busy: AtomicBool,
        random: UnsafeCell<Option<Random>>,
    }
    // Safe because only whoever has set `busy` looks inside.
    unsafe impl Sync for Source {}
    static SOURCE: Source = Source { busy: AtomicBool::new(false), random: UnsafeCell::new(None) };

    fn with<R>(f: impl FnOnce(&mut Option<Random>) -> R) -> R {
        while SOURCE.busy.swap(true, Acquire) {
            core::hint::spin_loop();
        }
        let result = f(unsafe { &mut *SOURCE.random.get() });
        SOURCE.busy.store(false, Release);
        result
    }

    /// This has to come before the first connection. Without it, no connection is possible.
    pub fn use_random_numbers(random: Random) {
        with(|r| *r = Some(random));
    }

    fn fill(buffer: &mut [u8]) -> Result<(), getrandom::Error> {
        with(|random| {
            let random = random.as_mut().ok_or(NonZeroU32::new(getrandom::Error::CUSTOM_START).unwrap())?;
            for part in buffer.chunks_mut(4) {
                part.copy_from_slice(&random.next().to_le_bytes()[..part.len()]);
            }
            Ok(())
        })
    }
    getrandom::register_custom_getrandom!(fill);
}
#[cfg(target_os = "none")]
pub use randomness::use_random_numbers;
