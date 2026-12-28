//! TCP/IP for one program, which may connect to one place, or let others connect to one port. The launcher starts
//! one of us for each such right. See `network` in the library for what the program can ask.
//!
//! The protocols themselves come from the library smoltcp. If somebody takes us over from the network, then they
//! have nothing but the connection that they have anyway: we have no other capabilities than those to the gate, which
//! looks at every packet, and to this one program. See gate/DESIGN.md.
#![no_std]
#![no_main]

use core::fmt::Write;
use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet, SocketStorage};
use smoltcp::phy::{self, DeviceCapabilities, Medium};
use smoltcp::socket::tcp;
use smoltcp::time::{Duration, Instant};
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address};
use user::gate::{Wire, ADDRESS as OUR_ADDRESS, FIRST, LARGEST, PLACE, RULE};
use user::names::{FIND, HOST};
use user::network::{NetError, ACCEPT, ADDRESS, BUFFER_PAGES, CLOSE, CONNECT, DATA_AT, FAILED, LISTEN};
use user::network::{MEET, RECEIVE_DATA, REQUEST, SEND_DATA, MOST_CONNECTIONS, ROOM_PAGES, STACK_BUFFER, STACK_ROOMS, STACK_EVENTS, STACK_GATE, STACK_LEAVE, STACK_NAMES};
use user::session::{CLOCK, LAST_PART, OWN, RANDOMNESS};
use user::text::Text;
use user::{exit, give_up, stop, table_in, Memory, Sender, NEWS, PAGE_SIZE};

/// For what we share with the gate: two slots.
const SHARED: u64 = 16;
/// For the capability to answer our program.
const REPLIES: [u64; 2] = [18, 19];
const BUFFER: Memory = Memory { slot: STACK_BUFFER, pages: BUFFER_PAGES, first: 0 };

// Where we map things, as page numbers.
const SHARED_AT: usize = 1 << 20;
const BUFFER_AT: usize = SHARED_AT + 64;
const ROOMS_AT: usize = SHARED_AT + (1 << 18);

/// So many of our own ports are ours: see `gate`.
const PORTS: u16 = gate::PORTS;
const CONNECTIONS: usize = MOST_CONNECTIONS;
/// For each connection. Whoever listens mostly sends, and whoever connects mostly receives.
const LARGE: usize = 64 * 1024;
const SMALL: usize = 16 * 1024;

struct Device(Wire);

struct Received([u8; PLACE], usize);

impl phy::RxToken for Received {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R { f(&self.0[..self.1]) }
}

struct Sending<'a>(&'a mut Wire);

impl phy::TxToken for Sending<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, length: usize, f: F) -> R {
        let mut packet = [0; LARGEST];
        let result = f(&mut packet[..length]);
        self.0.send(&packet[..length]);
        result
    }
}

impl phy::Device for Device {
    type RxToken<'a> = Received;
    type TxToken<'a> = Sending<'a>;

    fn receive(&mut self, _: Instant) -> Option<(Received, Sending<'_>)> {
        let mut packet = [0; PLACE];
        let length = self.0.receive(&mut packet)?;
        Some((Received(packet, length), Sending(&mut self.0)))
    }

    fn transmit(&mut self, _: Instant) -> Option<Sending<'_>> { Some(Sending(&mut self.0)) }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut c = DeviceCapabilities::default();
        c.medium = Medium::Ip;
        c.max_transmission_unit = LARGEST;
        c
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Use {
    /// We have no memory for so many.
    Absent,
    Free,
    Connection,
    /// The program listens, but does not know this connection yet.
    Listening,
    /// Nobody needs it any more, but the other side may not know that yet.
    Closing,
}

#[derive(Clone, Copy)]
enum Want {
    Connection(usize),
    Accept,
    /// The buffer has so many bytes.
    Send(usize, usize),
    /// There is room for so many.
    Receive(usize, usize),
}

type Answer = Result<usize, NetError>;

struct Stack {
    iface: Interface,
    device: Device,
    sockets: SocketSet<'static>,
    handles: [SocketHandle; CONNECTIONS],
    uses: [Use; CONNECTIONS],
    /// When it began to listen, by how many had before.
    since: [u64; CONNECTIONS],
    count: u64,
    /// So many connections can be waiting until the program accepts them.
    waiting: usize,
    /// Do we listen? And at which port, or where do we connect to?
    listens: bool,
    port: u16,
    host: Text,
    first_port: u16,
    next_port: u16,
    wants: Option<Want>,
    /// Our slot for answering the program, while it waits.
    reply: u64,
    /// The program listens.
    is_open: bool,
    /// The program has ended. We only finish what it has begun.
    leaving: bool,
}

impl Stack {
    fn tcp(&mut self, i: usize) -> &mut tcp::Socket<'static> { self.sockets.get_mut(self.handles[i]) }

    fn free_socket(&mut self) -> Result<usize, NetError> {
        if let Some(i) = self.uses.iter().position(|u| *u == Use::Free) {
            return Ok(i);
        }
        let i = (0..CONNECTIONS).find(|i| self.uses[*i] == Use::Closing && self.tcp(*i).state() == tcp::State::TimeWait);
        let i = i.or_else(|| (0..CONNECTIONS).find(|i| self.uses[*i] == Use::Closing && self.is_over(*i))).ok_or(NetError::TooMany)?;
        self.tcp(i).abort();
        self.uses[i] = Use::Free;
        Ok(i)
    }

    /// Have both sides closed it, and has everything arrived? Then it only waits in case that something old still
    /// comes. In the state `Closing`, we do not know yet whether the other side has noticed that we have closed it.
    /// We may never learn that: if both sides close it at the same time, and the other side tells us so together with
    /// its own end, once more, then smoltcp 0.12 ignores that.
    fn is_over(&mut self, i: usize) -> bool {
        let socket = self.tcp(i);
        socket.state() == tcp::State::TimeWait || socket.state() == tcp::State::Closing && socket.send_queue() == 0
    }

    /// Has everything been sent that the program wanted to send?
    fn is_done(&mut self) -> bool { (0..CONNECTIONS).all(|i| matches!(self.uses[i], Use::Absent | Use::Free) || self.is_over(i)) }

    fn check(&self, i: usize) -> Result<usize, NetError> {
        if self.uses.get(i) == Some(&Use::Connection) { Ok(i) } else { Err(NetError::BadRequest) }
    }

    /// Our address, which may have changed.
    fn configure(&mut self) -> Result<u32, NetError> {
        let address = self.device.0.ask(OUR_ADDRESS, 0).unwrap_or(0) as u32;
        if address == 0 {
            return Err(NetError::NoNetwork);
        }
        // Whoever we talk to, the gate knows the way.
        let ours = IpCidr::new(Ipv4Address::from(address).into(), 0);
        if self.iface.ip_addrs() != [ours] {
            self.iface.update_ip_addrs(|a| {
                a.clear();
                let _ = a.push(ours);
            });
        }
        Ok(address)
    }

    /// Where may we connect to? If we do not know the address yet, then somebody else finds it.
    fn target(&mut self) -> Result<IpAddress, NetError> {
        let ask = |s: &Self| s.device.0.ask(RULE, 0).map_or(0, |r| (r >> 16) as u32);
        if ask(self) == 0 && Sender(STACK_NAMES).call(FIND << 56, OWN) != Ok(0) {
            return Err(NetError::UnknownHost);
        }
        match ask(self) {
            0 => Err(NetError::UnknownHost),
            address => Ok(Ipv4Address::from(address).into()),
        }
    }

    fn connect(&mut self) -> Result<Want, NetError> {
        self.configure()?;
        let to = self.target()?;
        let i = self.free_socket()?;
        self.next_port = (self.next_port + 1) % PORTS;
        let ours = self.first_port + self.next_port;
        let port = self.port;
        let socket = self.sockets.get_mut::<tcp::Socket>(self.handles[i]);
        socket.connect(self.iface.context(), (to, port), ours).map_err(|_| NetError::Unreachable)?;
        self.uses[i] = Use::Connection;
        Ok(Want::Connection(i))
    }

    fn listen_once(&mut self) -> Result<(), NetError> {
        let (i, port) = (self.free_socket()?, self.port);
        self.tcp(i).listen(port).map_err(|_| NetError::BadRequest)?;
        self.uses[i] = Use::Listening;
        self.count += 1;
        self.since[i] = self.count;
        Ok(())
    }

    /// Has nobody called yet?
    fn is_listening(&self, i: usize) -> bool {
        matches!(self.sockets.get::<tcp::Socket>(self.handles[i]).state(), tcp::State::Listen | tcp::State::SynReceived)
    }

    fn close(&mut self, i: usize) {
        self.tcp(i).close();
        self.uses[i] = Use::Closing;
    }

    /// The program begins anew.
    fn forget(&mut self) {
        if self.wants.take().is_some() {
            let _ = give_up(self.reply);
        }
        self.is_open = false;
        for i in 0..CONNECTIONS {
            match self.uses[i] {
                Use::Connection => self.close(i),
                Use::Listening => {
                    self.tcp(i).abort();
                    self.uses[i] = Use::Closing;
                }
                _ => {}
            }
        }
    }

    /// Start with what the program wants: either there is an answer at once, or something to wait for.
    fn start(&mut self, buffer: &mut [u8]) -> Result<Result<Want, usize>, NetError> {
        let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
        let (what, a, b) = (word(0), word(1) as usize, word(2) as usize);
        match what {
            CONNECT => {
                let name = buffer[DATA_AT..].get(..b).and_then(|n| core::str::from_utf8(n).ok()).ok_or(NetError::BadRequest)?;
                // The gate would not let us go anywhere else. This is only to say so.
                if self.listens || a != self.port as usize || !name.eq_ignore_ascii_case(self.host.as_str()) {
                    return Err(NetError::NotAllowed);
                }
                self.connect().map(Ok)
            }
            LISTEN => {
                if !self.listens || a != self.port as usize {
                    return Err(NetError::NotAllowed);
                }
                if self.is_open {
                    return Err(NetError::BadRequest);
                }
                self.is_open = true;
                self.tidy_up();
                Ok(Err(0))
            }
            ACCEPT => Ok(Ok(Want::Accept)),
            SEND_DATA if b <= buffer.len() - DATA_AT => Ok(Ok(Want::Send(self.check(a)?, b))),
            RECEIVE_DATA => Ok(Ok(Want::Receive(self.check(a)?, b.min(buffer.len())))),
            CLOSE => {
                let i = self.check(a)?;
                self.close(i);
                Ok(Err(0))
            }
            ADDRESS => {
                let address = self.configure()?;
                buffer[..4].copy_from_slice(&address.to_be_bytes());
                Ok(Err(4))
            }
            _ => Err(NetError::BadRequest),
        }
    }

    /// Can we answer now?
    fn go_on(&mut self, want: Want) -> Option<Answer> {
        // The buffer is ours until we answer.
        let view = || BUFFER.write(BUFFER_AT).unwrap();
        match want {
            Want::Connection(i) => match self.tcp(i).state() {
                tcp::State::SynSent => None,
                tcp::State::Closed => {
                    self.uses[i] = Use::Closing;
                    Some(Err(NetError::Unreachable))
                }
                _ => Some(Ok(i)),
            },
            Want::Accept => {
                // The one that has waited longest, or nearly.
                let i = (0..CONNECTIONS).filter(|i| self.uses[*i] == Use::Listening && !self.is_listening(*i)).min_by_key(|i| self.since[*i])?;
                // Another one takes its place: see `tidy_up`.
                self.uses[i] = Use::Connection;
                Some(Ok(i))
            }
            Want::Send(i, length) => {
                let socket = self.tcp(i);
                if !socket.may_send() {
                    return Some(Err(NetError::Closed));
                }
                if !socket.can_send() && length > 0 {
                    return None;
                }
                Some(socket.send_slice(&view()[DATA_AT..][..length]).map_err(|_| NetError::Closed))
            }
            Want::Receive(i, length) => {
                if self.tcp(i).can_recv() {
                    return Some(self.tcp(i).recv_slice(&mut view()[..length]).map_err(|_| NetError::Closed));
                }
                // No more will come, once the other side has closed.
                if self.tcp(i).may_recv() { None } else { Some(Ok(0)) }
            }
        }
    }

    fn answer(&mut self, answer: Answer) {
        self.wants = None;
        let value = answer.map_or_else(|e| FAILED + e as u64, |n| n as u64);
        let _ = Sender(self.reply).try_send_with(value, BUFFER.lend_to_write());
        let _ = give_up(self.reply);
    }

    /// Some connections are over, and somebody may have given up one that the program has not accepted. If we
    /// listen, then there should always be some that wait. If there is no room, then fewer do.
    fn tidy_up(&mut self) {
        for i in 0..CONNECTIONS {
            if self.tcp(i).is_open() {
                continue;
            }
            match self.uses[i] {
                Use::Closing => self.uses[i] = Use::Free,
                Use::Listening => {
                    let port = self.port;
                    let _ = self.tcp(i).listen(port);
                }
                _ => {}
            }
        }
        if self.is_open && !self.leaving {
            while (0..CONNECTIONS).filter(|i| self.uses[*i] == Use::Listening && self.is_listening(*i)).count() < self.waiting && self.listen_once().is_ok() {}
        }
    }
}

/// The name that the user has typed, or an address.
fn find_host(rule: u64) -> Text {
    let mut host = Text::EMPTY;
    let mut from = 0;
    while let Ok(answer) = Sender(STACK_NAMES).call(HOST << 56 | from, OWN) {
        let n = (answer >> 56 & 7) as usize;
        if answer == u64::MAX {
            break;
        }
        host.add(core::str::from_utf8(&answer.to_le_bytes()[..n]).unwrap_or("?"));
        from += n as u64;
        if answer & LAST_PART != 0 {
            break;
        }
    }
    if host.length == 0 {
        let _ = write!(host, "{}", Ipv4Address::from((rule >> 16) as u32));
    }
    host
}

#[no_mangle]
extern "C" fn main(places: usize) -> ! {
    // Where our memory really is: only to see where large pages fit.
    let (places, first) = (places & 0xffff, places >> 16);
    let Ok(wire) = Wire::connect(Sender(STACK_GATE), OWN, STACK_EVENTS, SHARED, SHARED_AT) else { stop() };
    let Some(rule) = wire.ask(RULE, 0) else { stop() };
    let listens = rule >> 48 == 1;
    let host = if listens { Text::EMPTY } else { find_host(rule) };
    let first_port = wire.ask(FIRST, 0).unwrap_or(0) as u16;
    let mut device = Device(wire);

    const _: () = assert!(ROOM_PAGES * PAGE_SIZE == LARGE + SMALL);
    let places = places.clamp(1, CONNECTIONS);
    let rooms = Memory { slot: STACK_ROOMS, pages: places * ROOM_PAGES, first };
    let rooms = table_in(rooms, rooms.good_place(ROOMS_AT), places, [0u8; LARGE + SMALL]).unwrap();
    static mut STORAGE: [SocketStorage; CONNECTIONS] = [SocketStorage::EMPTY; CONNECTIONS];
    let mut rooms = rooms.iter_mut();
    let time = || Instant::from_micros(CLOCK.now().unwrap_or(0) as i64 / 1000);
    // Others should not be able to guess the numbers of our connections. That makes it harder
    // to interfere, but it does not replace encryption.
    let random = || RANDOMNESS.next().unwrap_or_else(|_| CLOCK.now().unwrap_or(1));
    let mut config = Config::new(HardwareAddress::Ip);
    config.random_seed = random();
    let iface = Interface::new(config, &mut device, time());
    let mut sockets = SocketSet::new(unsafe { &mut *(&raw mut STORAGE) }.as_mut_slice());
    let mut handle = None;
    let handles = core::array::from_fn(|i| {
        if i >= places { return handle.unwrap(); }
        let (receiving, sending) = rooms.next().unwrap().split_at_mut(if listens { SMALL } else { LARGE });
        let mut socket = tcp::Socket::new(tcp::SocketBuffer::new(receiving), tcp::SocketBuffer::new(sending));
        // Notice when the other side has disappeared.
        socket.set_timeout(Some(Duration::from_secs(30)));
        socket.set_keep_alive(Some(Duration::from_secs(10)));
        *handle.insert(sockets.add(socket))
    });
    let mut s = Stack {
        iface, device, sockets, handles, uses: core::array::from_fn(|i| if i < places { Use::Free } else { Use::Absent }), since: [0; CONNECTIONS], count: 0, waiting: (places / 8).max(4), listens, port: rule as u16, host, first_port,
        next_port: random() as u16 % PORTS, wants: None, reply: REPLIES[0], leaving: false, is_open: false,
    };
    let _ = s.configure();
    let mut incoming = REPLIES[1];
    let mut alarm = u64::MAX;
    loop {
        if s.device.0.is_lost() {
            // The gate has forgotten us, and all our connections are gone.
            if s.wants.is_some() { s.answer(Err(NetError::NoNetwork)); }
            exit();
        }
        // Do everything that can be done now.
        loop {
            s.iface.poll(time(), &mut s.device, &mut s.sockets);
            s.tidy_up();
            let Some(answer) = s.wants.and_then(|want| s.go_on(want)) else { break };
            s.answer(answer);
        }
        if s.leaving && s.is_done() {
            exit();
        }
        // When does the library have something to do by itself?
        let now = CLOCK.now().unwrap_or(0);
        if let Some(delay) = s.iface.poll_delay(Instant::from_micros(now as i64 / 1000), &s.sockets) {
            let delay = delay.total_micros() * 1000;
            if delay == 0 {
                continue;
            }
            // An alarm that comes too early does no harm.
            if now + delay < alarm {
                alarm = now + delay;
                let _ = CLOCK.only_alarm(STACK_EVENTS, delay);
            }
        }
        let Ok(message) = STACK_EVENTS.receive_into(Sender(incoming)) else { stop() };
        if message.badge == NEWS && message.value & STACK_LEAVE != 0 {
            s.forget();
            s.leaving = true;
        }
        // Perhaps this was the alarm.
        if message.badge == NEWS { alarm = u64::MAX; }
        if message.badge == NEWS || !message.gift {
            continue;
        }
        if message.value == MEET {
            s.forget();
        } else if s.wants.is_some() {
            // It has another request already.
            let _ = Sender(incoming).try_send(FAILED + NetError::BadRequest as u64);
            let _ = give_up(incoming);
            continue;
        }
        core::mem::swap(&mut incoming, &mut s.reply);
        let _ = BUFFER.take_back(true);
        let result = {
            let mut view = BUFFER.write(BUFFER_AT).unwrap();
            if message.value == REQUEST { s.start(&mut view) } else { Ok(Err(0)) }
        };
        match result {
            Ok(Ok(want)) => s.wants = Some(want),
            Ok(Err(value)) => s.answer(Ok(value)),
            Err(e) => s.answer(Err(e)),
        }
    }
}
