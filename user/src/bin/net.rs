//! The network: the driver of a virtio network card, TCP/IP, and a server that offers
//! connections to all other programs. See `network` in the library for what they can ask.
//!
//! The protocols themselves come from the library smoltcp. As with the disk, the card can
//! access nothing but the pages that we lend it.
//!
//! Each client has a handle, as with the file server, which says what it may do. It stands for
//! a path like `connect/example.com/80` or `listen/80`, or for the beginning of one.
//!
//! We wait at one endpoint for everything: packets, requests, and that some time has passed.
//! After each of these, we look whether something can go on that a client waits for.
#![no_std]
#![no_main]

use core::fmt::Write;
use core::sync::atomic::Ordering::SeqCst;
use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet, SocketStorage};
use smoltcp::phy::{self, DeviceCapabilities, Medium};
use smoltcp::socket::{dhcpv4, dns, tcp};
use smoltcp::time::{Duration, Instant};
use smoltcp::wire::{DnsQueryType, EthernetAddress, IpAddress, IpCidr, Ipv4Address};
use user::network::{NetError, ACCEPT, ADDRESS, CLOSE, CONNECT, DATA_AT, FAILED, LISTEN};
use user::network::{BUFFER_PAGES, COLLECT, MEET, NARROW, RECEIVE_DATA, REQUEST, SEND_DATA, WITHDRAW};
use user::{give_up, println, stop, Randomness, table_of_handles, Gift, GRANT, SEND, TABLE_PAGES, Clock, LiveView, Memory, Receiver, Registers, Sender, Slots};
use user::{Thread, Threads, NEWS, PAGE_SIZE, SLOTS};

// Our slots:
const CARD: Threads = Threads { slot: 1, count: 1 };
const FOR_CARD: Slots = Slots { slot: 2, count: SLOTS as usize };
const MEMORY: u64 = 3;
const REQUESTS: Memory = Memory::page(4);
const ANSWERS: Memory = Memory::page(5);
const REGISTERS: Memory = Memory { slot: 6, pages: 4, first: 0 };
const EVENTS: Receiver = Receiver(7);
const CLOCK: Clock = Clock { server: Sender(8), reply: Receiver(9) };
const FROM_CARD: Memory = Memory { slot: 10, pages: 64, first: 0 };
const TO_CARD: Memory = Memory { slot: 11, pages: 64, first: 0 };
/// While we get ready, nothing else arrives where the clock's answers do.
const RANDOMNESS: Randomness = Randomness { server: Sender(12), reply: Receiver(9) };
const AFTER_TABLES: u64 = 13;
/// From here on, a buffer for each client, and then the memory that is left.
const FIRST_BUFFER: u64 = 16;
/// From here on, slots for the capabilities to answer clients, and one more.
const FIRST_REPLY: u64 = FIRST_BUFFER + CLIENTS as u64 + 2;

const DEVICE_BIT: u64 = 1 << 63;

const CLIENTS: usize = 64;
const CONNECTIONS: usize = 64;
/// So many connections can be waiting for each port until the program accepts them.
const WAITING: usize = 4;
/// For each direction of each connection.
const BUFFER: usize = 64 * 1024;

// ------------------------------------------------------------------ The card

const QUEUE: usize = 64;
const PACKET: usize = 2048;
/// Something for the card that comes before each packet. We need none of it.
const HEADER: usize = 12;

// Where the card sees our pages.
const REQUESTS_AT: u64 = 0x1_0000_0000;
const ANSWERS_AT: u64 = 0x2_0000_0000;
const FROM_CARD_AT: u64 = 0x3_0000_0000;
const TO_CARD_AT: u64 = 0x4_0000_0000;

/// One of the card's two queues, as the virtio standard describes them. Each buffer always
/// has the descriptor with the same number.
struct Queue {
    number: u16,
    /// Where its parts are in both pages, in bytes: descriptors, buffers for the card, and
    /// buffers that the card has finished with.
    descriptors: usize,
    available: usize,
    used: usize,
    /// Where the card sees the buffers, and whether it writes there.
    buffers: u64,
    card_writes: bool,
    /// What we have written to `available`.
    shadow: [u64; 2 + QUEUE / 4],
    given: u16,
    returned: u16,
}

struct Pages {
    registers: Registers,
    requests: LiveView,
    answers: LiveView,
    common: u64,
    notify: u64,
    notify_step: u64,
}

impl Queue {
    fn new(number: u16, buffers: u64, card_writes: bool) -> Queue {
        let n = number as usize;
        Queue {
            number, descriptors: n * 16 * QUEUE, available: 2 * 16 * QUEUE + n * 256,
            used: n * 1024, buffers, card_writes, shadow: [0; 2 + QUEUE / 4], given: 0,
            returned: 0,
        }
    }

    /// Tell the card where this queue is.
    fn set_up(&self, p: &Pages) {
        let (r, c) = (&p.registers, p.common);
        r.write16(c + 22, self.number);
        assert!(r.read16(c + 24) as usize >= QUEUE, "the card has small queues");
        r.write16(c + 24, QUEUE as u16);
        r.write64(c + 32, REQUESTS_AT + self.descriptors as u64);
        r.write64(c + 40, REQUESTS_AT + self.available as u64);
        r.write64(c + 48, ANSWERS_AT + self.used as u64);
        r.write16(c + 28, 1);
    }

    /// Give the card this buffer: to fill it, or to send so many bytes.
    fn give(&mut self, p: &Pages, buffer: usize, length: usize) {
        let place = (self.descriptors + 16 * buffer) / 8;
        p.requests[place].store(self.buffers + (buffer * PACKET) as u64, SeqCst);
        let write = if self.card_writes { 2 << 32 } else { 0 };
        p.requests[place + 1].store(length as u64 | write, SeqCst);
        // The ring has 2 bytes for each buffer, after 4 bytes that say how many there were.
        let at = 4 + 2 * (self.given as usize % QUEUE);
        let shift = at % 8 * 8;
        let word = &mut self.shadow[at / 8];
        *word = *word & !(0xffff << shift) | (buffer as u64) << shift;
        p.requests[self.available / 8 + at / 8].store(*word, SeqCst);
        self.given = self.given.wrapping_add(1);
        self.shadow[0] = self.shadow[0] & !(0xffff << 16) | (self.given as u64) << 16;
        p.requests[self.available / 8].store(self.shadow[0], SeqCst);
        // It says itself where it wants to hear about this queue.
        p.registers.write16(p.common + 22, self.number);
        let step = p.registers.read16(p.common + 30) as u64;
        p.registers.write16(p.notify + step * p.notify_step, self.number);
    }

    /// A buffer that the card has finished with, and how many bytes it has written.
    fn take(&mut self, p: &Pages) -> Option<(usize, usize)> {
        let word = |at: usize| {
            (p.answers[(self.used + at) / 8].load(SeqCst) >> ((self.used + at) % 8 * 8)) as u32
        };
        if (word(0) >> 16) as u16 == self.returned {
            return None;
        }
        let at = 4 + 8 * (self.returned as usize % QUEUE);
        self.returned = self.returned.wrapping_add(1);
        // The card is not to be trusted with these.
        Some((word(at) as usize % QUEUE, (word(at + 4) as usize).min(PACKET)))
    }
}

struct Card {
    pages: Pages,
    receiving: Queue,
    sending: Queue,
    incoming: LiveView,
    outgoing: LiveView,
    /// Which buffers for sending are free: a bit for each.
    free: u64,
    /// The packet that we have received last, and room for the one that we send.
    received: [u8; PACKET],
    to_send: [u8; PACKET],
}

fn lend(card: Thread, memory: Memory, slot: u64, at: u64, write: bool) {
    let gift = if write { memory.lend_to_write() } else { memory.lend_to_read() };
    card.give(gift, slot).unwrap();
    card.map(slot, at, 2 | write as u64).unwrap();
}

impl Card {
    /// Switch the card on. Returns its address too.
    fn new(tables: Memory, common: u64, notify: u64, notify_step: u64, device: u64) -> (Card, [u8; 6]) {
        for page in [REQUESTS, ANSWERS] {
            page.live(0, true).unwrap().iter().for_each(|word| word.store(0, SeqCst));
        }
        let card = CARD.get(0);
        card.equip(FOR_CARD).unwrap();
        card.furnish(tables).unwrap();
        lend(card, REQUESTS, 0, REQUESTS_AT, false);
        lend(card, ANSWERS, 1, ANSWERS_AT, true);
        lend(card, FROM_CARD, 2, FROM_CARD_AT, true);
        lend(card, TO_CARD, 3, TO_CARD_AT, false);

        let r = REGISTERS.registers(0).unwrap();
        r.write8(common + 20, 0);
        while r.read8(common + 20) != 0 {}
        r.write8(common + 20, 1 | 2); // we have seen it, and can drive it
        r.write32(common + 8, 0);
        r.write32(common + 12, 1 << 5); // feature 5: it knows its address
        r.write32(common + 8, 1); // features 32 and 33:
        r.write32(common + 12, 1 | 2); // the current standard, and an IOMMU
        r.write8(common + 20, 1 | 2 | 8);
        assert!(r.read8(common + 20) & 8 != 0, "the card wants something else");
        let address = core::array::from_fn(|i| r.read8(device + i as u64));

        let pages = Pages {
            registers: r, requests: REQUESTS.live(8, true).unwrap(),
            answers: ANSWERS.live(9, false).unwrap(), common, notify, notify_step,
        };
        let (receiving, sending) =
            (Queue::new(0, FROM_CARD_AT, true), Queue::new(1, TO_CARD_AT, false));
        receiving.set_up(&pages);
        sending.set_up(&pages);
        pages.registers.write8(common + 20, 1 | 2 | 4 | 8);
        let mut card = Card {
            pages, receiving, sending, incoming: FROM_CARD.live(16, false).unwrap(),
            outgoing: TO_CARD.live(96, true).unwrap(), free: u64::MAX, received: [0; PACKET],
            to_send: [0; PACKET],
        };
        for buffer in 0..QUEUE {
            card.receiving.give(&card.pages, buffer, PACKET);
        }
        (card, address)
    }
}

/// A packet that has arrived.
struct Received<'a>(&'a [u8]);

impl phy::RxToken for Received<'_> {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(self.0)
    }
}

/// The right to send one packet.
struct Sending<'a> {
    pages: &'a Pages,
    queue: &'a mut Queue,
    outgoing: &'a LiveView,
    free: &'a mut u64,
    packet: &'a mut [u8; PACKET],
}

impl phy::TxToken for Sending<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, length: usize, f: F) -> R {
        self.packet[..HEADER].fill(0);
        let all = HEADER + length;
        let result = f(&mut self.packet[HEADER..all]);
        let buffer = self.free.trailing_zeros() as usize;
        *self.free &= !(1 << buffer);
        let place = buffer * PACKET / 8;
        for (word, bytes) in self.outgoing[place..].iter().zip(self.packet[..all.next_multiple_of(8)].chunks_exact(8)) {
            word.store(u64::from_le_bytes(bytes.try_into().unwrap()), SeqCst);
        }
        self.queue.give(self.pages, buffer, all);
        result
    }
}

impl phy::Device for Card {
    type RxToken<'a> = Received<'a>;
    type TxToken<'a> = Sending<'a>;

    fn receive(&mut self, now: Instant) -> Option<(Received<'_>, Sending<'_>)> {
        // An answer may be necessary, so there has to be room for one.
        self.transmit(now)?;
        let (buffer, length) = self.receiving.take(&self.pages)?;
        let place = buffer * PACKET / 8;
        for (bytes, word) in self.received.chunks_exact_mut(8).zip(self.incoming[place..].iter()).take(length.div_ceil(8)) {
            bytes.copy_from_slice(&word.load(SeqCst).to_le_bytes());
        }
        self.receiving.give(&self.pages, buffer, PACKET);
        let Card { pages, sending, outgoing, free, received, to_send, .. } = self;
        let packet = &received[HEADER.min(length)..length];
        Some((Received(packet), Sending { pages, queue: sending, outgoing, free, packet: to_send }))
    }

    fn transmit(&mut self, _: Instant) -> Option<Sending<'_>> {
        while let Some((buffer, _)) = self.sending.take(&self.pages) {
            self.free |= 1 << buffer;
        }
        if self.free == 0 {
            return None;
        }
        let Card { pages, sending, outgoing, free, to_send, .. } = self;
        Some(Sending { pages, queue: sending, outgoing, free, packet: to_send })
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut c = DeviceCapabilities::default();
        c.medium = Medium::Ethernet;
        c.max_transmission_unit = 1514;
        c
    }
}

// --------------------------------------------------------------- Connections

#[derive(Clone, Copy, PartialEq)]
enum Use {
    Free,
    /// A connection of this client.
    Connection(usize),
    /// This client listens on this port, but does not know this connection yet.
    Listening(usize, u16),
    /// Nobody needs it any more, but the other side may not know that yet.
    Closing,
}

struct Client {
    /// Its handle: the place in the table. `None` if nobody uses this.
    handle: Option<usize>,
    /// The number of the handle that it has just made.
    made: Option<u64>,
    buffer: Memory,
    reply: u64,
    /// What it is waiting for.
    wants: Option<Want>,
}

#[derive(Clone, Copy)]
enum Want {
    /// The address of a host, to connect to this port.
    Name(dns::QueryHandle, u16),
    Connection(usize),
    Accept(u16),
    /// Its buffer has so many bytes.
    Send(usize, usize),
    /// There is room for so many.
    Receive(usize, usize),
}

type Answer = Result<usize, NetError>;

struct Network {
    table: handles::Table,
    sockets: SocketSet<'static>,
    handles: [SocketHandle; CONNECTIONS],
    uses: [Use; CONNECTIONS],
    dns: SocketHandle,
    dhcp: SocketHandle,
    clients: [Client; CLIENTS],
    next_port: u16,
}

/// Where we map the buffers of clients, as page numbers, one at a time.
const CLIENT_AT: usize = 0x1000;
const TABLE_AT: usize = 0x1800;
const SOCKETS_AT: usize = 0x2000;

impl Network {
    fn tcp(&mut self, i: usize) -> &mut tcp::Socket<'static> {
        self.sockets.get_mut(self.handles[i])
    }

    fn free_socket(&self) -> Option<usize> {
        self.uses.iter().position(|u| *u == Use::Free)
    }

    /// Connection `i`, if it belongs to this client.
    fn check(&self, client: usize, i: usize) -> Result<usize, NetError> {
        match self.uses.get(i) {
            Some(Use::Connection(c)) if *c == client => Ok(i),
            _ => Err(NetError::BadRequest),
        }
    }

    fn connect(&mut self, iface: &mut Interface, client: usize, to: IpAddress, port: u16)
        -> Result<Want, NetError>
    {
        let i = self.free_socket().ok_or(NetError::TooMany)?;
        // The numbers from here on are for this purpose.
        self.next_port = if self.next_port >= 65000 { 49152 } else { self.next_port + 1 };
        let ours = self.next_port;
        let socket = self.sockets.get_mut::<tcp::Socket>(self.handles[i]);
        socket.connect(iface.context(), (to, port), ours).map_err(|_| NetError::Unreachable)?;
        self.uses[i] = Use::Connection(client);
        Ok(Want::Connection(i))
    }

    fn listen_once(&mut self, client: usize, port: u16) -> Result<(), NetError> {
        let i = self.free_socket().ok_or(NetError::TooMany)?;
        self.tcp(i).listen(port).map_err(|_| NetError::BadRequest)?;
        self.uses[i] = Use::Listening(client, port);
        Ok(())
    }

    fn close(&mut self, i: usize) {
        self.tcp(i).close();
        self.uses[i] = Use::Closing;
    }

    /// Close everything that this client has.
    fn forget(&mut self, client: usize) {
        if let Some(Want::Name(query, _)) = self.clients[client].wants {
            self.sockets.get_mut::<dns::Socket>(self.dns).cancel_query(query);
        }
        if self.clients[client].wants.take().is_some() {
            let _ = give_up(self.clients[client].reply);
        }
        for i in 0..CONNECTIONS {
            match self.uses[i] {
                Use::Connection(c) if c == client => self.close(i),
                Use::Listening(c, _) if c == client => {
                    self.tcp(i).abort();
                    self.uses[i] = Use::Closing;
                }
                _ => {}
            }
        }
    }

    /// May this client do that? The rest of the path is a host and a port, or only a port.
    fn is_allowed(&self, client: usize, kind: &str, host: &str, port: u16) -> bool {
        let mut path = Path { bytes: [0; 300], length: 0 };
        let ok = if host == "" { write!(path, "{kind}/{port}") } else { write!(path, "{kind}/{host}/{port}") };
        let Some(handle) = self.clients[client].handle.filter(|_| ok.is_ok()) else { return false };
        // Names of hosts mean the same in large and small letters.
        path.bytes.make_ascii_lowercase();
        !host.contains('/') && self.table.allows(handle, &path.bytes[..path.length])
    }

    fn withdraw(&mut self, by: usize, badge: u64) -> Result<(), NetError> {
        let mut gone = [false; handles::SIZE];
        let place = self.table.find(badge).ok_or(NetError::NotAllowed)?;
        if !self.table.withdraw(by, place, &mut gone) {
            return Err(NetError::NotAllowed);
        }
        for client in 0..CLIENTS {
            if self.clients[client].handle.is_some_and(|h| gone[h]) {
                self.forget(client);
                self.clients[client].handle = None;
                self.clients[client].buffer.take_back(true).unwrap();
            }
        }
        Ok(())
    }

    /// Whoever has this handle meets us, perhaps not for the first time.
    fn meet(&mut self, handle: usize) -> Option<usize> {
        let client = self.clients.iter().position(|c| c.handle == Some(handle))
            .or_else(|| self.clients.iter().position(|c| c.handle.is_none()))?;
        self.forget(client);
        self.clients[client].handle = Some(handle);
        self.clients[client].made = None;
        Some(client)
    }

    /// Start with what this client wants: either there is an answer at once, or something to
    /// wait for.
    fn start(&mut self, iface: &mut Interface, client: usize, buffer: &mut [u8]) -> Result<Result<Want, usize>, NetError> {
        let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
        let (what, a, b) = (word(0), word(1) as usize, word(2) as usize);
        let port = if a <= 0xffff { a as u16 } else { 0 };
        match what {
            CONNECT => {
                let name = buffer[DATA_AT..].get(..b).and_then(|n| core::str::from_utf8(n).ok());
                let name = name.filter(|n| port != 0 && *n != "").ok_or(NetError::BadRequest)?;
                if !self.is_allowed(client, "connect", name, port) {
                    return Err(NetError::NotAllowed);
                }
                if iface.ipv4_addr().is_none() {
                    return Err(NetError::NoNetwork);
                }
                if let Ok(address) = name.parse::<Ipv4Address>() {
                    return self.connect(iface, client, address.into(), port).map(Ok);
                }
                let dns = self.sockets.get_mut::<dns::Socket>(self.dns);
                match dns.start_query(iface.context(), name, DnsQueryType::A) {
                    Ok(query) => Ok(Ok(Want::Name(query, port))),
                    Err(dns::StartQueryError::NoFreeSlot) => Err(NetError::TooMany),
                    Err(_) => Err(NetError::UnknownHost),
                }
            }
            LISTEN => {
                if !self.is_allowed(client, "listen", "", port) {
                    return Err(NetError::NotAllowed);
                }
                let taken = |u: &Use| matches!(u, Use::Listening(_, p) if *p == port);
                if port == 0 || self.uses.iter().any(taken) {
                    return Err(NetError::BadRequest);
                }
                (0..WAITING).try_for_each(|_| self.listen_once(client, port))?;
                Ok(Err(0))
            }
            ACCEPT => Ok(Ok(Want::Accept(port))),
            SEND_DATA if b <= buffer.len() - DATA_AT => {
                Ok(Ok(Want::Send(self.check(client, a)?, b)))
            }
            RECEIVE_DATA => Ok(Ok(Want::Receive(self.check(client, a)?, b.min(buffer.len())))),
            CLOSE => {
                let i = self.check(client, a)?;
                self.close(i);
                Ok(Err(0))
            }
            NARROW => {
                let path = buffer[DATA_AT..].get(..b).ok_or(NetError::BadRequest)?;
                let handle = self.clients[client].handle.ok_or(NetError::NotAllowed)?;
                let badge = self.table.derive(handle, path, true, true).ok_or(NetError::TooMany)?;
                self.clients[client].made = Some(badge);
                Ok(Err(badge as usize))
            }
            WITHDRAW => {
                let handle = self.clients[client].handle.ok_or(NetError::NotAllowed)?;
                self.withdraw(handle, a as u64).map(|_| Err(0))
            }
            ADDRESS => {
                let address = iface.ipv4_addr().ok_or(NetError::NoNetwork)?;
                buffer[..4].copy_from_slice(&address.octets());
                Ok(Err(4))
            }
            _ => Err(NetError::BadRequest),
        }
    }

    /// Can we answer this client now?
    fn go_on(&mut self, iface: &mut Interface, client: usize, want: Want) -> Option<Answer> {
        // Its buffer is ours until we answer.
        let view = |s: &Self| s.clients[client].buffer.write(CLIENT_AT).unwrap();
        match want {
            Want::Name(query, port) => {
                let dns = self.sockets.get_mut::<dns::Socket>(self.dns);
                match dns.get_query_result(query) {
                    Err(dns::GetQueryResultError::Pending) => None,
                    Ok(addresses) if !addresses.is_empty() => {
                        match self.connect(iface, client, addresses[0], port) {
                            Ok(next) => {
                                self.clients[client].wants = Some(next);
                                None
                            }
                            Err(e) => Some(Err(e)),
                        }
                    }
                    _ => Some(Err(NetError::UnknownHost)),
                }
            }
            Want::Connection(i) => match self.tcp(i).state() {
                tcp::State::SynSent => None,
                tcp::State::Closed => {
                    self.uses[i] = Use::Closing;
                    Some(Err(NetError::Unreachable))
                }
                _ => Some(Ok(i)),
            },
            Want::Accept(port) => {
                let i = (0..CONNECTIONS).find(|i| {
                    self.uses[*i] == Use::Listening(client, port) && !matches!(
                        self.sockets.get::<tcp::Socket>(self.handles[*i]).state(),
                        tcp::State::Listen | tcp::State::SynReceived)
                })?;
                self.uses[i] = Use::Connection(client);
                // Another one takes its place. If there is none left, then fewer wait.
                let _ = self.listen_once(client, port);
                Some(Ok(i))
            }
            Want::Send(i, length) => {
                let socket = self.sockets.get_mut::<tcp::Socket>(self.handles[i]);
                if !socket.may_send() {
                    return Some(Err(NetError::Closed));
                }
                if !socket.can_send() && length > 0 {
                    return None;
                }
                let view = self.clients[client].buffer.write(CLIENT_AT).unwrap();
                Some(socket.send_slice(&view[DATA_AT..][..length]).map_err(|_| NetError::Closed))
            }
            Want::Receive(i, length) => {
                if self.tcp(i).can_recv() {
                    let mut view = view(self);
                    let result = self.tcp(i).recv_slice(&mut view[..length]);
                    return Some(result.map_err(|_| NetError::Closed));
                }
                // No more will come, once the other side has closed.
                if self.tcp(i).may_recv() { None } else { Some(Ok(0)) }
            }
        }
    }

    fn answer(&mut self, client: usize, answer: Answer) {
        let c = &mut self.clients[client];
        c.wants = None;
        let value = answer.map_or_else(|e| FAILED + e as u64, |n| n as u64);
        let _ = Sender(c.reply).try_send_with(value, c.buffer.lend_to_write());
        let _ = give_up(c.reply);
    }

    /// Look at everything that somebody waits for. Returns whether something has happened.
    fn go_on_with_all(&mut self, iface: &mut Interface) -> bool {
        let mut progress = false;
        for client in 0..CLIENTS {
            if let Some(want) = self.clients[client].wants {
                if let Some(answer) = self.go_on(iface, client, want) {
                    self.answer(client, answer);
                    progress = true;
                }
            }
        }
        for i in 0..CONNECTIONS {
            if self.uses[i] == Use::Closing && !self.tcp(i).is_open() {
                self.uses[i] = Use::Free;
            }
            // Somebody gave up before the program has accepted it.
            if let Use::Listening(_, port) = self.uses[i] {
                if !self.tcp(i).is_open() {
                    let _ = self.tcp(i).listen(port);
                }
            }
        }
        progress
    }

    /// Learn our address from the network.
    fn configure(&mut self, iface: &mut Interface) {
        match self.sockets.get_mut::<dhcpv4::Socket>(self.dhcp).poll() {
            Some(dhcpv4::Event::Configured(c)) => {
                iface.update_ip_addrs(|a| {
                    a.clear();
                    let _ = a.push(IpCidr::Ipv4(c.address));
                });
                iface.routes_mut().remove_default_ipv4_route();
                if let Some(router) = c.router {
                    let _ = iface.routes_mut().add_default_ipv4_route(router);
                }
                let mut servers = [IpAddress::Ipv4(Ipv4Address::UNSPECIFIED); 1];
                let n = c.dns_servers.len().min(1);
                for (place, server) in servers.iter_mut().zip(c.dns_servers.iter()) {
                    *place = (*server).into();
                }
                self.sockets.get_mut::<dns::Socket>(self.dns).update_servers(&servers[..n]);
            }
            Some(dhcpv4::Event::Deconfigured) => iface.update_ip_addrs(|a| a.clear()),
            None => {}
        }
    }
}

/// Text that we put together.
struct Path {
    bytes: [u8; 300],
    length: usize,
}

impl Write for Path {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let place = self.bytes.get_mut(self.length..self.length + s.len()).ok_or(core::fmt::Error)?;
        place.copy_from_slice(s.as_bytes());
        self.length += s.len();
        Ok(())
    }
}

/// Without a card, all we can do is to say so.
fn serve_without_card() -> ! {
    let mut next = EVENTS.receive_into(Sender(FIRST_REPLY));
    while let Ok(_) = next {
        next = EVENTS.answer(Sender(FIRST_REPLY), FAILED + NetError::NoNetwork as u64, Sender(FIRST_REPLY));
    }
    stop()
}

#[no_mangle]
extern "C" fn main(is_there: u64, common: u64, notify: u64, notify_step: u64, device: u64,
    first: usize, reason: u64) -> ! {
    if is_there == 0 {
        serve_without_card();
    }
    // Divide our memory: page tables for the card, buffers for clients, and for connections.
    let (tables, mut rest) = Memory { slot: MEMORY, pages: 4096, first }.split(16, AFTER_TABLES).unwrap();
    let clients = core::array::from_fn(|i| {
        let (buffer, others) = rest.split(BUFFER_PAGES, FIRST_BUFFER + i as u64).unwrap();
        rest = others;
        Client { handle: None, made: None, buffer, reply: FIRST_REPLY + i as u64, wants: None }
    });
    let after = FIRST_BUFFER + CLIENTS as u64;
    let (table, rest) = rest.split(TABLE_PAGES, after).unwrap();
    let table = table_of_handles(table, TABLE_AT).unwrap();
    let (memory, _) = rest.split(2 * CONNECTIONS * BUFFER / PAGE_SIZE, after + 1).unwrap();
    let mut view = memory.write(memory.good_place(SOCKETS_AT)).unwrap();
    let buffers: &'static mut [u8] =
        unsafe { core::slice::from_raw_parts_mut(view.as_mut_ptr(), view.len()) };
    core::mem::forget(view);

    static mut CARD_STATE: Option<Card> = None;
    static mut STORAGE: [SocketStorage; CONNECTIONS + 2] = [SocketStorage::EMPTY; CONNECTIONS + 2];
    static mut QUERIES: [Option<dns::DnsQuery>; 8] = [const { None }; 8];
    static mut NETWORK: Option<Network> = None;
    let (card, address) = Card::new(tables, common, notify, notify_step, device);
    let card = unsafe { (*(&raw mut CARD_STATE)).insert(card) };

    let time = || Instant::from_micros(CLOCK.now().unwrap_or(0) as i64 / 1000);
    let mut config = Config::new(EthernetAddress(address).into());
    // Others should not be able to guess the numbers of our connections. That makes it harder
    // to interfere, but it does not replace encryption.
    let random = || RANDOMNESS.next().unwrap_or_else(|_| {
        println!("no source of random numbers: others may guess the numbers of our connections");
        CLOCK.now().unwrap_or(1)
    });
    config.random_seed = random();
    let mut iface = Interface::new(config, card, time());

    let mut sockets = SocketSet::new(unsafe { &mut *(&raw mut STORAGE) }.as_mut_slice());
    let dns = dns::Socket::new(&[], unsafe { &mut *(&raw mut QUERIES) }.as_mut_slice());
    let (dns, dhcp) = (sockets.add(dns), sockets.add(dhcpv4::Socket::new()));
    let mut parts = buffers.chunks_exact_mut(BUFFER);
    let handles = core::array::from_fn(|_| {
        let mut buffer = || tcp::SocketBuffer::new(parts.next().unwrap());
        let mut socket = tcp::Socket::new(buffer(), buffer());
        // Notice when the other side has disappeared.
        socket.set_timeout(Some(Duration::from_secs(30)));
        socket.set_keep_alive(Some(Duration::from_secs(10)));
        sockets.add(socket)
    });
    let net = unsafe {
        (*(&raw mut NETWORK)).insert(Network {
            table, sockets, handles, uses: [Use::Free; CONNECTIONS], dns, dhcp, clients,
            next_port: 49152 + (random() % 10000) as u16,
        })
    };

    // Where the next capability to answer goes. With one more slot than there are clients,
    // there is always a free one.
    let mut incoming = FIRST_REPLY + CLIENTS as u64;
    let mut alarm = u64::MAX;
    loop {
        // Do everything that can be done now.
        loop {
            iface.poll(time(), card, &mut net.sockets);
            net.configure(&mut iface);
            if !net.go_on_with_all(&mut iface) {
                break;
            }
        }
        // When does the network have something to do by itself?
        let now = CLOCK.now().unwrap_or(0);
        if alarm <= now {
            alarm = u64::MAX;
        }
        if let Some(delay) = iface.poll_delay(Instant::from_micros(now as i64 / 1000), &net.sockets) {
            let delay = delay.total_micros() * 1000;
            if delay == 0 {
                continue;
            }
            if now + delay < alarm {
                // A later alarm that is still set does no harm.
                alarm = now + delay;
                let _ = CLOCK.alarm(EVENTS, delay);
            }
        }

        let Ok(message) = EVENTS.receive_into(Sender(incoming)) else { stop() };
        if message.badge == NEWS {
            if message.value & DEVICE_BIT != 0 {
                // Reading this register makes the card stop interrupting.
                card.pages.registers.read8(reason);
                let _ = EVENTS.acknowledge();
            }
            continue;
        }
        if !message.gift {
            continue;
        }
        let refuse = |e: NetError| {
            let _ = Sender(incoming).try_send(FAILED + e as u64);
            let _ = give_up(incoming);
        };
        let Some(handle) = net.table.find(message.badge) else {
            refuse(NetError::NotAllowed);
            continue;
        };
        let known = if message.value == MEET {
            net.meet(handle)
        } else {
            net.clients.iter().position(|c| c.handle == Some(handle))
        };
        let Some(client) = known else {
            refuse(NetError::TooMany);
            continue;
        };
        if net.clients[client].wants.is_some() {
            // It has another request already.
            refuse(NetError::BadRequest);
            continue;
        }
        if message.value == COLLECT {
            // Whoever gets this may pass it on.
            match net.clients[client].made.take() {
                Some(badge) => {
                    let gift = Gift { slot: EVENTS.0, rights: SEND | GRANT };
                    let _ = Sender(incoming).try_send_with_badge(0, gift, badge);
                    let _ = give_up(incoming);
                }
                None => refuse(NetError::BadRequest),
            }
            continue;
        }
        core::mem::swap(&mut incoming, &mut net.clients[client].reply);
        let buffer = net.clients[client].buffer;
        buffer.take_back(true).unwrap();
        let result = {
            let mut view = buffer.write(CLIENT_AT).unwrap();
            match message.value {
                REQUEST => net.start(&mut iface, client, &mut view),
                _ => {
                    // A new client must not see what an older one left there.
                    view.fill(0);
                    Ok(Err(0))
                }
            }
        };
        match result {
            Ok(Ok(want)) => net.clients[client].wants = Some(want),
            Ok(Err(value)) => net.answer(client, Ok(value)),
            Err(e) => net.answer(client, Err(e)),
        }
    }
}
