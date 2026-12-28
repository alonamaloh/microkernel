//! The gate: the only program that can use the network card. It looks at every packet. One may only leave if
//! the rule of its sender allows that, and what arrives goes only to whom it is for. So nobody else needs
//! to be trusted: not TCP/IP by others, nor the programs that use it. See gate/DESIGN.md.
//!
//! The verified library `gate` decides all of that. Only the card is left for us, as well as memory and messages.
//! As with the disk, the card can access nothing but the pages that we lend it.
#![no_std]
#![no_main]

use core::sync::atomic::Ordering::{Acquire, Release, SeqCst};
use gate::neighbours::{Neighbours, LENGTH};
use gate::{Gate, Reply, Rule, CLIENTS, HARDWARE, LAUNCHER, REFUSED};
use user::gate::{copy_from, copy_to, FORGOTTEN, IN_PAGES, LARGEST, OUT_PAGES, PLACE, PLACES};
use user::{give_up, restart, stop, Gift, LiveView, Memory, Receiver, Registers, Sender, Slots};
use user::{Thread, Threads, GRANT, NEWS, SEND, SLOTS};

// Our slots:
const CARD: Threads = Threads { slot: 1, count: 1 };
const FOR_CARD: Slots = Slots { slot: 2, count: SLOTS as usize };
/// Page tables for the card.
const TABLES: u64 = 3;
const REQUESTS: Memory = Memory::page(4);
const ANSWERS: Memory = Memory::page(5);
const REGISTERS: Memory = Memory { slot: 6, pages: 4, first: 0 };
const EVENTS: Receiver = Receiver(7);
/// This is for sharing with clients.
const SHARED: u64 = 8;
const FROM_CARD: Memory = Memory { slot: 10, pages: 64, first: 0 };
const TO_CARD: Memory = Memory { slot: 11, pages: 64, first: 0 };
/// From here on, two pieces of memory for each client, a capability for waking it, and one more slot.
const FIRST_MEMORY: u64 = 16;
const FIRST_WAKE: u64 = FIRST_MEMORY + 2 * CLIENTS as u64 + 1;

/// Where we map the memory of clients, as page numbers.
const CLIENTS_AT: usize = 0x1000;
const PAGES_EACH: usize = IN_PAGES + OUT_PAGES;

const DEVICE_BIT: u64 = 1 << 63;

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
}

fn lend(card: Thread, memory: Memory, slot: u64, at: u64, write: bool) {
    let gift = if write { memory.lend_to_write() } else { memory.lend_to_read() };
    card.give(gift, slot).unwrap();
    card.map(slot, at, 2 | write as u64).unwrap();
}

impl Card {
    /// Switch the card on. Returns its address too.
    fn new(tables: Memory, common: u64, notify: u64, notify_step: u64, device: u64) -> (Card, [u8; 6]) {
        let r = REGISTERS.registers(0).unwrap();
        // Whatever it is doing, it stops now.
        r.write8(common + 20, 0);
        while r.read8(common + 20) != 0 {}
        for memory in [REQUESTS, ANSWERS, FROM_CARD, TO_CARD] { memory.take_back(true).unwrap(); }
        for page in [REQUESTS, ANSWERS] {
            page.live(8, true).unwrap().iter().for_each(|word| word.store(0, SeqCst));
        }
        let card = CARD.get(0);
        // It keeps its address space, also after a restart.
        if !restart::has_happened() {
            card.equip(FOR_CARD).unwrap();
            card.furnish(tables).unwrap();
        }
        lend(card, REQUESTS, 0, REQUESTS_AT, false);
        lend(card, ANSWERS, 1, ANSWERS_AT, true);
        lend(card, FROM_CARD, 2, FROM_CARD_AT, true);
        lend(card, TO_CARD, 3, TO_CARD_AT, false);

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
            outgoing: TO_CARD.live(96, true).unwrap(), free: u64::MAX,
        };
        for buffer in 0..QUEUE {
            card.receiving.give(&card.pages, buffer, PACKET);
        }
        (card, address)
    }

    /// The next packet that has arrived, with the header of Ethernet. Returns its length.
    fn receive(&mut self, to: &mut [u8; PACKET]) -> Option<usize> {
        let (buffer, length) = self.receiving.take(&self.pages)?;
        let length = length.saturating_sub(HEADER);
        // The header has 12 bytes, so the packet begins in the middle of a word.
        let place = buffer * PACKET / 8;
        let word = |i: usize| self.incoming[place + i].load(SeqCst).to_le_bytes();
        for i in 0..length.div_ceil(8) {
            let end = (8 * i + 8).min(length);
            let (a, b) = (word(i + 1), if i + 2 < PACKET / 8 { word(i + 2) } else { [0; 8] });
            let both = [a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3]];
            to[8 * i..end].copy_from_slice(&both[..end - 8 * i]);
        }
        self.receiving.give(&self.pages, buffer, PACKET);
        Some(length)
    }

    /// Send this packet. If all buffers are in use, then it is lost.
    fn send(&mut self, header: &[u8; 14], packet: &[u8]) {
        while let Some((buffer, _)) = self.sending.take(&self.pages) {
            self.free |= 1 << buffer;
        }
        let all = HEADER + header.len() + packet.len();
        if self.free == 0 || all > PACKET {
            return;
        }
        let buffer = self.free.trailing_zeros() as usize;
        self.free &= !(1 << buffer);
        let mut bytes = [0; PACKET];
        bytes[HEADER..][..14].copy_from_slice(header);
        bytes[HEADER + 14..all].copy_from_slice(packet);
        for (word, bytes) in self.outgoing[buffer * PACKET / 8..].iter().zip(bytes[..all.next_multiple_of(8)].chunks_exact(8)) {
            word.store(u64::from_le_bytes(bytes.try_into().unwrap()), SeqCst);
        }
        self.sending.give(&self.pages, buffer, all);
    }
}

// ------------------------------------------------------------------- Clients

/// What we share with a client.
struct Shared {
    incoming: Memory,
    outgoing: Memory,
    /// We write here all the time. The other is only there while the client has it.
    to_client: LiveView,
    from_client: Option<LiveView>,
    /// How many packets it has got.
    count: u64,
    /// Our slot with the capability to wake it, and whether it is there.
    wake: u64,
    can_wake: bool,
    has_news: bool,
}

impl Shared {
    /// For somebody new: nothing of anybody else may be left.
    fn clear(&mut self) {
        self.from_client = None;
        let _ = self.incoming.take_back(true);
        let _ = self.outgoing.take_back(true);
        self.to_client.iter().for_each(|word| word.store(0, SeqCst));
        if let Ok(view) = self.outgoing.live(place_of(CLIENTS), true) {
            view.iter().for_each(|word| word.store(0, SeqCst));
        }
        if core::mem::take(&mut self.can_wake) {
            let _ = give_up(self.wake);
        }
        (self.count, self.has_news) = (0, false);
    }

    /// If it does not take its packets in time, then they are lost.
    fn give(&mut self, packet: &[u8]) {
        let taken = self.from_client.as_ref().map_or(0, |v| v[0].load(Acquire));
        // The client can write anything there. It only hurts itself.
        if packet.len() > LARGEST || self.count.wrapping_sub(taken) >= PLACES as u64 {
            return;
        }
        let first = (1 + self.count as usize % PLACES) * PLACE / 8;
        copy_to(&self.to_client, first + 1, packet);
        self.to_client[first].store(packet.len() as u64, Release);
        self.count += 1;
        self.to_client[0].store(self.count, Release);
        self.has_news = true;
    }
}

fn place_of(client: usize) -> usize { CLIENTS_AT + client * PAGES_EACH }

/// A packet that has to wait until we know the hardware address of the next computer. If another one comes, then
/// this one is lost. That is allowed: whoever needs it sends it again.
struct Waiting {
    stop: u32,
    packet: [u8; LARGEST],
    length: usize,
}

struct Network {
    gate: &'static mut Gate,
    neighbours: Neighbours,
    card: Card,
    shared: [Shared; CLIENTS],
    waiting: Waiting,
}

fn number(b: &[u8]) -> u32 { u32::from_be_bytes(b[..4].try_into().unwrap()) }

impl Network {
    fn send(&mut self, hardware: [u8; 6], packet: &[u8]) {
        let mut header = [0; 14];
        header[..6].copy_from_slice(&hardware);
        header[6..12].copy_from_slice(&self.neighbours.hardware);
        header[12] = 8; // IP
        self.card.send(&header, packet);
    }

    fn send_whole(&mut self, packet: &[u8; LENGTH]) { self.card.send(packet[..14].try_into().unwrap(), &packet[14..]); }

    /// Client `i` wants to send a packet, which the verified code has not seen yet.
    fn leaves(&mut self, i: usize, length: usize) -> u64 {
        let Some(view) = self.shared[i].from_client.as_ref().filter(|_| length <= LARGEST) else { return REFUSED };
        // Copy it first: the client could still change it after we have looked at it.
        let mut packet = [0; LARGEST];
        copy_from(view, 1, &mut packet[..length]);
        let packet = &packet[..length];
        if !self.gate.leaves(i, packet) {
            return REFUSED;
        }
        let stop = match number(&packet[16..]) { 0xffff_ffff => 0xffff_ffff, to => self.neighbours.first_stop(to) };
        match self.neighbours.find(stop) {
            Some(hardware) => self.send(hardware, packet),
            None if stop != 0 => {
                self.waiting.packet[..length].copy_from_slice(packet);
                (self.waiting.stop, self.waiting.length) = (stop, length);
                let question = self.neighbours.question(stop);
                self.send_whole(&question);
            }
            None => {}
        }
        0
    }

    /// Something has come from the network.
    fn arrives(&mut self, frame: &[u8]) {
        if frame.len() < 34 {
            return;
        }
        if frame[12..14] == [8, 0] {
            // Short packets are followed by zeros, which do not belong to them.
            let length = u16::from_be_bytes([frame[16], frame[17]]) as usize;
            let Some(packet) = frame[14..].get(..length) else { return };
            if let Some(i) = self.gate.arrives(packet) {
                self.shared[i].give(packet);
            }
            return;
        }
        if let Some(answer) = self.neighbours.hear(frame) {
            self.send_whole(&answer);
        }
        if self.waiting.length > 0 {
            if let Some(hardware) = self.neighbours.find(self.waiting.stop) {
                let (packet, length) = (self.waiting.packet, core::mem::take(&mut self.waiting.length));
                self.send(hardware, &packet[..length]);
            }
        }
    }

    fn empty_card(&mut self) {
        let mut frame = [0; PACKET];
        while let Some(length) = self.card.receive(&mut frame) {
            self.arrives(&frame[..length]);
        }
        for s in &mut self.shared {
            if core::mem::take(&mut s.has_news) && s.can_wake {
                let _ = Sender(s.wake).signal();
            }
        }
    }

    /// Our answer to a request, and perhaps what comes with it, and with which badge.
    fn serve(&mut self, badge: u64, message: u64, gift: &mut u64) -> (u64, Option<Gift>, Option<u64>) {
        if message >> 56 == HARDWARE {
            let h = self.neighbours.hardware;
            return (u64::from_be_bytes([0, 0, h[0], h[1], h[2], h[3], h[4], h[5]]), None, None);
        }
        let value = match self.gate.serve(badge, message) {
            Reply::Number(n) => n,
            Reply::New(badge) => {
                // Nobody may ever get this number again, also after a restart.
                restart::keep(0, badge);
                if let Some(i) = self.gate.find(badge) {
                    self.shared[i].clear();
                }
                return (badge, Some(Gift { slot: EVENTS.0, rights: SEND | GRANT }), Some(badge));
            }
            Reply::In(i) => {
                // It meets us, perhaps again: one of us could have started again. (Only `names` can go on after that, as it
                // has the first number.)
                self.shared[i].clear();
                return (0, Some(self.shared[i].incoming.lend_to_read()), None);
            }
            Reply::Out(i) => return (0, Some(self.shared[i].outgoing.lend_to_write()), None),
            Reply::Wake(i) => {
                // It stays there, so the next one needs another slot.
                let s = &mut self.shared[i];
                if s.can_wake {
                    let _ = give_up(s.wake);
                }
                core::mem::swap(&mut s.wake, gift);
                s.can_wake = true;
                // By now, it has the other memory too.
                s.from_client = s.outgoing.live(place_of(i) + IN_PAGES, false).ok();
                0
            }
            Reply::Packet(i, length) => self.leaves(i, length),
            Reply::Gone(i) => {
                self.shared[i].clear();
                0
            }
            Reply::Near(address, prefix) => {
                let router = self.neighbours.router;
                self.neighbours.configure(address, prefix, router);
                0
            }
            Reply::Router(router) => {
                let (address, prefix) = (self.neighbours.address, self.neighbours.prefix);
                self.neighbours.configure(address, prefix, router);
                0
            }
        };
        (value, None, None)
    }
}

/// Without a card, all we can do is to say so.
fn serve_without_card() -> ! {
    let incoming = Sender(FIRST_WAKE - 1);
    let mut next = EVENTS.receive_into(incoming);
    while let Ok(_) = next {
        next = EVENTS.answer(incoming, REFUSED, incoming);
    }
    stop()
}

#[no_mangle]
extern "C" fn main(is_there: u64, common: u64, notify: u64, notify_step: u64, device: u64,
    _: usize, reason: u64) -> ! {
    if is_there == 0 {
        serve_without_card();
    }
    let (card, hardware) = Card::new(Memory { slot: TABLES, pages: 16, first: 0 }, common, notify, notify_step, device);
    let mut rest = Memory { slot: SHARED, pages: CLIENTS * PAGES_EACH, first: 0 };
    let mut cut = |pages: usize, slot: u64| {
        // The last piece needs no cut.
        if rest.pages == pages {
            return rest;
        }
        let (piece, others) = rest.split_once(pages, slot).unwrap();
        rest = others;
        piece
    };
    let shared = core::array::from_fn(|i| {
        let incoming = cut(IN_PAGES, FIRST_MEMORY + 2 * i as u64);
        let outgoing = cut(OUT_PAGES, FIRST_MEMORY + 2 * i as u64 + 1);
        Shared {
            incoming, outgoing, to_client: incoming.live(place_of(i), true).unwrap(), from_client: None, count: 0,
            wake: FIRST_WAKE + i as u64, can_wake: false, has_news: false,
        }
    });
    if restart::has_happened() {
        // Everybody has to know that we have forgotten them.
        shared.iter().for_each(|s: &Shared| s.to_client[0].store(FORGOTTEN, SeqCst));
        for slot in FIRST_WAKE - 1..FIRST_WAKE + CLIENTS as u64 {
            let _ = Sender(slot).signal();
            let _ = give_up(slot);
        }
    }
    // Perhaps the card had just interrupted us. It cannot do that again before we say so.
    if restart::has_happened() {
        card.pages.registers.read8(reason);
        let _ = EVENTS.acknowledge();
    }
    // This is too large for our stack.
    static mut GATE: Gate = Gate::new();
    static mut NETWORK: Option<Network> = None;
    let net = unsafe {
        (*(&raw mut NETWORK)).insert(Network {
            gate: &mut *(&raw mut GATE), neighbours: Neighbours::new(hardware), card, shared,
            waiting: Waiting { stop: 0, packet: [0; LARGEST], length: 0 },
        })
    };
    // The boot table gives this number to the one who asks for names.
    assert!(net.gate.add(Rule::Names) == Some(1) && LAUNCHER == 0);
    net.gate.skip(restart::kept(0));
    let mut incoming = FIRST_WAKE - 1;
    loop {
        net.empty_card();
        let Ok(message) = EVENTS.receive_into(Sender(incoming)) else { stop() };
        if message.badge == NEWS {
            if message.value & DEVICE_BIT != 0 {
                // Reading this register makes the card stop interrupting.
                net.card.pages.registers.read8(reason);
                let _ = EVENTS.acknowledge();
            }
            continue;
        }
        if !message.gift {
            continue;
        }
        restart::is_possible("gate", (FIRST_WAKE as usize) + CLIENTS, Sender(incoming), REFUSED);
        let is_wake = message.value >> 56 == gate::WAKE;
        let (value, gift, badge) = net.serve(message.badge, message.value, &mut incoming);
        if is_wake {
            // This was not for an answer.
            continue;
        }
        let client = Sender(incoming);
        let _ = match (gift, badge) {
            (Some(gift), Some(badge)) => client.try_send_with_badge(value, gift, badge),
            (Some(gift), None) => client.try_send_with(value, gift),
            _ => client.try_send(value),
        };
        let _ = give_up(incoming);
    }
}
