//! Finds our own address (DHCP), and those of others (DNS), with the library smoltcp.
//!
//! We are not trusted with much. The gate only lets us talk to the servers for these things, and lets us say
//! once which address a stack may connect to. If somebody has taken us over, or lies to us in the network,
//! then names lead to the wrong computers. Nothing protects DNS against that. `https` does.
#![no_std]
#![no_main]

use smoltcp::iface::{Config, Interface, SocketSet, SocketStorage};
use smoltcp::phy::{self, DeviceCapabilities, Medium};
use smoltcp::socket::{dhcpv4, dns};
use smoltcp::time::Instant;
use smoltcp::wire::{DnsQueryType, EthernetAddress, IpAddress, IpCidr, Ipv4Address};
use user::gate::{Wire, FOUND, HARDWARE, LARGEST, OUR_ADDRESS, PLACE, ROUTER, SERVER};
use user::names::{BIND, FAILED, FIND, FORGET, HOST, LAUNCHER, TEXT, PART};
use user::{give_up, println, restart, stop, Clock, Randomness, Receiver, Sender, NEWS, NOWHERE};

// Our slots:
const GATE: Sender = Sender(1);
const REPLY: Receiver = Receiver(2);
const EVENTS: Receiver = Receiver(3);
const CLOCK: Clock = Clock { server: Sender(4), reply: REPLY };
const RANDOMNESS: Randomness = Randomness { server: Sender(5), reply: REPLY };
/// Two, for what we share with the gate.
const SHARED: u64 = 6;
/// From here on, one for each stack, for answering it, and one more.
const FIRST_REPLY: u64 = 16;

const STACKS: usize = 256;
const LONGEST: usize = 255;

/// The library wants Ethernet for DHCP, but the gate only takes what is inside. So we add the headers here, and
/// answer questions about hardware addresses ourselves: this one stands for everybody.
const EVERYBODY: [u8; 6] = [2, 0, 0, 0, 0, 1];
const HEADER: usize = 14;

struct Device {
    wire: Wire,
    ours: [u8; 6],
    received: [u8; HEADER + PLACE],
    /// An answer to such a question, if there is one.
    answer: Option<[u8; 42]>,
}

struct Received<'a>(&'a [u8]);

impl phy::RxToken for Received<'_> {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R { f(self.0) }
}

struct Sending<'a>(&'a mut Wire, &'a mut Option<[u8; 42]>);

impl phy::TxToken for Sending<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, length: usize, f: F) -> R {
        let mut frame = [0; HEADER + LARGEST];
        let result = f(&mut frame[..length]);
        let frame = &frame[..length];
        if length >= 42 && frame[12..14] == [8, 6] {
            // A question: who has this address? We turn it around.
            let mut a = [0; 42];
            a.copy_from_slice(&frame[..42]);
            let asker: [u8; 6] = frame[6..12].try_into().unwrap();
            a[..6].copy_from_slice(&asker);
            a[6..12].copy_from_slice(&EVERYBODY);
            a[21] = 2;
            a[22..28].copy_from_slice(&EVERYBODY);
            a[28..32].copy_from_slice(&frame[38..42]);
            a[32..38].copy_from_slice(&asker);
            a[38..42].copy_from_slice(&frame[28..32]);
            if frame[21] == 1 && frame[28..32] != frame[38..42] {
                *self.1 = Some(a);
            }
        } else if length > HEADER && frame[12..14] == [8, 0] {
            self.0.send(&frame[HEADER..]);
        }
        result
    }
}

impl phy::Device for Device {
    type RxToken<'a> = Received<'a>;
    type TxToken<'a> = Sending<'a>;

    fn receive(&mut self, _: Instant) -> Option<(Received<'_>, Sending<'_>)> {
        let Device { wire, ours, received, answer } = self;
        if let Some(a) = answer.take() {
            received[..42].copy_from_slice(&a);
            return Some((Received(&received[..42]), Sending(wire, answer)));
        }
        let mut packet = [0; PLACE];
        let length = wire.receive(&mut packet)?;
        // What was for everybody still is.
        let to = if packet[16..20] == [255; 4] { [255; 6] } else { *ours };
        received[..6].copy_from_slice(&to);
        received[6..12].copy_from_slice(&EVERYBODY);
        received[12..14].copy_from_slice(&[8, 0]);
        received[HEADER..][..length].copy_from_slice(&packet[..length]);
        Some((Received(&received[..HEADER + length]), Sending(wire, answer)))
    }

    fn transmit(&mut self, _: Instant) -> Option<Sending<'_>> { Some(Sending(&mut self.wire, &mut self.answer)) }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut c = DeviceCapabilities::default();
        c.medium = Medium::Ethernet;
        c.max_transmission_unit = HEADER + LARGEST;
        c
    }
}

/// A stack that needs an address.
#[derive(Clone, Copy)]
struct Stack {
    /// 0 for nobody.
    number: u64,
    host: [u8; LONGEST],
    length: usize,
    /// It waits for this, and our slot for the answer.
    query: Option<dns::QueryHandle>,
    reply: u64,
}

impl Stack {
    fn host(&self) -> &str { core::str::from_utf8(&self.host[..self.length]).unwrap_or("") }

    fn answer(&mut self, value: u64) {
        let _ = Sender(self.reply).try_send(value);
        let _ = give_up(self.reply);
        self.query = None;
    }
}

struct Names {
    stacks: [Stack; STACKS],
    /// What the launcher is telling us.
    text: [u8; LONGEST],
    length: usize,
}

impl Names {
    fn find(&mut self, number: u64) -> Option<&mut Stack> { self.stacks.iter_mut().find(|s| s.number == number) }

    /// A request from the launcher.
    fn serve_launcher(&mut self, dns: &mut dns::Socket, kind: u64, about: u64) -> u64 {
        match kind {
            // The first byte says which part this is. (It can come twice. But if we have started again in between, then the first
            // ones are missing, and what we have is part of another name.)
            TEXT => {
                let bytes = about.to_le_bytes();
                let from = bytes[0] as usize * PART;
                let part = bytes[1..=PART].split(|b| *b == 0).next().unwrap_or(&[]);
                if from > self.length { return FAILED; }
                let Some(place) = self.text.get_mut(from..from + part.len()) else { return FAILED };
                place.copy_from_slice(part);
                self.length = from + part.len();
                0
            }
            BIND => {
                if about != 0 && self.find(about).is_some() { return 0; }
                let (text, length) = (self.text, core::mem::take(&mut self.length));
                let Some(s) = self.find(0).filter(|_| about != 0 && length > 0) else { return FAILED };
                (s.number, s.host, s.length) = (about, text, length);
                0
            }
            FORGET => {
                if let Some(s) = self.find(about).filter(|_| about != 0) {
                    if let Some(query) = s.query {
                        dns.cancel_query(query);
                        s.answer(FAILED);
                    }
                    s.number = 0;
                }
                0
            }
            _ => FAILED,
        }
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    // Whoever waits for an address gets none if we had to start again.
    if restart::has_happened() {
        for slot in FIRST_REPLY..=FIRST_REPLY + STACKS as u64 {
            let _ = Sender(slot).try_send(FAILED);
            let _ = give_up(slot);
        }
    }
    restart::is_possible("server for names", FIRST_REPLY as usize + STACKS + 1, NOWHERE, FAILED);
    if restart::is_hopeless() { serve_without_card(); }
    let Ok(wire) = Wire::connect(GATE, REPLY, EVENTS, SHARED, 0) else { serve_without_card() };
    let Some(hardware) = wire.ask(HARDWARE, 0) else { serve_without_card() };
    let ours: [u8; 6] = hardware.to_be_bytes()[2..].try_into().unwrap();

    static mut DEVICE: Option<Device> = None;
    static mut STORAGE: [SocketStorage; 2] = [SocketStorage::EMPTY; 2];
    static mut QUERIES: [Option<dns::DnsQuery>; 16] = [const { None }; 16];
    static mut NAMES: Names = Names {
        stacks: [Stack { number: 0, host: [0; LONGEST], length: 0, query: None, reply: 0 }; STACKS], text: [0; LONGEST], length: 0,
    };
    let device = unsafe { (*(&raw mut DEVICE)).insert(Device { wire, ours, received: [0; HEADER + PLACE], answer: None }) };
    let names = unsafe { &mut *(&raw mut NAMES) };
    for (i, s) in names.stacks.iter_mut().enumerate() {
        s.reply = FIRST_REPLY + 1 + i as u64;
    }
    let time = || Instant::from_micros(CLOCK.now().unwrap_or(0) as i64 / 1000);
    let mut config = Config::new(EthernetAddress(ours).into());
    config.random_seed = RANDOMNESS.next().unwrap_or_else(|_| {
        println!("no source of random numbers: others may guess our questions about names");
        CLOCK.now().unwrap_or(1)
    });
    let mut iface = Interface::new(config, device, time());
    let mut sockets = SocketSet::new(unsafe { &mut *(&raw mut STORAGE) }.as_mut_slice());
    let dns = dns::Socket::new(&[], unsafe { &mut *(&raw mut QUERIES) }.as_mut_slice());
    let dns = sockets.add(dns);
    let dhcp = sockets.add(dhcpv4::Socket::new());

    let mut incoming = FIRST_REPLY;
    let mut alarm = u64::MAX;
    loop {
        assert!(!device.wire.is_lost(), "the network card's driver had to start again");
        iface.poll(time(), device, &mut sockets);
        match sockets.get_mut::<dhcpv4::Socket>(dhcp).poll() {
            Some(dhcpv4::Event::Configured(c)) => {
                let _ = iface.update_ip_addrs(|a| {
                    a.clear();
                    let _ = a.push(IpCidr::Ipv4(c.address));
                });
                iface.routes_mut().remove_default_ipv4_route();
                if let Some(router) = c.router {
                    let _ = iface.routes_mut().add_default_ipv4_route(router);
                }
                let (server, ours) = (c.dns_servers.first().copied(), c.address);
                let (address, router) = (u32::from(ours.address()) as u64, c.router);
                let servers = [IpAddress::Ipv4(server.unwrap_or(Ipv4Address::UNSPECIFIED))];
                sockets.get_mut::<dns::Socket>(dns).update_servers(&servers[..server.is_some() as usize]);
                let _ = device.wire.ask(ROUTER, router.map_or(0, |r| u32::from(r) as u64));
                let _ = device.wire.ask(SERVER, server.map_or(0, |s| u32::from(s) as u64));
                let _ = device.wire.ask(OUR_ADDRESS, address << 8 | ours.prefix_len() as u64);
            }
            Some(dhcpv4::Event::Deconfigured) => {
                iface.update_ip_addrs(|a| a.clear());
                let _ = device.wire.ask(OUR_ADDRESS, 0);
            }
            None => {}
        }
        for s in &mut names.stacks {
            let Some(query) = s.query else { continue };
            match sockets.get_mut::<dns::Socket>(dns).get_query_result(query) {
                Err(dns::GetQueryResultError::Pending) => {}
                Ok(found) if !found.is_empty() => {
                    let IpAddress::Ipv4(address) = found[0];
                    let done = device.wire.ask(FOUND, s.number << 32 | u32::from(address) as u64);
                    s.answer(if done.is_some() { 0 } else { FAILED });
                }
                _ => s.answer(FAILED),
            }
        }

        // When does the library have something to do by itself?
        let now = CLOCK.now().unwrap_or(0);
        if let Some(delay) = iface.poll_delay(Instant::from_micros(now as i64 / 1000), &sockets) {
            let delay = delay.total_micros() * 1000;
            if delay == 0 || device.answer.is_some() {
                continue;
            }
            // An alarm that comes too early does no harm.
            if now + delay < alarm {
                alarm = now + delay;
                let _ = CLOCK.only_alarm(EVENTS, delay);
            }
        }
        restart::there_is_hope();
        let Ok(message) = EVENTS.receive_into(Sender(incoming)) else { stop() };
        // Perhaps this was the alarm.
        if message.badge == NEWS { alarm = u64::MAX; }
        if message.badge == NEWS || !message.gift {
            continue;
        }
        let (kind, about) = (message.value >> 56, message.value & 0xff_ffff_ffff_ffff);
        let dns = sockets.get_mut::<dns::Socket>(dns);
        let answer = if message.badge == LAUNCHER {
            // It asks again if it gets no answer: see `Doubtful` in the library.
            if names.serve_launcher(dns, kind, about) == 0 { message.value } else { FAILED }
        } else {
            match (kind, names.find(message.badge)) {
                (HOST, Some(s)) => user::text::part(&s.host[..s.length], about as usize),
                (FIND, Some(s)) if s.query.is_none() => match dns.start_query(iface.context(), s.host(), DnsQueryType::A) {
                    Ok(query) => {
                        // The answer comes later, so the next one needs another slot.
                        s.query = Some(query);
                        core::mem::swap(&mut s.reply, &mut incoming);
                        continue;
                    }
                    Err(_) => FAILED,
                },
                _ => FAILED,
            }
        };
        let _ = Sender(incoming).try_send(answer);
        let _ = give_up(incoming);
    }
}

/// Perhaps there is no card, or the gate has just had to start again. So whoever asks us makes us try again.
fn serve_without_card() -> ! {
    loop {
        let Ok(request) = EVENTS.receive_into(Sender(FIRST_REPLY)) else { stop() };
        if request.gift {
            let _ = Sender(FIRST_REPLY).try_send(FAILED);
            restart::there_is_hope();
            restart::now();
        }
    }
}
