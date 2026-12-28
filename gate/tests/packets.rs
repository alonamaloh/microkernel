//! The proofs say that the gate obeys its rules. They do not say that it understands packets in the same way
//! as others do. So here smoltcp makes and reads them.
use gate::{look_at, Gate, Rule, FIRST_PORT, PORTS};
use smoltcp::iface::{Config, Interface, SocketSet};
use smoltcp::phy::{Device, Loopback, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpProtocol, Ipv4Address, Ipv4Packet, TcpPacket, UdpPacket};

const US: Ipv4Address = Ipv4Address::new(10, 0, 2, 15);
const THEM: Ipv4Address = Ipv4Address::new(93, 184, 216, 34);

fn number(a: Ipv4Address) -> u32 { u32::from_be_bytes(a.octets()) }

/// One computer, with one socket, and what it wants to send.
struct Computer {
    wire: Loopback,
    iface: Interface,
    sockets: SocketSet<'static>,
    socket: smoltcp::iface::SocketHandle,
}

impl Computer {
    fn new(address: Ipv4Address, seed: u64) -> Computer {
        let mut wire = Loopback::new(Medium::Ip);
        let mut config = Config::new(HardwareAddress::Ip);
        config.random_seed = seed;
        let mut iface = Interface::new(config, &mut wire, Instant::from_millis(0));
        iface.update_ip_addrs(|a| a.push(IpCidr::new(address.into(), 0)).unwrap());
        let buffer = || tcp::SocketBuffer::new(vec![0; 20000]);
        let mut sockets = SocketSet::new(vec![]);
        let socket = sockets.add(tcp::Socket::new(buffer(), buffer()));
        Computer { wire, iface, sockets, socket }
    }

    fn tcp(&mut self) -> &mut tcp::Socket<'static> { self.sockets.get_mut(self.socket) }

    fn connect(&mut self, to: Ipv4Address, port: u16, ours: u16) {
        let socket = self.sockets.get_mut::<tcp::Socket>(self.socket);
        socket.connect(self.iface.context(), (IpAddress::Ipv4(to), port), ours).unwrap();
    }

    /// Let it work, with these packets for it. Returns those that it sends.
    fn step(&mut self, incoming: Vec<Vec<u8>>, time: i64) -> Vec<Vec<u8>> {
        for packet in incoming {
            let token = self.wire.transmit(Instant::from_millis(time)).unwrap();
            token.consume(packet.len(), |b| b.copy_from_slice(&packet));
        }
        // A loopback gives back what is sent. So we take the answers out before it can read them.
        let mut all = vec![];
        let n = self.wire_length();
        for _ in 0..n {
            self.iface.poll_ingress_single(Instant::from_millis(time), &mut self.wire, &mut self.sockets);
        }
        while self.iface.poll_egress(Instant::from_millis(time), &mut self.wire, &mut self.sockets) != smoltcp::iface::PollResult::None {}
        while let Some((r, _)) = self.wire.receive(Instant::from_millis(time)) { all.push(r.consume(|b| b.to_vec())); }
        all
    }

    fn wire_length(&mut self) -> usize { self.waiting() }

    fn waiting(&mut self) -> usize {
        let mut all = vec![];
        while let Some((r, _)) = self.wire.receive(Instant::from_millis(0)) { all.push(r.consume(|b| b.to_vec())); }
        let n = all.len();
        for p in all { self.wire.transmit(Instant::from_millis(0)).unwrap().consume(p.len(), |b| b.copy_from_slice(&p)); }
        n
    }
}

/// Both sides work, and all packets go through the gate, where `inside` is a client. Returns how many the gate
/// has stopped.
fn run(gate: &mut Gate, client: usize, inside: &mut Computer, outside: &mut Computer, rounds: i64) -> usize {
    let (mut to_inside, mut stopped) = (vec![], 0);
    for time in 0..rounds {
        let mut to_outside = inside.step(std::mem::take(&mut to_inside), time * 10);
        let before = to_outside.len();
        to_outside.retain(|p| gate.leaves(client, p));
        stopped += before - to_outside.len();
        for p in outside.step(to_outside, time * 10) {
            match gate.arrives(&p) {
                Some(i) if i == client => to_inside.push(p),
                _ => stopped += 1,
            }
        }
    }
    stopped
}

fn new_gate(rule: Rule) -> (Gate, usize) {
    let mut gate = Gate::new();
    gate.configure(number(US), 0x0808_0808);
    // Somebody else is there too.
    gate.add(Rule::Names).unwrap();
    let badge = gate.add(rule).unwrap();
    let i = gate.find(badge).unwrap();
    (gate, i)
}

/// Sends a text in both directions.
fn talk(gate: &mut Gate, client: usize, inside: &mut Computer, outside: &mut Computer) -> usize {
    let mut stopped = run(gate, client, inside, outside, 100);
    assert!(inside.tcp().may_send() && outside.tcp().may_send(), "no connection");
    let text: Vec<u8> = (0..15000u32).map(|i| (i * 7 % 251) as u8).collect();
    assert_eq!(inside.tcp().send_slice(&text), Ok(text.len()));
    assert_eq!(outside.tcp().send_slice(&text), Ok(text.len()));
    stopped += run(gate, client, inside, outside, 200);
    for side in [inside, outside] {
        let mut got = vec![0; 20000];
        assert_eq!(side.tcp().recv_slice(&mut got), Ok(text.len()));
        assert_eq!(&got[..text.len()], &text[..]);
    }
    stopped
}

#[test]
fn a_connection_works() {
    let (mut gate, i) = new_gate(Rule::Connect { address: number(THEM), port: 443 });
    let (mut a, mut b) = (Computer::new(US, 1), Computer::new(THEM, 2));
    b.tcp().listen(443).unwrap();
    a.connect(THEM, 443, FIRST_PORT + i as u16 * PORTS + 7);
    assert_eq!(talk(&mut gate, i, &mut a, &mut b), 0);
}

#[test]
fn others_can_connect() {
    let (mut gate, i) = new_gate(Rule::Listen { port: 80 });
    let (mut a, mut b) = (Computer::new(US, 1), Computer::new(THEM, 2));
    a.tcp().listen(80).unwrap();
    b.connect(US, 80, 50000);
    assert_eq!(talk(&mut gate, i, &mut a, &mut b), 0);
}

#[test]
fn nobody_goes_elsewhere() {
    let first = |i: usize| FIRST_PORT + i as u16 * PORTS;
    for (rule, port, ours) in [
        (Rule::Connect { address: number(THEM), port: 443 }, 80, 7),
        (Rule::Connect { address: number(THEM) + 1, port: 443 }, 443, 7),
        // The ports of somebody else.
        (Rule::Connect { address: number(THEM), port: 443 }, 443, PORTS + 7),
        // Whoever listens cannot call.
        (Rule::Listen { port: 80 }, 443, 7),
        (Rule::Names, 443, 7),
    ] {
        let mut gate = Gate::new();
        gate.configure(number(US), 0x0808_0808);
        let badge = gate.add(rule).unwrap();
        let i = gate.find(badge).unwrap();
        let (mut a, mut b) = (Computer::new(US, 1), Computer::new(THEM, 2));
        b.tcp().listen(port).unwrap();
        a.connect(THEM, port, first(i) + ours);
        assert!(run(&mut gate, i, &mut a, &mut b, 100) > 0);
        assert_eq!(b.tcp().state(), tcp::State::Listen);
    }
    // As long as nobody has found the address, there is nothing to send to.
    let (mut gate, i) = new_gate(Rule::Connect { address: 0, port: 443 });
    let (mut a, mut b) = (Computer::new(US, 1), Computer::new(THEM, 2));
    b.tcp().listen(443).unwrap();
    a.connect(THEM, 443, first(i) + 7);
    assert!(run(&mut gate, i, &mut a, &mut b, 100) > 0);
    assert_eq!(b.tcp().state(), tcp::State::Listen);
    // Not even from the port where it listens.
    let (mut gate, i) = new_gate(Rule::Listen { port: 80 });
    let (mut a, mut b) = (Computer::new(US, 1), Computer::new(THEM, 2));
    b.tcp().listen(443).unwrap();
    a.connect(THEM, 443, 80);
    assert!(run(&mut gate, i, &mut a, &mut b, 100) > 0);
    assert_eq!(b.tcp().state(), tcp::State::Listen);
}

struct Random(u64);

impl Random {
    fn next(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// What smoltcp sees in a packet, if it accepts it at all, and it is not one that we refuse on purpose.
fn as_others_see_it(b: &[u8]) -> Option<gate::Packet> {
    let ip = Ipv4Packet::new_checked(b).ok()?;
    if ip.version() != 4 || ip.header_len() != 20 || ip.total_len() as usize != b.len() || ip.more_frags() || ip.frag_offset() != 0 { return None; }
    let (from, to) = (number(ip.src_addr()), number(ip.dst_addr()));
    match ip.next_header() {
        IpProtocol::Tcp => {
            let t = TcpPacket::new_checked(ip.payload()).ok()?;
            Some(gate::Packet { is_tcp: true, from, to, from_port: t.src_port(), to_port: t.dst_port(), begins: t.syn() && !t.ack() })
        }
        IpProtocol::Udp => {
            let u = UdpPacket::new_checked(ip.payload()).ok()?;
            Some(gate::Packet { is_tcp: false, from, to, from_port: u.src_port(), to_port: u.dst_port(), begins: false })
        }
        _ => None,
    }
}

#[test]
fn we_read_packets_as_others_do() {
    let mut random = Random(88172645463325252);
    let (mut accepted, mut refused) = (0, 0);
    for round in 0..2_000_000 {
        // A good one of some length, and then up to three changes.
        let is_tcp = round % 3 != 0;
        let length = if is_tcp { 40 } else { 28 } + random.next(60);
        let mut b: Vec<u8> = (0..length).map(|_| random.next(256) as u8).collect();
        b[..4].copy_from_slice(&[0x45, 0, 0, length as u8]);
        b[6..8].copy_from_slice(&[if random.next(2) == 0 { 0x40 } else { 0 }, 0]);
        b[9] = if is_tcp { 6 } else { 17 };
        if is_tcp { b[32] = 0x50; } else { b[24..26].copy_from_slice(&[0, length as u8 - 20]); }
        for _ in 0..random.next(4) {
            // Mostly in the headers.
            let i = random.next(length.min(44));
            b[i] = if random.next(2) == 0 { random.next(256) as u8 } else { b[i] ^ 1 << random.next(8) };
        }
        let ours = look_at(&b);
        if let Some(p) = ours {
            // What we accept, others see in the same way.
            assert!(Some(p) == as_others_see_it(&b), "{b:?}");
            accepted += 1;
        } else {
            refused += 1;
        }
    }
    assert!(accepted > 500_000 && refused > 100_000, "{accepted} {refused}");
}
