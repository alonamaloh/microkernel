//! The rules of the network: which packets may leave, and whom those are for that arrive. See DESIGN.md.
//!
//! Each client of the gate has one right: to connect to one address at one port, or to listen at one port.
//! It has the code that makes packets, and that code is not trusted. So we look at every packet. What is
//! proved: a packet only leaves if the right of its client allows that; what arrives goes only to the one
//! client that it is for; and nobody ever gets the number of somebody who is gone.
//!
//! Read it in this order:
//!   1. Packets  what the bytes mean
//!   2. Rules    who may send what, and who gets what
//!   3. Code
//!   4. Proofs
#![no_std]
#![allow(non_shorthand_field_patterns)] // caused by the verus! macro

use vstd::prelude::*;

pub mod neighbours;

verus! {

// ------------------------------------------------------------- 1. Packets

/// What we want to know about a packet.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub struct Packet {
    pub is_tcp: bool,
    pub from: u32,
    pub from_port: u16,
    pub to: u32,
    pub to_port: u16,
    /// The first packet of a new connection: SYN, but not ACK.
    pub begins: bool,
}

pub open spec fn two(b: Seq<u8>, i: int) -> int { b[i] * 256 + b[i + 1] }

pub open spec fn four(b: Seq<u8>, i: int) -> int { two(b, i) * 65536 + two(b, i + 2) }

pub const TCP: u8 = 6;
pub const UDP: u8 = 17;

/// A complete IPv4 packet with TCP or UDP, and with nothing unusual: version 4 and a header without
/// options (0x45); its length is that of the packet; and it is no part of a larger one. (0x40 means that
/// nobody may cut it in parts.)
pub open spec fn is_ordinary(b: Seq<u8>) -> bool {
    &&& 28 <= b.len() <= 65535 && b[0] == 0x45 && two(b, 2) == b.len()
    &&& (b[6] == 0 || b[6] == 0x40) && b[7] == 0
    // The header of TCP can have options. It has to fit.
    &&& b[9] == TCP && b.len() >= 40 && 5 <= b[32] / 16 && 20 + 4 * (b[32] / 16) <= b.len() || b[9] == UDP && two(b, 24) == b.len() - 20
}

pub open spec fn read(b: Seq<u8>) -> Packet {
    Packet {
        is_tcp: b[9] == TCP, from: four(b, 12) as u32, to: four(b, 16) as u32, from_port: two(b, 20) as u16, to_port: two(b, 22) as u16,
        begins: b[9] == TCP && b[33] / 2 % 2 == 1 && b[33] / 16 % 2 == 0,
    }
}

// --------------------------------------------------------------- 2. Rules

/// What a client may do.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Rule {
    /// Connect to this address at this port, and nowhere else.
    Connect { address: u32, port: u16 },
    /// Let others connect to this port of ours.
    Listen { port: u16 },
    /// Ask for our address (DHCP), and for those of others (DNS).
    Names,
}

/// So many clients at a time.
pub const CLIENTS: usize = 64;
/// Each has so many ports of its own, from here on. Nobody can listen at these.
pub const FIRST_PORT: u16 = 49152;
pub const PORTS: u16 = 256;
/// Whoever listens can answer the last so many who have sent something.
pub const PEERS: usize = 64;

pub const ASKS_FOR_ADDRESS: u16 = 68;
pub const GIVES_ADDRESSES: u16 = 67;
pub const GIVES_NAMES: u16 = 53;

pub open spec fn first_port(i: int) -> int { FIRST_PORT + PORTS * i }

/// Is this port one of those that belong to client `i`?
pub open spec fn is_port_of(i: int, port: u16) -> bool { first_port(i) <= port < first_port(i) + PORTS }

#[derive(Clone, Copy)]
pub struct Client {
    /// Its number, which nobody else ever gets.
    pub badge: u64,
    pub rule: Rule,
    /// Who has sent something to the port where it listens: address and port.
    pub peers: [(u32, u16); PEERS],
    /// How many there are, and which one we forget next.
    pub known: usize,
    pub oldest: usize,
}

impl Client {
    pub open spec fn knows(self, address: u32, port: u16) -> bool { exists|k: int| 0 <= k < self.known && #[trigger] self.peers@[k] == (address, port) }

    pub open spec fn ok(self) -> bool { self.known <= PEERS && self.oldest < PEERS }
}

pub struct Gate {
    pub clients: [Option<Client>; CLIENTS],
    /// Our address, and that of the server for names: 0 if we do not know them yet.
    pub address: u32,
    pub names: u32,
    /// For new numbers.
    pub next: u64,
}

/// WHO MAY SEND WHAT. Client `i` wants to send this packet.
pub open spec fn may_leave(g: Gate, i: int, p: Packet) -> bool {
    g.clients@[i] matches Some(c) && match c.rule {
        Rule::Connect { address, port } => p.is_tcp && g.address != 0 && p.from == g.address && is_port_of(i, p.from_port) && p.to == address && p.to_port == port,
        // Only an answer, to somebody who has sent us something there.
        Rule::Listen { port } => p.is_tcp && g.address != 0 && p.from == g.address && p.from_port == port && !p.begins && c.knows(p.to, p.to_port),
        Rule::Names => !p.is_tcp && {
            ||| p.from_port == ASKS_FOR_ADDRESS && p.to_port == GIVES_ADDRESSES && (p.from == 0 || p.from == g.address)
            ||| g.address != 0 && p.from == g.address && is_port_of(i, p.from_port) && g.names != 0 && p.to == g.names && p.to_port == GIVES_NAMES
        },
    }
}

/// WHO GETS WHAT. Is this packet from the network for client `i`?
pub open spec fn is_for(g: Gate, i: int, p: Packet) -> bool {
    g.clients@[i] matches Some(c) && match c.rule {
        Rule::Connect { address, port } => p.is_tcp && g.address != 0 && p.to == g.address && is_port_of(i, p.to_port) && p.from == address && p.from_port == port,
        Rule::Listen { port } => p.is_tcp && g.address != 0 && p.to == g.address && p.to_port == port,
        Rule::Names => !p.is_tcp && {
            ||| p.to_port == ASKS_FOR_ADDRESS && p.from_port == GIVES_ADDRESSES
            ||| g.address != 0 && p.to == g.address && is_port_of(i, p.to_port) && g.names != 0 && p.from == g.names && p.from_port == GIVES_NAMES
        },
    }
}

/// Which rules make sense.
pub open spec fn is_good(r: Rule) -> bool {
    match r {
        // Not nobody (0), nor many at once (from 224.0.0.0 on).
        Rule::Connect { address, port } => port != 0 && 0 < address < 0xe000_0000,
        Rule::Listen { port } => 0 < port < FIRST_PORT,
        Rule::Names => true,
    }
}

/// Can both have their right at the same time?
pub open spec fn are_compatible(r: Rule, q: Rule) -> bool {
    match (r, q) {
        (Rule::Listen { port: a }, Rule::Listen { port: b }) => a != b,
        (Rule::Names, Rule::Names) => false,
        _ => true,
    }
}

impl Gate {
    pub open spec fn ok(self) -> bool {
        &&& 1 <= self.next
        &&& forall|i: int| 0 <= i < CLIENTS ==> ((#[trigger] self.clients@[i]) matches Some(c) ==> c.ok() && is_good(c.rule) && c.badge < self.next)
        &&& forall|i: int, j: int| 0 <= i < CLIENTS && 0 <= j < CLIENTS && i != j && (#[trigger] self.clients@[i]) is Some && (#[trigger] self.clients@[j]) is Some
                ==> self.clients@[i]->0.badge != self.clients@[j]->0.badge && are_compatible(self.clients@[i]->0.rule, self.clients@[j]->0.rule)
    }

    /// Is this the number of client `i`?
    pub open spec fn is_at(self, badge: u64, i: int) -> bool { 0 <= i < CLIENTS && (self.clients@[i] matches Some(c) && c.badge == badge) }
}

/// NOBODY ELSE GETS IT. A packet is for one client at most.
pub proof fn theorem_one_receiver(g: Gate, p: Packet, i: int, j: int)
    requires g.ok(), 0 <= i < CLIENTS, 0 <= j < CLIENTS, is_for(g, i, p), is_for(g, j, p),
    ensures i == j,
{
    if i != j {
        let (c, d) = (g.clients@[i]->0, g.clients@[j]->0);
        assert(are_compatible(c.rule, d.rule) && is_good(c.rule) && is_good(d.rule));
    }
}

/// NO CALLS TO ANYBODY ELSE. Whoever has the right to connect to one place sends packets nowhere else. And
/// whoever listens does not begin any connection.
pub proof fn theorem_only_there(g: Gate, i: int, p: Packet)
    requires 0 <= i < CLIENTS, may_leave(g, i, p),
    ensures
        g.clients@[i]->0.rule matches Rule::Connect { address, port } ==> p.to == address && p.to_port == port,
        g.clients@[i]->0.rule is Listen ==> !p.begins && g.clients@[i]->0.knows(p.to, p.to_port),
        !(g.clients@[i]->0.rule is Names) ==> p.is_tcp && p.from == g.address,
{
}

// ---------------------------------------------------------------- 3. Code

fn read_two(b: &[u8], i: usize) -> (n: u16)
    requires i + 1 < b@.len(),
    ensures n == two(b@, i as int),
{
    b[i] as u16 * 256 + b[i + 1] as u16
}

fn read_four(b: &[u8], i: usize) -> (n: u32)
    requires i + 3 < b@.len(),
    ensures n == four(b@, i as int),
{
    let _n = b.len();
    assert(i + 3 < _n);
    read_two(b, i) as u32 * 65536 + read_two(b, i + 2) as u32
}

/// What kind of packet is this? `None` if there is anything unusual about it.
pub fn look_at(b: &[u8]) -> (r: Option<Packet>)
    ensures match r { Some(p) => is_ordinary(b@) && p == read(b@), None => !is_ordinary(b@) },
{
    if b.len() < 28 || b.len() > 65535 || b[0] != 0x45 || read_two(b, 2) as usize != b.len() { return None; }
    if b[6] != 0 && b[6] != 0x40 || b[7] != 0 { return None; }
    let is_tcp = if b[9] == TCP {
        if b.len() < 40 { return None; }
        let words = (b[32] / 16) as usize;
        if words < 5 || 20 + 4 * words > b.len() { return None; }
        true
    } else {
        if b[9] != UDP || read_two(b, 24) as usize != b.len() - 20 { return None; }
        false
    };
    Some(Packet {
        is_tcp, from: read_four(b, 12), to: read_four(b, 16), from_port: read_two(b, 20), to_port: read_two(b, 22),
        begins: is_tcp && b[33] / 2 % 2 == 1 && b[33] / 16 % 2 == 0,
    })
}

fn is_my_port(i: usize, port: u16) -> (b: bool)
    requires i < CLIENTS,
    ensures b == is_port_of(i as int, port),
{
    assert(PORTS * i <= 256 * 63) by (nonlinear_arith) requires i <= 63, PORTS == 256;
    let first = FIRST_PORT as u32 + PORTS as u32 * i as u32;
    first <= port as u32 && (port as u32) < first + PORTS as u32
}

fn makes_sense(r: Rule) -> (b: bool)
    ensures b == is_good(r),
{
    match r {
        Rule::Connect { address, port } => port != 0 && 0 < address && address < 0xe000_0000,
        Rule::Listen { port } => 0 < port && port < FIRST_PORT,
        Rule::Names => true,
    }
}

fn go_together(r: Rule, q: Rule) -> (b: bool)
    ensures b == are_compatible(r, q),
{
    match (r, q) {
        (Rule::Listen { port: a }, Rule::Listen { port: b }) => a != b,
        (Rule::Names, Rule::Names) => false,
        _ => true,
    }
}

impl Client {
    fn has_met(&self, address: u32, port: u16) -> (b: bool)
        requires self.ok(),
        ensures b == self.knows(address, port),
    {
        let mut k = 0;
        while k < self.known
            invariant k <= self.known, self.ok(), forall|l: int| 0 <= l < k ==> #[trigger] self.peers@[l] != (address, port),
            decreases self.known - k,
        {
            if self.peers[k].0 == address && self.peers[k].1 == port { return true; }
            k += 1;
        }
        false
    }

    /// Remember this one, and forget the oldest if there is no room.
    fn meet(&mut self, address: u32, port: u16)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).rule == old(self).rule, final(self).badge == old(self).badge, final(self).knows(address, port),
            forall|a: u32, p: u16| #[trigger] final(self).knows(a, p) ==> old(self).knows(a, p) || a == address && p == port,
    {
        if self.has_met(address, port) { return; }
        let ghost before = *self;
        let k = if self.known < PEERS { self.known } else { self.oldest };
        self.peers[k] = (address, port);
        if self.known < PEERS { self.known += 1; } else { self.oldest = if self.oldest + 1 < PEERS { self.oldest + 1 } else { 0 }; }
        proof {
            assert(self.peers@[k as int] == (address, port));
            assert forall|a: u32, p: u16| #[trigger] self.knows(a, p) implies before.knows(a, p) || a == address && p == port by {
                let l = choose|l: int| 0 <= l < self.known && #[trigger] self.peers@[l] == (a, p);
                if l != k { assert(before.peers@[l] == (a, p)); }
            }
        }
    }
}

impl Gate {
    pub fn new() -> (g: Gate)
        ensures g.ok(), g.address == 0, g.names == 0, forall|i: int| 0 <= i < CLIENTS ==> (#[trigger] g.clients@[i]) is None,
    {
        Gate { clients: [None; CLIENTS], address: 0, names: 0, next: 1 }
    }

    /// What the network has told us about ourselves.
    pub fn configure(&mut self, address: u32, names: u32)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).clients == old(self).clients, final(self).address == address, final(self).names == names, final(self).next == old(self).next,
    {
        self.address = address;
        self.names = names;
    }

    pub fn find(&self, badge: u64) -> (r: Option<usize>)
        ensures match r { Some(i) => self.is_at(badge, i as int), None => forall|i: int| !#[trigger] self.is_at(badge, i) },
    {
        let mut i = 0;
        while i < CLIENTS
            invariant i <= CLIENTS, forall|j: int| 0 <= j < i ==> !#[trigger] self.is_at(badge, j),
            decreases CLIENTS - i,
        {
            if let Some(c) = &self.clients[i] {
                if c.badge == badge { return Some(i); }
            }
            i += 1;
        }
        None
    }

    /// A new client with this right. Returns its number. (Whoever may ask for this has to be checked before.)
    pub fn add(&mut self, rule: Rule) -> (r: Option<u64>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).address == old(self).address, final(self).names == old(self).names,
            match r {
                None => final(self).clients == old(self).clients,
                Some(badge) => badge == old(self).next && has_new(*final(self), *old(self), badge, rule),
            },
    {
        if !makes_sense(rule) || self.next >= u64::MAX - 1 { return None; }
        let mut free: Option<usize> = None;
        let mut i = 0;
        while i < CLIENTS
            invariant
                i <= CLIENTS, *self == *old(self), self.ok(), self.next < u64::MAX - 1, free matches Some(f) ==> f < CLIENTS && self.clients@[f as int] is None,
                forall|j: int| 0 <= j < i && (#[trigger] self.clients@[j]) is Some ==> are_compatible(self.clients@[j]->0.rule, rule) && are_compatible(rule, self.clients@[j]->0.rule),
            decreases CLIENTS - i,
        {
            match &self.clients[i] {
                Some(c) => { if !go_together(c.rule, rule) { return None; } }
                None => { if free.is_none() { free = Some(i); } }
            }
            i += 1;
        }
        let Some(f) = free else { return None };
        let badge = self.next;
        self.next = self.next + 1;
        self.clients[f] = Some(Client { badge, rule, peers: [(0, 0); PEERS], known: 0, oldest: 0 });
        assert(self.is_at(badge, f as int));
        assert(self.clients@ =~= old(self).clients@.update(f as int, self.clients@[f as int]));
        assert(is_new(*self, *old(self), f as int, badge, rule));
        assert(has_new(*self, *old(self), badge, rule));
        Some(badge)
    }

    /// This client is gone.
    pub fn remove(&mut self, i: usize)
        requires old(self).ok(), i < CLIENTS,
        ensures
            final(self).ok(), final(self).address == old(self).address, final(self).names == old(self).names, final(self).next == old(self).next,
            final(self).clients@ == old(self).clients@.update(i as int, None),
    {
        self.clients[i] = None;
    }

    /// May client `i` send this?
    pub fn leaves(&self, i: usize, b: &[u8]) -> (r: bool)
        requires self.ok(), i < CLIENTS,
        ensures r ==> is_ordinary(b@) && may_leave(*self, i as int, read(b@)), is_ordinary(b@) && may_leave(*self, i as int, read(b@)) ==> r,
    {
        let Some(p) = look_at(b) else { return false };
        let Some(c) = &self.clients[i] else { return false };
        let is_from_us = self.address != 0 && p.from == self.address;
        match c.rule {
            Rule::Connect { address, port } => p.is_tcp && is_from_us && is_my_port(i, p.from_port) && p.to == address && p.to_port == port,
            Rule::Listen { port } => p.is_tcp && is_from_us && p.from_port == port && !p.begins && c.has_met(p.to, p.to_port),
            Rule::Names => !p.is_tcp && (p.from_port == ASKS_FOR_ADDRESS && p.to_port == GIVES_ADDRESSES && (p.from == 0 || p.from == self.address)
                || is_from_us && is_my_port(i, p.from_port) && self.names != 0 && p.to == self.names && p.to_port == GIVES_NAMES),
        }
    }

    fn is_mine(&self, i: usize, p: &Packet) -> (r: bool)
        requires i < CLIENTS,
        ensures r == is_for(*self, i as int, *p),
    {
        let Some(c) = &self.clients[i] else { return false };
        let is_to_us = self.address != 0 && p.to == self.address;
        match c.rule {
            Rule::Connect { address, port } => p.is_tcp && is_to_us && is_my_port(i, p.to_port) && p.from == address && p.from_port == port,
            Rule::Listen { port } => p.is_tcp && is_to_us && p.to_port == port,
            Rule::Names => !p.is_tcp && (p.to_port == ASKS_FOR_ADDRESS && p.from_port == GIVES_ADDRESSES
                || is_to_us && is_my_port(i, p.to_port) && self.names != 0 && p.from == self.names && p.from_port == GIVES_NAMES),
        }
    }

    /// Whom is this packet for, which has come from the network?
    pub fn arrives(&mut self, b: &[u8]) -> (r: Option<usize>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).address == old(self).address, final(self).names == old(self).names, final(self).next == old(self).next,
            match r {
                None => final(self).clients == old(self).clients && (is_ordinary(b@) ==> forall|i: int| 0 <= i < CLIENTS ==> !#[trigger] is_for(*old(self), i, read(b@))),
                Some(i) => i < CLIENTS && is_ordinary(b@) && is_for(*old(self), i as int, read(b@)) && is_known_now(*final(self), *old(self), i as int, read(b@)),
            },
    {
        let Some(p) = look_at(b) else { return None };
        let mut i = 0;
        while i < CLIENTS
            invariant i <= CLIENTS, *self == *old(self), self.ok(), p == read(b@), is_ordinary(b@), forall|j: int| 0 <= j < i ==> !#[trigger] is_for(*self, j, p),
            decreases CLIENTS - i,
        {
            if self.is_mine(i, &p) {
                if let Some(mut c) = self.clients[i] {
                    if let Rule::Listen { .. } = c.rule {
                        c.meet(p.from, p.from_port);
                        self.clients[i] = Some(c);
                    }
                }
                assert(self.clients@ =~= old(self).clients@.update(i as int, self.clients@[i as int]));
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

/// Client `i` is new, with this number and this right, and knows nobody. Nothing else has changed.
pub open spec fn is_new(new: Gate, old: Gate, i: int, badge: u64, rule: Rule) -> bool {
    &&& new.is_at(badge, i) && old.clients@[i] is None && new.clients@[i]->0.rule == rule && new.clients@[i]->0.known == 0
    &&& new.clients@ == old.clients@.update(i, new.clients@[i])
}

pub open spec fn has_new(new: Gate, old: Gate, badge: u64, rule: Rule) -> bool { exists|i: int| #[trigger] is_new(new, old, i, badge, rule) }

/// Nothing changes, except that client `i` knows now who has sent it a packet, if it listens.
pub open spec fn is_known_now(new: Gate, old: Gate, i: int, p: Packet) -> bool {
    &&& new.clients@ == old.clients@.update(i, new.clients@[i])
    &&& old.clients@[i] is Some && new.clients@[i] is Some
    &&& ({
        let (c, d) = (old.clients@[i]->0, new.clients@[i]->0);
        c.badge == d.badge && c.rule == d.rule && forall|a: u32, q: u16| #[trigger] d.knows(a, q) ==> c.knows(a, q) || a == p.from && q == p.from_port
    })
}

} // verus!
