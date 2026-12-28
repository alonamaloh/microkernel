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
//!   4. Requests  who may ask for which rights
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
    /// Connect to this address at this port, and nowhere else. The address is 0 as long as nobody has found
    /// it: then it cannot send anything.
    Connect { address: u32, port: u16 },
    /// Let others connect to this port of ours.
    Listen { port: u16 },
    /// Ask for our address (DHCP), and for those of others (DNS).
    Names,
}

/// So many clients at a time.
pub const CLIENTS: usize = 256;
/// Each has so many ports of its own, from here on. Nobody can listen at these.
pub const FIRST_PORT: u16 = 49152;
pub const PORTS: u16 = 64;
/// Whoever listens can answer so many other computers: those that have sent something last.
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
    /// Who has sent something to the port where it listens, and when, by the number of packets.
    pub peers: [(u32, u64); PEERS],
    /// How many there are, and how many packets have come.
    pub known: usize,
    pub count: u64,
}

impl Client {
    pub open spec fn knows(self, address: u32) -> bool { exists|k: int| 0 <= k < self.known && (#[trigger] self.peers@[k]).0 == address }

    pub open spec fn ok(self) -> bool { self.known <= PEERS }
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
        Rule::Connect { address, port } => p.is_tcp && g.address != 0 && p.from == g.address && is_port_of(i, p.from_port) && address != 0 && p.to == address && p.to_port == port,
        // Only an answer, to somebody who has sent us something there.
        Rule::Listen { port } => p.is_tcp && g.address != 0 && p.from == g.address && p.from_port == port && !p.begins && c.knows(p.to),
        Rule::Names => !p.is_tcp && {
            ||| p.from_port == ASKS_FOR_ADDRESS && p.to_port == GIVES_ADDRESSES && (p.from == 0 || p.from == g.address)
            // From any port: nobody else has UDP, and the more ports there are, the harder it is to forge an answer.
            ||| g.address != 0 && p.from == g.address && g.names != 0 && p.to == g.names && p.to_port == GIVES_NAMES
        },
    }
}

/// WHO GETS WHAT. Is this packet from the network for client `i`?
pub open spec fn is_for(g: Gate, i: int, p: Packet) -> bool {
    g.clients@[i] matches Some(c) && match c.rule {
        Rule::Connect { address, port } => p.is_tcp && g.address != 0 && p.to == g.address && is_port_of(i, p.to_port) && address != 0 && p.from == address && p.from_port == port,
        Rule::Listen { port } => p.is_tcp && g.address != 0 && p.to == g.address && p.to_port == port,
        Rule::Names => !p.is_tcp && {
            ||| p.to_port == ASKS_FOR_ADDRESS && p.from_port == GIVES_ADDRESSES
            ||| g.address != 0 && p.to == g.address && g.names != 0 && p.from == g.names && p.from_port == GIVES_NAMES
        },
    }
}

/// Which rules make sense.
pub open spec fn is_good(r: Rule) -> bool {
    match r {
        // Not many computers at once (from 224.0.0.0 on).
        Rule::Connect { address, port } => port != 0 && address < 0xe000_0000,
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
        g.clients@[i]->0.rule is Listen ==> !p.begins && g.clients@[i]->0.knows(p.to),
        !(g.clients@[i]->0.rule is Names) ==> p.is_tcp && p.from == g.address,
{
}

/// EVERYBODY CAN BE ANSWERED. Client `i` has just got packet `p`. Then it may send one back to where that came
/// from. (Unless it listens, and wants to begin a new connection.)
pub proof fn theorem_can_answer(new: Gate, old: Gate, i: int, p: Packet, answer: Packet)
    requires
        0 <= i < CLIENTS, is_for(old, i, p), is_known_now(new, old, i, p), new.address == old.address, new.names == old.names,
        answer.is_tcp == p.is_tcp && answer.from == new.address && answer.from_port == p.to_port && answer.to == p.from && answer.to_port == p.from_port && !answer.begins,
    ensures may_leave(new, i, answer),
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
    assert(PORTS * i <= 64 * 255) by (nonlinear_arith) requires i <= 255, PORTS == 64;
    let first = FIRST_PORT as u32 + PORTS as u32 * i as u32;
    first <= port as u32 && (port as u32) < first + PORTS as u32
}

fn makes_sense(r: Rule) -> (b: bool)
    ensures b == is_good(r),
{
    match r {
        Rule::Connect { address, port } => port != 0 && address < 0xe000_0000,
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
    fn find(&self, address: u32) -> (r: Option<usize>)
        requires self.ok(),
        ensures match r { Some(k) => k < self.known && self.peers@[k as int].0 == address, None => !self.knows(address) },
    {
        let mut k = 0;
        while k < self.known
            invariant k <= self.known, self.ok(), forall|l: int| 0 <= l < k ==> (#[trigger] self.peers@[l]).0 != address,
            decreases self.known - k,
        {
            if self.peers[k].0 == address { return Some(k); }
            k += 1;
        }
        None
    }

    fn has_met(&self, address: u32) -> (b: bool)
        requires self.ok(),
        ensures b == self.knows(address),
    {
        let r = self.find(address);
        assert(r matches Some(k) ==> self.peers@[k as int].0 == address);
        r.is_some()
    }

    /// Of whom have we heard nothing for the longest time?
    fn quietest(&self) -> (k: usize)
        ensures k < PEERS, forall|l: int| 0 <= l < PEERS ==> self.peers@[k as int].1 <= (#[trigger] self.peers@[l]).1,
    {
        let mut k = 0;
        let mut l = 1;
        while l < PEERS
            invariant k < PEERS, 1 <= l <= PEERS, forall|m: int| 0 <= m < l ==> self.peers@[k as int].1 <= (#[trigger] self.peers@[m]).1,
            decreases PEERS - l,
        {
            if self.peers[l].1 < self.peers[k].1 { k = l; }
            l += 1;
        }
        k
    }

    /// Remember this one, and forget somebody else if there is no room.
    fn meet(&mut self, address: u32)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).rule == old(self).rule, final(self).badge == old(self).badge, final(self).knows(address),
            forall|a: u32| #[trigger] final(self).knows(a) ==> old(self).knows(a) || a == address,
    {
        let ghost before = *self;
        if self.count < u64::MAX { self.count += 1; }
        let k = match self.find(address) {
            Some(k) => k,
            None => if self.known < PEERS { self.known } else { self.quietest() },
        };
        self.peers[k] = (address, self.count);
        if k == self.known { self.known += 1; }
        proof {
            assert(self.peers@[k as int].0 == address);
            assert forall|a: u32| #[trigger] self.knows(a) implies before.knows(a) || a == address by {
                let l = choose|l: int| 0 <= l < self.known && (#[trigger] self.peers@[l]).0 == a;
                if l != k { assert(before.peers@[l].0 == a); }
            }
        }
    }
}

impl Gate {
    pub const fn new() -> (g: Gate)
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

    /// Numbers up to here may be in use somewhere, from before we started again: nobody gets one of them.
    pub fn skip(&mut self, last: u64)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).clients == old(self).clients, final(self).address == old(self).address, final(self).names == old(self).names,
            final(self).next >= old(self).next, last < u64::MAX ==> final(self).next > last,
    {
        if last < u64::MAX && self.next <= last { self.next = last + 1; }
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
        self.clients[f] = Some(Client { badge, rule, peers: [(0, 0); PEERS], known: 0, count: 0 });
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
            Rule::Connect { address, port } => p.is_tcp && is_from_us && is_my_port(i, p.from_port) && address != 0 && p.to == address && p.to_port == port,
            Rule::Listen { port } => p.is_tcp && is_from_us && p.from_port == port && !p.begins && c.has_met(p.to),
            Rule::Names => !p.is_tcp && (p.from_port == ASKS_FOR_ADDRESS && p.to_port == GIVES_ADDRESSES && (p.from == 0 || p.from == self.address)
                || is_from_us && self.names != 0 && p.to == self.names && p.to_port == GIVES_NAMES),
        }
    }

    fn is_mine(&self, i: usize, p: &Packet) -> (r: bool)
        requires i < CLIENTS,
        ensures r == is_for(*self, i as int, *p),
    {
        let Some(c) = &self.clients[i] else { return false };
        let is_to_us = self.address != 0 && p.to == self.address;
        match c.rule {
            Rule::Connect { address, port } => p.is_tcp && is_to_us && is_my_port(i, p.to_port) && address != 0 && p.from == address && p.from_port == port,
            Rule::Listen { port } => p.is_tcp && is_to_us && p.to_port == port,
            Rule::Names => !p.is_tcp && (p.to_port == ASKS_FOR_ADDRESS && p.from_port == GIVES_ADDRESSES
                || is_to_us && self.names != 0 && p.from == self.names && p.from_port == GIVES_NAMES),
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
                        c.meet(p.from);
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
        &&& c.badge == d.badge && c.rule == d.rule && forall|a: u32| #[trigger] d.knows(a) ==> c.knows(a) || a == p.from
        // So it can answer: see `theorem_can_answer`.
        &&& c.rule is Listen ==> d.knows(p.from)
    })
}

// ------------------------------------------------------------ 4. Requests

/// The launcher has this number. Nobody else can get it: new ones begin with 1.
pub const LAUNCHER: u64 = 0;

// The kind of a request is in the upper 8 bits. What it is about is in the other 56.
pub const IN: u64 = 1;
pub const OUT: u64 = 2;
pub const WAKE: u64 = 3;
pub const SEND: u64 = 4;
pub const RULE: u64 = 5;
pub const ADDRESS: u64 = 6;
pub const FIRST: u64 = 7;
pub const HARDWARE: u64 = 8;
// Only from whoever asks for names:
pub const OUR_ADDRESS: u64 = 9;
pub const ROUTER: u64 = 10;
pub const SERVER: u64 = 11;
pub const FOUND: u64 = 12;
// Only from the launcher:
pub const CONNECT: u64 = 13;
pub const LISTEN: u64 = 14;
pub const REMOVE: u64 = 15;

pub const REFUSED: u64 = 0xffff_ffff_ffff_ffff;

/// What to do for a request.
#[derive(Clone, Copy)]
pub enum Reply {
    /// Answer with this number.
    Number(u64),
    /// With this one, which belongs to a new client, and the right to send messages with it.
    New(u64),
    /// Client `i` wants the memory for what arrives, or for what it sends.
    In(usize),
    Out(usize),
    /// This capability is for telling client `i` that something has arrived.
    Wake(usize),
    /// Client `i` has put a packet there, with so many bytes.
    Packet(usize, usize),
    /// Client `i` is gone. Its number was this one.
    Gone(usize),
    /// We know our network now: our address with the length of its prefix, or the router.
    Near(u32, u32),
    Router(u32),
}

/// The right of client `i`, if there is one.
pub open spec fn rule_of(g: Gate, i: int) -> Option<Rule> { match g.clients@[i] { Some(c) => Some(c.rule), None => None } }

/// Is this number for the one who asks for names?
pub open spec fn is_names(g: Gate, badge: u64) -> bool { exists|i: int| #[trigger] g.is_at(badge, i) && rule_of(g, i) == Some(Rule::Names) }

/// WHO MAY CHANGE RIGHTS. A request with this number has turned `old` into `new`. Then nobody has got a right, or
/// another one, except in these ways.
pub open spec fn is_allowed(new: Gate, old: Gate, badge: u64) -> bool {
    &&& forall|i: int| 0 <= i < CLIENTS && #[trigger] rule_of(new, i) != rule_of(old, i) ==> {
            // The launcher gives rights, and ends them.
            ||| badge == LAUNCHER && (rule_of(old, i) is None || rule_of(new, i) is None)
            // Names can find an address for somebody who has none yet. The port stays.
            ||| is_names(old, badge) && (rule_of(old, i) matches Some(Rule::Connect { address: 0, port }) && rule_of(new, i) matches Some(Rule::Connect { port: p, .. }) && p == port)
        }
    // Only names can say who we are, and who knows names.
    &&& new.address != old.address || new.names != old.names ==> is_names(old, badge)
}

impl Gate {
    /// This address has been found for the client with this number, if it still waits for one.
    fn found(&mut self, badge: u64, address: u32) -> (done: bool)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).address == old(self).address, final(self).names == old(self).names, final(self).next == old(self).next,
            forall|i: int| 0 <= i < CLIENTS && #[trigger] rule_of(*final(self), i) != rule_of(*old(self), i) ==>
                (rule_of(*old(self), i) matches Some(Rule::Connect { address: 0, port }) && rule_of(*final(self), i) matches Some(Rule::Connect { port: p, .. }) && p == port),
    {
        let Some(i) = self.find(badge) else { return false };
        let Some(mut c) = self.clients[i] else { return false };
        if let Rule::Connect { address: old_address, port } = c.rule {
            if old_address != 0 || address == 0 || address >= 0xe000_0000 { return false; }
            c.rule = Rule::Connect { address, port };
            self.clients[i] = Some(c);
            return true;
        }
        false
    }

    /// Decide about a request. Most of them change nothing here.
    pub fn serve(&mut self, badge: u64, message: u64) -> (r: Reply)
        requires old(self).ok(),
        ensures
            final(self).ok(), is_allowed(*final(self), *old(self), badge),
            // What is about memory and packets is for the client itself.
            match r {
                Reply::In(i) | Reply::Out(i) | Reply::Wake(i) => old(self).is_at(badge, i as int),
                Reply::Packet(i, n) => old(self).is_at(badge, i as int) && n <= 0xffff,
                Reply::New(b) => badge == LAUNCHER && b == old(self).next,
                Reply::Gone(i) => badge == LAUNCHER && i < CLIENTS && final(self).clients@[i as int] is None,
                _ => true,
            },
    {
        let kind = message / 0x100_0000_0000_0000;
        let about = message % 0x100_0000_0000_0000;
        let low = (about % 0x1_0000_0000) as u32;
        let port = (about % 0x1_0000) as u16;
        if badge == LAUNCHER {
            if kind == CONNECT || kind == LISTEN {
                let rule = if kind == CONNECT { Rule::Connect { address: (about / 0x1_0000 % 0x1_0000_0000) as u32, port } } else { Rule::Listen { port } };
                return match self.add(rule) {
                    Some(b) => {
                        proof {
                            let i = choose|i: int| #[trigger] is_new(*self, *old(self), i, b, rule);
                            assert(is_new(*self, *old(self), i, b, rule));
                        }
                        Reply::New(b)
                    }
                    None => Reply::Number(REFUSED),
                };
            }
            if kind == REMOVE {
                if let Some(i) = self.find(about) {
                    // Names has to stay.
                    if let Some(c) = &self.clients[i] {
                        if let Rule::Names = c.rule { return Reply::Number(REFUSED); }
                    }
                    self.remove(i);
                    return Reply::Gone(i);
                }
            }
            return Reply::Number(REFUSED);
        }
        let Some(i) = self.find(badge) else { return Reply::Number(REFUSED) };
        let rule = match &self.clients[i] { Some(c) => c.rule, None => return Reply::Number(REFUSED) };
        assert(self.is_at(badge, i as int));
        if kind == IN { return Reply::In(i); }
        if kind == OUT { return Reply::Out(i); }
        if kind == WAKE { return Reply::Wake(i); }
        if kind == SEND { return if about <= 0xffff { Reply::Packet(i, about as usize) } else { Reply::Number(REFUSED) }; }
        if kind == ADDRESS { return Reply::Number(self.address as u64); }
        if kind == FIRST {
            assert(PORTS * i <= 64 * 255) by (nonlinear_arith) requires i <= 255, PORTS == 64;
            return Reply::Number(FIRST_PORT as u64 + PORTS as u64 * i as u64);
        }
        if kind == RULE {
            return Reply::Number(match rule {
                Rule::Listen { port } => 0x1_0000_0000_0000 + port as u64,
                Rule::Connect { address, port } => 0x2_0000_0000_0000 + address as u64 * 0x1_0000 + port as u64,
                Rule::Names => 0,
            });
        }
        if let Rule::Names = rule {
            assert(is_names(*old(self), badge)) by { assert(rule_of(*old(self), i as int) == Some(Rule::Names)); }
            if kind == OUR_ADDRESS {
                let address = (about / 0x100 % 0x1_0000_0000) as u32;
                let names = self.names;
                self.configure(address, names);
                return Reply::Near(address, (about % 0x100) as u32);
            }
            if kind == SERVER {
                let address = self.address;
                self.configure(address, low);
                return Reply::Number(0);
            }
            if kind == ROUTER { return Reply::Router(low); }
            if kind == FOUND { return Reply::Number(if self.found(about / 0x1_0000_0000, low) { 0 } else { REFUSED }); }
        }
        Reply::Number(REFUSED)
    }
}

} // verus!
