//! How stacks talk to the gate, which has the network card: see gate/DESIGN.md. The gate looks at every packet, and
//! only lets through what the rule of its sender allows.

use crate::{Error, LiveView, Memory, Receiver, Sender, SEND};
use core::sync::atomic::Ordering::{Acquire, Release};
pub use gate::{ADDRESS, CONNECT, FIRST, FOUND, HARDWARE, LISTEN, OUR_ADDRESS, REFUSED, REMOVE, ROUTER, RULE, SERVER};

/// The largest packet.
pub const LARGEST: usize = 1500;

// What arrives comes in this memory. The first word says how many there have been. Then there are places for so
// many packets, each with its length in front.
pub const IN_PAGES: usize = 16;
pub const PLACES: usize = 31;
pub const PLACE: usize = 2048;
/// What a client sends goes here. The first word says how many of the others it has read.
pub const OUT_PAGES: usize = 1;

/// Copy a packet from shared memory, beginning with this word.
pub fn copy_from(view: &LiveView, first: usize, to: &mut [u8]) {
    for (bytes, word) in to.chunks_mut(8).zip(view[first..].iter()) {
        bytes.copy_from_slice(&word.load(Acquire).to_le_bytes()[..bytes.len()]);
    }
}

pub fn copy_to(view: &LiveView, first: usize, from: &[u8]) {
    for (bytes, word) in from.chunks(8).zip(view[first..].iter()) {
        let mut all = [0; 8];
        all[..bytes.len()].copy_from_slice(bytes);
        word.store(u64::from_le_bytes(all), Release);
    }
}

/// The gate writes this in place of the number of packets when it has started again, and has forgotten us.
pub const FORGOTTEN: u64 = u64::MAX;

/// Our connection to the gate.
pub struct Wire {
    gate: Sender,
    reply: Receiver,
    incoming: LiveView,
    outgoing: LiveView,
    taken: u64,
}

impl Wire {
    /// Meet the gate. It lends us memory, which comes into two slots from `slot` on, and which we map at `place`. It
    /// will signal `events` when something has arrived.
    pub fn connect(gate: Sender, reply: Receiver, events: Receiver, slot: u64, place: usize) -> Result<Wire, Error> {
        let memory = |kind: u64, i: usize, pages: usize| {
            let m = gate.call_into(kind << 56, reply, slot + i as u64)?;
            if m.value != 0 || !m.gift { return Err(Error::NoCapability); }
            Memory { slot: slot + i as u64, pages, first: 0 }.live(place + i * IN_PAGES, kind == ::gate::OUT)
        };
        let incoming = memory(::gate::IN, 0, IN_PAGES)?;
        let outgoing = memory(::gate::OUT, 1, OUT_PAGES)?;
        gate.send_with(::gate::WAKE << 56, crate::Gift { slot: events.0, rights: SEND })?;
        Ok(Wire { gate, reply, incoming, outgoing, taken: 0 })
    }

    /// Has the gate started again? Then we cannot use this any more.
    pub fn is_lost(&self) -> bool { self.incoming[0].load(Acquire) == FORGOTTEN }

    pub fn ask(&self, kind: u64, about: u64) -> Option<u64> {
        self.gate.call(kind << 56 | about, self.reply).ok().filter(|n| *n != REFUSED)
    }

    /// The next packet that has arrived, if there is one. Returns its length.
    pub fn receive(&mut self, to: &mut [u8; PLACE]) -> Option<usize> {
        if self.incoming[0].load(Acquire) == self.taken || self.is_lost() { return None; }
        let first = (1 + self.taken as usize % PLACES) * PLACE / 8;
        let length = (self.incoming[first].load(Acquire) as usize).min(LARGEST);
        copy_from(&self.incoming, first + 1, &mut to[..length]);
        self.taken += 1;
        self.outgoing[0].store(self.taken, Release);
        Some(length)
    }

    /// If the gate does not let it through, then it is lost, like others in the network.
    pub fn send(&mut self, packet: &[u8]) {
        if packet.len() <= LARGEST {
            copy_to(&self.outgoing, 1, packet);
            let _ = self.ask(::gate::SEND, packet.len() as u64);
        }
    }
}
