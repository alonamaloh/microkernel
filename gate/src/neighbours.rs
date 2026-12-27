//! Other computers in our own network: which hardware address belongs to which IP address (ARP). Packets for all
//! others go to the router. If something here is wrong, or if somebody lies to us, then packets go to the wrong
//! computer nearby. The network could always do that. So all that is proved is that nothing can go wrong with
//! the code itself, whatever arrives.

use vstd::prelude::*;

verus! {

pub const KNOWN: usize = 64;
/// How long a question or an answer is, with the header of the packet.
pub const LENGTH: usize = 42;

pub type Hardware = [u8; 6];

pub struct Neighbours {
    /// Our own.
    pub hardware: Hardware,
    pub address: u32,
    /// Which addresses are in our network: those that begin with the same `prefix` bits. All others are behind the router.
    pub prefix: u32,
    pub router: u32,
    pub list: [(u32, Hardware); KNOWN],
    pub next: usize,
}

pub open spec fn has_room(n: Neighbours) -> bool { n.next < KNOWN && n.prefix <= 32 }

fn number(b: &[u8], i: usize) -> u32
    requires i + 3 < b@.len(),
{
    (b[i] as u32) * 0x100_0000 + (b[i + 1] as u32) * 0x1_0000 + (b[i + 2] as u32) * 0x100 + b[i + 3] as u32
}

fn put(b: &mut [u8; LENGTH], i: usize, n: u32)
    requires i + 3 < LENGTH,
{
    b[i] = (n / 0x100_0000) as u8;
    b[i + 1] = (n / 0x1_0000 % 0x100) as u8;
    b[i + 2] = (n / 0x100 % 0x100) as u8;
    b[i + 3] = (n % 0x100) as u8;
}

fn copy(b: &mut [u8; LENGTH], i: usize, from: &Hardware)
    requires i + 5 < LENGTH,
{
    let mut k = 0;
    while k < 6
        invariant i + 5 < LENGTH,
        decreases 6 - k,
    {
        b[i + k] = from[k];
        k += 1;
    }
}

impl Neighbours {
    pub fn new(hardware: Hardware) -> (n: Neighbours)
        ensures has_room(n),
    {
        Neighbours { hardware, address: 0, prefix: 0, router: 0, list: [(0, [0; 6]); KNOWN], next: 0 }
    }

    pub fn configure(&mut self, address: u32, prefix: u32, router: u32)
        requires has_room(*old(self)),
        ensures has_room(*final(self)),
    {
        self.address = address;
        self.prefix = if prefix <= 32 { prefix } else { 32 };
        self.router = router;
    }

    /// Where a packet for this address goes first.
    pub fn first_stop(&self, to: u32) -> u32
        requires has_room(*self),
    {
        let is_near = self.prefix > 0 && (to ^ self.address) >> (32 - self.prefix) == 0;
        if is_near { to } else { self.router }
    }

    /// The hardware address for this one, if we know it. Packets for all go to all.
    pub fn find(&self, address: u32) -> Option<Hardware>
        requires has_room(*self),
    {
        if address == 0xffff_ffff { return Some([255; 6]); }
        let mut i = 0;
        while i < KNOWN
            decreases KNOWN - i,
        {
            if address != 0 && self.list[i].0 == address { return Some(self.list[i].1); }
            i += 1;
        }
        None
    }

    fn learn(&mut self, address: u32, hardware: Hardware)
        requires has_room(*old(self)),
        ensures has_room(*final(self)),
    {
        if address == 0 { return; }
        let mut i = 0;
        while i < KNOWN
            invariant has_room(*self),
            decreases KNOWN - i,
        {
            if self.list[i].0 == address {
                self.list[i] = (address, hardware);
                return;
            }
            i += 1;
        }
        self.list[self.next] = (address, hardware);
        self.next = if self.next + 1 < KNOWN { self.next + 1 } else { 0 };
    }

    /// A question to all: who has this address?
    pub fn question(&self, about: u32) -> (b: [u8; LENGTH]) {
        self.message(1, &[255; 6], &[0; 6], about)
    }

    fn message(&self, kind: u8, to: &Hardware, about: &Hardware, address: u32) -> (b: [u8; LENGTH]) {
        // 0x0806 is ARP. Then: Ethernet (1), IPv4 (0x0800), with addresses of 6 and 4 bytes.
        let mut b = [0u8; LENGTH];
        copy(&mut b, 0, to);
        copy(&mut b, 6, &self.hardware);
        b[12] = 8;
        b[13] = 6;
        b[15] = 1;
        b[16] = 8;
        b[18] = 6;
        b[19] = 4;
        b[21] = kind;
        copy(&mut b, 22, &self.hardware);
        put(&mut b, 28, self.address);
        copy(&mut b, 32, about);
        put(&mut b, 38, address);
        b
    }

    /// Something has arrived that is no IP packet. Returns an answer, if it is a question about us. Only what
    /// is meant for us teaches us anything.
    pub fn hear(&mut self, b: &[u8]) -> (r: Option<[u8; LENGTH]>)
        requires has_room(*old(self)),
        ensures has_room(*final(self)),
    {
        if b.len() < LENGTH || b[12] != 8 || b[13] != 6 || b[14] != 0 || b[15] != 1 || b[16] != 8 || b[17] != 0 || b[18] != 6 || b[19] != 4 || b[20] != 0 { return None; }
        if self.address == 0 || number(b, 38) != self.address { return None; }
        let from: Hardware = [b[22], b[23], b[24], b[25], b[26], b[27]];
        let address = number(b, 28);
        self.learn(address, from);
        if b[21] == 1 { Some(self.message(2, &from, &from, address)) } else { None }
    }
}

} // verus!
