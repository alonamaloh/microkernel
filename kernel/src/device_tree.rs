//! Unverified. Finds out how much memory and which cores the machine has. QEMU describes
//! the machine in a "flattened device tree", at the start of RAM.

use crate::machine::HIGH;

pub const RAM: u64 = 0x4000_0000;
/// The programs' images start here. Everything before is for the device tree.
pub const END: u64 = RAM + 0x20_0000;

fn word(address: u64) -> u32 {
    u32::from_be(unsafe { ((HIGH + address) as *const u32).read_volatile() })
}

fn byte(address: u64) -> u8 {
    unsafe { ((HIGH + address) as *const u8).read_volatile() }
}

/// Does the text at this address, up to a 0, start with `s`?
fn starts_with(address: u64, s: &str) -> bool {
    s.bytes().enumerate().all(|(i, b)| byte(address + i as u64) == b)
}

/// The value of a property: big-endian words of 32 bits.
struct Value {
    address: u64,
    words: u64,
}

impl Value {
    fn word(&self, i: u64) -> u64 {
        assert!(i < self.words, "unexpected device tree");
        word(self.address + 4 * i) as u64
    }

    /// An address and a size, of 64 bits each: the `i`th of them.
    fn range(&self, i: u64) -> (u64, u64) {
        let double = |j| self.word(j) << 32 | self.word(j + 1);
        (double(4 * i), double(4 * i + 2))
    }
}

/// Call `f` for the property `reg` of every node whose name starts with `node`. This
/// says where devices are, and it is the number of a core.
fn for_each_reg(node: &str, f: impl FnMut(Value)) {
    for_each(node, "reg\0", f)
}

fn for_each(node: &str, property: &str, mut f: impl FnMut(Value)) {
    assert!(word(RAM) == 0xd00d_feed, "no device tree at the start of RAM");
    let (mut at, names) = (RAM + word(RAM + 8) as u64, RAM + word(RAM + 12) as u64);
    let mut inside = false;
    loop {
        let token = word(at);
        at += 4;
        match token {
            1 => {
                // A node begins. Its name follows.
                inside = starts_with(at, node);
                while byte(at) != 0 {
                    at += 1;
                }
                at = (at + 4) & !3;
            }
            2 => inside = false, // a node ends: properties come before inner nodes
            3 => {
                // A property: its length, its name, and then its value.
                let (length, name) = (word(at) as u64, names + word(at + 4) as u64);
                at += 8;
                if inside && starts_with(name, property) {
                    f(Value { address: at, words: length / 4 });
                }
                at = (at + length + 3) & !3;
            }
            4 => {}
            _ => return,
        }
    }
}

/// The boot loader leaves 32 random bytes for us, new ones each time. Whoever knows them can
/// compute all our random numbers, so this erases them: it works only once, and only before
/// this memory becomes read-only.
pub fn take_seed() -> Option<[u64; 4]> {
    let mut seed = None;
    for_each("chosen", "rng-seed\0", |v| {
        if v.words >= 8 {
            seed = Some(core::array::from_fn(|i| v.word(2 * i as u64) << 32 | v.word(2 * i as u64 + 1)));
        }
        for i in 0..v.words {
            unsafe { ((HIGH + v.address + 4 * i) as *mut u32).write_volatile(0) };
        }
    });
    // Zeros mean that somebody was here before.
    seed.filter(|s| *s != [0; 4])
}

/// Where RAM ends.
pub fn end_of_ram() -> u64 {
    let mut end = None;
    for_each_reg("memory", |v| {
        assert!(end.is_none() && v.words == 4 && v.range(0).0 == RAM, "unexpected memory layout");
        end = Some(RAM + v.range(0).1);
    });
    end.expect("no memory in the device tree")
}

/// The number by which the hardware knows each core. These need not be consecutive.
pub fn for_each_core(mut f: impl FnMut(u64)) {
    for_each_reg("cpu@", |v| {
        f(if v.words == 1 { v.word(0) } else { v.word(0) << 32 | v.word(1) })
    });
}

/// The interrupt controller has a part for each core. They are in a few ranges of
/// addresses, and this is the `i`th: start and end.
pub fn interrupts_per_core(i: u64) -> Option<(u64, u64)> {
    let mut found = None;
    for_each_reg("intc@", |v| {
        // The first range is the shared part.
        if 4 * (i + 2) <= v.words {
            let (start, size) = v.range(i + 1);
            found = Some((start, start + size));
        }
    });
    // Some machines list other things behind these ranges, but `virt` does not.
    found
}

/// The registers of the device that knows the date.
pub fn calendar() -> Option<u64> {
    let mut found = None;
    for_each_reg("pl031@", |v| found = Some(v.range(0).0));
    found
}

/// The IOMMU's registers: start and end.
pub fn iommu() -> Option<(u64, u64)> {
    let mut found = None;
    for_each_reg("smmuv3@", |v| found = Some((v.range(0).0, v.range(0).0 + v.range(0).1)));
    found
}

pub struct Pci {
    /// The registers that say which devices there are.
    pub configuration: u64,
    /// From here on, there is room for the registers of the devices themselves.
    pub registers: u64,
}

pub fn pci() -> Option<Pci> {
    let (mut configuration, mut registers) = (None, None);
    for_each_reg("pcie@", |v| configuration = Some(v.range(0).0));
    for_each("pcie@", "ranges\0", |v| {
        // Each has 7 words: the kind, the address on the bus, ours, and the size. Kind 2 is
        // for registers with 32-bit addresses. These are the same on the bus.
        for i in (0..v.words).step_by(7) {
            if v.word(i) >> 24 == 2 {
                registers = Some(v.word(i + 3) << 32 | v.word(i + 4));
            }
        }
    });
    Some(Pci { configuration: configuration?, registers: registers? })
}

/// The number of the interrupt that a PCI device uses. `at` says which device it is (its
/// number times 2048), and
/// `pin` which of the four interrupt lines of the bus it uses, from 1.
pub fn pci_interrupt(at: u32, pin: u32) -> Option<u64> {
    let mut mask = [0; 4];
    for_each("pcie@", "interrupt-map-mask\0", |v| mask = [0, 1, 2, 3].map(|i| v.word(i) as u32));
    let mut found = None;
    for_each("pcie@", "interrupt-map\0", |v| {
        // Each entry has 10 words: three for the place, the pin, the interrupt controller,
        // two we do not need, and then the kind, the number, and how it is signalled. Kind
        // 0 is shared by all cores, and starts at 32.
        for i in (0..v.words).step_by(10) {
            if v.word(i) as u32 == at & mask[0] && v.word(i + 3) as u32 == pin & mask[3] {
                assert!(v.word(i + 7) == 0, "unexpected kind of interrupt");
                found = Some(32 + v.word(i + 8));
            }
        }
    });
    found
}
