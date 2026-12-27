//! Unverified. Looks for a disk and a network card on the PCI bus at boot, and switches them
//! on. What programs get of them are only their own registers, not their place on the bus.

use crate::device_tree;
use crate::machine::{device_read, device_write};

/// QEMU puts the devices for programs on bus 0: up to 32, with 8 functions each.
const BUS_SIZE: u64 = 32 << 15;

/// Where the registers are that say which devices there are, as physical addresses.
pub fn configuration() -> Option<(u64, u64)> {
    device_tree::pci().map(|p| (p.configuration, p.configuration + BUS_SIZE))
}

/// The devices that we know.
#[derive(Clone, Copy)]
pub enum Kind {
    /// The first disk is ours.
    Disk,
    Network,
    /// The second one is for exchanging files with other computers.
    Exchange,
}

impl Kind {
    /// Their numbers in the virtio standard.
    fn number(self) -> u32 { match self { Kind::Disk | Kind::Exchange => 0x1042, Kind::Network => 0x1041 } }
}

/// How many pages of registers each has.
const PAGES: u64 = 4;

/// The registers of such a device, or where they would be if there were one.
pub fn registers(kind: Kind) -> Option<(u64, u64)> {
    let place = match kind { Kind::Disk => 0, Kind::Network => 1, Kind::Exchange => 2 };
    device_tree::pci().map(|p| p.registers + place * PAGES * 4096).map(|r| (r, r + PAGES * 4096))
}

/// A virtio device. Each field but the first is an offset in its registers.
pub struct Device {
    /// The number that comes with everything it reads or writes: see iommu.rs.
    pub stream: u64,
    pub common: u64,
    pub notify: u64,
    pub notify_step: u64,
    pub device: u64,
    pub interrupts: u64,
    /// Its number for the interrupt controller.
    pub interrupt: u64,
}

const VIRTIO: u32 = 0x1af4;

/// Find such a device and switch it on. It may access memory from now on, so the
/// IOMMU must be running.
pub fn find(kind: Kind) -> Option<Device> {
    let (start, end) = configuration()?;
    let registers = registers(kind)?.0;
    let at = (start..end)
        .step_by(1 << 12)
        .filter(|at| device_read(*at) == kind.number() << 16 | VIRTIO)
        .nth(matches!(kind, Kind::Exchange) as usize)?;
    let byte = |offset: u64| (device_read(at + (offset & !3)) >> (8 * (offset & 3))) & 0xff;

    // Its list of capabilities says where in its registers things are.
    let mut found = Device {
        stream: (at - start) >> 12, common: 0, notify: 0, notify_step: 0, device: 0,
        interrupts: 0, interrupt: device_tree::pci_interrupt(((at - start) >> 4) as u32, byte(0x3d))?,
    };
    let mut region = None;
    let mut next = byte(0x34) as u64;
    while next != 0 {
        let (kind, bar) = (byte(next + 3), byte(next + 4) as u64);
        let offset = device_read(at + next + 8) as u64;
        if byte(next) == 9 && (1..=4).contains(&kind) {
            assert!(region.is_none_or(|r| r == bar), "unexpected kind of device");
            assert!(offset < PAGES * 4096, "unexpected kind of device");
            region = Some(bar);
            match kind {
                1 => found.common = offset,
                2 => {
                    found.notify = offset;
                    found.notify_step = device_read(at + next + 16) as u64;
                }
                3 => found.interrupts = offset,
                4 => found.device = offset,
                _ => {}
            }
        }
        next = byte(next + 1) as u64;
    }

    // Put that region where we want it, after asking for its size.
    let bar = at + 0x10 + 4 * region?;
    device_write(bar, 0xffff_ffff);
    let size = !(device_read(bar) & !0xf) as u64 + 1;
    assert!(size == PAGES * 4096 && registers % size == 0, "unexpected kind of device");
    device_write(bar, registers as u32);
    device_write(bar + 4, (registers >> 32) as u32);
    // It may be asked for its registers, access memory, and interrupt.
    device_write(at + 4, 1 << 2 | 1 << 1);
    Some(found)
}
