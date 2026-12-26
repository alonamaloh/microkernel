//! Unverified. Finds out how much memory the machine has. QEMU describes the
//! machine in a "flattened device tree", at the start of RAM.

use crate::machine::HIGH;

pub const RAM: u64 = 0x4000_0000;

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

/// Where RAM ends. This has to be called while the boot table is in use.
pub fn end_of_ram() -> u64 {
    assert!(word(RAM) == 0xd00d_feed, "no device tree at the start of RAM");
    let (mut at, names) = (RAM + word(RAM + 8) as u64, RAM + word(RAM + 12) as u64);
    let mut in_memory_node = false;
    loop {
        let token = word(at);
        at += 4;
        match token {
            1 => {
                // A node begins. Its name follows.
                in_memory_node = starts_with(at, "memory");
                while byte(at) != 0 {
                    at += 1;
                }
                at = (at + 4) & !3;
            }
            2 | 4 => {} // a node ends, or nothing
            3 => {
                // A property: its length, its name, and then its value.
                let (length, name) = (word(at) as u64, names + word(at + 4) as u64);
                at += 8;
                if in_memory_node && starts_with(name, "reg\0") {
                    // Address and size, of 64 bits each. There is only one range.
                    let field = |i| (word(at + i) as u64) << 32 | word(at + i + 4) as u64;
                    assert!(length == 16 && field(0) == RAM, "unexpected memory layout");
                    return RAM + field(8);
                }
                at = (at + length + 3) & !3;
            }
            _ => panic!("no memory in the device tree"),
        }
    }
}
