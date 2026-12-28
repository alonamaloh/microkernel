//! What one can ask `names.rs`, which finds the addresses of other computers. See gate/DESIGN.md.

// As elsewhere, the kind of a request is in the upper 8 bits.
/// From a stack: up to 7 characters of the name that it is for, from here on. (See `Text::part`.)
pub const HOST: u64 = 1;
/// Find its address, and tell the gate. The answer comes when that is done: 0, or `FAILED`.
pub const FIND: u64 = 2;
/// So many characters of a name are in one message, after a byte that says which part it is.
pub const PART: usize = 6;
/// From the launcher: a part of a name.
pub const TEXT: u64 = 3;
/// This name is for the stack with this number at the gate.
pub const BIND: u64 = 4;
/// That stack is gone.
pub const FORGET: u64 = 5;

pub const FAILED: u64 = u64::MAX;

/// The launcher has this badge. Stacks have their number at the gate.
pub const LAUNCHER: u64 = 0;
