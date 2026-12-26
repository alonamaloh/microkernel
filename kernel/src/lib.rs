//! The verified part of the kernel. Everything outside this library
//! (main.rs and the files it includes) is trusted, not verified.
#![no_std]
#![allow(non_shorthand_field_patterns)] // caused by the verus! macro

pub mod context; // Arm-specific: saved registers and system-call decoding
pub mod ipc;     // portable: threads, queues, messages, scheduling
#[allow(dead_code)] // one field is only for proofs
pub mod lock;    // portable: the kernel lock, and the way into the kernel
pub mod paging;  // Arm-specific: page tables
pub mod space;   // Arm-specific: the next page tables, not in use yet
pub mod system;  // proofs only: the whole machine, and what is true of every run
