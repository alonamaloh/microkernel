//! The verified part of the kernel. Everything outside this library
//! (main.rs and the files it includes) is trusted, not verified.
#![no_std]

pub mod context; // Arm-specific: saved registers and system-call decoding
pub mod ipc;     // portable: threads, queues, messages, scheduling
pub mod lock;    // portable: the kernel lock, and the way into the kernel
pub mod paging;  // Arm-specific: page tables
