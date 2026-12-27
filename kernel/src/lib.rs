//! The verified part of the kernel. Everything outside this library
//! (main.rs and the files it includes) is trusted, not verified.
#![no_std]
#![allow(non_shorthand_field_patterns)] // caused by the verus! macro

/// For arguments that only exist in proofs.
pub use vstd::prelude::Ghost;

pub mod captable; // portable: the slots for capabilities of all threads
#[path = "../../files/src/contract.rs"]
pub mod contract; // proofs only: what the file server relies on
pub mod context; // Arm-specific: saved registers and system-call decoding
pub mod ids; // Arm-specific: what the MMUs of the cores may remember
pub mod ipc;     // portable: threads, queues, messages, scheduling
#[allow(dead_code)] // one field is only for proofs
pub mod lock;    // portable: the kernel lock, and the way into the kernel
pub mod promises; // portable: what a server can rely on
pub mod rings;   // portable: which slots hold capabilities for the same object
pub mod secrets; // proofs only: what a program can learn from the kernel
pub mod sides; // proofs only: groups that share nothing learn nothing about each other
pub mod sizes;   // proofs only: how many cores, threads and endpoints there are
pub mod space;   // Arm-specific: the page tables of one address space
pub mod spaces;  // portable: all address spaces
pub mod streams; // Arm-specific: which device may use which page tables
pub mod turns; // proofs only: nobody can get in front of those who wait
pub mod system;  // proofs only: the whole machine, and what is true of every run
