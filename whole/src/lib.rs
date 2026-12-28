//! The whole system: proofs that use several of our libraries at once. (Proofs only: nothing here ever runs.)
//!
//! `files_and_kernel.rs`: the kernel and the file server. `calls.rs`: what system calls do, for programs. `between.rs`: that
//! nothing changes in between.
#![no_std]
#![allow(unused_imports)]

pub mod between;
pub mod calls;
pub mod files_and_kernel;
