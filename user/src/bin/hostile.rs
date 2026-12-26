//! The hostile program that kernel/attack.sh runs in place of sender.rs. It is
//! in assembly because it checks every register.
#![no_std]
#![no_main]

use user as _; // for the start of the program, and the panic handler

core::arch::global_asm!(include_str!("../hostile.s"));
