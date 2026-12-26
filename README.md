# A verified microkernel

A small microkernel for 64-bit Arm, written in Rust and proved correct with
[Verus](https://github.com/verus-lang/verus). It is an early prototype that
runs in QEMU.

## Getting started

You need an Apple silicon Mac with `rustup` and QEMU (`brew install rustup qemu`).

    tools/get-verus.sh      # once: fetch the exact Verus version we use
    cd kernel
    ./check.sh              # check our proofs (about 2 seconds)
    ./run.sh                # verify everything, build and boot (about 20 seconds)
    ./boot.sh               # boot the last build; `./boot.sh tcg` emulates
    ./type.sh               # type at the shell, and check its answers
    ./attack.sh             # run hostile user programs (about 15 seconds)
    ./stability.sh          # check the proofs under several solver seeds

After booting, you can type numbers at a small shell. Ctrl-D ends the session;
Ctrl-A followed by X stops QEMU at any time.

## What is verified

`kernel/src/lib.rs` and the five files it includes are verified:

| File | Contents |
|---|---|
| `system.rs` | The main theorems, about every possible run of the whole machine |
| `ipc.rs` | Threads, endpoints, capabilities, messages, scheduling |
| `lock.rs` | The kernel lock, and the one way into the kernel |
| `context.rs` | Saved registers and system-call decoding |
| `paging.rs` | Page tables |

Everything else is trusted: `boot.s`, `machine.rs`, `mmu.rs`, `main.rs`, the
linker script, the compiler and Verus itself. The user programs, in
`user.s`, `user_keyboard.s` and `user_sender.s`, are demonstrations that nobody needs to trust.

`trial/` is the first experiment with Verus, kept for reference.
