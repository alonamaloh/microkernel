# What is missing for a usable, robust system

`UNPROVED.md` lists what is not *proved*. This list is about what the system cannot *do* yet, where it gives up too
early, and which limits are too small. Whoever finishes something removes it here, or says what is left.

Sizes of work: S is hours, M is days, L is weeks or more.

## 1. Robust: nothing may bring the system down, or make it useless

- [ ] One program can take all of the disk that programs can have: 15 of 16 parts. The rest is for the user. A limit for each program is missing. (S)
- [ ] When a server ends because of a mistake, nobody starts it again. Whoever asks it waits for ever, and if that is the
      launcher, then the machine even switches itself off, as nothing can happen any more. (M) Done for `names.rs`, which
      reads what strangers send: the kernel tells the launcher, and only the network is gone. Missing: disk, files,
      second disk, gate, clock, console, and starting any of them again.
- [ ] A server that never finishes blocks everybody, as servers have higher priorities. (M: find out, and start it again)
- [ ] After the disk has reported one error, the file server refuses everything until the next start. (M)
- [ ] Nobody checks the disk for blocks that have become unreadable or changed by themselves. (M: checksums)

## 2. No small limits

Raised on 2026-12-28, by constants that can go up further. What still costs too much, or needs another design:

| What | Now | What it needs |
|---|---|---|
| [ ] Clients of the file server | 1 for 2 MB of memory, up to 1024 | Each has a buffer of 64 KB all the time. Clients could bring their own. |
| [ ] Handles for files and folders | 2048 | The table is searched from the beginning. |
| [ ] Clients of the server for the second disk | 128 | the same |
| [ ] Threads of all programs that the shell has started | 1024, or about 900 with 512 MB | Every thread has 80 slots, whether or not it needs them. |
| [ ] Rights to connect, of all programs | 255 | The gate compares each packet with all of them. |
| [ ] Files and places that one command can name | 16 | |
| [ ] Connections of one program | 16, or 256 if it listens | smoltcp looks at all of them for each packet. |
| [ ] Computers that a listening program remembers | 64 | |
| [ ] Bytes in a path | 1024 | |
| [ ] One kernel lock for all cores: this limits how much more many cores can do | | another kernel design (L) |

## 3. Usable: what people expect

- [ ] Moving folders (`move` copies files, and then removes the old one). When a file was changed. (M)
- [ ] Building programs on the system itself, or running those of others: a C library, or the standard library of Rust. (L)
- [ ] IPv6, and UDP for programs. (M)
- [ ] A screen with windows, a mouse, and sound. (L)
- [ ] Several users, each with their own folder and password. (M)
- [ ] Installing and updating the system and programs, with signatures. (M)

## 4. Real hardware

- [ ] Start on a real computer, such as a Raspberry Pi 5 or a server with UEFI. (L. Needs the machine.)
- [ ] USB, for keyboards and disks. NVMe disks. Real network cards. (L)
- [ ] Saving power: cores that sleep, and standby. (M)

## 5. Then harden it

In the order of `UNPROVED.md`: the kernel and what the file server relies on, for messages and for what is in memory;
the launcher's and the gate's system calls; the unverified code in the kernel; encryption.
