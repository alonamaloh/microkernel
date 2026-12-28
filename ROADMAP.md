# What is missing for a usable, robust system

`UNPROVED.md` lists what is not *proved*. This list is about what the system cannot *do* yet, where it gives up too
early, and which limits are too small. Whoever finishes something removes it here, or says what is left.

Sizes of work: S is hours, M is days, L is weeks or more.

## 1. Robust: nothing may bring the system down, or make it useless

- [ ] A program can fill the whole disk, and then nobody can save anything. (M)
- [ ] When a server ends because of a mistake, nobody starts it again, and whoever asks it waits for ever. (M: disk, files, gate, names, clock, console)
- [ ] A server that never finishes blocks everybody, as servers have higher priorities. (M: find out, and start it again)
- [ ] A program that makes many calls gets slow next to others that only compute. (M, in the kernel's scheduler)
- [ ] Shutting down does not wait until the file server has finished. (S. The disk is safe at any moment, but the last changes may be lost.)
- [ ] After the disk has reported one error, the file server refuses everything until the next start. (M)
- [ ] Nobody checks the disk for blocks that have become unreadable or changed by themselves. (M: checksums)

## 2. No small limits

| What | Now | Where |
|---|---|---|
| [ ] Clients of the file server | 64 | `files.rs`, `mail.rs` (proved up to 1024) |
| [ ] Handles for files and folders | 512 | `handles/` |
| [ ] Clients of the server for the second disk | 64 | `exchange.rs` |
| [ ] Threads of all programs that the shell has started | 256 | `launcher.rs` |
| [ ] Rights to connect, of all programs | 64 | `launcher.rs`, `gate/`, `names.rs` |
| [ ] Files and places that one command can name | 4 | `launch.rs` |
| [ ] Connections of one program | 48 | `stack.rs` |
| [ ] Calls that can wait until a program accepts them | 4 | `stack.rs` |
| [ ] Computers that a listening program remembers | 64 | `gate/` |
| [ ] Bytes in a path | 512 | `handles/`, `files/` |
| [ ] Programs that print | 500 | `console.rs` |
| [ ] Cores | 32 | `lock.rs` |
| [ ] One kernel lock for all cores: this limits how much more many cores can do | | kernel (L) |

## 3. Usable: what people expect

- [ ] The shell: earlier lines with the arrow keys, completing names with Tab, moving in the line. (S)
- [ ] Moving and renaming files. When a file was changed, and how large it is. (M)
- [ ] The output of one program as the input of another, and into files. (M)
- [ ] A text editor. (M)
- [ ] A way to see what each program uses, and what it may do. (S)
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
