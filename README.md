# A verified microkernel

An operating system for 64-bit Arm, built around a small kernel, and written in Rust. We prove mathematically that
its most important parts do what they should, with [Verus](https://github.com/verus-lang/verus). The goal is a whole
system without security holes, with a proof of that. We are not there yet.

> **This is a prototype. Do not rely on it for security.** Important parts are not proved, nobody outside of the project
> has reviewed it, and it only runs in the emulator QEMU, not on real computers.

What it can do: run many programs on several cores, with a shell, a text editor, files that survive a power failure, and
the network, including `https`. Programs have no rights by themselves. They can only use what you name when you start
them: `edit +notes.txt` can change that one file, and `fetch https://www.debian.org/` can only connect to there.

**Proved**, among other things:

- The kernel keeps threads apart that nobody can connect, in every possible run of the machine: any number of steps, on any
  number of cores. For two programs that you start from the shell, this is only proved for each single step, not yet for whole runs.
- A page of memory never has two writers, and whoever takes memory back really has it alone.
- The file system does exactly what its specification says. If the power fails, the old files are there, or the new ones.
- The file server and the kernel together: a program can only read or change the files that you have named, and those in
  its own folder. This relies on some code and assumptions that are not proved.
- The rules that decide which network packets may leave, and whom the others are for.

**Not proved**, among other things: about 1,950 lines of the kernel that deal with the hardware, the start of the system,
most of what drivers and servers do around their verified parts, and the libraries for encryption and TCP/IP. We also rely
on the hardware, the Rust compiler, and Verus itself.

[UNPROVED.md](UNPROVED.md) is the honest list of what is not proved, and of what could go wrong because of that.
[ROADMAP.md](ROADMAP.md) says what the system cannot do yet.

**To try it**, you need a Mac with Apple silicon, `rustup` and QEMU:

    brew install rustup qemu
    export PATH="$(brew --prefix rustup)/bin:$PATH"
    git clone https://github.com/alonamaloh/microkernel.git
    cd microkernel
    tools/get-verus.sh && tools/get-z3.sh
    cd kernel && ./run.sh

This checks the proofs of the kernel, builds everything, and starts the system. The first time, that takes about 5 minutes.
Then try `help`, `list`, `guess` or `edit +notes.txt`. Ctrl-D ends it.

## Getting started

You need an Apple silicon Mac with `rustup` and QEMU (`brew install rustup qemu`). Some tests also
need OpenSSL (`brew install openssl`).

    tools/get-verus.sh      # once: fetch the exact Verus version we use
    tools/get-z3.sh         # once: and a newer solver than the one it comes with
    cd kernel
    ./check.sh              # check all proofs, and run the tests that need no QEMU (some minutes)
    ./run.sh                # check the kernel's proofs, build and boot (about 4 minutes the first time)
    ./boot.sh               # boot the last build; `./boot.sh tcg` emulates
    MEMORY=4G ./boot.sh     # with more memory
    CORES=8 ./boot.sh       # with more cores: normally there are 4
    ./type.sh               # boot a demo with many tests, type at the shell, check answers
    ./net.sh                # test the network, between the system and this Mac
    ./random.sh             # test that random numbers differ after each start
    ./crash.sh              # stop the machine at random moments, and check the disk
    ./fail.sh               # make servers fail all the time: they have to start again
    ./attack.sh             # run hostile user programs
    ./attack.sh tcg         # the same, emulated: this notices more kinds of bugs
    ./stability.sh          # check the proofs under several solver seeds
    ./test-all.sh           # all of this, on a copy, with 1 to 20 cores
    ./bench.sh              # measure system calls next to 10, 100 and 1000 programs
    MEMORY=4G ./bench.sh    # and next to 8000
    CORES=8 ./scale.sh      # measure how much several cores get done together

After booting, there is a small shell, and `help` shows what it knows. It runs programs from
the disk: try `guess`, or `primes 3000000 4`. With `&` at the end, they run in the
background. `A | B` gives what A prints to B, and `A > FILE` saves it. `edit +FILE` is a text editor.
Tab completes names, and the arrow keys bring back earlier lines. Ctrl-C stops the one in front. `fetch https://www.debian.org/` shows a web page, and
after `PORT=8080 ./boot.sh`, `serve / :80` lets a browser on the Mac see the disk at
http://localhost:8080. The disk is made from the folder `disk/`, so you can put files there.
Changes are lost at the end, except with `KEEP=1 ./boot.sh`. (Then they last until something
in that folder or our programs changes, as the disk is made anew.) Ctrl-D ends the session;
Ctrl-A followed by X stops QEMU at any time.

There are two disks. The first one is the system's own. `tools/disk/target/release/disk` reads and
writes it on the Mac: call it without arguments to see how. The second one is an ordinary FAT32
disk, made from the folder `exchange/`, which every other computer can read. In the shell, its files
begin with `fat:`, as in `copy fat:readme.txt mine.txt`.

## What is verified

`kernel/src/lib.rs` and these files, which it includes, are verified:

| File | Contents |
|---|---|
| `system.rs` | The main theorems, about every possible run of the whole machine |
| `ipc.rs` | Threads, endpoints, capabilities, messages, scheduling |
| `promises.rs` | What a server can rely on: genuine badges, and buffers that nobody else sees |
| `contract.rs` | The same in few words, for the proofs of the file server |
| `secrets.rs` | What a program can learn from the answers of the kernel: a short list |
| `sides.rs` | If two groups of threads share nothing, neither learns anything about the other, ever |
| `ids.rs` | What the MMUs of the cores may remember, and when they have to forget it |
| `streams.rs` | Which device may use which page tables: what the IOMMU is told, and when |
| `turns.rs` | Getting in front of a thread that waits for a core is limited, so everybody gets a turn |
| `lock.rs` | The kernel lock, for which cores queue, and the one way into the kernel |
| `captable.rs` | The slots for capabilities of all threads |
| `context.rs` | Saved registers and system-call decoding |
| `sizes.rs` | How many cores, threads and endpoints there are: the proofs hold for any number |
| `rings.rs` | Which slots hold capabilities for the same object |
| `spaces.rs` | All address spaces |
| `space.rs` | The page tables of one address space |

The main theorem, `theorem_integrity`, is about a *policy*: a list of the
capabilities that each thread may ever hold. Threads can pass on capabilities
that carry the `grant` right, so the policy has to take that into account. If
it does, then no thread ever holds anything outside it, and threads that it keeps
apart can never disturb each other. This does not cover two programs that the launcher has started, as it controls
the threads of both: see [UNPROVED.md](UNPROVED.md).

Memory works the same way. A capability for some pages, however many, lets a
thread map them into its address space. The owner can split them, lend them, take
them back, or move them to somebody else, by rules like those of Rust's borrow
checker:

- A page never has more than one writer.
- Unless the page is *live*, nobody else can read it while it has one.

`theorem_one_writer_on_machine` says that this is true of the real page tables,
and of the translations that the cores remember. `theorem_revoke` says that when
an owner takes something back, no copy is left anywhere.

Programs can start others, with threads, endpoints, slots for capabilities and pages
that they own. One capability covers a whole range of these, and can be split. Whoever controls a thread can also stop it, and take
back everything that it had. This includes memory for its page tables: whoever
creates a program provides that, and cannot touch it until the program is gone.
A program can map up to 128 TB, with pages of 4 KB, 2 MB and 1 GB.
`theorem_code_is_constant` says that nobody can
change a page while it can be executed.

A program can also have several threads in one address space. Whoever controls a thread
can let it into their own, and then it sees all memory there. In the policy, threads that
may ever be together like that form a *group*. Threads of different groups stay apart in
every run. `Team` in the library is the safe way to use this: Rust checks that no two
threads get in each other's way.

Devices follow the same rules. The disk accesses memory through an IOMMU, a page table for
devices, and for the kernel this is the address space of a thread that never runs. Its
driver, `user/src/bin/disk.rs`, is an ordinary program: it can only let the disk use memory
that it could lend to any other program. In the proofs, a device can use *any* address
space at any time (`Step::Dma` in `system.rs`), and all theorems hold regardless.

The registers of a device are a piece of memory that programs can have a capability for,
like any other. But they are never code or page tables.

`queue/` is verified too: a fast queue between two programs, through live pages.
Its theorems say that every item arrives, in order, and that neither side sleeps
through a wake-up, if both use this library. If one side does not, the other may
receive nonsense, but it never goes out of bounds.

`handles/` is verified as well. It is the rule for who may use which files. The file server
knows no users and no lists of permissions: whoever has a *handle* for a folder may use what
is in it, and can make narrower ones for others, such as for a folder further down, or only
for reading. Its theorem says that nobody ever gets a wider one like that. All else is up to
whoever gives out handles. Our shell gives each program a folder of its own, `data/NAME`, and
the files and folders that you name after it: only for reading, unless there is a `+` before
the name. It is the same in the network: a program can only connect to what you name, as in
`fetch https://www.debian.org/`. Another shell could have users instead, or anything else.
These handles are *final*: a program can neither pass them on nor have others made from them.

`random/` is verified too: it makes random numbers with ChaCha20. The proof says that it computes
exactly what the first half of the file describes, which one can compare with RFC 8439, that it
gives out each part of the stream once, and that it keeps nothing it has given out. (That
nobody can guess the numbers is what cryptographers believe about ChaCha20. Nobody can prove it.)
The secret seed comes from the boot loader, here QEMU. The kernel passes it to one server and
erases its own copy. Without a seed, that server refuses to answer. See `Randomness` in the library.

`files/` is a verified file system, with a format of our own. Its theorems say:

- By a handle, nobody learns anything about other files, or changes them.
- Whatever a program asks for, and however often, it only changes what the user has named with a `+`,
  and what is in its own folder (`theorem_program_changes`), and only learns about what the user has
  named (`theorem_program_learns`).
- Together with the kernel, this is true for every run of the machine, whatever other programs do. This assumes that the file
  server makes its system calls correctly, and that programs begin with the right handles, and get no others from elsewhere
  (`theorem_program` in `together.rs`, and `theorem_contract` in the kernel's `promises.rs`. `whole/` makes one
  theorem of both.)
- Every request does exactly what the specification says. If the power fails at any moment, then
  either the old files are there, or the new ones.
- No space is lost.

The file server and the shell use this code. [files/DESIGN.md](files/DESIGN.md) explains how it works, and
what the chain of proofs does not cover yet.

`fat/` reads and writes disks with the FAT32 file system, for exchanging files with other computers. It
is tested, but not verified, and it need not be trusted with anything else: only the server for the
second disk uses it. 

`gate/` has the verified rules of the network. The library [smoltcp](https://github.com/smoltcp-rs/smoltcp) does TCP/IP,
but nobody trusts it: each right to connect has a copy of it in a program of its own (`stack.rs`), and the *gate*
looks at every packet. So if somebody finds a mistake in it, they only get the connection that they have anyway.
See [gate/DESIGN.md](gate/DESIGN.md).

`tls/` makes encrypted connections for `https`, with the libraries
[rustls](https://github.com/rustls/rustls) and [ring](https://github.com/briansmith/ring) and Mozilla's
list of certificate authorities, which is part of the program: updating it means building a new
version. This runs in the program that wants to talk, so not even the stack sees the
text. It needs random numbers and the date, and refuses to connect without them.

Everything else in `kernel/` is trusted: `boot.s`, `machine.rs`, `cores.rs`, `mmu.rs`, `iommu.rs`, `pci.rs`, `programs.rs`,
`device_tree.rs`, `image.rs`, `log.rs`, `main.rs` and the linker script. So are the compiler and Verus itself.

[UNPROVED.md](UNPROVED.md) is the complete list of what we rely on without proofs, and of what is left to do.

## User programs

Nobody needs to trust the programs in `user/`. They are ordinary Rust, without
its standard library. Each file in `user/src/bin` is one program, and
`user/src/lib.rs` has what they share: system calls and `println!`.

To add a program that is there at boot, create `user/src/bin/<name>.rs` and add it to
`kernel/src/programs.rs`, which says what it may do. A program that prints needs
a badge of its own, up to `PAGE_CLIENTS` in `console.rs`. Then use `./run.sh`.

A program that others start is made in another way: add its name to `children` in
`user/build.sh`. See `parent.rs` and `child.rs`.

To put a program on the disk, add it to `programs` in `kernel/make-disk.sh` too. It can
print, read what the user types, ask the clock server for the time and date, get random numbers, have a heap, read files, use the network, and
borrow memory and more threads from the launcher: see `session` in the library, and `primes.rs`.

`trial/` is the first experiment with Verus, kept for reference.

## License

[MIT](LICENSE). The libraries by others that the build downloads, such as `ring`, `rustls`, `smoltcp` and `vstd`, have
their own licenses. They are not in this repository, but parts of them end up in the programs that it builds.
