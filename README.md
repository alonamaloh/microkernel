# A verified microkernel

A small microkernel for 64-bit Arm, written in Rust and proved correct with
[Verus](https://github.com/verus-lang/verus). It is an early prototype that
runs in QEMU.

## Getting started

You need an Apple silicon Mac with `rustup` and QEMU (`brew install rustup qemu`).

    tools/get-verus.sh      # once: fetch the exact Verus version we use
    tools/get-z3.sh         # once: and a newer solver than the one it comes with
    cd kernel
    ./check.sh              # check our proofs (about a minute)
    ./run.sh                # verify everything, build and boot (about 2 minutes)
    ./boot.sh               # boot the last build; `./boot.sh tcg` emulates
    MEMORY=4G ./boot.sh     # with more memory: this also runs a 3 GB program
    CORES=8 ./boot.sh       # with more cores: normally there are 4
    ./type.sh               # type at the shell, and check its answers
    ./attack.sh             # run hostile user programs
    ./attack.sh tcg         # the same, emulated: this notices more kinds of bugs
    ./stability.sh          # check the proofs under several solver seeds
    ./bench.sh              # measure system calls next to 10, 100 and 1000 programs
    MEMORY=4G ./bench.sh    # and next to 8000
    CORES=8 ./scale.sh      # measure how much several cores get done together

After booting, there is a small shell. It squares numbers, and knows the commands `list`,
`show`, `run`, `write`, `copy`, `folder` and `remove`, for what is on the disk: try
`run programs/hello`. The disk is made from the folder `disk/`, so you can put files there.
Changes are lost at the end, except with `KEEP=1 ./boot.sh`. (Then they last until something
in that folder or our programs changes, as the disk is made anew.) Ctrl-D ends the session;
Ctrl-A followed by X stops QEMU at any time.

## What is verified

`kernel/src/lib.rs` and the nine files it includes are verified:

| File | Contents |
|---|---|
| `system.rs` | The main theorems, about every possible run of the whole machine |
| `ipc.rs` | Threads, endpoints, capabilities, messages, scheduling |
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
apart can never disturb each other.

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

`fat/` reads and writes disks with the FAT32 file system. It is tested, but not verified, and it need
not be trusted either: only the file server uses it, which is an ordinary program.

Everything else in `kernel/` is trusted: `boot.s`, `machine.rs`, `cores.rs`, `mmu.rs`, `iommu.rs`, `pci.rs`,
`device_tree.rs`, `image.rs`, `log.rs`, `main.rs` and the linker script. So are the compiler and Verus itself.

## User programs

Nobody needs to trust the programs in `user/`. They are ordinary Rust, without
its standard library. Each file in `user/src/bin` is one program, and
`user/src/lib.rs` has what they share: system calls and `println!`.

To add a program, create `user/src/bin/<name>.rs` and add an entry to
`programs()` in `kernel/src/main.rs`, which says what it may do. Also raise the
number `PROGRAMS`. A program that prints needs
a badge of its own, up to `MAX_BADGE` in `console.rs`. Then use `./run.sh`.

A program that others start is made in another way: add its name to `children` in
`user/build.sh`. See `parent.rs` and `child.rs`.

To put a program on the disk, add it to `programs` in `kernel/make-disk.sh` too. When the
shell starts it, it can print, ask the clock server, read files, and has an endpoint of its
own: see `sleeper.rs`.

`trial/` is the first experiment with Verus, kept for reference.
