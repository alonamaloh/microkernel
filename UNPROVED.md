# What is not proved yet

The goal of this project is a whole system without security holes, and a formal proof of that.
This list says what is missing. Whoever adds something without a proof adds it here, with what
could go wrong because of it. Whoever proves something removes it.

Sizes are lines without blank lines and comments, counted on 2026-12-28.

## The statement that we want in the end

Proved parts do not make a proved system. We want theorems about all of it, in words that a user
understands, such as:

> A program can only read or change the files that the user has named after it, and those in its
> own folder.

- [ ] For files: from the shell, through the file server and the kernel, down to the disk. This
      is proved for the file server and the kernel together, for every run of the machine. Missing are
      the system calls of the file server, the launcher and the disk driver: see `files/DESIGN.md`.
- [ ] For the network: a program only connects to what the user has named. The rules for packets are proved, and
      the kernel keeps programs apart. Missing are the gate's network card, and how the launcher asks for rights:
      see `gate/DESIGN.md`.
- [ ] For secrets: what is sent with `https` can only be read by the computer with that name

For secrets, we have only pieces.

## 1. Promises that the kernel does not make

- [ ] **Two programs from the same launcher.** `theorem_integrity` says nothing about them. It asks for a list of all that each
      thread may ever hold, and whoever controls two threads could give both the same, or let them into one address space. The
      launcher controls the threads of all programs, so for that theorem they are all in one group. What is proved:
      each single step of a program disturbs no other one, as long as they share nothing at that moment (`lemma_step_integrity`).
      And for files, `theorem_program` holds for each program. Missing: that programs share nothing in every run,
      because the launcher never gives them the same. If it did, then one program could read or change another.
- [ ] **Secrets.** Proved: who can have memory in their address space; that the answers to a program's own
      system calls depend only on a short list of things that it has capabilities for (`secrets.rs`); and
      that if two groups of threads share nothing, then nothing that one of them does or knows makes any
      difference for the other, after any number of steps (`theorem_secrets` in `sides.rs`). Not proved:
      what servers tell their clients about others, except for files. And programs can pass on memory without
      clearing it. (The launcher clears what it lends. The kernel does not clear anything for programs.)
- [ ] **Timing.** Programs can learn something by measuring how long things take. Processors do
      not promise enough for a complete proof, but one can make this harder.
- [ ] **Availability.** Proved: programs cannot get a higher priority than others. And whoever waits for a core gets it
      after the others in front have had a limited number of turns: getting in front costs credit, and new credit only
      comes at the end of the queue. (`turns.rs` proves this for each step. That it adds up to a limit over many steps
      is an argument in words.) That all these turns together are no longer than one whole
      turn is up to `enter` in `main.rs`, and is not proved. The launcher keeps some memory and
      threads for starting programs. And no request
      can clog a server, so that it could not answer others (`theorem_never_clogged`). Not proved: that our servers, which have higher priorities, always finish,
      and that they never fail. When one of a server's checks fails, it starts again by itself (`user/src/restart.rs`, 90 lines
      with assembly, tested by `kernel/fail.sh`): if that is wrong, then the server could go on with something left of its old state.
      Programs that had files open lose them then. What is proved: a server starting again gives nobody
      a number that somebody else could still have, as long as `files.rs`, `exchange.rs` and `gate.rs` remember the last one.
      This does not help if the launcher fails, if a stack is too small (the kernel stops the server for that), or before the
      disk driver has checked the disk. Then everything can stop.
      One that does not would block everybody. One program can take the disk space of all
      others, but the last sixteenth is only for the user.

## 2. What the theorems about the kernel rely on

If something here is wrong, then they may not be true for the real machine.

- [ ] **Our unverified code in the kernel**, about 1,950 lines:

  | File | Lines | If it is wrong |
  |---|---|---|
  | `boot.s` | 230 | Registers of one program could reach another, or anything else |
  | `machine.rs`, `cores.rs` | 425 | Two cores are in the kernel at once, or an instruction does something else than we think. (When cores have to forget translations is proved: `ids.rs`) |
  | `mmu.rs`, `image.rs` | 242 | Programs start with the wrong memory |
  | `iommu.rs`, `pci.rs` | 200 | A device reaches memory that it should not. (What we write into the IOMMU's tables, and when, is proved: `streams.rs`) |
  | `device_tree.rs`, `log.rs` | 180 | We misunderstand the machine, or a message gets lost |
  | `main.rs` | 343 | What the verified part decides is not what happens |
  | `programs.rs` | 327 | It is the policy: somebody gets too many rights at the start. (Verified code checks that nobody has power over the file server or the gate, and that the shell can give nothing to programs.) |

- [ ] **Our description of the hardware**, in the verified files: what the MMU does with a table,
      what the MMU and the IOMMU remember, and what a core or a device can do between two system
      calls. At every boot, we compare the first with the real MMU for many addresses.
- [ ] **The Rust compiler**, and the linker. We prove things about the source, not about the
      machine code.
- [ ] **Verus and Z3.** Z3 has accepted something wrong before, so we use another version, and a
      fresh solver for each function: see `tools/solver-bug`. We also try to prove wrong things,
      to see that this fails.

## 3. Programs

The kernel keeps them apart, whatever they do. But each can damage what it has been trusted with.

- [ ] **The launcher** (517): what it gives to which program is proved, and that threads are empty in between. Only its
      system calls are left. If they are wrong, a program could get what is meant for another, or see what
      another has left in memory.
- [ ] **The shell** (583): it speaks for the user, so it can change all files, or run another command than the one
      typed. But the kernel keeps it from giving rights to programs, whatever it does.
- [ ] **The file server** (120): how it uses system calls is proved (`files/src/mail.rs`): each answer goes to whoever
      has asked last, and a buffer is only lent while the server does not see it. What its own calls do is proved too
      (`whole/src/calls.rs`), and that between two of them, others change nothing that it relies on: not what is in its slots, and
      not a single byte of its memory (`whole/src/between.rs`). Left are the start, a few lines for each system call, and
      one proof over its whole life from all of these pieces. If one of them is wrong, a
      program could get the buffer of another. (This has happened: the first version lent the wrong buffers,
      because of a mistake in the start. The tests found it, not the proofs.)
- [ ] **The disk driver** (194): what it tells the disk for each request is proved, and what the file server
      tells the driver. Setting up the disk, its registers, and the shared memory are left. The disk itself
      can only use memory that the driver lends to it.
- [ ] **The server for the second disk** (276) **and `fat/`** (700): they could lose or mix up the files
      there. Tested against macOS, and with simulated power failures.
- [ ] **`tools/disk`** (130), the program for the Mac: it uses the verified library too.
- [ ] **The library for all programs**, `user/src/lib.rs` (1,670). Some of it is `unsafe`.
- [ ] **The gate** (411) has the network card. Which packet may leave, and whom one is for, is proved: see
      `gate/DESIGN.md`. The card and copying packets are left. If they are wrong, a program could reach other
      computers, or get packets of others.
- [ ] **Stacks** (382) **and `names.rs`** (252) **with smoltcp** (about 41,000): each program has a stack of its own,
      which can only talk to where the program may connect anyway. If somebody takes over a stack, they have that
      connection. If somebody takes over `names.rs`, then names lead to the wrong computers. The network could
      always do that: only `https` notices.
- [ ] **Console, keyboard, clock and randomness servers** (295 together). They see what is typed and
      printed, wake others up, tell the date, and pass on the seed.
- [ ] **How servers use verified libraries.** `queue/`, `handles/` and `random/` are proved. That
      others call them in the right way is not.

### Encryption

If something here is wrong, others could read or change what we send, or pretend to be somebody else.

- [ ] **`tls/`** (273): it moves the bytes for rustls. Tested with OpenSSL, which is only a part of
      the tests, not of the system.
- [ ] **rustls** (about 36,000): the protocol
- [ ] **webpki** (about 7,000): certificates
- [ ] **ring** (about 16,000 lines of Rust, more in C, and 13,000 of assembly): the ciphers. Some of
      its arithmetic comes from fiat-crypto, which is proved.

Others have verified ciphers and parts of TLS: HACL\*, libcrux, s2n-bignum, miTLS, Bertie. We have not
looked yet at what exactly they prove, and what could run here.

Known gaps, whatever the proofs say: nothing against quantum computers, no check for withdrawn
certificates, and no new randomness while the system runs.

## 4. What always remains

Nobody can prove these today, or ever. This part should stay short.

- That disks understand us as `files/src/driver.rs` says, and do what `files/src/disk.rs` says: after a flush, everything is safe, and
  a sector is never written in part. Some cheap disks lie about this.
- The processor, other hardware, and firmware. For now also QEMU and macOS.
- That the ciphers are hard to break.
- That the seed for random numbers is secret, and that the date is right.
- That the certificate authorities are honest.
- That our definitions and theorems say what we mean. They are there to be read.

## In which order?

1. The missing connections in the chain for files: only system calls and registers are left, in three programs
2. The kernel's missing promises: secrets, then availability
3. Prove or remove most of the unverified code in the kernel
4. Ciphers, TLS and certificates
5. The machine code
