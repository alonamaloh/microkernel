# A verified file system: the design

The aim is one complete chain of proofs, from what the user types down to the disk:

> A program can only read or change the files that the user has named after it, and those in its
> own folder. And a file that has been written stays as it is until somebody changes it, also
> when the power fails.

## The layers

| | What it is | What we prove | State |
|---|---|---|---|
| 1 | What a file system is (`src/lib.rs`) | By a handle, one learns nothing about other files, and changes nothing else | done |
| 2 | A model of the disk (`src/disk.rs`) | Nothing: this is what we rely on, see below | done |
| 2b | The driver, and the messages to it (`src/driver.rs`) | A block that is read or written is the right one, and nothing else is touched | done |
| 3 | A tree of blocks on the disk, which works like a large sorted table (`src/store.rs`, `node.rs`, `tree.rs`), and a cache (`src/cache.rs`) | It holds what was put there, also after a power failure. The cache changes nothing about that | done |
| 4 | Folders and files in that table (`src/volume.rs`) | They behave exactly as layer 1 says, and no space is lost | done |
| 5 | The file server (`src/server.rs`) | Every answer is the one from layer 1, for the handle that belongs to the badge | done |
| 6 | Which rights a command gives (`src/whole.rs`) | What the user has named, and nothing else | done |
| 7 | From messages to answers (`src/front.rs`) | Every single answer is right for the badge of its message | done |
| 8 | The kernel's part (`kernel/src/promises.rs`) | Badges are genuine and come from the server, and nobody else sees its buffers, in every run of the machine | done |
| 9 | Starting and ending programs (`src/launch.rs`) | At any moment, each thread has only what its command line names, and unused threads have nothing | done |
| 10 | All of it together (`src/together.rs`) | The sentence at the top, whatever all programs do, and in whatever order | done, except for the connections below |

## How the kernel and the file server fit together

`src/contract.rs` is a short file that is part of both libraries. It says what the kernel promises about
badges. The kernel proves that every run of the machine keeps this contract (`theorem_contract`). The
file server's side proves from it what we want (`theorem_program`): every message that a program could
ever send changes only what its command line names with a `+` and its own folder, and the answers say
nothing about other files.

In words, the proof goes like this. A program begins with badges for what is named. It can only get another
one in three ways. Somebody in the program passes it on: then the program had it already. Somebody else
gives it one: then the user has trusted that other program with it. Or the server gives it out: then
it belongs to a handle made from one that the program had, so it allows no more. And numbers of handles are
never used again, so an old badge never means something new.

What the kernel proves is about a server that is *careful* (`is_careful`), and that nobody else has
power over (`serves`). The kernel itself checks the second at boot, with verified code, and does not
start if it is not true.

## What the chain does not cover yet

These steps from the theorems to the running system are not proved:

- **`user/src/bin/files.rs`** (120 lines) starts the server, and has a few lines for each system call. What the
  library needs (`Post`) is proved from what single system calls do, in `src/mail.rs`: every answer goes to
  whoever has asked last, a buffer is only lent when we do not see it, and nothing else ever leaves the server
  but the right to send with a new badge. Left are:
  - what `src/calls.rs` says about system calls. That the kernel does this to the server's slots and memory is
    proved for each call that the server makes (`whole/src/calls.rs`), but not for what others do in between, nor
    for what is in the memory.
  - what `Mail::new` requires at the start, such as buffer `c` being in slot `16 + c`. We had this wrong once, and
    clients would have got the buffers of others. Now the server checks it when it starts.
  - that `is_careful` and `fits` follow from what `src/mail.rs` proves.
- **`user/src/bin/launcher.rs`** (about 517 lines) makes the system calls for starting and ending programs. It
  has to do what the library says at `Hands`, in `src/launch.rs`. For example, `give_file` must give exactly
  this right, to exactly this thread, without `GRANT`.
- **`user/src/bin/disk.rs`** (about 194 lines), the disk driver, sets up the disk, and has to do what the library says at
  `Wires`, in `src/driver.rs`. The disk itself has to be as in our model.
- **`Volume::open`** relies on this: if a disk looks like one of ours, then only our code has written to it.

The theorems of the kernel and of the file server are one theorem now: `theorem_whole` in `whole/src/`.
Verus checks there that both libraries mean the same by a `Moment`.

After the disk has reported an error, the server only answers with errors, and the theorem says nothing
about changes from then on.

Layer 1 also says what remains visible: whether the folder that a named file belongs in exists,
and whether the disk is full. (And time: how long an answer takes. No theorem here is about that.)

## What we rely on about the disk

- What it says it has read is what was written there last.
- After a power failure, each write since the last flush has happened, or not, or in part, and
  this in any combination. What was there before the flush is safe.
- Each sector of 512 bytes is written completely, or not at all. Only the root needs this.
- It understands what the driver writes into memory as `order_in` in `src/driver.rs` says. That is our reading
  of the virtio standard.

## Never overwrite what is in use

This is the main idea of layer 3, and what makes the proof possible. A change writes new blocks to
free places: the data, and then all blocks of the tree that lead there. Nothing that is in use is
touched. At the end, writing a single block, the *root*, makes all of it valid at once. There
are two places for the root, used in turns, with a number that grows. After a power failure, the one
with the highest number counts. All of it is in one sector, so it is never there in part.

There is one thing to show: everything that the last root leads to is still as it was. The model
remembers every state that the disk goes through, and the theorems are about all of them. So they
cover a power failure at any moment, also in the middle of a function.

- The table is a B-tree: finding something takes a few steps, however many files there are.
- One table has everything. Its keys are "folder, name" for what is in a folder, and "file, position" for
  the contents. So a folder with a million files is no problem, and neither are files larger
  than 4 GB.
- When entries are removed, a block may stay almost empty, but never quite empty. So after removing very
  much, the table can take more room than it needs. This keeps the code and the proof small.
- If the disk is full in the middle of a change, we go back to before it. That is easy, as nothing has
  been overwritten.
- Opening a disk checks everything, so nonsense there does no harm.
- Everything that says where a block is also has a checksum of what is in it, up to the root, which has
  its own. If a disk returns something else than what we wrote, we notice, and write nothing more.
  This is against broken disks, not against people who change them on purpose.
- Names are bytes. Large and small letters are different.
- Which blocks are free follows from the tree. At first we compute this when the system starts, by
  going through the tree once. That is a stopgap: with a very large disk, it takes too long.

## Folders and files in the table

This is layer 4.

- Every folder and file has a number that is never used again. The keys are "folder, name" for an entry,
  with the number and the length as its value, and "file, position" for 1000 bytes of contents: four of these fill a block.
- The contents are in the table itself, not in blocks of their own. So the proof of this layer is only
  about a table, and needs to know nothing about blocks. The price is speed, as every piece goes
  through the tree. The cache makes up for most of that: 1 MB is read in about 20 ms, and written in 100.
- A new file is written under a number that no folder mentions, with a note that it is unfinished. One
  last change gives it a name, and takes that from the old file, if there is one.
- Moving something only changes its entry, however large it is: a folder keeps its number, and so everything in it stays.
- What nobody needs any more gets such a note too, and is removed afterwards, bit by bit. If the power
  fails before that is done, we go on with it at the next start. So no space is lost.
- Some blocks have to be kept in reserve, since removing something also needs room at first.

## What to do with FAT32

Its proof would be much harder: it changes things in place, in an order that matters; everything
long has two names; and large and small letters are the same in some places. After a power
failure, blocks can be lost. Files end at 4 GB, and finding a file means reading its whole folder.

So `fat/` stays for exchanging files with other computers, on a second disk, with a server of its own that
nobody needs to trust with anything else.
