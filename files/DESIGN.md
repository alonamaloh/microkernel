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
| 3 | A tree of blocks on the disk, which works like a large sorted table | It holds what was put there, also after a power failure | done (`src/store.rs`, `node.rs`, `tree.rs`), and tested with simulated power failures |
| 4 | Folders and files in that table | They behave exactly as layer 1 says | |
| 5 | The file server: requests, buffers, badges | Every answer is the one from layer 1, for the handle that belongs to the badge | |
| 6 | The part of the shell that decides who gets which handle | It gives out what the user has named, and nothing else | |
| 7 | All of it together, with the theorems about the kernel | The sentence at the top | |

Layer 1 also says what remains visible: whether the folder that a named file belongs in exists,
and whether the disk is full. (And time: how long an answer takes. No theorem here is about that.)

## What we rely on about the disk

- What it says it has read is what was written there last.
- After a power failure, each write since the last flush has happened, or not, or in part, and
  this in any combination. What was there before the flush is safe.
- Each sector of 512 bytes is written completely, or not at all. Only the root needs this.

The driver is in between, so it has to be proved later as well. It stays on the list until then.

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
- Opening a disk checks everything, so nonsense there does no harm. But there are no checksums yet: if
  the disk returns wrong contents that look right, we do not notice.
- Names are bytes. Large and small letters are different.
- Which blocks are free follows from the tree. At first we compute this when the system starts, by
  going through the tree once. That is a stopgap: with a very large disk, it takes too long.

## What to do with FAT32

Its proof would be much harder: it changes things in place, in an order that matters; everything
long has two names; and large and small letters are the same in some places. After a power
failure, blocks can be lost. Files end at 4 GB, and finding a file means reading its whole folder.

`fat/` could stay for exchanging files with other computers, as a server of its own that nobody
needs to trust with anything else.
