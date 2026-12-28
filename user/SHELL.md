# The shell in two parts

State: done.

## The problem

`theorem_program` in `files/src/together.rs` assumes two things about the shell:

- `begins_with_named`: a program starts with rights only for what its command line names.
- `nobody_adds`: nobody gives it more later.

At first, one program of 812 lines had all rights to files *and* did everything else: it edited lines, showed
files, copied them, answered programs. So a mistake in any of these lines could break the assumptions.
Proving all of them would be much work, and we would have to do it again after every change.

## The idea

Two programs, so that the kernel keeps apart what we do not want to prove:

| | Does | Has |
|---|---|---|
| **Launcher** (small, its decisions are verified) | Starts and ends programs, and gives them rights | Threads, memory, the first handle of the disk, with the right to pass parts of it on |
| **Shell** (as large as we like) | Keys, lines, `list`, `show`, `copy`, ... It asks the launcher to run a command line | A handle for the disk that it *cannot* pass on. No power over any thread |

The shell still speaks for the user: it can read and change all files, and it decides which command
line the launcher gets. A mistake there can damage files, or run a wrong command. But it can no longer give
a program more than the command line says.

## What this needed

1. **Handles that nobody can pass on** (done). The kernel already refuses to pass on a capability without
   `GRANT`. But whoever had a handle could ask the file server for a new one (`NARROW`), and that came with
   `GRANT`. So now there are *final* handles, from which no others can be made (`theorem_final`, and
   `theorem_final_stays_alone` for the server). All programs get such handles, and the shell too.
   So `nobody_adds` follows for it from the theorems, without looking at its code.
2. **The launcher** (done). What it decides is in a verified library, `files/src/launch.rs`, with a trait for
   its system calls (`Hands`), like `front.rs` for the file server. Proved, for each thread and at any moment
   (`is_right`):
   - before a program starts, and after it has ended, none of its slots has a right to files or connections;
   - in between, it has only what its command line names, and that is the line that the shell sent (`is_command`);
   - its helpers have no rights of their own, and end before it does.
   And `theorem_launcher_gives_named` says that this is what the theorem for whole programs needs.
3. **Input for programs** (done). They ask the shell for keys and lines, and the launcher for memory and helpers.

## What stays unproved

The launcher's system calls, as with the file server. That the shell passes on the command line that the
user has typed. And that the launcher asks the gate for the
right computer and port: see `gate/DESIGN.md`.
