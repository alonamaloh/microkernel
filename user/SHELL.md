# The shell in two parts: the design

State: steps 1 and 3 below are done, and there are two programs. What is left is to verify the launcher.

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
| **Launcher** (small, to be verified) | Starts and ends programs, and gives them rights | Threads, memory, the first handle of the disk, with the right to pass parts of it on |
| **Shell** (as large as we like) | Keys, lines, `list`, `show`, `copy`, ... It asks the launcher to run a command line | A handle for the disk that it *cannot* pass on. No power over any thread |

The shell still speaks for the user: it can read and change all files, and it decides which command
line the launcher gets. A mistake there can damage files, or run a wrong command. But it can no longer give
a program more than the command line says.

## What this needs

1. **Handles that nobody can pass on** (done). The kernel already refuses to pass on a capability without
   `GRANT`. But whoever had a handle could ask the file server for a new one (`NARROW`), and that came with
   `GRANT`. So now there are *final* handles, from which no others can be made (`theorem_final`, and
   `theorem_final_stays_alone` for the server). All programs get such handles, and the shell too.
   So `nobody_adds` follows for it from the theorems, without looking at its code.
2. **The launcher.** What it decides goes into a verified library, with a trait for its system calls, like
   `front.rs` for the file server. To prove, for each thread:
   - before a program starts, none of its slots has a right to files;
   - it gets one handle for each of `grants(program, line)`, or fewer, without `GRANT`, and no others;
   - when it ends, its slots are emptied and its handles withdrawn, before the thread is used again.
3. **Input for programs** (done). They ask the shell for keys and lines, and the launcher for memory and helpers.

## What stays unproved then

The launcher's system calls, as with the file server. That the shell passes on the command line that the
user has typed. And the network: the same launcher gives out those rights, but its server is not proved.
