# The network in parts

> A program can only talk to the computers, and at the ports, that the user has named after it. That stays
> true even if somebody has taken over the code that handles its connections.

State: done.

## The problem

At first, one program had everything: the network card, about 41,000 lines of TCP/IP by others (smoltcp), the
rules, and the connections of all programs. Whoever sends packets to us talks to these 41,000 lines. If there is a
mistake that somebody can use, they have the data of all programs, and can send anything to anybody.

## The parts

| Program | Does | If somebody takes it over |
|---|---|---|
| **Gate** (`gate.rs`, small, with this verified library) | Has the card. Each packet out of a stack has to fit its rule. Each packet from the network goes only to the stack that it is for | They have the network. So this part has to be right |
| **Stack** (`stack.rs`), one for each right to connect | TCP, with smoltcp, for one program | They have the one connection that this right is for. That is what they had anyway, as they are at the other end or in between |
| **Names** (`names.rs`), also with smoltcp | Asks the network for our address (DHCP), and for the addresses of others (DNS) | Names lead to the wrong computers. Whoever is in the network could always do that, as nothing protects DNS. `https` notices |

The launcher asks *names* for the address of what the user has named, and then the gate for the right to that
address and port. So a stack cannot choose where it goes.

## Rules

- **Connect to ADDRESS at PORT**: TCP to exactly there, from ports that nobody else has. Only what comes from there
  to these ports comes back.
- **Listen at PORT**: TCP from this port, but only to computers that have sent us something there before, and never
  the beginning of a new connection. So a program that serves others cannot call anybody.
- **Names**: UDP to port 67 (DHCP), and to port 53 of the server that DHCP has told us.

Packets that are in any way unusual are dropped: parts of larger ones, or with options in the IP header. We need
neither, and the rules stay simple.

## What is not in there

How large packets are, and when they are sent, can carry information. And a stack can send whatever it likes to the
one computer that it may talk to. The rules are about *who*, not about *what*.

## What stays unproved

- **`user/src/bin/gate.rs`** (about 446 lines): the network card, and copying packets. It has to ask the library about each
  packet, after it has copied it, and then send exactly that one.
- **The launcher** asks the gate for the right that the user has named: it reads `HOST:PORT`, and gives the
  program the right to ask the stack that is for that. `src/launch.rs` in `files/` only proves that it was a word
  of the command line.
- That we read packets as others do. The tests compare that with smoltcp, for two million damaged packets.

We tried it, too: a stack that connects somewhere else on purpose gets there without the checks of the gate, and
not with them.
