// Three user programs, one page each. They run at EL0, each in its own address
// space, and all believe they start at address 0x10000.
//
// System calls: x7 = which (1 send, 3 receive, 4 yield), x0 = which of our
// capabilities to use, x1 = message. Afterwards x0 = result, and for receive
// x1 = message, x2 = the sender's badge.

.section .user, "ax"

// say(x19 = text): send it one character at a time using capability 0. The
// final 0 makes sure that everything before it was printed.
.macro define_say name
\name:
1:  ldrb w1, [x19], #1
    mov  x0, #0
    mov  x7, #1                 // send
    svc  #0
    cbnz w1, 1b
    ret
.endm

// Holds one capability: to send to the console. Tries to get away with more.
.balign 4096
.global __user_sender
__user_sender:
    adr  x19, hello
    bl   say

    mov  x0, #0                 // receive with a capability that only allows
    mov  x7, #3                 // sending: that would steal others' messages
    svc  #0
    cmp  x0, #3                 // 3 = no such capability
    b.ne 9f
    mov  x0, #1                 // send using a slot that holds nothing
    mov  x7, #1
    svc  #0
    cmp  x0, #3
    b.ne 9f
    mov  x0, #-1                // and one that does not exist
    mov  x7, #1
    svc  #0
    cmp  x0, #3
    b.ne 9f
    adr  x19, refused
    bl   say

9:  ldr  x0, =0xffffff8040200000
    ldr  x0, [x0]               // try to read the kernel's memory
    b    9b                     // never reached
    define_say say
hello:
    .asciz "hello from EL0, one message per character\n"
refused:
    .asciz "using capabilities I do not have: refused\n"
    .balign 8
    .ltorg

// The console server: owns the serial port, and prints what it receives. It
// starts each line with the badge of the client that sent it.
.balign 4096
.global __user_console
__user_console:
    mov  x19, #0x20000          // where its address space has the serial port
    mov  x20, #1                // are we at the start of a line?
    mov  x21, #0                // the last client's badge
1:  mov  x0, #0
    mov  x7, #3                 // receive
    svc  #0
    cbz  w1, 1b
    cmp  x2, x21                // a different client from last time?
    b.eq 2f
    mov  x21, x2
    cbnz x20, 2f
    mov  w3, #'\n'              // then it gets a new line
    str  w3, [x19]
    mov  x20, #1
2:  cbz  x20, 3f
    mov  w3, #'['
    str  w3, [x19]
    add  w3, w21, #'0'
    str  w3, [x19]
    mov  w3, #']'
    str  w3, [x19]
    mov  w3, #' '
    str  w3, [x19]
3:  str  w1, [x19]
    cmp  w1, #'\n'
    cset x20, eq
    b    1b

// Computes for a long time without a single system call. Before there was a
// timer, nobody else could have run until it finished.
.balign 4096
.global __user_busy
__user_busy:
    mov  x20, #0x100000000
1:  subs x20, x20, #1
    b.ne 1b
    adr  x19, 3f
    bl   say2
    brk  #0                     // there is no way to exit yet
    define_say say2
3:  .asciz "the busy program is done\n"
    .balign 8
