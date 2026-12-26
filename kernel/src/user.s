// User programs, one page each (more in user_keyboard.s and user_sender.s). They run at EL0, each in its own address
// space, and all believe they start at address 0x10000.
//
// System calls: x7 = which (1 send, 2 send without waiting, 3 receive, 4 yield,
// 5 call, 6 acknowledge a device), x0 = which of our capabilities to use, x1 = message, and for call
// x3 = which capability receives the reply. Afterwards x0 = result, and after
// receive or call x1 = message, x2 = the sender's badge.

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

// The console server: owns the serial port, and prints what it receives. It
// starts each line with the badge of the client that sent it.
.balign 4096
.global __user_console
__user_console:
    mov  x19, #0x20000          // where its address space has the serial port
    mov  x20, #1                // are we at the start of a line?
    mov  x21, #0                // the last client's badge
1:  mov  sp, x19                // we need neither of these registers, but if the
    msr  tpidr_el0, x19         // kernel mixed up ours and a client's, the tests
    mov  x0, #0                 // in tests/hostile.s would notice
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
    mov  x20, #0x40000000
1:  subs x20, x20, #1
    b.ne 1b
    adr  x19, 3f
    bl   say2
    mov  x0, #1                 // tell the shell that it can start
    mov  x1, #0
    mov  x7, #1
    svc  #0
    mov  x0, #2                 // wait forever: there is no way to exit yet
    mov  x7, #3
    svc  #0
    brk  #0                     // only if we may not even wait
    define_say say2
3:  .asciz "the busy program is done\n"
    .balign 8

// The square server: receives a number and replies with its square. Capability
// 0 receives requests. Capability n sends replies to the client with badge n.
// It never waits for a client, so no client can make it hang.
.balign 4096
.global __user_square
__user_square:
1:  mov  x0, #0
    mov  x7, #3                 // receive
    svc  #0
    mul  x1, x1, x1
    mov  x0, x2                 // the badge says who is asking
    mov  x7, #2                 // send without waiting
    svc  #0
    b    1b
