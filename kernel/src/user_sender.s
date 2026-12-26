// The fourth user program. See user.s, which this follows.

.section .user, "ax"

// Holds three capabilities: 0 sends to the console, 1 sends to the square
// server, 2 receives its replies. Uses them, then tries to get away with more.
.balign 4096
.global __user_sender
__user_sender:
    adr  x19, hello
    bl   say

    mov  x20, #20               // ask for the squares of 20 to 1
1:  mov  x0, #1
    mov  x1, x20
    mov  x3, #2
    mov  x7, #5                 // call
    svc  #0
    cbnz x0, 9f
    mul  x4, x20, x20
    cmp  x1, x4                 // check the answer
    b.ne 9f
    subs x20, x20, #1
    b.ne 1b
    adr  x19, squares
    bl   say

    mov  x0, #0                 // receive with a capability that only allows
    mov  x7, #3                 // sending: that would steal others' messages
    svc  #0
    cmp  x0, #3                 // 3 = no such capability
    b.ne 9f
    mov  x0, #3                 // send using a slot that holds nothing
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
squares:
    .asciz "asked the square server 20 times: all correct\n"
refused:
    .asciz "using capabilities I do not have: refused\n"
    .balign 8
    .ltorg
