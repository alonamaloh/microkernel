// The keyboard driver and the shell. See user.s, which this follows.

.section .user, "ax"

// The keyboard driver: sleeps until the serial port has received something,
// and passes it on to the shell. Capability 0 receives the port's interrupts,
// 1 sends to the shell, 2 waits forever. The console server uses the same
// port, but only to print.
.balign 4096
.global __user_keyboard
__user_keyboard:
    mov  x19, #0x20000          // the serial port
    mov  w0, #0x301             // switch on: sending and receiving
    str  w0, [x19, #0x30]
    mov  w0, #0x10              // interrupt when there is a character
    str  w0, [x19, #0x38]
1:  mov  x0, #0                 // sleep until it interrupts
    mov  x7, #3
    svc  #0
2:  ldr  w0, [x19, #0x18]       // anything left to read?
    tbnz w0, #4, 3f
    ldr  w20, [x19]
    and  x20, x20, #0xff
    mov  x0, #1                 // pass it on
    mov  x1, x20
    mov  x7, #1
    svc  #0
    cmp  x20, #4                // Ctrl-D: no more input
    b.eq 4f
    b    2b
3:  mov  x0, #0                 // we have served the device: it may interrupt
    mov  x7, #6                 // us again
    svc  #0
    b    1b
4:  mov  x0, #2                 // wait forever
    mov  x7, #3
    svc  #0
    brk  #0

// The shell: reads a number and prints its square. Capability 0 sends to the
// console, 1 receives what was typed, 2 calls the square server, 3 receives
// its replies.
.balign 4096
.global __user_shell
__user_shell:
    mov  x0, #1                 // wait for the other programs to finish, or for
    mov  x7, #3                 // an impatient user
    svc  #0
    mov  x22, x1                // the character typed, or 0
    adr  x19, banner
    bl   shell_say
prompt:
    mov  x20, #0                // the number so far
    mov  x21, #0                // and how many digits it has
    adr  x19, prompt_text
    bl   shell_say
    cbnz x22, 2f
1:  mov  x0, #1                 // read a character
    mov  x7, #3
    svc  #0
    mov  x22, x1
2:  mov  x23, x22
    mov  x22, #0
    cmp  x23, #4                // Ctrl-D
    b.eq end_of_input
    cmp  x23, #'\r'             // Enter
    b.eq enter
    cmp  x23, #127              // Backspace, on a Mac
    b.eq backspace
    cmp  x23, #8                // Backspace, elsewhere
    b.eq backspace
    cmp  x23, #'0'
    b.lo 1b
    cmp  x23, #'9'
    b.hi 1b
    cmp  x21, #9                // at most 9 digits, so that the square fits
    b.eq 1b
    sub  x0, x23, #'0'
    mov  x1, #10
    madd x20, x20, x1, x0
    add  x21, x21, #1
    mov  x1, x23
    bl   put
    b    1b
backspace:
    cbz  x21, 1b
    sub  x21, x21, #1
    mov  x0, #10
    udiv x20, x20, x0
    adr  x19, erase_text
    bl   shell_say
    b    1b
enter:
    mov  x1, #'\n'
    bl   put
    cbz  x21, prompt
    mov  x0, #2                 // call the square server
    mov  x1, x20
    mov  x3, #3
    mov  x7, #5
    svc  #0
    cbnz x0, failed_call
    mov  x20, x1
    adr  x19, answer_text
    bl   shell_say
    ldr  x24, =1000000000000000000  // print it, without leading zeros
    mov  x25, #0
3:  udiv x26, x20, x24
    msub x20, x26, x24, x20
    orr  x25, x25, x26
    cmp  x24, #1
    ccmp x25, #0, #0, ne
    b.eq 4f
    add  x1, x26, #'0'
    bl   put
4:  mov  x0, #10
    udiv x24, x24, x0
    cbnz x24, 3b
    mov  x1, #'\n'
    bl   put
    b    prompt
failed_call:
    adr  x19, failed_text_shell
    bl   shell_say
    b    prompt
end_of_input:
    adr  x19, goodbye
    bl   shell_say
5:  mov  x0, #1                 // nobody will send any more: wait forever
    mov  x7, #3
    svc  #0
    b    5b

put:                            // print the character in x1
    mov  x0, #0
    mov  x7, #1
    svc  #0
    ret
    define_say shell_say
banner:
    .asciz "Type a number and press Enter to get its square. Ctrl-D ends.\n"
prompt_text:
    .asciz "> "
erase_text:
    .asciz "\b \b"
answer_text:
    .asciz "its square is "
failed_text_shell:
    .asciz "the square server did not answer\n"
goodbye:
    .asciz "\ngoodbye\n"
    .balign 8
    .ltorg
