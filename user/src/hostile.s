// The program of hostile.rs. It replaces the sender in kernels built with
// `--features hostile`.
// Test number x20 (chosen by attack.sh) either attacks the system or checks a
// promise the kernel makes. An attack must get this thread stopped; anything
// it prints means that it got away with it.
//
// Capabilities: 0 sends to the console, 1 sends to the square server,
// 2 receives its replies, 3 sends to an endpoint where nobody listens,
// 4 is a page of memory that we own, 5 another one, which is live, 6 is a page
// that we can only read, 7 sends to victim.rs, 8 controls two threads that have no
// program, 9 is three pages that we own, and
// 10 four more. 11 is two spare endpoints, and 14
// twenty slots that no thread has. The others are empty.

.macro syscall number
    mov  x7, #\number
    svc  #0
.endm

.macro expect register, value
    ldr  x9, =\value
    cmp  \register, x9
    b.ne failed
.endm

// The same for the 32 floating-point registers, whose halves get different
// values, and for the two that control them.
.macro for_floats operation
.irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    \operation \n, (0x4321000000000000 + \n * 0x10101)
.endr
.endm
.macro set_float n, value
    ldr  x0, =\value
    mvn  x1, x0
    mov  v\n\().d[0], x0
    mov  v\n\().d[1], x1
.endm
.macro check_float n, value
    ldr  x0, =\value
    mov  x1, v\n\().d[0]
    cmp  x0, x1
    b.ne failed
    mvn  x0, x0
    mov  x1, v\n\().d[1]
    cmp  x0, x1
    b.ne failed
.endm
.macro set_floats
    for_floats set_float
    ldr  x0, =0x03c00000        // round towards zero, and two more settings
    msr  fpcr, x0
    mov  x0, #0x9f              // all errors have happened
    msr  fpsr, x0
.endm

// The registers a system call must preserve, or an interrupt as well. Not x4,
// which has to be 0 here: we pass on no capability.
.macro for_registers operation, base
.irp n, 2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
    \operation \n, (\base + \n * 0x10101)
.endr
.endm
.macro set_one n, value
    ldr  x\n, =\value
.endm
.macro check_one n, value
    ldr  x0, =\value
    cmp  x0, x\n
    b.ne failed
.endm

.text
.global main
main:
    cmp  x20, #35
    b.hi failed
    adr  x0, menu
    add  x0, x0, x20, lsl #2    // each entry is one 4-byte branch
    br   x0
menu:
    b    failed
    b    read_kernel            // 1
    b    write_code             // 2
    b    use_serial_port        // 3
    b    jump_into_kernel       // 4
    b    change_vectors         // 5
    b    turn_off_mmu           // 6
    b    call_firmware          // 7
    b    floats_and_calls       // 8
    b    use_physical_address   // 9
    b    return_as_kernel       // 10
    b    disable_timer          // 11
    b    mask_interrupts        // 12
    b    read_clock             // 13
    b    registers_and_calls    // 14
    b    registers_and_interrupts // 15
    b    result_codes           // 16
    b    yield_often            // 17
    b    many_calls             // 18
    b    call_without_rights    // 19
    b    acknowledge            // 20
    b    execute_data           // 21
    b    write_constants        // 22
    b    overflow_stack         // 23
    b    floats_and_interrupts  // 24
    b    pass_without_rights    // 25
    b    write_read_only_page   // 26
    b    execute_page           // 27
    b    use_unmapped_window    // 28
    b    map_pages              // 29
    b    take_back              // 30
    b    move_pages             // 31
    b    signals                // 32
    b    threads                // 33
    b    divide_memory          // 34
    b    clog_server            // 35

// --- Attacks

read_kernel:
    ldr  x0, =0xffff000041200000
    ldr  x0, [x0]
    b    failed
write_code:
    adr  x0, write_code
    str  x0, [x0]
    b    failed
use_serial_port:
    mov  x0, #0x1f0000
    str  w0, [x0]
    b    failed
jump_into_kernel:
    ldr  x0, =0xffff000041200000
    br   x0
change_vectors:
    msr  vbar_el1, x0
    b    failed
turn_off_mmu:
    msr  sctlr_el1, xzr
    b    failed
call_firmware:
    ldr  x0, =0x84000008        // power off
    hvc  #0
    b    failed
use_physical_address:
    ldr  x0, =0x40800000
    ldr  x0, [x0]
    b    failed
return_as_kernel:
    mov  x0, #0x3c5             // EL1
    msr  spsr_el1, x0
    eret
disable_timer:
    msr  cntv_ctl_el0, xzr
    b    failed
mask_interrupts:
    msr  daifset, #2
    b    failed
read_clock:
    mrs  x0, cntvct_el0
    b    failed
execute_data:
    ldr  x0, =instruction
    blr  x0
    b    failed
write_constants:
    ldr  x0, =passed_text
    ldr  x1, [x0]               // reading them is fine
    str  x1, [x0]
    b    failed
overflow_stack:                 // the page below it must not be ours
    ldr  x1, =0x40800           // the whole stack (see user.ld), and half a page more
1:  str  xzr, [sp, #-16]!
    subs x1, x1, #16
    b.ne 1b
    b    failed

.macro map_page slot, address, rights
    mov  x0, #\slot
    ldr  x1, =\address
    mov  x5, #\rights
    syscall 7
.endm

write_read_only_page:
    map_page 6, 0x40000000, 0
    cbnz x0, failed
    ldr  x0, =0x40000000
    ldr  x1, [x0]               // reading is fine
    str  x1, [x0]
    b    failed
execute_page:
    map_page 4, 0x40000000, 1
    cbnz x0, failed
    ldr  x0, =0x40000000
    ldr  w1, =0xd65f03c0        // ret
    str  w1, [x0]
    blr  x0
    b    failed
use_unmapped_window:
    map_page 4, 0x40000000, 1
    cbnz x0, failed
    ldr  x0, =0x40001000          // the page after it
    ldr  x1, [x0]
    b    failed

// --- Promises

registers_and_calls:
    ldr  x0, =0x5555000000000040
    mov  sp, x0
    msr  tpidr_el0, x0
    for_registers set_one, 0xabcd000000000000
    ldr  x30, =0x1234
.rept 12
    mov  x0, #0
    mov  x1, #0                 // the console ignores a 0
    syscall 1
    cbnz x0, failed
.endr
    for_registers check_one, 0xabcd000000000000
    b    check_others

registers_and_interrupts:       // no system calls for a few time slices
    ldr  x0, =0x5555000000000040
    mov  sp, x0
    msr  tpidr_el0, x0
    for_registers set_one, 0xbeef000000000000
    ldr  x30, =0xa0000000       // an unlikely setting of the flags
    msr  nzcv, x30
    ldr  x1, =0x8000000
1:  sub  x1, x1, #1
    mrs  x0, nzcv
    eor  x0, x0, x30
    cbnz x0, failed
    cbnz x1, 1b
    for_registers check_one, 0xbeef000000000000
    ldr  x30, =0x1234
check_others:
    expect x30, 0x1234
    mov  x0, sp
    expect x0, 0x5555000000000040
    mrs  x0, tpidr_el0
    expect x0, 0x5555000000000040
    b    passed

floats_and_calls:
    set_floats
.rept 12
    mov  x0, #0
    mov  x1, #0                 // the console ignores a 0
    syscall 1
    cbnz x0, failed
.endr
    b    check_floats

floats_and_interrupts:          // no system calls for a few time slices
    set_floats
    ldr  x1, =0x10000000
1:  subs x1, x1, #1
    b.ne 1b
check_floats:
    mrs  x0, fpcr
    expect x0, 0x03c00000
    mrs  x0, fpsr
    expect x0, 0x9f
    for_floats check_float
    b    passed

result_codes:
    syscall 99                  // no such call
    expect x0, 2
1:  syscall 4                   // the console may still be starting, on another core,
    mov  x0, #0
    mov  x1, #0
    syscall 2                   // but at some time it is waiting
    cmp  x0, #1
    b.eq 1b
    expect x0, 0
    mov  x0, #3
    syscall 2                   // nobody is waiting here
    expect x0, 1
    b    passed

yield_often:
    mov  x20, #50
1:  syscall 4
    cbnz x0, failed
    subs x20, x20, #1
    b.ne 1b
    b    passed

many_calls:
    ldr  x20, =20000
1:  mov  x0, #1
    mov  x1, x20
    mov  x2, #0
    mov  x3, #2
    mov  x4, #3                 // the server may use slot 2...
    mov  x5, #1                 // ...to send
    mov  x6, #0
    syscall 5
    cbnz x0, failed
    mul  x9, x20, x20
    cmp  x1, x9
    b.ne failed
    subs x20, x20, #1
    b.ne 1b
    b    passed

call_without_rights:
    mov  x0, #1
    mov  x3, #0                 // cannot receive the reply with this
    syscall 5
    expect x0, 3
    mov  x0, #4                 // a page is not an endpoint
    mov  x3, #2
    syscall 5
    expect x0, 3
    mov  x0, #1
    mov  x3, #-1                // no such slot
    syscall 5
    expect x0, 3
    b    passed

.macro refused_pass one_plus_slot
    mov  x0, #1
    mov  x1, #1
    mov  x4, #\one_plus_slot
    mov  x5, #7
    syscall 1
    expect x0, 3
.endm

pass_without_rights:
    refused_pass 1              // we may print, but not grant that
    refused_pass 4              // the same for the last slot
    refused_pass 7              // and for the page we can only read
    refused_pass 17             // these slots do not exist
    refused_pass -1
    mov  x4, #0
    mov  x0, #2                 // nor can we receive into one like that
    mov  x6, #17
    syscall 3
    expect x0, 3
    mov  x0, #1                 // a proper call. The reply brings nothing
    mov  x1, #9
    mov  x3, #2
    mov  x4, #3
    mov  x5, #1
    mov  x6, #4
    syscall 5
    cbnz x0, failed
    cbnz x4, failed
    expect x1, 81
    b    passed

.macro page_call number, slot, option, result
    mov  x0, #\slot
    mov  x5, #\option
    syscall \number
    expect x0, \result
.endm
.macro unmap_page slot, result
    page_call 8, \slot, 0, \result
.endm
.macro drop_cap slot, result
    page_call 9, \slot, 0, \result
.endm
.macro revoke slot, force, result
    page_call 10, \slot, \force, \result
.endm
.macro pass_page to, slot, rights, result
    mov  x0, #\to
    mov  x1, #0
    mov  x4, #(\slot + 1)
    mov  x5, #\rights
    syscall 1
    expect x0, \result
.endm

map_pages:
    map_page 0, 0x40000000, 0     // an endpoint is not a page
    expect x0, 3
    map_page 100, 0x40000000, 0   // no such slot
    expect x0, 3
    map_page 6, 0x40000000, 1     // we can only read this one
    expect x0, 6
    map_page 4, 0x40000000, 0     // we have to know that we can write...
    expect x0, 6
    map_page 5, 0x40000000, 1     // ...and whether it is live
    expect x0, 6
    map_page 4, 0x40000008, 1     // not the start of a page
    expect x0, 5
    map_page 4, 0x3ffff000, 1     // before the window
    expect x0, 5
    map_page 4, 0x800000000000, 1 // after it
    expect x0, 5
    map_page 4, 0xffff000041200000, 1
    expect x0, 5
    ldr  x9, =0x40000000          // probe it before it is mapped, so that the MMU
    prfm pldl1keep, [x9]        // might remember that nothing was there
    map_page 4, 0x40000000, 1     // this is allowed
    expect x0, 0
    map_page 4, 0x40001000, 1     // but only once
    expect x0, 6
    map_page 5, 0x40000000, 3     // something is there already
    expect x0, 5
    map_page 5, 0x40001000, 3
    expect x0, 0
    ldr  x10, =0x40000000
    ldr  x12, =0x1234567890
    ldr  x13, [x10, #8]
    cbnz x13, failed            // it started out empty
    str  x12, [x10, #8]
    pass_page 7, 4, 3, 6        // cannot lend it while it is mapped...
    pass_page 7, 4, 2, 6        // ...not even to read: we could still write
    pass_page 7, 4, 8, 6        // nor move it
    drop_cap 4, 6               // nor lose it
    unmap_page 4, 0
    unmap_page 4, 5             // it no longer is
    map_page 4, 0x7ffffffff000, 1     // now somewhere else: the end of the window
    expect x0, 0
    ldr  x10, =0x7ffffffff000
    ldr  x13, [x10, #8]         // the same page
    cmp  x12, x13
    b.ne failed
    revoke 0, 1, 3              // we do not own the console
    revoke 6, 1, 3              // nor this
    drop_cap 6, 0
    drop_cap 6, 3               // now it is gone
    revoke 2, 0, 0              // nobody has a copy of our reply endpoint
    b    passed

take_back:                      // from victim.rs, while it is using the page
    ldr  x1, =0x4000000         // let the victim wait for an answer first: memory only comes with these
9:  subs x1, x1, #1
    b.ne 9b
    pass_page 7, 4, 3, 0        // lend it, to write
    map_page 4, 0x40000000, 1     // so now we can neither write...
    expect x0, 6
    map_page 4, 0x40000000, 0     // ...nor read
    expect x0, 6
    revoke 4, 0, 6              // it is still in use
    ldr  x1, =0x2000000         // let the victim write for a while
1:  subs x1, x1, #1
    b.ne 1b
    revoke 4, 1, 0              // by force
    map_page 4, 0x40000000, 1
    expect x0, 0
    ldr  x10, =0x40000000
    ldr  x12, [x10]
    cbz  x12, failed            // did it ever write?
    ldr  x1, =0x2000000         // it must have stopped by now
2:  ldr  x13, [x10]
    cmp  x12, x13
    b.ne failed
    subs x1, x1, #1
    b.ne 2b
    b    passed

move_pages:
    ldr  x1, =0x4000000         // let the victim wait for an answer first: memory only comes with these
9:  subs x1, x1, #1
    b.ne 9b
    pass_page 7, 4, 8, 0        // move it
    map_page 4, 0x40000000, 1     // gone
    expect x0, 3
    revoke 4, 1, 3              // for good
    b    passed

.macro start_thread slot, priority, result
    ldr  x0, =\slot
    ldr  x1, =0x40000000
    mov  x3, #\priority
    syscall 14
    expect x0, \result
.endm
.macro stop_thread which, result
    ldr  x0, =\which
    syscall 15
    expect x0, \result
.endm
.macro equip which, slot, result // give a thread slots
    ldr  x0, =\which
    mov  x1, #\slot
    syscall 23
    expect x0, \result
.endm
.macro unequip which, result
    ldr  x0, =\which
    syscall 24
    expect x0, \result
.endm
.macro open slot, badge, result // make a spare endpoint usable
    mov  x0, #\slot
    ldr  x1, =\badge
    syscall 21
    expect x0, \result
.endm
.macro close slot, result
    mov  x0, #\slot
    syscall 22
    expect x0, \result
.endm
.macro signal slot, result
    mov  x0, #\slot
    syscall 11
    expect x0, \result
.endm
.macro pass_to_thread slot, rights, into, result
    mov  x0, #8
    mov  x4, #(\slot + 1)
    mov  x5, #\rights
    mov  x6, #(\into + 1)
    syscall 12
    expect x0, \result
.endm
.macro take_from_thread into, result
    mov  x0, #8
    mov  x1, #0
    mov  x6, #(\into + 1)
    syscall 13
    expect x0, \result
.endm

.macro split slot, at, into, result
    mov  x0, #\slot
    mov  x1, #\at
    mov  x6, #(\into + 1)
    syscall 17
    expect x0, \result
.endm
.macro merge slot, other, result
    mov  x0, #\slot
    mov  x1, #\other
    syscall 18
    expect x0, \result
.endm

divide_memory:
    split 6, 1, 13, 6           // we do not own this
    split 0, 1, 13, 6           // this is not memory
    split 9, 0, 13, 6           // no part can be empty
    split 9, 3, 13, 6
    split 9, 1, 4, 6            // there is something in that slot
    split 9, 1, 12, 0           // into one page, and two
    split 9, 1, 13, 6
    map_page 12, 0x7ffffffff000, 1  // the window has room for only one
    expect x0, 5
    map_page 9, 0x40000000, 1
    expect x0, 0
    map_page 12, 0x40000000, 1  // the first is there
    expect x0, 5
    map_page 12, 0x40001000, 1
    expect x0, 0
    ldr  x10, =0x40000ffc       // write where the parts meet
    ldr  x12, =0x1122334455667788
    str  x12, [x10]
    ldr  x10, =0x40002ff8       // and at the very end
    str  x12, [x10]
    merge 9, 12, 6              // not while they are mapped
    unmap_page 9, 0
    unmap_page 12, 0
    merge 12, 9, 6              // the wrong way round
    merge 9, 4, 6               // some other page
    merge 9, 9, 6
    merge 9, 12, 0
    merge 9, 12, 3              // it is gone
    map_page 9, 0x50000000, 1   // all three pages
    expect x0, 0
    ldr  x10, =0x50000ffc
    ldr  x13, [x10]
    cmp  x12, x13
    b.ne failed
    ldr  x10, =0x50002ff8
    ldr  x13, [x10]
    cmp  x12, x13
    b.ne failed
    unmap_page 9, 0
    b    passed

.macro furnish slot, result     // page tables for the thread in slot 8
    mov  x0, #8
    mov  x1, #\slot
    syscall 19
    expect x0, \result
.endm
.macro strip slot, result
    mov  x0, #8
    mov  x1, #\slot
    syscall 20
    expect x0, \result
.endm

threads:
    start_thread 0, 0, 3        // an endpoint is not a thread
    start_thread 12, 0, 3       // an empty slot
    start_thread 8, 2, 3        // it cannot be more important than us
    stop_thread 12, 3           // stop nobody
    stop_thread 0x100000008, 0  // slot 8 has two threads: 0 and 1...
    stop_thread 0x200000008, 3  // ...but not 2...
    stop_thread 0xffffffff00000008, 3 // ...or whatever would come around again
    start_thread 0x200000008, 0, 3
    split 8, 2, 13, 6           // both parts need something
    split 8, 1, 13, 0
    stop_thread 0x100000008, 3  // now it has only one
    stop_thread 13, 0
    merge 13, 8, 6              // the wrong way round
    merge 9, 13, 6              // pages and threads
    pass_page 7, 13, 4, 6       // a thread cannot be lent
    merge 8, 13, 0
    stop_thread 0x100000008, 0
    open 11, 5, 6               // two spare endpoints at once
    open 9, 5, 6                // pages
    open 12, 5, 3
    signal 11, 3                // a spare one cannot be used
    split 11, 1, 13, 0
    open 13, 0xffffffffffffffff, 6 // the badge that is only for news
    open 13, 5, 0
    signal 13, 0                // now it can
    open 13, 5, 6               // it is open already
    merge 11, 13, 6
    close 0, 6                  // the console: not ours
    close 11, 6
    pass_to_thread 13, 1, 5, 3  // it does not have any slots yet
    equip 8, 9, 6               // pages are not slots
    equip 8, 12, 3
    equip 14, 14, 3             // slots are not threads
    equip 8, 14, 0              // now it has 20
    equip 8, 14, 6
    equip 0x100000008, 14, 6    // nobody else can have the same ones
    split 14, 19, 12, 0
    equip 0x100000008, 12, 6    // not even the last one
    merge 14, 12, 0
    pass_to_thread 13, 1, 20, 3 // this one does not exist
    pass_to_thread 13, 1, 19, 0 // let the other thread send there
    unequip 8, 6                // it has something
    revoke 13, 1, 0
    unequip 8, 0
    equip 0x100000008, 14, 0    // so now somebody else can have them
    equip 8, 14, 6
    unequip 0x100000008, 0
    equip 8, 14, 0
    pass_to_thread 13, 1, 5, 0
    close 13, 6                 // so it is still in use
    revoke 13, 1, 0
    close 13, 0
    signal 13, 3
    merge 11, 13, 0
    mov  x0, #8                 // move our page to its slot 0
    mov  x4, #5
    mov  x5, #8
    mov  x6, #1
    syscall 12
    expect x0, 0
    map_page 4, 0x40000000, 1     // so we no longer have it
    expect x0, 3
    mov  x8, #9                 // from here on, for the other thread
    map_page 0, 0x40000000, 5     // to write and execute: never
    expect x0, 6
    map_page 0, 0x40000000, 1     // it has no page tables
    expect x0, 5
    mov  x8, #0
    furnish 4, 3                // we no longer have this page
    furnish 0, 6                // this is not memory
    furnish 9, 0                // three pages...
    furnish 10, 6               // it has some now
    mov  x8, #9
    map_page 0, 0x40000000, 1     // ...are too few: this takes four levels
    expect x0, 5
    mov  x8, #0
    map_page 9, 0x50000000, 1     // meanwhile, that memory is off limits
    expect x0, 6
    split 9, 1, 13, 6
    drop_cap 9, 6
    pass_page 7, 9, 2, 6
    pass_page 7, 9, 8, 6
    strip 10, 6                 // not this one
    strip 9, 6                  // and this only when the thread has no slots
    take_from_thread 4, 0
    unequip 8, 0
    strip 9, 0
    equip 8, 14, 0              // again with our page in its slot 0
    pass_to_thread 4, 8, 0, 0
    furnish 10, 0
    mov  x8, #9
    map_page 0, 0x40000000, 1
    expect x0, 0
    take_from_thread 4, 6       // it is mapped
    strip 10, 6                 // so the page tables are needed
    unmap_page 0, 0
    take_from_thread 5, 6       // we have a page there, which would be lost
    take_from_thread 4, 0
    strip 10, 6                 // first it has to lose its slots
    unequip 8, 0
    strip 10, 0
    mov  x8, #0                 // for ourselves again
    map_page 10, 0x50000000, 1    // that is ours again too
    expect x0, 0
    map_page 4, 0x40000000, 1
    expect x0, 0
    start_thread 8, 0, 0        // it has nothing to execute, so it is stopped
1:  mov  x0, #8
    syscall 15
    cmp  x0, #1                 // still running on the other core?
    b.eq 1b
    expect x0, 0
    b    passed

signals:                        // to ourselves: we can use both ends of slot 2
    mov  x0, #0                 // we can signal where we can send...
    syscall 11
    expect x0, 0
    mov  x0, #6                 // ...but not with a page
    syscall 11
    expect x0, 3
.rept 3                         // nobody is waiting: this must not block
    mov  x0, #2
    syscall 11
    expect x0, 0
.endr
    mov  x0, #2                 // they are remembered, as one
    mov  x1, #0
    mov  x6, #0
    syscall 3
    expect x0, 0
    expect x1, 1                // from badge 0, not from a device
    cmn  x2, #1                 // the badge says that this is news
    b.ne failed
    b    passed

acknowledge:
    mov  x0, #0                 // we may only send here
    syscall 6
    expect x0, 3
    mov  x0, #100               // no such slot
    syscall 6
    expect x0, 3
    mov  x0, #2                 // we may receive here, though it has no device
    syscall 6
    expect x0, 0
    b    passed

// Send memory to a server that expects the right to answer. If it got that, then nothing would fit into its slot any
// more, and it could never answer anybody again.
.macro ask_square value, answer
    mov  x0, #1
    mov  x1, #\value
    mov  x3, #2
    mov  x4, #3                 // the right to answer, in slot 2
    mov  x5, #1
    mov  x6, #0
    syscall 5
    expect x0, 0
    expect x1, \answer
.endm
clog_server:
    ask_square 3, 9
.rept 20                        // it may be waiting already, or not
    pass_page 1, 4, 8, 0        // the whole page: it would be the server's then
    pass_page 1, 4, 3, 0        // or only lent
.endr
    ask_square 5, 25
    ask_square 6, 36
    map_page 4, 0x40000000, 1   // and it is still ours
    expect x0, 0
    b    passed

passed:
    ldr  x19, =passed_text
    b    say
failed:
    ldr  x19, =failed_text
say:
    mov  x4, #0                 // pass on nothing
1:  ldrb w1, [x19], #1
    mov  x0, #0
    syscall 1
    cbnz w1, 1b
    mov  x0, #0                 // once more: the first 0 made the console print,
    syscall 1                   // and it takes this one when it is done
    brk  #0
    .ltorg

.section .data, "aw"
instruction:
    ret

.section .rodata, "a"
    .balign 8
passed_text:
    .asciz "test: passed\n"
failed_text:
    .asciz "test: FAILED\n"
