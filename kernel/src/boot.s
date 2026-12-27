// Unverified. The first instructions each core executes, and the way into and
// out of user mode.

// ------------------------------------------------------------------- Boot

.section .text.boot, "ax"
.global _start
_start:                         // core 0 starts here, with the MMU off
    adrp x0, boot_root          // adrp/adr give addresses relative to where we
    adrp x1, boot_table         // are running, so they are physical here...
    orr  x1, x1, #3
    str  x1, [x0]               // the root points to the next table
    bl   enable_mmu
    ldr  x1, =1f                // ...while ldr = gives the high address
    br   x1                     // leave low addresses for good
1:  ldr  x0, =vectors
    msr  vbar_el1, x0           // report exceptions instead of vanishing
    mov  x1, #(3 << 20)         // allow floating point, for user code. The
    msr  cpacr_el1, x1          // kernel only saves and restores its registers
    ldr  x0, =__boot_stack_top  // later, core 0 gets a stack like the others
    mov  sp, x0
    ldr  x0, =__bss_start       // Rust expects zeroed statics
    ldr  x1, =__bss_end
2:  cmp  x0, x1
    b.hs 3f
    str  xzr, [x0], #8
    b    2b
3:  bl   kmain
4:  wfe
    b    4b

.global _start_secondary
_start_secondary:               // the others start here, when core 0 asks
    mov  x19, x0                // the physical address of its Core: see cores.rs
    adrp x0, boot_root
    bl   enable_mmu
    ldr  x1, =1f
    br   x1
1:  ldr  x0, =vectors
    msr  vbar_el1, x0
    mov  x1, #(3 << 20)
    msr  cpacr_el1, x1
    orr  x19, x19, #0xffff000000000000
    ldr  x0, [x19]              // the first field: the kernel tables' address
    bl   use_kernel_tables
    mov  sp, x19                // its stack ends where its Core begins, and
    msr  tpidr_el1, x19         // this register always says where that is
    bl   secondary_main
4:  wfe
    b    4b

// enable_mmu(x0 = physical address of a top page table)
//
// Uses the table for both halves of the address space, so the code keeps
// running at its low physical address and can then jump to its high one.
enable_mmu:
    // Memory types an entry can select: 0 = normal cached RAM, 1 = device.
    ldr  x1, =0x04ff
    msr  mair_el1, x1
    // For each half: 48-bit addresses, 4 KB pages, and the MMU reads tables
    // through the shared caches.
    ldr  x1, =(16 | (1 << 8) | (1 << 10) | (3 << 12))
    ldr  x2, =((16 << 16) | (1 << 24) | (1 << 26) | (3 << 28) | (2 << 30))
    orr  x1, x1, x2
    mrs  x2, id_aa64mmfr0_el1   // physical address size this CPU supports
    and  x2, x2, #0xf
    cmp  x2, #5                 // at most 48 bits
    mov  x3, #5
    csel x2, x2, x3, lo
    orr  x1, x1, x2, lsl #32
    mrs  x2, id_aa64mmfr0_el1   // if it has them, use 16 bits to tell address
    ubfx x2, x2, #4, #4         // spaces apart, not 8: see mmu.rs
    cmp  x2, #2
    cset x2, eq
    orr  x1, x1, x2, lsl #36
    msr  tcr_el1, x1
    msr  ttbr0_el1, x0
    msr  ttbr1_el1, x0
    isb
    tlbi vmalle1                // forget any stale translations
    ic   iallu                  // and any stale instructions
    dsb  nsh
    isb
    mrs  x1, sctlr_el1
    ldr  x2, =0x04009005        // MMU, data cache, instruction cache. User code
                                // may tell the caches that it has written code
    orr  x1, x1, x2
    msr  sctlr_el1, x1
    isb                         // from here on, every address is translated
    ret

// use_kernel_tables(x0 = physical address of the real kernel tables)
//
// Replaces the boot table. Arm forbids changing the size of a mapping while it
// is in use, so we step down to low addresses, empty the high half, install
// the new tables and step back up. Finally we empty the low half.
.global use_kernel_tables
use_kernel_tables:
    adr  x1, 1f
    and  x1, x1, #0xffffffffffff // the same instruction's low address
    br   x1
1:  adrp x2, empty_table
    msr  ttbr1_el1, x2
    isb
    tlbi vmalle1
    dsb  nsh
    isb
    msr  ttbr1_el1, x0
    isb
    ldr  x1, =2f
    br   x1
2:  msr  ttbr0_el1, x2
    isb
    tlbi vmalle1
    dsb  nsh
    isb
    ret

// The only tables we do not prove anything about: two 1 GB blocks, used for the
// first moments of each core. Devices are in the first, RAM in the second.
.section .data, "aw"
.balign 4096
boot_root:
    .fill 512, 8, 0
boot_table:
    .quad 0x0060000000000705    // device, read-write
    .quad 0x0040000040000701    // RAM, everything allowed to the kernel
    .fill 510, 8, 0

.section .rodata, "a"
.balign 4096
.global empty_table
empty_table:
    .fill 512, 8, 0

// -------------------------------------------- Into and out of the kernel

.section .text, "ax"

// While user code runs, this core's kernel stack is empty. The first thing any
// exception does is to save the user's registers there, as a Context (see
// context.rs for the layout). Only this core uses its stack, so no lock is
// needed until the kernel looks at anything else.
.equ CONTEXT_SIZE, 816
.arch_extension fp              // the compiler may not use these registers in
.arch_extension simd            // the kernel, but we do

// Apply `operation` (stp or ldp) to all floating-point and vector registers.
.macro all_vectors operation
    \operation q0,  q1,  [sp, #304]
    \operation q2,  q3,  [sp, #336]
    \operation q4,  q5,  [sp, #368]
    \operation q6,  q7,  [sp, #400]
    \operation q8,  q9,  [sp, #432]
    \operation q10, q11, [sp, #464]
    \operation q12, q13, [sp, #496]
    \operation q14, q15, [sp, #528]
    \operation q16, q17, [sp, #560]
    \operation q18, q19, [sp, #592]
    \operation q20, q21, [sp, #624]
    \operation q22, q23, [sp, #656]
    \operation q24, q25, [sp, #688]
    \operation q26, q27, [sp, #720]
    \operation q28, q29, [sp, #752]
    \operation q30, q31, [sp, #784]
.endm

.macro save_context
    sub  sp, sp, #CONTEXT_SIZE
    stp  x0,  x1,  [sp, #0]
    stp  x2,  x3,  [sp, #16]
    stp  x4,  x5,  [sp, #32]
    stp  x6,  x7,  [sp, #48]
    stp  x8,  x9,  [sp, #64]
    stp  x10, x11, [sp, #80]
    stp  x12, x13, [sp, #96]
    stp  x14, x15, [sp, #112]
    stp  x16, x17, [sp, #128]
    stp  x18, x19, [sp, #144]
    stp  x20, x21, [sp, #160]
    stp  x22, x23, [sp, #176]
    stp  x24, x25, [sp, #192]
    stp  x26, x27, [sp, #208]
    stp  x28, x29, [sp, #224]
    mrs  x0, sp_el0
    stp  x30, x0,  [sp, #240]
    mrs  x0, elr_el1
    mrs  x1, spsr_el1
    stp  x0,  x1,  [sp, #256]
    mrs  x0, tpidr_el0
    str  x0,       [sp, #272]
    bl   save_vectors           // there is no room for that here
    mov  x0, sp                 // first argument: the saved Context
.endm

// 16 entries of 128 bytes: 4 origins, times 4 kinds of exception.
.balign 2048
vectors:
.rept 8                         // from the kernel itself: always a bug
    b    unexpected
    .balign 128
.endr

// From user code, synchronous: a system call or a fault.
    save_context
    mrs  x1, esr_el1            // why we are here
    mrs  x2, far_el1            // and, for a memory fault, which address
    bl   handle_trap
    b    leave
    .balign 128

// From user code, an interrupt.
    save_context
    bl   handle_interrupt
    b    leave
    .balign 128

.rept 6                         // kinds we never turn on, and 32-bit code
    b    unexpected
    .balign 128
.endr

.org vectors + 2048             // an error if an entry above was too long

save_vectors:
    mrs  x0, fpcr
    mrs  x1, fpsr
    stp  x0,  x1,  [sp, #280]
    all_vectors stp
    ret

unexpected:                     // the old stack may be the problem: switch
    ldr  x0, =__fault_stack_top
    mov  sp, x0
    mrs  x0, esr_el1
    mrs  x1, elr_el1
    mrs  x2, far_el1
    bl   unexpected_exception
5:  wfe
    b    5b

// Start running user threads on this core. Never returns.
.global run_threads
run_threads:
    mrs  x0, tpidr_el1          // empty the stack: nothing on it matters now
    mov  sp, x0
    sub  sp, sp, #CONTEXT_SIZE
    mov  x0, sp
    bl   first_thread           // fills in the Context
    // continue into `leave`

// Continue the user thread whose Context is on the stack. Its address space is
// already in place.
leave:
    ldp  x0,  x1,  [sp, #280]
    msr  fpcr, x0
    msr  fpsr, x1
    all_vectors ldp
    ldr  x0,       [sp, #272]
    msr  tpidr_el0, x0
    ldp  x0,  x1,  [sp, #256]
    msr  elr_el1, x0            // where it continues
    msr  spsr_el1, x1           // its flags, and user mode
    ldp  x30, x0,  [sp, #240]
    msr  sp_el0, x0
    ldp  x2,  x3,  [sp, #16]
    ldp  x4,  x5,  [sp, #32]
    ldp  x6,  x7,  [sp, #48]
    ldp  x8,  x9,  [sp, #64]
    ldp  x10, x11, [sp, #80]
    ldp  x12, x13, [sp, #96]
    ldp  x14, x15, [sp, #112]
    ldp  x16, x17, [sp, #128]
    ldp  x18, x19, [sp, #144]
    ldp  x20, x21, [sp, #160]
    ldp  x22, x23, [sp, #176]
    ldp  x24, x25, [sp, #192]
    ldp  x26, x27, [sp, #208]
    ldp  x28, x29, [sp, #224]
    ldp  x0,  x1,  [sp, #0]     // last: we were using these
    add  sp, sp, #CONTEXT_SIZE  // the stack is empty again
    eret
