/* Memory layout for QEMU's `virt` machine, whose RAM starts at 0x40000000.
   We load 2 MB in: QEMU puts the device tree at the start of RAM.

   The kernel runs at HIGH + its physical address, leaving low addresses to
   user programs. AT(...) gives each section its physical address.
   Each region starts on a page boundary, so it can have its own permissions. */
HIGH = 0xffff000000000000;
_start_physical = _start - HIGH;    /* the MMU is off when we start */
ENTRY(_start_physical)
SECTIONS
{
    . = HIGH + 0x40200000;
    /* Not kernel memory: the user programs' images. */
    .user   : AT(ADDR(.user) - HIGH) ALIGN(4096) { KEEP(*(.user)) . = ALIGN(4096); }
    ASSERT(. <= HIGH + 0x40800000, "the programs' images are too large")
    . = HIGH + 0x40800000;
    __kernel_start = .;
    .text   : AT(ADDR(.text) - HIGH) { KEEP(*(.text.boot)) *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : AT(ADDR(.rodata) - HIGH) { *(.rodata .rodata.*) }
    . = ALIGN(4096);
    __rodata_end = .;
    .data   : AT(ADDR(.data) - HIGH) { *(.data .data.*) }
    .bss    : AT(ADDR(.bss) - HIGH) ALIGN(16) {
        __bss_start = .;
        *(.bss .bss.*) *(COMMON)
        . = ALIGN(16);
        __bss_end = .;
    }
    . = ALIGN(4096);
    __data_end = .;
    /* The gap below each stack stays unmapped, so overflowing a stack faults. */
    .stacks (NOLOAD) : AT(ADDR(.stacks) - HIGH) {
        . += 0x1000;
        __stack0_bottom = .;    . += 0x40000;  __stack0_top = .;
        . += 0x1000;
        __stack1_bottom = .;    . += 0x40000;  __stack1_top = .;
        . += 0x1000;
        __fault_stack_bottom = .; . += 0x4000; __fault_stack_top = .;
    }
    /* After this, main.rs puts tables whose size depends on the machine. */
    __kernel_end = .;
    /DISCARD/ : { *(.comment) *(.eh_frame*) }
}
