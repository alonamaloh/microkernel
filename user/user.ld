/* Memory layout of a user program. The kernel gives each part its own
   permissions, so each starts on a page boundary. A program's image is all of
   this, byte for byte, including the zeros. */
ENTRY(_start)
SECTIONS
{
    /* USER_START in kernel/src/mmu.rs, or for programs that others start, the
       window where they can map pages. See build.sh. */
    . = DEFINED(CHILD) ? 0x200000 : 0x10000;
    .text   : { KEEP(*(.header)) *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : { *(.rodata .rodata.*) *(.got .got.*) }
    . = ALIGN(4096);
    __rodata_end = .;
    .data   : {
        *(.data .data.*) *(.bss .bss.*) *(COMMON)
        . = ALIGN(4096);
        __data_end = .;
        . += 0x1000;            /* never mapped: overflowing the stack faults */
        __stack_bottom = .;
        . += (DEFINED(CHILD) ? 0x1000 : 0x4000) - 8;
        KEEP(*(.stack_end))     /* 8 bytes */
        __stack_top = .;
    }
    /DISCARD/ : { *(.comment) *(.eh_frame*) }
}
