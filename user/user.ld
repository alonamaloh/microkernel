/* Memory layout of a user program. The kernel gives each part its own
   permissions, so each starts on a page boundary. A program's image is all of
   this, byte for byte, including the zeros. */
ENTRY(_start)
SECTIONS
{
    . = 0x10000;                /* USER_START in kernel/src/mmu.rs */
    .text   : { KEEP(*(.header)) *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : { *(.rodata .rodata.*) *(.got .got.*) }
    . = ALIGN(4096);
    __rodata_end = .;
    .data   : {
        . = ALIGN(16);          /* these four are for restart.rs */
        __init_start = .;
        *(.data .data.*)
        . = ALIGN(16);
        __init_end = .;
        *(.bss .bss.*) *(COMMON)
        . = ALIGN(16);
        __zero_end = .;
        KEEP(*(.keep))
        . = ALIGN(16);
        __init_copy = .;
        . += __init_end - __init_start;
        . = ALIGN(4096);
        __data_end = .;
        . += 0x1000;            /* never mapped: overflowing the stack faults */
        __stack_bottom = .;
        . += 0x40000 - 8;       /* hostile.s knows this size too */
        KEEP(*(.stack_end))     /* 8 bytes */
        __stack_top = .;
        __file_end = .;
    }
    /DISCARD/ : { *(.comment) *(.eh_frame*) }
}
