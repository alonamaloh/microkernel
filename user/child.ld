/* Memory layout of a program that another program starts: see `Thread::load` in
   src/lib.rs. It goes where programs can map memory. Its file ends after the
   initialized data. Whoever loads it provides the zeros after that. */
ENTRY(_start)
SECTIONS
{
    . = 0x40000000;             /* WINDOW in src/lib.rs */
    .text   : { KEEP(*(.header)) *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : { *(.rodata .rodata.*) *(.got .got.*) }
    . = ALIGN(4096);
    __rodata_end = .;
    .data   : { *(.data .data.*) }
    __file_end = .;
    .bss    : { *(.bss .bss.*) *(COMMON) }
    . = ALIGN(4096);
    __data_end = .;
    . += 0x1000;                /* never mapped: overflowing the stack faults */
    __stack_bottom = .;
    . += 0x40000;
    __stack_top = .;
    /DISCARD/ : { *(.stack_end) *(.comment) *(.eh_frame*) }
}
