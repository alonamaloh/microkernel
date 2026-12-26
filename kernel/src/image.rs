//! Unverified. The user programs' images, which are part of the kernel's file.
//! They are used where they are, not copied, so each can run only once.

use crate::machine::HIGH;
use crate::mmu::USER_START;
use core::cell::UnsafeCell;

/// The bytes of an image, on pages of their own.
#[repr(C, align(4096))]
pub struct Bytes<const N: usize>(pub UnsafeCell<[u8; N]>);
// The kernel only reads an image before its program starts. After that, the
// program changes it.
unsafe impl<const N: usize> Sync for Bytes<N> {}

/// A page of zeros for user programs, outside kernel memory.
#[macro_export]
macro_rules! free_page {
    () => {{
        #[link_section = ".user"]
        static PAGE: $crate::image::Bytes<4096> =
            $crate::image::Bytes(core::cell::UnsafeCell::new([0; 4096]));
        PAGE.0.get() as u64 - $crate::machine::HIGH
    }};
}

/// An image that ../user/build.sh made, by its name.
#[macro_export]
macro_rules! image {
    ($name:literal) => {{
        const FILE: &[u8] = include_bytes!(concat!("../../user/target/images/", $name));
        #[link_section = ".user"] // kernel.ld puts these outside kernel memory
        static IMAGE: $crate::image::Bytes<{ FILE.len() }> = $crate::image::Bytes(
            core::cell::UnsafeCell::new(*include_bytes!(
                concat!("../../user/target/images/", $name))));
        $crate::image::Image::open(&IMAGE)
    }};
}

/// What an image starts with (see user/src/lib.rs): addresses, as the program
/// sees them. It comes from the program, so do not believe it.
#[repr(C)]
#[derive(Clone, Copy)]
struct Header {
    entry: u64,
    text_end: u64,
    rodata_end: u64,
    data_end: u64,
    stack_bottom: u64,
    stack_top: u64,
}

#[derive(Clone, Copy)]
pub struct Image {
    physical: u64,
    header: Header,
}

/// A range of a program's memory, whose pages all have the same permissions.
pub struct Part {
    pub start: u64,
    pub end: u64,
    pub write: bool,
    pub exec: bool,
}

impl Image {
    /// Call this only while the boot table is in use: the kernel's real tables
    /// do not map the images.
    pub fn open<const N: usize>(bytes: &'static Bytes<N>) -> Image {
        assert!(N >= size_of::<Header>());
        let start = bytes.0.get();
        let h = unsafe { start.cast::<Header>().read_volatile() };
        // Pages beyond the image belong to somebody else.
        let ends = [USER_START, h.text_end, h.rodata_end, h.data_end, h.stack_bottom, h.stack_top];
        assert!(ends.is_sorted() && ends.iter().all(|e| e % 4096 == 0), "bad program image");
        assert!(h.stack_top - USER_START <= N as u64, "bad program image");
        Image { physical: start as u64 - HIGH, header: h }
    }

    /// Where the program starts.
    pub fn entry(&self) -> u64 {
        self.header.entry
    }

    /// Everything to map. The page between data and stack is left out.
    pub fn parts(&self) -> [Part; 4] {
        let h = &self.header;
        let part = |start, end, write, exec| Part { start, end, write, exec };
        [
            part(USER_START, h.text_end, false, true),
            part(h.text_end, h.rodata_end, false, false),
            part(h.rodata_end, h.data_end, true, false),
            part(h.stack_bottom, h.stack_top, true, false),
        ]
    }

    /// The physical address of an address in one of the parts.
    pub fn physical(&self, address: u64) -> u64 {
        self.physical + (address - USER_START)
    }
}
