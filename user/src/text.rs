//! Short texts of a fixed size, such as a line that the user types.

use crate::session::LAST_PART;
use core::str::from_utf8;

#[derive(Clone, Copy)]
pub struct Text<const N: usize = 100> {
    pub bytes: [u8; N],
    pub length: usize,
}

impl<const N: usize> Text<N> {
    pub const EMPTY: Self = Text { bytes: [0; N], length: 0 };

    pub fn new(s: &str) -> Self {
        let mut t = Self::EMPTY;
        t.add(s);
        t
    }

    pub fn number(n: u16) -> Self {
        let mut t = Self::EMPTY;
        let _ = core::fmt::Write::write_fmt(&mut t, format_args!("{n}"));
        t
    }

    /// What does not fit is lost.
    pub fn add(&mut self, s: &str) {
        let mut n = s.len().min(self.bytes.len() - self.length);
        while !s.is_char_boundary(n) { n -= 1; }
        self.bytes[self.length..][..n].copy_from_slice(&s.as_bytes()[..n]);
        self.length += n;
    }

    pub fn as_str(&self) -> &str {
        from_utf8(&self.bytes[..self.length]).unwrap_or("")
    }

    pub fn is_number(&self) -> bool {
        self.length > 0 && self.bytes[..self.length].iter().all(u8::is_ascii_digit)
    }

    /// Up to 7 characters from here on, as an answer to a program.
    pub fn part(&self, from: usize) -> u64 { part(&self.bytes[..self.length], from) }
}

impl<const N: usize> core::fmt::Write for Text<N> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.add(s);
        Ok(())
    }
}

/// Up to 7 characters of this text from here on, how many there are, and whether these are the last.
pub fn part(text: &[u8], from: usize) -> u64 {
    let rest = &text[from.min(text.len())..];
    let mut word = [0; 8];
    let n = rest.len().min(7);
    word[..n].copy_from_slice(&rest[..n]);
    word[7] = n as u8;
    u64::from_le_bytes(word) | if n == rest.len() { LAST_PART } else { 0 }
}
