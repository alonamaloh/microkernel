//! A line that the user types: moving in it, changing it, and earlier lines. This only knows keys and what to print,
//! so that `tests/programs` can try it on the Mac.

use crate::text::Text;
use core::fmt::Write;
use core::str::from_utf8;

/// The longest line. (The launcher takes 4096 bytes, with the names of the user's files made complete.)
pub const LONGEST: usize = 2000;
pub type Line = Text<LONGEST>;

const BACKSPACE: u8 = 8;
const DELETE: u8 = 127; // what a Mac sends for backspace
const ESCAPE: u8 = 27;
const fn ctrl(key: u8) -> u8 { key & 31 }

/// What to do after a key.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Next {
    /// Nothing: wait for the next key.
    More,
    /// The line is complete.
    Done,
    /// The user wants an earlier line, or a later one, or what a name can become.
    Earlier,
    Later,
    Complete,
}

#[derive(Clone, Copy)]
pub struct Editor {
    pub line: Line,
    /// Where the cursor is, in bytes.
    pub at: usize,
    /// Several bytes that make one key, or one character: what we have of them.
    begun: [u8; 8],
    count: usize,
}

impl Editor {
    pub const EMPTY: Editor = Editor { line: Line::EMPTY, at: 0, begun: [0; 8], count: 0 };

    fn before(&self) -> &str { from_utf8(&self.line.bytes[..self.at]).unwrap_or("") }

    fn after(&self) -> &str { from_utf8(&self.line.bytes[self.at..self.line.length]).unwrap_or("") }

    fn left(&mut self, out: &mut impl Write) -> bool {
        let Some(c) = self.before().chars().next_back() else { return false };
        self.at -= c.len_utf8();
        let _ = out.write_str("\x08");
        true
    }

    fn right(&mut self, out: &mut impl Write) -> bool {
        let Some(c) = self.after().chars().next() else { return false };
        self.at += c.len_utf8();
        let _ = out.write_char(c);
        true
    }

    /// Print what comes after the cursor again, with spaces over `gone` characters that are no longer there.
    fn show_rest(&self, gone: usize, out: &mut impl Write) {
        let _ = out.write_str(self.after());
        for _ in 0..gone { let _ = out.write_str(" "); }
        for _ in 0..gone + self.after().chars().count() { let _ = out.write_str("\x08"); }
    }

    /// Delete the character at the cursor.
    fn delete(&mut self, out: &mut impl Write) -> bool {
        let Some(c) = self.after().chars().next() else { return false };
        self.line.bytes.copy_within(self.at + c.len_utf8()..self.line.length, self.at);
        self.line.length -= c.len_utf8();
        self.show_rest(1, out);
        true
    }

    /// Put this at the cursor. If there is no room for all of it, then nothing happens.
    pub fn insert(&mut self, text: &str, out: &mut impl Write) {
        if text.len() > LONGEST - self.line.length { return; }
        self.line.bytes.copy_within(self.at..self.line.length, self.at + text.len());
        self.line.bytes[self.at..][..text.len()].copy_from_slice(text.as_bytes());
        self.line.length += text.len();
        self.at += text.len();
        let _ = out.write_str(text);
        self.show_rest(0, out);
    }

    /// Show another line in place of this one.
    pub fn replace(&mut self, text: &str, out: &mut impl Write) {
        while self.right(out) {}
        while self.left(out) { self.delete(out); }
        self.insert(text, out);
    }

    /// Change the line, and what is on the screen. Keys that mean nothing are ignored.
    pub fn key(&mut self, key: u8, out: &mut impl Write) -> Next {
        if self.count > 0 || key == ESCAPE || key >= 0x80 { return self.long_key(key, out); }
        const A: u8 = ctrl(b'A'); const B: u8 = ctrl(b'B'); const E: u8 = ctrl(b'E'); const F: u8 = ctrl(b'F');
        const K: u8 = ctrl(b'K'); const N: u8 = ctrl(b'N'); const P: u8 = ctrl(b'P'); const U: u8 = ctrl(b'U');
        const W: u8 = ctrl(b'W');
        match key {
            b'\r' => {
                while self.right(out) {}
                let _ = out.write_str("\n");
                return Next::Done;
            }
            b'\t' => return Next::Complete,
            P => return Next::Earlier,
            N => return Next::Later,
            BACKSPACE | DELETE => { if self.left(out) { self.delete(out); } }
            A => while self.left(out) {},
            E => while self.right(out) {},
            B => { self.left(out); }
            F => { self.right(out); }
            K => while self.delete(out) {},
            U => while self.left(out) { self.delete(out); },
            W => {
                while self.before().ends_with(' ') { self.left(out); self.delete(out); }
                while self.at > 0 && !self.before().ends_with(' ') { self.left(out); self.delete(out); }
            }
            b' '..=b'~' => self.insert(from_utf8(&[key]).unwrap_or(""), out),
            _ => {}
        }
        Next::More
    }

    fn long_key(&mut self, key: u8, out: &mut impl Write) -> Next {
        self.begun[self.count] = key;
        self.count += 1;
        let begun = self.begun;
        let all = &begun[..self.count];
        if all[0] == ESCAPE {
            // ESC [ LETTER, or ESC O LETTER, or ESC [ NUMBER ~
            let is_complete = match *all {
                [_] => false,
                [_, b'[' | b'O'] => false,
                [_, b'[' | b'O', .., last] => !(b'0'..=b'?').contains(&last),
                _ => true,
            };
            if !is_complete && self.count < 8 { return Next::More; }
            self.count = 0;
            match all[1..] {
                [_, b'A'] => return Next::Earlier,
                [_, b'B'] => return Next::Later,
                [_, b'C'] => { self.right(out); }
                [_, b'D'] => { self.left(out); }
                [_, b'H'] | [_, b'1', b'~'] => while self.left(out) {},
                [_, b'F'] | [_, b'4', b'~'] => while self.right(out) {},
                [_, b'3', b'~'] => { self.delete(out); }
                _ => {}
            }
            return Next::More;
        }
        match from_utf8(all) {
            Ok(c) => {
                self.count = 0;
                self.insert(c, out);
            }
            // More bytes of this character may come. Anything else is not text.
            Err(e) if e.error_len().is_none() && self.count < 4 => {}
            Err(_) => self.count = 0,
        }
        Next::More
    }
}

/// Earlier lines, each with a line end. The oldest ones go when there is no more room.
pub struct History {
    bytes: [u8; History::SIZE],
    length: usize,
    /// Where the line begins that the user looks at now.
    at: usize,
}

impl History {
    const SIZE: usize = 1 << 16;
    pub const EMPTY: History = History { bytes: [0; Self::SIZE], length: 0, at: 0 };

    pub fn add(&mut self, line: &str) {
        let last = self.bytes[..self.length].strip_suffix(b"\n").unwrap_or(&[]);
        let is_new = last.rsplit(|b| *b == b'\n').next() != Some(line.as_bytes());
        if line != "" && !line.contains('\n') && is_new {
            while self.length + line.len() + 1 > Self::SIZE {
                let first = self.bytes[..self.length].iter().position(|b| *b == b'\n').map_or(self.length, |i| i + 1);
                self.bytes.copy_within(first..self.length, 0);
                self.length -= first;
            }
            self.bytes[self.length..][..line.len()].copy_from_slice(line.as_bytes());
            self.length += line.len() + 1;
            self.bytes[self.length - 1] = b'\n';
        }
        self.at = self.length;
    }

    fn line(&self) -> &str {
        let rest = &self.bytes[self.at..self.length];
        from_utf8(rest.split(|b| *b == b'\n').next().unwrap_or(&[])).unwrap_or("")
    }

    pub fn earlier(&mut self) -> Option<&str> {
        if self.at == 0 { return None; }
        self.at = self.bytes[..self.at - 1].iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1);
        Some(self.line())
    }

    /// After the last one, there is an empty line.
    pub fn later(&mut self) -> Option<&str> {
        if self.at == self.length { return None; }
        self.at += self.line().len() + 1;
        Some(self.line())
    }
}

/// What the names that begin with the same letters have in common.
pub struct Completion {
    pub common: Line,
    pub count: usize,
    pub is_folder: bool,
}

impl Completion {
    pub fn new() -> Completion { Completion { common: Line::EMPTY, count: 0, is_folder: false } }

    pub fn add(&mut self, name: &str, is_folder: bool) {
        self.count += 1;
        if self.count == 1 {
            self.common = Line::new(name);
            self.is_folder = is_folder;
            return;
        }
        let same: usize = self.common.as_str().chars().zip(name.chars()).take_while(|(a, b)| a == b).map(|(a, _)| a.len_utf8()).sum();
        self.common.length = same;
    }
}
