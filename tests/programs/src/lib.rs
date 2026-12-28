//! Tests of those parts of the library for programs that need no system calls. They run on the Mac: see
//! kernel/check.sh.
#![allow(dead_code)]

#[path = "../../../user/src/line.rs"]
mod line;
#[path = "../../../user/src/text.rs"]
mod text;
mod session {
    pub const LAST_PART: u64 = 1 << 63;
}

#[cfg(test)]
mod tests {
    use crate::line::*;
    use std::fmt::Write;

    /// A terminal with one long line.
    #[derive(Default)]
    struct Terminal { cells: Vec<char>, at: usize }

    impl Write for Terminal {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            for c in s.chars() {
                match c {
                    '\x08' => self.at -= 1,
                    '\n' => (self.cells, self.at) = (vec![], 0),
                    _ => {
                        if self.at == self.cells.len() { self.cells.push(c) } else { self.cells[self.at] = c }
                        self.at += 1;
                    }
                }
            }
            Ok(())
        }
    }

    struct Both { e: Editor, t: Terminal }

    impl Both {
        fn new() -> Both { Both { e: Editor::EMPTY, t: Terminal::default() } }
        /// What is on the screen is always what is in the line, and the cursor is in the right place.
        fn check(&self) {
            let shown: String = self.t.cells.iter().collect();
            assert_eq!(shown.trim_end_matches(' '), self.e.line.as_str().trim_end_matches(' '));
            assert_eq!(self.t.at, std::str::from_utf8(&self.e.line.bytes[..self.e.at]).unwrap().chars().count());
        }
        fn press(&mut self, keys: &str) -> Next { self.bytes(keys.as_bytes()) }
        fn bytes(&mut self, keys: &[u8]) -> Next {
            let mut next = Next::More;
            for k in keys {
                next = self.e.key(*k, &mut self.t);
                if next != Next::Done { self.check(); }
            }
            next
        }
    }

    #[test]
    fn keys() {
        let mut b = Both::new();
        b.press("hello world\x1b[D\x1b[D\x7fX");
        assert_eq!(b.e.line.as_str(), "hello woXld");
        b.press("\x01\x1b[3~J\x05!");
        assert_eq!(b.e.line.as_str(), "Jello woXld!");
        b.press("\x17");
        assert_eq!(b.e.line.as_str(), "Jello ");
        b.press("\x1b[H\x1b[C\x0b");
        assert_eq!(b.e.line.as_str(), "J");
        b.press("\x15Álvaro ñandú 日本\x1b[D\x7f");
        assert_eq!(b.e.line.as_str(), "Álvaro ñandú 本");
        assert_eq!(b.press("\x1b[A"), Next::Earlier);
        assert_eq!(b.press("\t"), Next::Complete);
        assert_eq!(b.press("\r"), Next::Done);
    }

    #[test]
    fn any_keys() {
        let mut seed = 1u64;
        let mut random = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % n };
        let some: [&[u8]; 16] = [b"\x1b[D", b"\x1b[C", b"\x1b[3~", b"\x7f", b"\x01", b"\x05", b"\x17", b"\x0b", "é".as_bytes(), "本".as_bytes(), b"\x1b", b"[", b"\xff", b" ", b"\xc3", b"abc"];
        for round in 0..300 {
            let mut b = Both::new();
            for _ in 0..if round == 0 { 20_000 } else { 200 } {
                let r = random(40) as usize;
                if r < some.len() { b.bytes(some[r]); } else { b.bytes(&[random(256) as u8 | 32]); }
            }
            assert!(b.e.line.length <= LONGEST);
        }
        let mut b = Both::new();
        b.press(&"x".repeat(LONGEST + 5));
        assert_eq!(b.e.line.length, LONGEST);
    }

    #[test]
    fn earlier_lines() {
        let mut h = Box::new(History::EMPTY);
        assert_eq!(h.earlier(), None);
        for line in ["one", "two", "two", "", "three"] { h.add(line); }
        assert_eq!(h.earlier(), Some("three"));
        assert_eq!(h.earlier(), Some("two"));
        assert_eq!(h.earlier(), Some("one"));
        assert_eq!(h.earlier(), None);
        assert_eq!(h.later(), Some("two"));
        assert_eq!(h.later(), Some("three"));
        assert_eq!(h.later(), Some(""));
        assert_eq!(h.later(), None);
        for i in 0..100_000 { h.add(&format!("line {i}")); }
        for i in (99_000..100_000).rev() { assert_eq!(h.earlier(), Some(&*format!("line {i}"))); }
    }

    #[test]
    fn names() {
        let mut c = Completion::new();
        for name in ["ñandú", "ñame", "ñ"] { c.add(name, false); }
        assert_eq!((c.common.as_str(), c.count), ("ñ", 3));
    }
}
