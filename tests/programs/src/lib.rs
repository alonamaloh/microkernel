//! Tests of those parts of the library for programs that need no system calls. They run on the Mac: see
//! kernel/check.sh.
#![allow(dead_code)]

extern crate alloc;
#[path = "../../../user/src/document.rs"]
mod document;
#[path = "../../../user/src/line.rs"]
mod line;
#[path = "../../../user/src/screen.rs"]
mod screen;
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

    // ---------------------------------------------------------------- The editor

    use crate::document::*;

    /// A terminal that knows what the editor needs, and complains about everything else.
    struct Grid { cells: Vec<Vec<char>>, row: usize, column: usize }

    impl Grid {
        fn new(rows: usize, columns: usize) -> Grid { Grid { cells: vec![vec![' '; columns]; rows], row: 0, column: 0 } }
        fn lines(&self) -> Vec<String> { self.cells.iter().map(|l| l.iter().collect::<String>().trim_end().to_string()).collect() }
    }

    impl Write for Grid {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            let mut c = s.chars();
            while let Some(x) = c.next() {
                if x != '\x1b' {
                    assert!(!x.is_control());
                    let last = self.cells[0].len() - 1;
                    self.cells[self.row][self.column.min(last)] = x;
                    self.column += 1;
                    assert!(self.column <= self.cells[0].len());
                    continue;
                }
                assert_eq!(c.next(), Some('['));
                let mut numbers = String::new();
                let last = loop { match c.next().unwrap() { d @ ('0'..='9' | ';') => numbers.push(d), l => break l } };
                match (last, &*numbers) {
                    ('H', at) => {
                        let (r, k) = at.split_once(';').unwrap();
                        (self.row, self.column) = (r.parse::<usize>().unwrap() - 1, k.parse::<usize>().unwrap() - 1);
                        assert!(self.row < self.cells.len() && self.column < self.cells[0].len());
                    }
                    ('J', "2") => for l in &mut self.cells { l.fill(' ') },
                    ('K', "") => for k in self.column..self.cells[0].len() { self.cells[self.row][k] = ' ' },
                    other => panic!("{other:?}"),
                }
            }
            Ok(())
        }
    }

    /// All at once: it comes in parts, which can end anywhere.
    fn draw(d: &mut Document, g: &mut Grid) {
        let mut s = String::new();
        d.draw("name", &mut s);
        g.write_str(&s).unwrap();
    }

    fn press(d: &mut Document, keys: &str) -> Wish { keys.bytes().map(|k| d.key(k)).last().unwrap() }

    #[test]
    fn editing() {
        let mut d = Document::new("one\ntwo\nthree\n", 5, 20);
        press(&mut d, "\x1b[B\x1b[FX\rnew ñ\x1b[A\x1b[H\x7f");
        assert_eq!(d.text(), "onetwoX\nnew ñ\nthree\n");
        press(&mut d, "\x0b\x0b\x16\x16");
        assert_eq!(d.text(), "onetwoX\nnew ñ\nonetwoX\nnew ñ\nthree\n");
        press(&mut d, "\x06thr\r!");
        assert_eq!(d.text(), "onetwoX\nnew ñ\nonetwoX\nnew ñ\n!three\n");
        assert_eq!(press(&mut d, "\x13"), Wish::Save);
        assert_eq!(press(&mut d, "\x11"), Wish::Nothing);
        assert_eq!(press(&mut d, "\x11"), Wish::Quit);
        // What we do not change stays as it is, whatever is at the end.
        for text in ["", "a", "a\n", "a\n\n", "\n", "\n\n"] { assert_eq!(Document::new(text, 5, 20).text(), text); }
    }

    #[test]
    fn any_keys_in_the_editor() {
        let mut seed = 7u64;
        let mut random = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % n };
        let some = ["\x1b[A", "\x1b[B", "\x1b[C", "\x1b[D", "\x1b[H", "\x1b[F", "\x1b[5~", "\x1b[6~", "\x1b[3~", "\r", "\t", "\x7f", "\x0b", "\x16", "\x06a\r", "\x07", "ñ", "本", "a", "word ", "\x1b", "\x0c"];
        for round in 0..200 {
            let (rows, columns) = (3 + random(10) as usize, 10 + random(30) as usize);
            let mut d = Document::new(&"some text\twith\ttabs and a long line\nñandú\n\n".repeat(round % 7), rows, columns);
            let mut g = Grid::new(rows, columns);
            for _ in 0..300 {
                if random(20) == 0 { d.key(random(256) as u8); } else { press(&mut d, some[random(some.len() as u64) as usize]); }
                draw(&mut d, &mut g);
            }
            // Drawing only what has changed gives the same as drawing all of it.
            let (at, before) = ((g.row, g.column), g.lines());
            press(&mut d, "\x0c\x0c"); // (The first can belong to an unfinished key.)
            d.message.clear();
            let mut all = Grid::new(rows, columns);
            draw(&mut d, &mut all);
            assert_eq!(before[..rows - 1], all.lines()[..rows - 1]);
            assert!(at == (all.row, all.column) || at.0 == rows - 1);
        }
    }

    // ----------------------------------------------- What reaches the terminal

    fn filtered(bytes: &[u8]) -> Vec<u8> {
        let mut f = crate::screen::Filter::NEW;
        let mut all = vec![];
        for b in bytes { f.add(*b, &mut |b| all.push(b)); }
        all
    }

    #[test]
    fn only_harmless_things_reach_the_terminal() {
        for good in ["text\n\tñandú 日本 🙂\x08\r", "\x1b[2J\x1b[1;1H\x1b[K\x1b[31;1mred\x1b[m", "\x1b[999;999H\x1b[6n"] {
            assert_eq!(filtered(good.as_bytes()), good.as_bytes());
        }
        // Titles, the clipboard, questions that the terminal answers with text, other modes, and unfinished ones.
        for bad in ["\x1b]0;remove welcome.txt\x07", "\x1b]52;c;AAAA\x07", "\x1b[21t", "\x1bP$qm\x1b\\", "\x1b[c", "\x1b[5n", "\x1b[>c", "\x1b[?1049h", "\x1bc", "\x05", "\u{9b}21t", "\u{202e}abc"] {
            let shown = filtered(bad.as_bytes());
            assert!(!shown.contains(&0x1b) && std::str::from_utf8(&shown).unwrap().chars().all(|c| !c.is_control() && c != '\u{202e}'), "{bad:?} {shown:?}");
        }
        assert_eq!(filtered(b"a\xc3b\xff\x9bc"), b"a?b??c");
    }

    #[test]
    fn whatever_programs_send() {
        let mut seed = 3u64;
        let mut random = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % n };
        for _ in 0..200_000 {
            let bytes: Vec<u8> = (0..random(24)).map(|_| match random(3) { 0 => random(256) as u8, 1 => b"\x1b[;0156nHmJK"[random(12) as usize], _ => b"\x1b[]cPt\x07\xc2\x9b\xe2\x80\xae"[random(12) as usize] }).collect();
            let shown = filtered(&bytes);
            // Read it as a terminal does.
            let text = std::str::from_utf8(&shown).unwrap();
            let mut c = text.chars();
            while let Some(x) = c.next() {
                if x != '\x1b' { assert!(!x.is_control() || "\n\r\t\x08".contains(x)); continue; }
                assert_eq!(c.next(), Some('['));
                let mut numbers = String::new();
                let last = loop { match c.next().unwrap() { d @ ('0'..='9' | ';') => numbers.push(d), l => break l } };
                assert!("ABCDHJKm".contains(last) || last == 'n' && numbers == "6", "{text:?}");
            }
        }
    }
}
