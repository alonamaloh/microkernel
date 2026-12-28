//! The text editor without the system around it: a text, a cursor, keys, and what the screen shows. The program is
//! `bin/edit.rs`, and `tests/programs` tries this on the Mac.

use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};
use core::fmt::Write;
use core::str::from_utf8;

const ESCAPE: u8 = 27;
const fn ctrl(key: u8) -> u8 { key & 31 }
const TAB: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Wish {
    Nothing,
    Save,
    /// Leave, although something may have changed since the last time.
    Quit,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Text,
    /// The user types what to look for.
    Find,
}

pub struct Document {
    lines: Vec<String>,
    /// The line of the cursor, and the place in it, in bytes.
    row: usize,
    at: usize,
    /// The column where the cursor would like to be, when it moves up or down.
    wish: usize,
    /// What the screen shows first.
    top: usize,
    left: usize,
    /// The size of the screen.
    rows: usize,
    columns: usize,
    /// What is on the screen now.
    shown: Vec<String>,
    /// Bytes that belong to one key.
    begun: Vec<u8>,
    /// What Ctrl-K has taken away.
    cut: Vec<String>,
    was_cut: bool,
    mode: Mode,
    wanted: String,
    pub has_changed: bool,
    /// The user wants to leave, although there are changes.
    is_sure: bool,
    pub message: String,
    ends_with_line_end: bool,
    was_empty: bool,
}

/// How far to the right is this, on the screen?
fn width(text: &str) -> usize { text.chars().fold(0, |n, c| if c == '\t' { (n / TAB + 1) * TAB } else { n + 1 }) }

/// As the screen shows it. Characters that would move the cursor become `?`.
fn visible(line: &str) -> String {
    let mut s = String::new();
    let mut n = 0;
    for c in line.chars() {
        if c == '\t' {
            let to = (n / TAB + 1) * TAB;
            while n < to { s.push(' '); n += 1; }
        } else {
            s.push(if c.is_control() { '?' } else { c });
            n += 1;
        }
    }
    s
}

impl Document {
    pub fn new(text: &str, rows: usize, columns: usize) -> Document {
        let ends_with_line_end = text.is_empty() || text.ends_with('\n');
        let mut lines: Vec<String> = text.split('\n').map(String::from).collect();
        if lines.len() > 1 && ends_with_line_end { lines.pop(); }
        Document {
            lines, row: 0, at: 0, wish: 0, top: 0, left: 0, rows: rows.max(3), columns: columns.max(10), shown: vec![], begun: vec![],
            cut: vec![], was_cut: false, mode: Mode::Text, wanted: String::new(), has_changed: false, is_sure: false,
            message: String::from("Ctrl-S saves, Ctrl-Q leaves, Ctrl-F finds, Ctrl-K cuts a line, Ctrl-V puts it back"), ends_with_line_end, was_empty: text.is_empty(),
        }
    }

    pub fn text(&self) -> String {
        let mut s = self.lines.join("\n");
        if self.ends_with_line_end && !(self.was_empty && s == "") { s.push('\n'); }
        s
    }

    fn line(&self) -> &str { &self.lines[self.row] }

    /// The place in this line that is nearest to a column.
    fn place_at(line: &str, column: usize) -> usize {
        let mut n = 0;
        for (i, c) in line.char_indices() {
            if n >= column { return i; }
            n = if c == '\t' { (n / TAB + 1) * TAB } else { n + 1 };
        }
        line.len()
    }

    fn go_to(&mut self, row: usize) {
        self.row = row.min(self.lines.len() - 1);
        self.at = Self::place_at(self.line(), self.wish);
    }

    fn left(&mut self) {
        if let Some(c) = self.line()[..self.at].chars().next_back() { self.at -= c.len_utf8(); }
        else if self.row > 0 { self.row -= 1; self.at = self.line().len(); }
    }

    fn right(&mut self) {
        if let Some(c) = self.line()[self.at..].chars().next() { self.at += c.len_utf8(); }
        else if self.row + 1 < self.lines.len() { self.row += 1; self.at = 0; }
    }

    fn insert(&mut self, c: char) {
        let at = self.at;
        self.lines[self.row].insert(at, c);
        self.at += c.len_utf8();
        self.has_changed = true;
    }

    fn new_line(&mut self) {
        let rest = self.lines[self.row].split_off(self.at);
        self.row += 1;
        self.at = 0;
        self.lines.insert(self.row, rest);
        self.has_changed = true;
    }

    /// Delete the character at the cursor, or the end of the line.
    fn delete(&mut self) {
        if self.at < self.line().len() {
            let at = self.at;
            self.lines[self.row].remove(at);
        } else if self.row + 1 < self.lines.len() {
            let next = self.lines.remove(self.row + 1);
            self.lines[self.row].push_str(&next);
        } else {
            return;
        }
        self.has_changed = true;
    }

    fn cut_line(&mut self) {
        // Several, one after the other, stay together.
        if !self.was_cut { self.cut.clear(); }
        let line = if self.lines.len() > 1 { self.lines.remove(self.row) } else { core::mem::take(&mut self.lines[0]) };
        self.cut.push(line);
        self.wish = 0;
        self.go_to(self.row);
        self.has_changed = true;
    }

    fn put_back(&mut self) {
        let cut = self.cut.clone();
        if cut.is_empty() { return; }
        let n = cut.len();
        self.lines.splice(self.row..self.row, cut);
        self.row += n;
        // At the end, there would be no line for the cursor.
        if self.row == self.lines.len() { self.lines.push(String::new()); }
        self.at = 0;
        self.has_changed = true;
    }

    /// The next place after the cursor, also from the beginning again.
    fn find(&mut self) {
        let wanted = self.wanted.as_str();
        if wanted == "" { return; }
        let n = self.lines.len();
        for i in 0..=n {
            let row = (self.row + i) % n;
            // Not where we are now.
            let from = if i == 0 { self.at + self.line()[self.at..].chars().next().map_or(0, char::len_utf8) } else { 0 };
            if let Some(k) = self.lines[row][from..].find(wanted) {
                (self.row, self.at) = (row, from + k);
                return;
            }
        }
        self.message = format!("there is no `{wanted}`");
    }

    /// What this key does. Several bytes can make one key.
    pub fn key(&mut self, key: u8) -> Wish {
        if !self.begun.is_empty() || key == ESCAPE || key >= 0x80 {
            self.begun.push(key);
            let all = core::mem::take(&mut self.begun);
            if all[0] == ESCAPE {
                let is_complete = match all[..] {
                    [_] | [_, b'[' | b'O'] => false,
                    [_, b'[' | b'O', .., last] => !(b'0'..=b'?').contains(&last),
                    _ => true,
                };
                if !is_complete && all.len() < 16 { self.begun = all; } else { self.special(&all[1..]); }
            } else {
                match from_utf8(&all) {
                    Ok(s) => for c in s.chars() { self.character(c); },
                    Err(e) if e.error_len().is_none() => self.begun = all,
                    Err(_) => {}
                }
            }
            return Wish::Nothing;
        }
        const F: u8 = ctrl(b'F'); const G: u8 = ctrl(b'G'); const K: u8 = ctrl(b'K'); const L: u8 = ctrl(b'L');
        const Q: u8 = ctrl(b'Q'); const S: u8 = ctrl(b'S'); const V: u8 = ctrl(b'V');
        if self.mode == Mode::Find {
            match key {
                b'\r' => { self.mode = Mode::Text; self.find(); }
                8 | 127 => { self.wanted.pop(); }
                F | G | Q => self.mode = Mode::Text,
                L => self.shown.clear(),
                b' '..=b'~' => self.wanted.push(key as char),
                _ => {}
            }
            return Wish::Nothing;
        }
        let was_sure = core::mem::take(&mut self.is_sure);
        self.message.clear();
        match key {
            b'\r' => self.new_line(),
            b'\t' | b' '..=b'~' => self.insert(key as char),
            8 | 127 => if self.row > 0 || self.at > 0 { self.left(); self.delete(); },
            K => self.cut_line(),
            V => self.put_back(),
            // Once more finds the next one.
            F => { self.mode = Mode::Find; }
            G => self.find(),
            L => self.shown.clear(),
            S => return Wish::Save,
            Q if self.has_changed && !was_sure => {
                self.is_sure = true;
                self.message = String::from("There are changes: Ctrl-S saves them, and Ctrl-Q once more forgets them");
            }
            Q => return Wish::Quit,
            _ => {}
        }
        self.was_cut = key == K;
        self.wish = width(&self.line()[..self.at]);
        Wish::Nothing
    }

    fn character(&mut self, c: char) {
        if self.mode == Mode::Find { self.wanted.push(c); return; }
        self.insert(c);
        self.was_cut = false;
        self.wish = width(&self.line()[..self.at]);
    }

    fn special(&mut self, key: &[u8]) {
        // The answer of the terminal to our question: its size, as ROW;COLUMN.
        if let [b'[', size @ .., b'R'] = key {
            let mut n = size.split(|b| *b == b';').filter_map(|n| from_utf8(n).ok()?.parse::<usize>().ok());
            if let (Some(rows), Some(columns)) = (n.next(), n.next()) {
                (self.rows, self.columns) = (rows.clamp(3, 1000), columns.clamp(10, 1000));
                self.shown.clear();
            }
            return;
        }
        if self.mode == Mode::Find { return; }
        let page = self.rows - 2;
        self.was_cut = false;
        match key {
            [_, b'A'] => return self.go_to(self.row.saturating_sub(1)),
            [_, b'B'] => return self.go_to(self.row + 1),
            [_, b'5', b'~'] => return self.go_to(self.row.saturating_sub(page)),
            [_, b'6', b'~'] => return self.go_to(self.row + page),
            [_, b'C'] => self.right(),
            [_, b'D'] => self.left(),
            [_, b'H'] | [_, b'1', b'~'] => self.at = 0,
            [_, b'F'] | [_, b'4', b'~'] => self.at = self.line().len(),
            [_, b'3', b'~'] => self.delete(),
            _ => {}
        }
        self.wish = width(&self.line()[..self.at]);
    }

    /// Bring the screen up to date. Only what has changed is written.
    pub fn draw(&mut self, name: &str, out: &mut impl Write) {
        let page = self.rows - 1;
        self.top = self.top.clamp((self.row + 1).saturating_sub(page), self.row);
        let column = width(&self.line()[..self.at]);
        self.left = self.left.clamp((column + 1).saturating_sub(self.columns), column);
        let mut new: Vec<String> = (0..page).map(|i| match self.lines.get(self.top + i) {
            Some(line) => visible(line).chars().skip(self.left).take(self.columns).collect(),
            None => String::from("~"),
        }).collect();
        let last = match self.mode {
            Mode::Find => format!("find: {}", self.wanted),
            Mode::Text if self.message != "" => self.message.clone(),
            Mode::Text => format!("{name}{}, line {} of {}", if self.has_changed { " (changed)" } else { "" }, self.row + 1, self.lines.len()),
        };
        // The last column of the last line stays free: some terminals would scroll.
        new.push(visible(&last).chars().take(self.columns - 1).collect());
        if self.shown.len() != new.len() {
            let _ = out.write_str("\x1b[2J");
            self.shown = vec![String::new(); new.len()];
        }
        for (i, line) in new.iter().enumerate() {
            if self.shown[i] != *line { let _ = write!(out, "\x1b[{};1H{line}\x1b[K", i + 1); }
        }
        self.shown = new;
        let (row, column) = match self.mode {
            Mode::Find => (self.rows, (6 + self.wanted.chars().count()).min(self.columns - 1) + 1),
            Mode::Text => (self.row - self.top + 1, column - self.left + 1),
        };
        let _ = write!(out, "\x1b[{row};{column}H");
    }
}
