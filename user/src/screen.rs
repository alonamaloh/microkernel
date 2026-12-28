//! What programs may send to the user's terminal. A terminal does much more than show text: some can be told to send
//! something back, as if the user had typed it, and that would be a command for the shell. So only text goes
//! through, and a short list of sequences for moving the cursor, colors, and deleting. This needs no system calls: see
//! `tests/programs`.

/// `ESC [`, up to so many digits and semicolons, and a letter.
const LONGEST: usize = 12;

/// What we have seen of something that is longer than a byte, from one client.
#[derive(Clone, Copy)]
pub struct Filter {
    begun: [u8; LONGEST + 3],
    count: usize,
}

const ESCAPE: u8 = 27;

impl Filter {
    pub const NEW: Filter = Filter { begun: [0; LONGEST + 3], count: 0 };

    /// The next byte. `out` gets what may be shown: always complete characters and sequences.
    pub fn add(&mut self, byte: u8, out: &mut impl FnMut(u8)) {
        if self.count == 0 {
            match byte {
                b' '..=b'~' | b'\n' | b'\r' | b'\t' | 8 => out(byte),
                ESCAPE | 0xc2..=0xf4 => {
                    self.begun[0] = byte;
                    self.count = 1;
                }
                0x80.. => out(b'?'),
                _ => {}
            }
            return;
        }
        self.begun[self.count] = byte;
        self.count += 1;
        let all = &self.begun[..self.count];
        let is_escape = all[0] == ESCAPE;
        let (is_done, is_good) = if is_escape { sequence(all) } else { character(all) };
        if !is_done { return; }
        self.count = 0;
        if is_good {
            all.iter().for_each(|b| out(*b));
        } else if !is_escape {
            // It ended too early: this byte may begin something new.
            out(b'?');
            if byte < 0x80 || byte >= 0xc0 { self.add(byte, out); }
        } else if byte == ESCAPE || byte == b'\n' {
            self.add(byte, out);
        }
    }
}

/// Is this complete, and may a program send it?
fn sequence(all: &[u8]) -> (bool, bool) {
    match all {
        [_, b'['] => (false, false),
        [_, b'[', .., b'0'..=b'9' | b';'] => (all.len() >= LONGEST + 2, false),
        // The cursor, deleting, and colors.
        [_, b'[', .., b'A'..=b'D' | b'H' | b'J' | b'K' | b'm'] => (true, true),
        // Where is the cursor? The answer can only have two numbers.
        [_, b'[', b'6', b'n'] => (true, true),
        _ => (true, false),
    }
}

fn character(all: &[u8]) -> (bool, bool) {
    match core::str::from_utf8(all) {
        Ok(s) => (true, s.chars().all(|c| !matches!(c,
            // More control characters, and those that change the direction: then a text looks like another.
            '\u{80}'..='\u{9f}' | '\u{200e}' | '\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{2028}' | '\u{2029}' | '\u{feff}'))),
        Err(e) => (e.error_len().is_some(), false),
    }
}
