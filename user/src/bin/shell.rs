//! The shell. It knows a few commands, and asks the launcher to run programs from the disk. It decides
//! which program gets the keys, and what the user sees.
//!
//! It may read and change all files, for commands such as `copy`. But it cannot give a program the right
//! to anything: only the launcher can do that, from the command line. See user/SHELL.md.
//!
//! We wait at one endpoint for everything: keys, programs that want to read something, and news that some
//! program has ended. Badges say who it is.
#![no_std]
#![no_main]

use user::launcher::{Launcher, RunError};
use user::session::{END_OF_INPUT, FAILED, KEY, LAST_PART, LINE, OUTPUT, READ, WRITE};
use user::line::{Completion, Editor, History, Line, Next};
use user::text::Text;
use user::{exit, give_up, print, println, restart, share_lines_with, stop, FileError, Files};
use user::{Message, Receiver, Sender, NEWS, NOWHERE, PAGE_SIZE};

// Our slots:
const EVENTS: Receiver = Receiver(1);
const LAUNCHER: Launcher = Launcher { server: Sender(2), reply: REPLY };
const REPLY: Receiver = Receiver(3);
const SQUARE: Sender = Sender(4);
/// Acknowledging this "device" switches the machine off.
const POWER: Receiver = Receiver(5);
/// Two for each disk: what we may use there, and a buffer.
const FILES: u64 = 6;
const EXCHANGE_FILES: u64 = 8;
/// From here on, for answering programs: one slot for each, and one more.
const FIRST_SPARE: u64 = 16;

// Who sends us something, by badge.
const FROM_KEYBOARD: u64 = 1;
const FROM_BUSY: u64 = 2;
const FROM_PROGRAMS: u64 = 100;

/// As many as the launcher can have.
const MOST_PROGRAMS: usize = 1024;

// Where we map things, as page numbers.
const FILE_BUFFER_AT: usize = 0;
const EXCHANGE_BUFFER_AT: usize = 0x100;

/// How the names of files on the second disk begin.
const EXCHANGE: &str = "fat:";

const CTRL_C: u8 = 3;
const CTRL_D: u8 = 4;
const CTRL_Z: u8 = 26;

const MAX_DIGITS: usize = 9; // so that the square fits in 64 bits

// ------------------------------------------------------------ Lines and keys

/// The screen, for the editor.
struct Screen;

impl core::fmt::Write for Screen {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        print!("{s}");
        Ok(())
    }
}

/// So many keys can wait: enough for pasting a text.
const KEYS: usize = 1 << 16;

/// Keys that nobody has read yet.
struct Typed {
    keys: [u8; KEYS],
    first: usize,
    count: usize,
    /// There was a Ctrl-D: nothing more will come.
    has_ended: bool,
}

impl Typed {
    fn add(&mut self, key: u8) {
        if key == CTRL_D {
            self.has_ended = true;
        } else if self.count < self.keys.len() {
            self.keys[(self.first + self.count) % self.keys.len()] = key;
            self.count += 1;
        }
    }

    fn take(&mut self) -> Option<u8> {
        if self.count == 0 {
            return None;
        }
        let key = self.keys[self.first];
        self.first = (self.first + 1) % self.keys.len();
        self.count -= 1;
        Some(key)
    }

    fn is_at_end(&self) -> bool {
        self.count == 0 && self.has_ended
    }
}

// ------------------------------------------------------------------- Programs

#[derive(Clone, Copy)]
struct Program {
    name: Text,
    /// What the user has typed: it says what the program may use.
    command: Text,
    wants: Want,
    /// The pipe where its text goes, and the one that it reads from instead of the keyboard.
    to: Option<usize>,
    from: Option<usize>,
}

/// What one program has written, and another has not read yet.
#[derive(Clone, Copy)]
struct Pipe {
    bytes: [u8; Pipe::SIZE],
    first: usize,
    count: usize,
    /// These programs still run.
    writer: Option<usize>,
    reader: Option<usize>,
    /// The reader has the beginning of a line.
    in_line: bool,
}

impl Pipe {
    const SIZE: usize = 1 << 14;
    const EMPTY: Pipe = Pipe { bytes: [0; Self::SIZE], first: 0, count: 0, writer: None, reader: None, in_line: false };

    fn put(&mut self, bytes: &[u8]) -> bool {
        if bytes.len() > Self::SIZE - self.count { return false; }
        for b in bytes {
            self.bytes[(self.first + self.count) % Self::SIZE] = *b;
            self.count += 1;
        }
        true
    }

    /// Up to 7 bytes, or only up to the end of the line. `None` if there is nothing yet.
    fn part(&mut self, most: u64, is_line: bool) -> Option<u64> {
        let (mut answer, mut n) = (0, 0);
        while n < most && self.count > 0 {
            let b = self.bytes[self.first];
            self.first = (self.first + 1) % Self::SIZE;
            self.count -= 1;
            if is_line && b == b'\n' {
                self.in_line = false;
                return Some(answer | n << 56 | LAST_PART);
            }
            answer |= (b as u64) << (8 * n);
            n += 1;
        }
        if n > 0 {
            self.in_line = is_line;
            return Some(answer | n << 56);
        }
        if self.writer.is_some() { return None; }
        // The last line may have no line end.
        Some(if core::mem::take(&mut self.in_line) { LAST_PART } else { END_OF_INPUT })
    }
}

/// As many at a time.
const PIPES: usize = 64;

/// The line that the program in front is reading, and how much of it the program has.
struct Reading {
    program: usize,
    line: Editor,
    is_complete: bool,
    sent: usize,
}

impl Reading {
    const fn by(program: usize) -> Reading { Reading { program, line: Editor::EMPTY, is_complete: false, sent: 0 } }
}

#[derive(Clone, Copy, PartialEq)]
enum Want {
    Nothing,
    Line,
    Key,
    Read,
    /// To write this: there was no room.
    Write(u64),
}

struct Shell {
    launcher: Launcher,
    /// By the numbers that the launcher gives them.
    programs: [Option<Program>; MOST_PROGRAMS],
    /// For each of them: our slot for the capability to answer it.
    replies: [u64; MOST_PROGRAMS],
    /// Where the next capability that comes with a message goes.
    incoming: u64,
    typed: Typed,
    reading: Reading,
    pipes: [Pipe; PIPES],
    /// The program that gets the keys, unless it reads from others: then the first of these does. If there is
    /// none, then we do.
    front: Option<usize>,
    history: History,
    files: Option<Files>,
    exchange: Option<Files>,
}

impl Shell {
    fn set_front(&mut self, front: Option<usize>) {
        self.front = front;
        share_lines_with(front.map_or(0, |t| FROM_PROGRAMS + t as u64));
    }

    /// This program is gone.
    fn forget(&mut self, t: usize) {
        if self.reading.program == t { self.reading = Reading::by(0); }
        let Some(p) = self.programs[t].take() else { return };
        if p.wants != Want::Nothing {
            let _ = give_up(self.replies[t]);
        }
        // Whoever reads what it has written comes to an end, and whoever writes for it can stop.
        if let Some(i) = p.to {
            self.pipes[i].writer = None;
            self.move_on(i);
        }
        if let Some(i) = p.from {
            self.pipes[i].reader = None;
            self.move_on(i);
        }
        if self.front == Some(t) {
            self.set_front(None);
        }
    }

    fn look_for_ends(&mut self) {
        while let Some(t) = self.launcher.ended() {
            if let Some(p) = self.programs.get(t).copied().flatten() {
                if self.front != Some(t) && p.to.is_none() {
                    println!("[{t}] {} has ended", p.name.as_str());
                }
                self.forget(t);
            }
        }
    }

    // --------------------------------------------- What programs ask for

    /// Answer this program, which waits for that.
    fn answer(&mut self, t: usize, value: u64) {
        if let Some(p) = &mut self.programs[t] {
            // If it does not wait, contrary to what it should, then that is its problem.
            let _ = Sender(self.replies[t]).try_send(value);
            let _ = give_up(self.replies[t]);
            p.wants = Want::Nothing;
        }
    }

    fn request(&mut self, t: usize, message: Message) {
        let Some(Some(p)) = self.programs.get_mut(t) else { return };
        if !message.gift || p.wants != Want::Nothing {
            return;
        }
        let kind = message.value >> 56;
        p.wants = match kind {
            LINE => Want::Line,
            KEY => Want::Key,
            READ => Want::Read,
            OUTPUT => {
                let _ = Sender(self.incoming).try_send(p.to.is_some() as u64);
                let _ = give_up(self.incoming);
                return;
            }
            _ if kind > WRITE && kind < READ => Want::Write(message.value),
            _ => return,
        };
        let pipe = if let Want::Write(_) = p.wants { p.to } else { p.from };
        // It stays there until we answer, so the next one needs another slot.
        core::mem::swap(&mut self.replies[t], &mut self.incoming);
        match (pipe, kind >= READ || kind <= KEY) {
            (Some(i), _) => self.move_on(i),
            (None, true) => self.serve_keys(),
            // Its text goes to the console.
            (None, false) => self.answer(t, FAILED),
        }
    }

    fn wants(&self, t: Option<usize>) -> Want { t.and_then(|t| self.programs[t].as_ref()).map_or(Want::Nothing, |p| p.wants) }

    /// Something has changed at this pipe: who can go on?
    fn move_on(&mut self, i: usize) {
        loop {
            let (writer, reader) = (self.pipes[i].writer, self.pipes[i].reader);
            let mut is_done = true;
            if let (Some(t), Want::Write(value)) = (writer, self.wants(writer)) {
                let n = ((value >> 56) - WRITE) as usize;
                if reader.is_none() {
                    self.answer(t, FAILED);
                } else if self.pipes[i].put(&value.to_le_bytes()[..n]) {
                    self.answer(t, 0);
                }
            }
            let (most, is_line) = match self.wants(reader) {
                Want::Line => (7, true),
                Want::Key => (1, false),
                Want::Read => (7, false),
                _ => return,
            };
            if let (Some(t), Some(mut part)) = (reader, self.pipes[i].part(most, is_line)) {
                if most == 1 && part & END_OF_INPUT == 0 { part &= 0xff; }
                self.answer(t, part);
                // Now there may be room.
                is_done = !matches!(self.wants(writer), Want::Write(_));
            }
            if is_done { return; }
        }
    }

    /// Who reads the keys: the first of those that work for the one in front.
    fn reader(&self) -> Option<usize> {
        let mut t = self.front?;
        while let Some(i) = self.programs[t].as_ref()?.from { t = self.pipes[i].writer?; }
        Some(t)
    }

    /// Stop this one, and all that work for it.
    fn stop_all(&mut self, t: usize) {
        let mut next = Some(t);
        while let Some(t) = next {
            next = self.programs[t].as_ref().and_then(|p| p.from).and_then(|i| self.pipes[i].writer);
            self.launcher.stop(t);
            self.forget(t);
        }
    }

    // -------------------------------------------------------------- Keys

    /// If the program in front waits for keys, and there are some, give them to it.
    fn serve_keys(&mut self) {
        let Some(t) = self.reader() else { return };
        // If another one has begun a line, then that is lost.
        if self.reading.program != t { self.reading = Reading::by(t); }
        let r = &mut self.reading;
        loop {
            let Some(p) = &mut self.programs[t] else { return };
            let answer = match p.wants {
                Want::Key | Want::Read => match self.typed.take() {
                    Some(key) if p.wants == Want::Read => key as u64 | 1 << 56,
                    Some(key) => key as u64,
                    None if self.typed.is_at_end() => END_OF_INPUT,
                    None => return,
                },
                Want::Line if r.is_complete => {
                    let part = r.line.line.part(r.sent);
                    r.sent += 7;
                    if part & LAST_PART != 0 {
                        *r = Reading::by(t);
                    }
                    part
                }
                Want::Line => match self.typed.take() {
                    Some(key) => {
                        r.is_complete = r.line.key(key, &mut Screen) == Next::Done;
                        continue;
                    }
                    None if self.typed.is_at_end() => END_OF_INPUT,
                    None => return,
                },
                _ => return,
            };
            return self.answer(t, answer);
        }
    }

    /// Wait until something happens, and deal with it.
    fn next_event(&mut self) {
        let Ok(message) = EVENTS.receive_into(Sender(self.incoming)) else { stop() };
        match (message.badge, message.value as u8, self.front) {
            (NEWS, _, _) => self.look_for_ends(),
            (FROM_KEYBOARD, CTRL_C, Some(t)) => {
                self.stop_all(t);
                println!("\nstopped");
            }
            (FROM_KEYBOARD, CTRL_Z, Some(t)) => {
                if let Some(p) = &self.programs[t] {
                    println!("\n[{t}] {} continues in the background", p.name.as_str());
                }
                self.set_front(None);
            }
            (FROM_KEYBOARD, key, _) => {
                self.typed.add(key);
                self.serve_keys();
            }
            (badge, _, _) if badge >= FROM_PROGRAMS => self.request((badge - FROM_PROGRAMS) as usize, message),
            _ => {}
        }
    }

    /// Wait for a line for ourselves. `None` at the end of the input.
    fn read_line(&mut self) -> Option<Line> {
        let mut e = Editor::EMPTY;
        loop {
            let next = match self.typed.take() {
                Some(CTRL_C) => {
                    println!();
                    return Some(Line::EMPTY);
                }
                // Numbers have to stay small enough.
                Some(b'0'..=b'9') if e.line.is_number() && e.line.length == MAX_DIGITS => Next::More,
                Some(key) => e.key(key, &mut Screen),
                None if self.typed.is_at_end() => return None,
                None => {
                    self.next_event();
                    Next::More
                }
            };
            match next {
                Next::More => {}
                Next::Done => {
                    self.history.add(e.line.as_str());
                    return Some(e.line);
                }
                Next::Earlier => if let Some(line) = self.history.earlier() { e.replace(line, &mut Screen) },
                Next::Later => if let Some(line) = self.history.later() { e.replace(line, &mut Screen) },
                Next::Complete => self.complete(&mut e),
            }
        }
    }

    /// Complete the name before the cursor. If there are several, show them.
    fn complete(&mut self, e: &mut Editor) {
        let before = Line::new(core::str::from_utf8(&e.line.bytes[..e.at]).unwrap_or(""));
        let before = before.as_str();
        let word = before.rsplit(' ').next().unwrap_or("");
        let is_first = word.len() == before.len();
        let path = word.strip_prefix('+').unwrap_or(word);
        // In `fat:name`, the name begins after the colon.
        let start = path.rfind(['/', ':']).map_or(0, |i| i + 1);
        let (folder, begin) = path.split_at(start);
        let is_program = is_first && folder == "";
        let mut found = Completion::new();
        for shows in [false, true] {
            let mut add = |name: &str, is_folder: bool| if name.starts_with(begin) && (begin != "" || !name.starts_with('.')) {
                if shows { print!("{name}{}  ", if is_folder { "/" } else { "" }) } else { found.add(name, is_folder) }
            };
            if is_program {
                for command in COMMANDS { add(command, false); }
            }
            let from = if is_program { "programs" } else { folder.strip_suffix('/').unwrap_or(folder) };
            // If there is no such folder, then there is nothing to complete.
            let _ = self.at(from).and_then(|(files, path)| files.list(path, |name, size| add(name, size.is_none())));
            if shows {
                print!("\n> {}", e.line.as_str());
                let rest = core::str::from_utf8(&e.line.bytes[e.at..e.line.length]).unwrap_or("").chars().count();
                for _ in 0..rest { print!("\x08"); }
            }
            let more = found.common.as_str().get(begin.len()..).unwrap_or("");
            if shows || found.count == 0 { return; }
            if found.count == 1 {
                let more = more.len();
                e.insert(&found.common.as_str()[begin.len()..][..more], &mut Screen);
                return e.insert(if found.is_folder { "/" } else { " " }, &mut Screen);
            }
            if more != "" { return e.insert(more, &mut Screen); }
            println!();
        }
    }

    // ---------------------------------------------------------- Commands

    fn command(&mut self, line: &str) -> Result<(), RunError> {
        let (command, argument) = line.split_once(' ').unwrap_or((line, ""));
        let argument = argument.trim();
        match (command, argument) {
            ("", _) => Ok(()),
            ("help", _) => Ok(help()),
            ("programs", _) => Ok(self.show_programs()),
            ("stop", n) => Ok(match self.program(n) {
                Some(t) => self.stop_all(t),
                None => println!("there is no such program: see `programs`"),
            }),
            ("front", n) => {
                match self.program(n) {
                    Some(t) => {
                        self.set_front(Some(t));
                        self.serve_keys();
                    }
                    None => println!("there is no such program: see `programs`"),
                }
                Ok(())
            }
            ("list" | "show" | "write" | "copy" | "move" | "folder" | "remove", _) if command == "list" || argument != "" => {
                Ok(self.file_command(command, argument)?)
            }
            ("run", rest) if rest != "" => self.run_line(rest),
            // Everything else may be the name of a program.
            _ => match self.run_line(line) {
                Err(RunError::File(FileError::NotFound)) => {
                    println!("I do not know this. Try `help`, or `list programs`");
                    Ok(())
                }
                other => other,
            },
        }
    }

    fn file_command(&mut self, command: &str, argument: &str) -> Result<(), FileError> {
        match (command, argument) {
            ("list", path) => self.at(path).and_then(|(files, path)| files.list(path, |name, size| match size {
                // macOS puts many files there that say things about others.
                _ if name.starts_with('.') => {}
                Some(size) => println!("{size:>10}  {name}"),
                None => println!("            {name}/"),
            })),
            ("show", path) if path != "" => self.at(path).and_then(|(files, path)| show(files, path)),
            ("write", rest) if rest != "" => self.write(rest),
            ("copy", rest) if rest != "" => self.copy(rest),
            ("move", rest) if rest != "" => self.move_file(rest),
            ("folder", path) if path != "" => self.at(path).and_then(|(files, path)| files.make_folder(path)),
            ("remove", path) if path != "" => self.at(path).and_then(|(files, path)| files.remove(path)),
            _ => Ok(()),
        }
    }

    /// `PROGRAM ARGUMENTS`, and perhaps `&` at the end, to go on while it runs.
    fn run_line(&mut self, line: &str) -> Result<(), RunError> {
        let (line, in_front) = match line.strip_suffix('&') {
            Some(rest) => (rest.trim_end(), false),
            None => (line, true),
        };
        // `> FILE` at the end means `| save +FILE`.
        let (line, file) = match line.split_once(" > ") {
            Some((line, file)) => (line, Some(file.trim())),
            None => (line, None),
        };
        let mut save = Line::new("save +");
        save.add(file.unwrap_or(""));
        let count = line.split(" | ").count() + file.is_some() as usize;
        let parts = line.split(" | ").chain(file.map(|_| save.as_str()));
        // The pipe from the one before.
        let (mut from, mut before) = (None, None);
        for (n, part) in parts.enumerate() {
            let is_last = n + 1 == count;
            let to = if is_last { None } else { self.pipes.iter().position(|p| p.writer.is_none() && p.reader.is_none()) };
            // It may print something at once, so the console has to know before.
            if in_front && is_last { self.set_front(self.launcher.next()); }
            let result = if !is_last && to.is_none() { Err(RunError::TooMany) } else { self.launcher.run(part.trim()) };
            let t = match result {
                Ok(t) if t < MOST_PROGRAMS => t,
                other => {
                    self.set_front(None);
                    if let Some(t) = before { self.stop_all(t); }
                    return other.map(|_| ());
                }
            };
            let name = part.trim().split(' ').next().unwrap_or("").rsplit('/').next().unwrap_or("");
            // They can already have asked us for something: we hear about that later.
            self.programs[t] = Some(Program { name: Text::new(name), command: Text::new(part.trim()), wants: Want::Nothing, to, from });
            if let Some(i) = from { self.pipes[i].reader = Some(t); }
            if let Some(i) = to { self.pipes[i] = Pipe { writer: Some(t), ..Pipe::EMPTY }; }
            (from, before) = (to, Some(t));
            if in_front && is_last && self.front != Some(t) { self.set_front(Some(t)); }
        }
        Ok(())
    }

    /// Which file server knows this file, and by what name?
    fn at<'a, 'b>(&'a mut self, path: &'b str) -> Result<(&'a mut Files, &'b str), FileError> {
        let (files, which, slot, place, path) = match path.strip_prefix(EXCHANGE) {
            Some(rest) => (&mut self.exchange, 1, EXCHANGE_FILES, EXCHANGE_BUFFER_AT, rest),
            None => (&mut self.files, 0, FILES, FILE_BUFFER_AT, path),
        };
        if files.is_none() {
            *files = Some(self.launcher.disk(which, slot, place)?);
        }
        files.as_mut().map(|f| (f, path)).ok_or(FileError::NoServer)
    }

    /// `write FILE TEXT`
    fn write(&mut self, argument: &str) -> Result<(), FileError> {
        let (path, text) = argument.split_once(' ').unwrap_or((argument, ""));
        let (files, path) = self.at(path)?;
        files.begin()?;
        files.append(text.trim().as_bytes())?;
        files.append(b"\n")?;
        files.commit(path)
    }

    /// `copy FROM TO`, also from one disk to the other.
    fn copy(&mut self, argument: &str) -> Result<(), FileError> {
        let Some((from, to)) = argument.split_once(' ') else { return Err(FileError::NotFound) };
        let to = to.trim();
        let mut buffer = [0; 4 * PAGE_SIZE];
        let mut at = 0;
        self.at(to)?.0.begin()?;
        loop {
            let (files, path) = self.at(from)?;
            let n = files.read(path, at, &mut buffer)?;
            let (files, path) = self.at(to)?;
            files.append(&buffer[..n])?;
            at += n;
            if n < buffer.len() {
                return files.commit(path);
            }
        }
    }

    /// `move FROM TO`: a file or a folder. If there is a folder already, then it goes in there.
    fn move_file(&mut self, argument: &str) -> Result<(), FileError> {
        let (from, to) = argument.split_once(' ').ok_or(FileError::NotFound)?;
        let to = to.trim();
        let (files, path) = self.at(to)?;
        // Longer than any line, so nothing gets lost.
        let mut place = Text::<{ 2 * user::line::LONGEST }>::new(to);
        if files.size(path) == Ok(None) {
            place.add("/");
            place.add(from.trim_end_matches('/').rsplit(['/', ':']).next().unwrap_or(""));
        }
        let to = place.as_str();
        if !from.starts_with(EXCHANGE) && !to.starts_with(EXCHANGE) {
            // Only one change, also for the largest folder.
            let (files, _) = self.at(from)?;
            let result = files.move_to(from, to);
            if result == Err(FileError::WrongKind) {
                println!("there is something with this name already, or it is in what you want to move: nothing has changed");
                return Ok(());
            }
            return result;
        }
        // Here, there are two at first, so nothing gets lost if the power fails. This works only for files.
        // If both were the same, then the copy would be the only one.
        if Self::is_same_file(from, to) {
            println!("both names are the same, but for large and small letters: nothing has changed");
            return Ok(());
        }
        let mut both = Text::<{ 4 * user::line::LONGEST }>::new(from);
        both.add(" ");
        both.add(to);
        self.copy(both.as_str())?;
        self.at(from).and_then(|(files, path)| files.remove(path))
    }

    /// (FAT has the same file for large and small letters. So we rather do nothing in that case.)
    fn is_same_file(a: &str, b: &str) -> bool {
        let names = |p| str::split(p, '/').filter(|n| *n != "");
        let same = |x: &str, y: &str| x.chars().flat_map(char::to_lowercase).eq(y.chars().flat_map(char::to_lowercase));
        names(a).count() == names(b).count() && names(a).zip(names(b)).all(|(x, y)| same(x, y))
    }

    /// The program with this number, or the only one there is.
    fn program(&self, number: &str) -> Option<usize> {
        let mut all = (0..MOST_PROGRAMS).filter(|t| self.programs[*t].is_some());
        if number != "" {
            return all.find(|t| number.parse() == Ok(*t));
        }
        all.next().filter(|_| all.next().is_none())
    }

    fn show_programs(&self) {
        for (t, p) in self.programs.iter().enumerate() {
            if let (Some(p), Some((pages, threads))) = (p, self.launcher.size(t)) {
                println!("[{t}] {:<12} {:>8} KB {threads:>3} threads   {}", p.name.as_str(), pages * 4, p.command.as_str());
            }
        }
        println!("{} MB of memory are free", self.launcher.free_pages() / 256);
    }
}

fn show(files: &mut Files, path: &str) -> Result<(), FileError> {
    let mut buffer = [0; 512];
    let mut at = 0;
    loop {
        let n = files.read(path, at, &mut buffer)?;
        for part in buffer[..n].utf8_chunks() {
            print!("{}{}", part.valid(), if part.invalid().is_empty() { "" } else { "?" });
        }
        at += n;
        if n < buffer.len() {
            return Ok(());
        }
    }
}

/// What the shell does itself.
const COMMANDS: [&str; 12] = ["help", "programs", "stop", "front", "list", "show", "write", "copy", "move", "folder", "remove", "run"];

fn help() {
    println!("NAME ...        runs this program. With & at the end, in the background");
    println!("                Ctrl-C stops it, and Ctrl-Z puts it in the background");
    println!("                It may read files and folders that you name after it. With + before");
    println!("                a name, it may change that. Its own folder is data/NAME");
    println!("                HOST:PORT or http://HOST/ lets it connect to there, and");
    println!("                :PORT lets others connect to it");
    println!("A | B           gives what A prints to B, as in `primes 100 | find 7`");
    println!("A > FILE        saves it");
    println!("programs        shows which programs are running, and what they may use");
    println!("front [NUMBER]  brings one of them to the front, so that it gets the keys");
    println!("stop [NUMBER]   stops one of them");
    println!("list [FOLDER]   shows what is on the disk: programs are in `programs`");
    println!("show FILE       shows a text");
    println!("write FILE TEXT makes a file with this line");
    println!("copy FILE NEW   copies a file");
    println!("move FILE NEW   gives a file or folder another name or place");
    println!("folder NAME     makes a folder");
    println!("remove FILE     deletes a file or an empty folder");
    println!("fat:FILE        is on the second disk, for exchanging files with other computers");
    println!("a number        shows its square");
    println!("Tab completes names, and the arrow keys bring back earlier lines");
}

#[no_mangle]
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, slots: usize, _: u64, demo: u64) -> ! {
    static mut SHELL: Shell = Shell {
        launcher: LAUNCHER,
        programs: [None; MOST_PROGRAMS],
        replies: [0; MOST_PROGRAMS],
        incoming: FIRST_SPARE,
        typed: Typed { keys: [0; KEYS], first: 0, count: 0, has_ended: false },
        reading: Reading::by(0), pipes: [Pipe::EMPTY; PIPES], front: None, history: History::EMPTY, files: None, exchange: None,
    };
    let shell = unsafe { &mut *(&raw mut SHELL) };
    shell.replies = core::array::from_fn(|t| FIRST_SPARE + 1 + t as u64);
    restart::is_possible("shell", slots, NOWHERE, restart::SIGNAL);
    if restart::has_happened() {
        // We do not know any more which programs there are, and nobody else could stop them.
        for t in 0..MOST_PROGRAMS { shell.launcher.stop(t); }
        share_lines_with(0);
    } else if demo != 0 {
        // The busy program sends us a 0 when it is done, so that its output comes first.
        while EVENTS.receive().unwrap().badge != FROM_BUSY {}
    } else {
        println!("Welcome! `help` shows what you can do.");
    }
    println!("Type a number and press Enter to get its square, or help. Ctrl-D ends.");
    loop {
        while shell.front.is_some() {
            shell.next_event();
        }
        print!("> ");
        let Some(line) = shell.read_line() else { break };
        let text = line.as_str().trim();
        if line.is_number() {
            match SQUARE.call(text.parse().unwrap_or(0), REPLY) {
                Ok(square) => println!("its square is {square}"),
                Err(e) => println!("the square server did not answer: {e:?}"),
            }
        } else if let Err(e) = shell.command(text) {
            // Next time, ask the launcher for a new right.
            if e == RunError::File(FileError::Restarted) { (shell.files, shell.exchange) = (None, None); }
            println!("{e}");
        }
    }
    // Programs in the background would go on, with nobody to stop them.
    for t in 0..MOST_PROGRAMS {
        if shell.programs[t].is_some() {
            shell.launcher.stop(t);
        }
    }
    println!("\ngoodbye");
    let _ = POWER.acknowledge();
    exit()
}
