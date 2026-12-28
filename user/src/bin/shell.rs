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
use user::session::{END_OF_INPUT, KEY, LAST_PART, LINE};
use user::line::{Completion, Editor, History, Line, Next};
use user::text::Text;
use user::{exit, give_up, print, println, share_lines_with, stop, FileError, Files};
use user::{Message, Receiver, Sender, NEWS, PAGE_SIZE};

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
const MOST_PROGRAMS: usize = 256;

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

/// Keys that nobody has read yet.
struct Typed {
    keys: [u8; 256],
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
    wants: Want,
    /// The line that it is reading, and how much of it the program has.
    line: Editor,
    line_is_complete: bool,
    sent: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Want {
    Nothing,
    Line,
    Key,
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
    /// The program that gets the keys. If there is none, then we do.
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
        if self.programs[t].take().is_some_and(|p| p.wants != Want::Nothing) {
            let _ = give_up(self.replies[t]);
        }
        if self.front == Some(t) {
            self.set_front(None);
        }
    }

    fn look_for_ends(&mut self) {
        while let Some(t) = self.launcher.ended() {
            if let Some(p) = self.programs.get(t).copied().flatten() {
                if self.front != Some(t) {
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
        p.wants = match message.value >> 56 {
            LINE => Want::Line,
            KEY => Want::Key,
            _ => return,
        };
        // It stays there until we answer, so the next one needs another slot.
        core::mem::swap(&mut self.replies[t], &mut self.incoming);
        self.serve_keys();
    }

    // -------------------------------------------------------------- Keys

    /// If the program in front waits for keys, and there are some, give them to it.
    fn serve_keys(&mut self) {
        let Some(t) = self.front else { return };
        loop {
            let Some(p) = &mut self.programs[t] else { return };
            let answer = match p.wants {
                Want::Key => match self.typed.take() {
                    Some(key) => key as u64,
                    None if self.typed.is_at_end() => END_OF_INPUT,
                    None => return,
                },
                Want::Line if p.line_is_complete => {
                    let part = p.line.line.part(p.sent);
                    p.sent += 7;
                    if part & LAST_PART != 0 {
                        (p.line, p.line_is_complete, p.sent) = (Editor::EMPTY, false, 0);
                    }
                    part
                }
                Want::Line => match self.typed.take() {
                    Some(key) => {
                        p.line_is_complete = p.line.key(key, &mut Screen) == Next::Done;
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
                self.launcher.stop(t);
                self.forget(t);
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
                Some(t) => {
                    self.launcher.stop(t);
                    self.forget(t);
                }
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
            ("list" | "show" | "write" | "copy" | "folder" | "remove", _) if command == "list" || argument != "" => {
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
        // It may print something at once, so the console has to know before.
        if in_front {
            self.set_front(self.launcher.next());
        }
        match self.launcher.run(line) {
            Ok(t) if t < MOST_PROGRAMS => {
                let name = line.split(' ').next().unwrap_or("").rsplit('/').next().unwrap_or("");
                self.programs[t] = Some(Program {
                    name: Text::new(name), wants: Want::Nothing, line: Editor::EMPTY, line_is_complete: false, sent: 0,
                });
                if in_front && self.front != Some(t) {
                    self.set_front(Some(t));
                }
                Ok(())
            }
            other => {
                self.set_front(None);
                other.map(|_| ())
            }
        }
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
                println!("[{t}] {:<12} {:>8} KB {threads:>3} threads", p.name.as_str(), pages * 4);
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
const COMMANDS: [&str; 11] = ["help", "programs", "stop", "front", "list", "show", "write", "copy", "folder", "remove", "run"];

fn help() {
    println!("NAME ...        runs this program. With & at the end, in the background");
    println!("                Ctrl-C stops it, and Ctrl-Z puts it in the background");
    println!("                It may read files and folders that you name after it. With + before");
    println!("                a name, it may change that. Its own folder is data/NAME");
    println!("                HOST:PORT or http://HOST/ lets it connect to there, and");
    println!("                :PORT lets others connect to it");
    println!("programs        shows which programs are running");
    println!("front [NUMBER]  brings one of them to the front, so that it gets the keys");
    println!("stop [NUMBER]   stops one of them");
    println!("list [FOLDER]   shows what is on the disk: programs are in `programs`");
    println!("show FILE       shows a text");
    println!("write FILE TEXT makes a file with this line");
    println!("copy FILE NEW   copies a file");
    println!("folder NAME     makes a folder");
    println!("remove FILE     deletes a file or an empty folder");
    println!("fat:FILE        is on the second disk, for exchanging files with other computers");
    println!("a number        shows its square");
    println!("Tab completes names, and the arrow keys bring back earlier lines");
}

#[no_mangle]
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64, demo: u64) -> ! {
    static mut SHELL: Shell = Shell {
        launcher: LAUNCHER,
        programs: [None; MOST_PROGRAMS],
        replies: [0; MOST_PROGRAMS],
        incoming: FIRST_SPARE,
        typed: Typed { keys: [0; 256], first: 0, count: 0, has_ended: false },
        front: None, history: History::EMPTY, files: None, exchange: None,
    };
    let shell = unsafe { &mut *(&raw mut SHELL) };
    shell.replies = core::array::from_fn(|t| FIRST_SPARE + 1 + t as u64);
    if demo != 0 {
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
