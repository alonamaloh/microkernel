//! The file server for exchanging files with other computers. It is for a second disk, with the
//! file system FAT32, which all of them know. For our own disk, there is files.rs. Both understand
//! the same requests: see `Files` in the library. This one is tested, but not verified.
//!
//! Each client has a handle, which stands for one folder or one file. Whatever it asks for is
//! seen from there. From its handle, it can make narrower ones for others. The verified
//! library `handles` computes all of this. We know a handle by the badge on the messages,
//! which the kernel guarantees.
//!
//! Each client that has met us has a buffer, which belongs to us. We take it back before we
//! look at a request. So no client can change it, or make it go away, while we use it.
#![no_std]
#![no_main]

use fat::{Entry, Error, NewFile, Sectors, Volume};
use handles::{Path, Table};
use user::file_request::*;
use user::{println, restart, stop, table_in, Disk, FileError, Gift, Memory, Receiver, Sender};
use user::{FILE_BUFFER_PAGES, GRANT, SEND, TABLE_PAGES};

// Our slots:
/// We own this endpoint.
const CLIENTS: Receiver = Receiver(1);
const DRIVER: Sender = Sender(2);
const MEMORY: u64 = 3;
const DRIVER_REPLY: Receiver = Receiver(4);
const DISK_BUFFERS: [u64; 2] = [5, 6];
const CLIENT: Sender = Sender(7);
/// From here on, the buffers. (Slot 15 is special: see `LAST_WORDS`.)
const FIRST_BUFFER: u64 = 16;
const MOST_CLIENTS: usize = 128;

// Where we map things, as page numbers.
const BUFFER_AT: usize = 1000;
const TABLE_AT: usize = 2048;

struct TheDisk(Disk);

impl Sectors for TheDisk {
    fn read(&mut self, first: u64, buffer: &mut [u8]) -> Result<(), Error> {
        if self.0.read(first, buffer) { Ok(()) } else { Err(Error::Disk) }
    }

    fn write(&mut self, first: u64, buffer: &[u8]) -> Result<(), Error> {
        if self.0.write(first, buffer) { Ok(()) } else { Err(Error::Disk) }
    }

    fn flush(&mut self) -> Result<(), Error> {
        if self.0.flush() { Ok(()) } else { Err(Error::Disk) }
    }
}

/// What we know about a client that has met us.
struct Client {
    /// Its handle: the place in the table. `None` if nobody uses this.
    handle: Option<usize>,
    buffer: Memory,
    /// The file that it used last, since it usually goes on with the same.
    last: Option<(Path, Entry)>,
    /// The new file that it is writing.
    new: Option<NewFile>,
    /// The number of the handle that it has just made.
    made: Option<u64>,
}

fn number(e: Error) -> u64 {
    FAILED + match e {
        Error::Disk | Error::WrongFormat | Error::Damaged => FileError::Disk,
        Error::NotFound => FileError::NotFound,
        Error::WrongKind => FileError::WrongKind,
        Error::Full => FileError::Full,
        Error::BadName => FileError::BadName,
    } as u64
}

const BAD: Result<u64, Error> = Ok(FAILED + FileError::BadRequest as u64);
const NOT_ALLOWED: Result<u64, Error> = Ok(FAILED + FileError::NotAllowed as u64);

fn text(path: &Path) -> Result<&str, Error> {
    core::str::from_utf8(path.as_slice()).map_err(|_| Error::BadName)
}

/// Requests that change something. `path` is complete, and the handle allows changes there.
/// `is_itself` says that it is what the handle stands for.
fn change(volume: &mut Volume<TheDisk>, new: &mut Option<NewFile>, what: u64, path: &str,
    is_itself: bool, data: &[u8]) -> Result<u64, Error> {
    match what {
        BEGIN => {
            // Forget one that was never finished.
            let old = new.replace(volume.new_file());
            old.map_or(Ok(()), |old| volume.abandon(old))
        }
        APPEND => match new {
            Some(file) => volume.append(file, data),
            None => return BAD,
        },
        COMMIT => {
            let Some(file) = new.take() else { return BAD };
            let result = volume.commit(file, path);
            // If the disk has failed, then we do not know whether the file is in use. Better
            // lose some space than a file.
            if matches!(result, Err(e) if e != Error::Disk && e != Error::Damaged) {
                volume.abandon(file)?;
            }
            result
        }
        // Nobody can take away the ground under their own feet, or that of others who have
        // the same.
        REMOVE if !is_itself => volume.remove(path),
        MAKE_FOLDER if !is_itself => volume.make_directory(path),
        _ => return BAD,
    }
    .map(|_| 0)
}

/// Requests that only look at something. The answer goes into the buffer.
fn look(volume: &mut Volume<TheDisk>, last: &mut Option<(Path, Entry)>, what: u64, a: u64, b: u64,
    path: &Path, after: Option<Path>, buffer: &mut [u8]) -> Result<u64, Error> {
    let entry = match last {
        Some((p, entry)) if p.as_slice() == path.as_slice() => *entry,
        _ => {
            let entry = volume.find(text(path)?)?;
            *last = Some((*path, entry));
            entry
        }
    };
    match what {
        LOOK => {
            buffer[..8].copy_from_slice(&(entry.size as u64).to_le_bytes());
            Ok(entry.is_directory as u64)
        }
        READ => {
            let wanted = b.min(buffer.len() as u64) as usize;
            // Files are smaller than 4 GB.
            let offset = a.min(u32::MAX as u64) as u32;
            volume.read(entry, offset, &mut buffer[..wanted]).map(|n| n as u64)
        }
        LIST => {
            let (mut skip, mut count, mut used) = (after.is_some(), 0, 0);
            volume.list(entry, |name, e| {
                let name = name.as_str().as_bytes();
                if skip {
                    skip = after.is_some_and(|a| a.as_slice() != name);
                    return true;
                }
                let Some(place) = buffer[used..].get_mut(..12 + name.len()) else { return false };
                place[0] = e.is_directory as u8;
                place[1..3].copy_from_slice(&(name.len() as u16).to_le_bytes());
                place[3] = 0;
                place[4..12].copy_from_slice(&(e.size as u64).to_le_bytes());
                place[12..].copy_from_slice(name);
                used += place.len();
                count += 1;
                true
            })?;
            Ok(count)
        }
        _ => BAD,
    }
}

struct Server {
    table: Table,
    /// How many of them there can be depends on our memory.
    clients: &'static mut [Client],
    volume: Result<Volume<TheDisk>, Error>,
}

impl Server {
    /// Do what the request in this buffer says, which came by the handle at this place.
    fn handle(&mut self, c: usize, handle: usize, buffer: &mut [u8]) -> Result<u64, Error> {
        let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
        let (what, a, b, length) = (word(0), word(1), word(2), word(3) as usize);
        if what == WITHDRAW {
            return self.withdraw(handle, a);
        }
        let Some(data) = buffer[PATH_AT..].get(..length) else { return BAD };
        let may_change = self.table.may_change(handle);
        // For this one, the place of the path has something else.
        let given = if what == APPEND { &[] } else { data };
        // This is the only way to a path. It cannot lead out of what the handle stands for.
        let Some(path) = self.table.resolve(handle, given) else { return NOT_ALLOWED };
        let volume = self.volume.as_mut().map_err(|e| *e)?;
        match what {
            BEGIN | APPEND | COMMIT | REMOVE | MAKE_FOLDER => {
                if !may_change {
                    return NOT_ALLOWED;
                }
                // Whatever we remember of files may be wrong afterwards.
                self.clients.iter_mut().for_each(|c| c.last = None);
                let new = &mut self.clients[c].new;
                // Extra slashes mean nothing.
                let is_itself = given.iter().all(|b| *b == handles::SLASH);
                change(volume, new, what, text(&path)?, is_itself, data)
            }
            NARROW => {
                let (may_change, may_share) = (a & 1 != 0, a & 2 != 0);
                match volume.find(text(&path)?) {
                    Ok(_) => {}
                    // One can also give somebody the right to make a new file.
                    Err(Error::NotFound) if may_change => {
                        let (folder, _) = text(&path)?.rsplit_once('/').unwrap_or(("", ""));
                        if !volume.find(folder)?.is_directory {
                            return Err(Error::WrongKind);
                        }
                    }
                    Err(e) => return Err(e),
                }
                if may_change && !self.table.may_change(handle) || !self.table.may_share(handle) {
                    return NOT_ALLOWED;
                }
                match self.table.derive(handle, data, may_change, may_share) {
                    Some(badge) => {
                        self.clients[c].made = Some(badge);
                        Ok(badge)
                    }
                    None => Ok(FAILED + FileError::TooMany as u64),
                }
            }
            _ => {
                let mut after = None;
                if what == LIST && a == 1 {
                    let Some(name) = buffer[PATH_AT + length..].get(..b as usize) else { return BAD };
                    // From the root, this is just the name.
                    let Some(name) = self.table.resolve(handles::ROOT, name) else { return BAD };
                    after = Some(name);
                }
                look(volume, &mut self.clients[c].last, what, a, b, &path, after, buffer)
            }
        }
    }

    fn withdraw(&mut self, by: usize, badge: u64) -> Result<u64, Error> {
        let mut gone = [false; handles::SIZE];
        let Some(place) = self.table.find(badge) else { return NOT_ALLOWED };
        if !self.table.withdraw(by, place, &mut gone) {
            return NOT_ALLOWED;
        }
        for c in 0..self.clients.len() {
            let client = &mut self.clients[c];
            if client.handle.is_some_and(|h| gone[h]) {
                client.buffer.take_back(true).unwrap();
                (client.handle, client.last, client.made) = (None, None, None);
                if let (Some(new), Ok(volume)) = (client.new.take(), &mut self.volume) {
                    volume.abandon(new)?;
                }
            }
        }
        Ok(0)
    }

    /// Whoever has this handle meets us, perhaps not for the first time.
    fn meet(&mut self, handle: usize) -> Option<usize> {
        let clients = &self.clients;
        let c = clients.iter().position(|c| c.handle == Some(handle))
            .or_else(|| clients.iter().position(|c| c.handle.is_none()))?;
        let client = &mut self.clients[c];
        (client.handle, client.last, client.made) = (Some(handle), None, None);
        client.buffer.take_back(true).unwrap();
        // A new client must not see what an older one left there.
        client.buffer.write(BUFFER_AT).unwrap().fill(0);
        Some(c)
    }
}

#[no_mangle]
extern "C" fn main(pages: usize, first: usize) -> ! {
    // How much there is for buffers: see kernel/src/programs.rs.
    let count = ((pages - TABLE_PAGES) / FILE_BUFFER_PAGES).min(MOST_CLIENTS);
    let memory = Memory { slot: MEMORY, pages, first };
    let (table, mut memory) = memory.split_once(TABLE_PAGES, FIRST_BUFFER + MOST_CLIENTS as u64).unwrap();
    let table = Table::new(table_in(table, table.good_place(TABLE_AT), handles::SIZE, handles::Handle::nothing()).unwrap(), restart::kept(0));
    // All of this together would be too much for our stack.
    static mut KNOWN: [Client; MOST_CLIENTS] = [const {
        Client { handle: None, buffer: Memory::page(0), last: None, new: None, made: None }
    }; MOST_CLIENTS];
    let clients = &mut unsafe { &mut *(&raw mut KNOWN) }[..count];
    for (i, client) in clients.iter_mut().enumerate() {
        // The last piece needs no cut.
        (client.buffer, memory) = if memory.pages == FILE_BUFFER_PAGES { (memory, memory) } else { memory.split_once(FILE_BUFFER_PAGES, FIRST_BUFFER + i as u64).unwrap() };
    }
    // This disk comes from other computers, so anything can be on it.
    restart::is_possible("file server for the second disk", FIRST_BUFFER as usize + MOST_CLIENTS + 1, CLIENT, FAILED + FileError::Restarted as u64);
    if restart::is_hopeless() { refuse_all(); }
    let volume = match Disk::connect(DRIVER, DRIVER_REPLY, DISK_BUFFERS, 0) {
        Ok(disk) => Volume::open(TheDisk(disk)),
        Err(_) => Err(Error::Disk),
    };
    if let Err(Error::WrongFormat) = volume {
        println!("there is no FAT32 file system on the disk");
    }
    static mut SERVER: Option<Server> = None;
    let server = unsafe { &mut *(&raw mut SERVER) }
        .insert(Server { table, clients, volume });

    let mut answered = false;
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        if answered { restart::there_is_hope(); }
        answered = true;
        if !request.gift {
            next = CLIENTS.receive_into(CLIENT);
            continue;
        }
        // Without a valid handle, there is nothing to talk about.
        let Some(handle) = server.table.find(request.badge) else {
            next = CLIENTS.answer(CLIENT, FAILED + FileError::NotAllowed as u64, CLIENT);
            continue;
        };
        if request.value == CONNECT {
            next = match server.meet(handle) {
                Some(c) => {
                    let gift = server.clients[c].buffer.lend_to_write();
                    CLIENTS.answer_with(CLIENT, 0, Some(gift), CLIENT)
                }
                None => CLIENTS.answer(CLIENT, FAILED + FileError::TooMany as u64, CLIENT),
            };
            continue;
        }
        let Some(c) = server.clients.iter().position(|c| c.handle == Some(handle)) else {
            next = CLIENTS.answer(CLIENT, FAILED + FileError::BadRequest as u64, CLIENT);
            continue;
        };
        if request.value == COLLECT {
            next = match server.clients[c].made.take() {
                // Whoever gets this may pass it on.
                Some(badge) => {
                    // Nobody may ever get this number again, also after a restart.
                    restart::keep(0, Table::after(badge));
                    let gift = Gift { slot: CLIENTS.0, rights: SEND | GRANT };
                    CLIENTS.answer_with_badge(CLIENT, 0, Some(gift), Some(badge), CLIENT)
                }
                None => CLIENTS.answer(CLIENT, FAILED + FileError::BadRequest as u64, CLIENT),
            };
            continue;
        }
        let ours = server.clients[c].buffer;
        ours.take_back(true).unwrap();
        let answer = {
            let mut view = ours.write(BUFFER_AT).unwrap();
            server.handle(c, handle, &mut view).unwrap_or_else(number)
        };
        next = CLIENTS.answer_with(CLIENT, answer, Some(ours.lend_to_write()), CLIENT);
    }
}

/// We cannot even start with what is on this disk. Whoever comes to meet us makes us try again, and we know nobody else.
fn refuse_all() -> ! {
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        if request.gift && request.value == CONNECT {
            let _ = CLIENT.try_send(FAILED + FileError::Disk as u64);
            restart::there_is_hope();
            restart::now();
        }
        next = if request.gift { CLIENTS.answer(CLIENT, FAILED + FileError::BadRequest as u64, CLIENT) } else { CLIENTS.receive_into(CLIENT) };
    }
}
