//! The file server: the only client of the disk driver. It reads and writes files on a disk
//! with the FAT32 file system for all other programs: see `Files` in the library.
//!
//! Each client has a buffer, which belongs to us. We take it back before we look at a request.
//! So no client can change it, or make it go away, while we use it.
#![no_std]
#![no_main]

use fat::{Entry, Error, NewFile, Sectors, Volume};
use user::file_request::*;
use user::{println, stop, Disk, FileError, Memory, Receiver, Sender, FILE_BUFFER_PAGES};

// Our slots:
const CLIENTS: Receiver = Receiver(1);
const DRIVER: Sender = Sender(2);
const DRIVER_REPLY: Receiver = Receiver(3);
const MEMORY: u64 = 4;
const DISK_BUFFERS: [u64; 2] = [5, 6];
const CLIENT: Sender = Sender(7);
/// From here on, a buffer for each client. Badges count from 1. (Slot 15 is special: see
/// `LAST_WORDS`.)
const FIRST_BUFFER: u64 = 16;
const MAX_CLIENTS: usize = 64;
/// The client that may also change something, which is the shell. Others can only read.
const WRITER: usize = 0;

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

/// The file that a client used last, since it usually goes on with the same.
#[derive(Clone, Copy)]
struct Last {
    path: [u8; LONGEST_PATH],
    length: usize,
    entry: Option<Entry>,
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

/// The same for requests that change something.
fn change(volume: &mut Volume<TheDisk>, new: &mut Option<NewFile>, buffer: &[u8]) -> Result<u64, Error> {
    const BAD: Result<u64, Error> = Ok(FAILED + FileError::BadRequest as u64);
    let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
    let Some(data) = buffer[PATH_AT..].get(..word(3) as usize) else { return BAD };
    let path = core::str::from_utf8(data);
    match (word(0), path, new.take()) {
        (BEGIN, _, old) => {
            *new = Some(volume.new_file());
            old.map_or(Ok(()), |old| volume.abandon(old))
        }
        (APPEND, _, Some(mut file)) => {
            let result = volume.append(&mut file, data);
            *new = Some(file);
            result
        }
        (COMMIT, Ok(path), Some(file)) => {
            let result = volume.commit(file, path);
            // If the disk has failed, then we do not know whether the file is in use. Better
            // lose some space than a file.
            if matches!(result, Err(e) if e != Error::Disk && e != Error::Damaged) {
                volume.abandon(file)?;
            }
            result
        }
        (REMOVE, Ok(path), _) => volume.remove(path),
        (MAKE_FOLDER, Ok(path), _) => volume.make_directory(path),
        _ => return BAD,
    }
    .map(|_| 0)
}

/// Do what the request in this buffer says, and leave there what the client wants to know.
fn handle(volume: &mut Volume<TheDisk>, last: &mut Last, buffer: &mut [u8]) -> Result<u64, Error> {
    const BAD: Result<u64, Error> = Ok(FAILED + FileError::BadRequest as u64);
    let word = |i: usize| u64::from_le_bytes(buffer[8 * i..][..8].try_into().unwrap());
    let (what, a, b, length) = (word(0), word(1), word(2), word(3) as usize);
    if length > LONGEST_PATH {
        return BAD;
    }
    let path = &buffer[PATH_AT..][..length];
    let entry = match last.entry {
        Some(entry) if last.path[..last.length] == *path => entry,
        _ => {
            let Ok(text) = core::str::from_utf8(path) else { return BAD };
            let entry = volume.find(text)?;
            last.path[..length].copy_from_slice(path);
            last.length = length;
            last.entry = Some(entry);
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
            let (mut index, mut count, mut used) = (0, 0, 0);
            volume.list(entry, |name, e| {
                index += 1;
                if index <= a {
                    return true;
                }
                let name = name.as_str().as_bytes();
                let Some(place) = buffer[used..].get_mut(..8 + name.len()) else { return false };
                place[0] = e.is_directory as u8;
                place[1..3].copy_from_slice(&(name.len() as u16).to_le_bytes());
                place[3] = 0;
                place[4..8].copy_from_slice(&e.size.to_le_bytes());
                place[8..].copy_from_slice(name);
                used += place.len();
                count += 1;
                true
            })?;
            Ok(count)
        }
        _ => BAD,
    }
}

#[no_mangle]
extern "C" fn main(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64, demo: u64) -> ! {
    // With the demo, there is less memory left for us: see kernel/src/programs.rs.
    let clients = if demo != 0 { 7 } else { MAX_CLIENTS };
    let mut memory = Memory { slot: MEMORY, pages: (clients + 1) * FILE_BUFFER_PAGES, first: 0 };
    let buffers: [Memory; MAX_CLIENTS] = core::array::from_fn(|i| {
        if i >= clients {
            return memory; // never used
        }
        let (piece, rest) = memory.split(FILE_BUFFER_PAGES, FIRST_BUFFER + i as u64).unwrap();
        memory = rest;
        piece
    });
    static mut LAST: [Last; MAX_CLIENTS] =
        [const { Last { path: [0; LONGEST_PATH], length: 0, entry: None } }; MAX_CLIENTS];
    let last = unsafe { &mut *(&raw mut LAST) };
    let mut volume = match Disk::connect(DRIVER, DRIVER_REPLY, DISK_BUFFERS, 0) {
        Ok(disk) => Volume::open(TheDisk(disk)),
        Err(_) => Err(Error::Disk),
    };
    if let Err(Error::WrongFormat) = volume {
        println!("there is no FAT32 file system on the disk");
    }

    let mut new = None;
    let mut next = CLIENTS.receive_into(CLIENT);
    loop {
        let Ok(request) = next else { stop() };
        let client = (request.badge as usize).wrapping_sub(1);
        if client >= clients || !request.gift {
            next = CLIENTS.receive_into(CLIENT);
            continue;
        }
        let ours = buffers[client];
        ours.take_back(true).unwrap();
        let answer = {
            let mut view = ours.write(1000).unwrap();
            if request.value == REQUEST {
                let changes = u64::from_le_bytes(view[..8].try_into().unwrap()) >= BEGIN;
                match &mut volume {
                    Ok(_) if changes && client != WRITER => FAILED + FileError::NotAllowed as u64,
                    Ok(v) if changes => {
                        // Whatever we remember of files may be wrong afterwards.
                        last.iter_mut().for_each(|l| l.entry = None);
                        change(v, &mut new, &view).unwrap_or_else(number)
                    }
                    Ok(v) => handle(v, &mut last[client], &mut view).unwrap_or_else(number),
                    Err(e) => number(*e),
                }
            } else {
                // A new client must not see what an older one left there.
                view.fill(0);
                last[client].entry = None;
                0
            }
        };
        next = CLIENTS.answer_with(CLIENT, answer, Some(ours.lend_to_write()), CLIENT);
    }
}
