//! Reads and writes files on a disk with the FAT32 file system. Not verified, but it does
//! not trust the disk either: nonsense there leads to an error, never to a panic or an
//! endless loop. The tests damage images in thousands of ways to check that.
//!
//! Files are only written as a whole. The new contents go to free clusters, and then writing
//! a single sector makes them the file. So whenever the power goes off, either the old file
//! is there or the new one, provided that the disk writes a sector completely or not at all.
//! At worst, some clusters are marked as used that nobody uses. The tests stop after every
//! single write to check that.
//!
//! How FAT32 works: the disk is divided into clusters of some sectors each. A file is a
//! chain of clusters. The table that gives the format its name says, for each cluster, which
//! one comes next. A directory is a file with entries of 32 bytes.
#![no_std]
#![forbid(unsafe_code)]

pub const SECTOR: usize = 512;

/// A disk. `buffer` is any number of whole sectors.
pub trait Sectors {
    fn read(&mut self, first: u64, buffer: &mut [u8]) -> Result<(), Error>;
    fn write(&mut self, first: u64, buffer: &[u8]) -> Result<(), Error>;
    /// Return only when everything that was written before is safe. The disk may write
    /// things in another order, but not across this.
    fn flush(&mut self) -> Result<(), Error>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The disk does not answer, or says that it failed.
    Disk,
    /// This is no FAT32, or a kind that we cannot read.
    WrongFormat,
    /// It is FAT32, but something in it makes no sense.
    Damaged,
    NotFound,
    /// A directory where we need a file, or the other way round.
    WrongKind,
    Full,
    /// Not allowed on such disks: too long, or with one of a few characters.
    BadName,
}

/// A file or directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    first: u32,
    /// In bytes. For directories, this is 0.
    pub size: u32,
    pub is_directory: bool,
    /// The sector with its entry in its directory, and which of the 16 there it is. The
    /// directory at the top has none.
    place: Option<(u64, usize)>,
    /// How many entries right before that hold its long name.
    pieces: usize,
}

/// Every name fits: 255 characters, of up to 3 bytes each.
const LONGEST_NAME: usize = 255 * 3;

pub struct Name {
    bytes: [u8; LONGEST_NAME],
    length: usize,
}

impl Name {
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.length]).unwrap_or("?")
    }

    fn empty() -> Name {
        Name { bytes: [0; LONGEST_NAME], length: 0 }
    }

    fn push(&mut self, c: char) {
        let mut bytes = [0; 4];
        let encoded = c.encode_utf8(&mut bytes).as_bytes();
        if let Some(place) = self.bytes.get_mut(self.length..self.length + encoded.len()) {
            place.copy_from_slice(encoded);
            self.length += encoded.len();
        }
    }
}

pub struct Volume<D> {
    disk: D,
    sectors_per_cluster: u32,
    table: u64,
    data: u64,
    root: u32,
    /// Clusters have the numbers from 2 up to but not including this.
    end: u32,
    /// The sector that we read last, if it was read on its own.
    cached: Option<u64>,
    cache: [u8; SECTOR],
    /// Where the last reading ended: a file, how many clusters into it, and which cluster
    /// that was. So reading a file piece by piece does not start from its beginning every
    /// time.
    position: Option<(u32, u32, u32)>,
    /// How many copies of the table there are, and how many sectors each has.
    tables: u64,
    table_size: u64,
    /// Where to look for free clusters first.
    hint: u32,
    /// A sector that says how many clusters are free, if the disk has it and we have not
    /// yet marked it as out of date.
    summary: Option<u64>,
}

/// A new file that is not in any directory yet.
#[derive(Clone, Copy, Debug)]
pub struct NewFile {
    first: Option<u32>,
    last: u32,
    size: u32,
}

fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<D: Sectors> Volume<D> {
    pub fn open(mut disk: D) -> Result<Volume<D>, Error> {
        let mut b = [0; SECTOR];
        disk.read(0, &mut b)?;
        let sectors_per_cluster = b[13] as u32;
        let (reserved, tables) = (u16_at(&b, 14) as u64, b[16] as u64);
        let (total, table_size) = (u32_at(&b, 32) as u64, u32_at(&b, 36) as u64);
        // FAT12 and FAT16 have these two sizes elsewhere.
        if u16_at(&b, 510) != 0xaa55 || u16_at(&b, 11) as usize != SECTOR
            || !sectors_per_cluster.is_power_of_two() || reserved == 0 || tables == 0
            || total == 0 || table_size == 0 || u16_at(&b, 22) != 0 || u16_at(&b, 17) != 0
        {
            return Err(Error::WrongFormat);
        }
        let data = reserved + tables * table_size;
        let clusters = total.checked_sub(data).ok_or(Error::Damaged)? / sectors_per_cluster as u64;
        // Each entry of the table has 4 bytes, and the first two are for other things.
        let room = table_size * (SECTOR as u64 / 4);
        let end = (clusters + 2).min(room).min(0x0fff_fff0) as u32;
        let root = u32_at(&b, 44);
        Ok(Volume {
            disk, sectors_per_cluster, table: reserved, data, root, end,
            cached: Some(0), cache: b, position: None, tables, table_size, hint: 2,
            summary: Some(u16_at(&b, 48) as u64).filter(|s| *s != 0 && *s < reserved),
        })
    }

    pub fn root(&self) -> Entry {
        Entry { first: self.root, size: 0, is_directory: true, place: None, pieces: 0 }
    }

    fn cache(&mut self, sector: u64) -> Result<&[u8; SECTOR], Error> {
        if self.cached != Some(sector) {
            self.cached = None;
            self.disk.read(sector, &mut self.cache)?;
            self.cached = Some(sector);
        }
        Ok(&self.cache)
    }

    /// The first sector of a cluster.
    fn sector_of(&self, cluster: u32) -> Result<u64, Error> {
        if cluster < 2 || cluster >= self.end {
            return Err(Error::Damaged);
        }
        Ok(self.data + (cluster - 2) as u64 * self.sectors_per_cluster as u64)
    }

    /// The cluster that comes after this one, if there is one.
    fn after(&mut self, cluster: u32) -> Result<Option<u32>, Error> {
        self.sector_of(cluster)?; // is this a cluster?
        let place = cluster as usize * 4;
        let sector = self.table + (place / SECTOR) as u64;
        let next = u32_at(self.cache(sector)?, place % SECTOR) & 0x0fff_ffff;
        if next >= 0x0fff_fff8 {
            return Ok(None);
        }
        self.sector_of(next)?;
        Ok(Some(next))
    }

    /// Read from a file, from this place on. Returns how many bytes there were: less than
    /// asked for only at the end.
    pub fn read(&mut self, file: Entry, offset: u32, buffer: &mut [u8]) -> Result<usize, Error> {
        if file.is_directory {
            return Err(Error::WrongKind);
        }
        let left = file.size.saturating_sub(offset) as usize;
        let wanted = left.min(buffer.len());
        self.read_chain(file.first, offset, &mut buffer[..wanted])?;
        Ok(wanted)
    }

    fn read_chain(&mut self, first: u32, offset: u32, mut buffer: &mut [u8]) -> Result<(), Error> {
        let cluster_size = self.sectors_per_cluster * SECTOR as u32;
        let index = offset / cluster_size;
        let mut within = (offset % cluster_size) as usize;
        if buffer.is_empty() {
            return Ok(());
        }
        // Continue where we were, if that was in this file, and not behind this place.
        let (mut at, mut cluster) = match self.position {
            Some((f, i, c)) if f == first && i <= index => (i, c),
            _ => (0, first),
        };
        while at < index {
            cluster = self.after(cluster)?.ok_or(Error::Damaged)?;
            at += 1;
        }
        loop {
            // As many clusters as follow each other on the disk can be read at once.
            let mut run = 1;
            let mut last = cluster;
            let mut next = None;
            while run * cluster_size as usize - within < buffer.len() {
                next = self.after(last)?;
                match next {
                    Some(n) if n == last + 1 => {
                        last = n;
                        run += 1;
                    }
                    _ => break,
                }
            }
            let n = (run * cluster_size as usize - within).min(buffer.len());
            let (part, rest) = buffer.split_at_mut(n);
            self.read_bytes(self.sector_of(cluster)?, within, part)?;
            at += run as u32 - 1;
            self.position = Some((first, at, last));
            if rest.is_empty() {
                return Ok(());
            }
            cluster = next.ok_or(Error::Damaged)?;
            at += 1;
            within = 0;
            buffer = rest;
        }
    }

    /// Read these bytes, counted from the start of a sector, and all in a row on the disk.
    fn read_bytes(&mut self, sector: u64, within: usize, mut buffer: &mut [u8]) -> Result<(), Error> {
        let mut sector = sector + (within / SECTOR) as u64;
        let within = within % SECTOR;
        if within != 0 {
            let n = (SECTOR - within).min(buffer.len());
            let (part, rest) = buffer.split_at_mut(n);
            part.copy_from_slice(&self.cache(sector)?[within..within + n]);
            buffer = rest;
            sector += 1;
        }
        let whole = buffer.len() / SECTOR;
        let (part, rest) = buffer.split_at_mut(whole * SECTOR);
        if whole > 0 {
            self.disk.read(sector, part)?;
        }
        if !rest.is_empty() {
            let n = rest.len();
            rest.copy_from_slice(&self.cache(sector + whole as u64)?[..n]);
        }
        Ok(())
    }

    /// Call `f` with everything in a directory, until it returns false.
    pub fn list(&mut self, directory: Entry, mut f: impl FnMut(&Name, Entry) -> bool)
        -> Result<(), Error>
    {
        if !directory.is_directory {
            return Err(Error::WrongKind);
        }
        let mut long = LongName::new();
        let mut cluster = directory.first;
        // No directory has more clusters than the disk. If it seems so, it runs in circles.
        for _ in 0..self.end {
            let start = self.sector_of(cluster)?;
            for sector in start..start + self.sectors_per_cluster as u64 {
                for i in 0..SECTOR / 32 {
                    let mut e = [0; 32];
                    e.copy_from_slice(&self.cache(sector)?[32 * i..][..32]);
                    match (e[0], e[11]) {
                        (0, _) => return Ok(()),      // the end
                        (0xe5, _) => long.forget(),   // deleted
                        (_, a) if a & 0x3f == 0x0f => long.add(&e),
                        (_, a) if a & 0x08 != 0 => long.forget(), // the name of the disk
                        (_, a) => {
                            let (name, pieces) =
                                long.take(&e).unwrap_or_else(|| (short_name(&e), 0));
                            let first = (u16_at(&e, 20) as u32) << 16 | u16_at(&e, 26) as u32;
                            let is_directory = a & 0x10 != 0;
                            // A directory at the top says 0 for its parent.
                            let first = if is_directory && first == 0 { self.root } else { first };
                            let size = if is_directory { 0 } else { u32_at(&e, 28) };
                            let entry = Entry {
                                first, size, is_directory, place: Some((sector, i)), pieces,
                            };
                            if !f(&name, entry) {
                                return Ok(());
                            }
                        }
                    }
                }
            }
            match self.after(cluster)? {
                Some(next) => cluster = next,
                None => return Ok(()),
            }
        }
        Err(Error::Damaged)
    }

    /// Find a file or directory by its path, like `programs/sieve`. As usual with FAT, `A`
    /// and `a` are the same.
    pub fn find(&mut self, path: &str) -> Result<Entry, Error> {
        let mut at = self.root();
        for part in path.split('/').filter(|p| !p.is_empty()) {
            let mut found = None;
            self.list(at, |name, entry| {
                if name.as_str().eq_ignore_ascii_case(part) {
                    found = Some(entry);
                }
                found.is_none()
            })?;
            at = found.ok_or(Error::NotFound)?;
        }
        Ok(at)
    }
}

// ------------------------------------------------------------------- Writing

/// An entry, and up to 20 for its long name.
const MOST_ENTRIES: usize = 21;
const LAST_OF_CHAIN: u32 = 0x0fff_ffff;
const FREE: u32 = 0;

impl<D: Sectors> Volume<D> {
    /// Change one sector.
    fn change(&mut self, sector: u64, f: impl FnOnce(&mut [u8; SECTOR])) -> Result<(), Error> {
        self.cache(sector)?;
        f(&mut self.cache);
        // If this fails, then we do not know what is there.
        self.cached = None;
        self.disk.write(sector, &self.cache)?;
        self.cached = Some(sector);
        Ok(())
    }

    /// Say in all copies of the table what comes after this cluster.
    fn link(&mut self, cluster: u32, next: u32) -> Result<(), Error> {
        self.sector_of(cluster)?;
        let place = cluster as usize * 4;
        for copy in 0..self.tables {
            let sector = self.table + copy * self.table_size + (place / SECTOR) as u64;
            self.change(sector, |bytes| {
                // The upper 4 bits are not ours.
                let old = u32_at(bytes, place % SECTOR) & 0xf000_0000;
                bytes[place % SECTOR..][..4].copy_from_slice(&(old | next).to_le_bytes());
            })?;
        }
        Ok(())
    }

    /// Find a free cluster, and mark it as the last one of a chain.
    fn allocate(&mut self) -> Result<u32, Error> {
        if let Some(sector) = self.summary.take() {
            // We do not count, so say that we do not know. Others then count for themselves.
            self.change(sector, |bytes| {
                if u32_at(bytes, 0) == 0x4161_5252 {
                    bytes[488..496].fill(0xff);
                }
            })?;
        }
        for cluster in (self.hint..self.end).chain(2..self.hint) {
            let place = cluster as usize * 4;
            let sector = self.table + (place / SECTOR) as u64;
            if u32_at(self.cache(sector)?, place % SECTOR) & 0x0fff_ffff == FREE {
                self.link(cluster, LAST_OF_CHAIN)?;
                self.hint = cluster + 1;
                return Ok(cluster);
            }
        }
        Err(Error::Full)
    }

    /// Nobody uses these clusters any more.
    fn free(&mut self, first: u32) -> Result<(), Error> {
        self.position = None;
        let mut cluster = Some(first);
        while let Some(c) = cluster {
            // As they are free then, this ends even if they are in a circle.
            cluster = match self.after(c) {
                Ok(next) => next,
                Err(Error::Damaged) => None,
                Err(e) => return Err(e),
            };
            self.link(c, FREE)?;
            self.hint = self.hint.min(c);
        }
        Ok(())
    }

    pub fn new_file(&self) -> NewFile {
        NewFile { first: None, last: 0, size: 0 }
    }

    /// Write more at the end of a new file.
    pub fn append(&mut self, file: &mut NewFile, mut data: &[u8]) -> Result<(), Error> {
        let cluster_size = self.sectors_per_cluster as usize * SECTOR;
        if data.len() > (u32::MAX - file.size) as usize {
            return Err(Error::Full);
        }
        while !data.is_empty() {
            let within = file.size as usize % cluster_size;
            if within == 0 {
                let new = self.allocate()?;
                match file.first {
                    None => file.first = Some(new),
                    Some(_) => self.link(file.last, new)?,
                }
                file.last = new;
            }
            let sector = self.sector_of(file.last)? + (within / SECTOR) as u64;
            let left = cluster_size - within;
            let n = if within % SECTOR == 0 && data.len() >= SECTOR {
                let n = data.len().min(left) / SECTOR * SECTOR;
                self.cached = None;
                self.disk.write(sector, &data[..n])?;
                n
            } else {
                let start = within % SECTOR;
                let n = data.len().min(SECTOR - start);
                self.change(sector, |bytes| bytes[start..start + n].copy_from_slice(&data[..n]))?;
                n
            };
            file.size += n as u32;
            data = &data[n..];
        }
        Ok(())
    }

    /// Forget a new file, and give its clusters back.
    pub fn abandon(&mut self, file: NewFile) -> Result<(), Error> {
        file.first.map_or(Ok(()), |c| self.free(c))
    }

    /// Give a new file its name. If there is a file with this name, the new one takes its
    /// place. When this has returned, the file is safe.
    pub fn commit(&mut self, file: NewFile, path: &str) -> Result<(), Error> {
        let (first, size) = (file.first.unwrap_or(0), file.size);
        match self.find(path) {
            Ok(old) => {
                let (sector, i) = old.place.ok_or(Error::WrongKind)?;
                if old.is_directory {
                    return Err(Error::WrongKind);
                }
                // The contents have to be there before anything refers to them.
                self.disk.flush()?;
                self.change(sector, |bytes| set_contents(&mut bytes[32 * i..][..32], first, size))?;
                self.disk.flush()?;
                self.position = None;
                if old.first != 0 { self.free(old.first) } else { Ok(()) }
            }
            Err(Error::NotFound) => {
                self.disk.flush()?;
                self.add_entry(path, 0x20, first, size)?;
                self.disk.flush()
            }
            Err(e) => Err(e),
        }
    }

    /// Delete a file, or a directory with nothing in it.
    pub fn remove(&mut self, path: &str) -> Result<(), Error> {
        let old = self.find(path)?;
        let (sector, i) = old.place.ok_or(Error::WrongKind)?;
        if old.is_directory {
            let mut is_empty = true;
            self.list(old, |name, _| {
                is_empty = matches!(name.as_str(), "." | "..");
                is_empty
            })?;
            if !is_empty {
                return Err(Error::WrongKind);
            }
        }
        let (directory, _) = self.parent_of(path)?;
        let (pieces, count) = self.pieces_of(directory, old)?;
        // First the entry itself. Without that, the pieces of its long name mean nothing.
        self.change(sector, |bytes| bytes[32 * i] = 0xe5)?;
        self.disk.flush()?;
        // But they must not stay: macOS does not show what comes after them.
        for place in &pieces[..count] {
            self.set_kind_of_entry(*place, 0xe5)?;
        }
        if old.first != 0 { self.free(old.first) } else { Ok(()) }
    }

    pub fn make_directory(&mut self, path: &str) -> Result<(), Error> {
        match self.find(path) {
            Ok(_) => return Err(Error::WrongKind),
            Err(Error::NotFound) => {}
            Err(e) => return Err(e),
        }
        let (parent, _) = self.parent_of(path)?;
        let new = self.empty_cluster()?;
        // It starts with entries for itself and for its parent.
        let up = if parent.first == self.root { 0 } else { parent.first };
        let sector = self.sector_of(new)?;
        self.change(sector, |bytes| {
            for (i, (name, cluster)) in [(b".          ", new), (b"..         ", up)].into_iter().enumerate() {
                let e = &mut bytes[32 * i..][..32];
                e[..11].copy_from_slice(name);
                e[11] = 0x10;
                set_contents(e, cluster, 0);
            }
        })?;
        self.disk.flush()?;
        self.add_entry(path, 0x10, new, 0)?;
        self.disk.flush()
    }

    /// The directory that something is in, and its own name.
    fn parent_of<'p>(&mut self, path: &'p str) -> Result<(Entry, &'p str), Error> {
        let path = path.trim_end_matches('/');
        let (parent, name) = path.rsplit_once('/').unwrap_or(("", path));
        let parent = self.find(parent)?;
        if parent.is_directory { Ok((parent, name)) } else { Err(Error::WrongKind) }
    }

    /// A new cluster, full of zeros, as directories need it.
    fn empty_cluster(&mut self) -> Result<u32, Error> {
        let new = self.allocate()?;
        self.clear(new)?;
        Ok(new)
    }

    fn clear(&mut self, cluster: u32) -> Result<(), Error> {
        let start = self.sector_of(cluster)?;
        for sector in start..start + self.sectors_per_cluster as u64 {
            self.cached = None;
            self.disk.write(sector, &[0; SECTOR])?;
        }
        self.disk.flush()
    }

    fn add_entry(&mut self, path: &str, kind: u8, first: u32, size: u32) -> Result<(), Error> {
        let (directory, name) = self.parent_of(path)?;
        let mut units = [0u16; 255];
        let mut length = 0;
        for unit in name.encode_utf16() {
            *units.get_mut(length).ok_or(Error::BadName)? = unit;
            length += 1;
        }
        if length == 0 || name.ends_with(['.', ' '])
            || name.chars().any(|c| c < ' ' || c == '\x7f' || "\"*/:<>?\\|".contains(c))
        {
            return Err(Error::BadName);
        }
        let mut entry = [0; 32];
        let is_short = simple_short_name(name, &mut entry);
        if !is_short {
            self.make_short_name(directory, name, &mut entry)?;
        }
        entry[11] = kind;
        set_contents(&mut entry, first, size);
        let pieces = if is_short { 0 } else { length.div_ceil(PIECE) };
        let places = self.free_entries(directory, pieces + 1)?;

        // The entry itself comes last, in every sense: without it, the pieces mean nothing.
        for number in (1..=pieces).rev() {
            let mut e = [0xff; 32];
            e[0] = number as u8 | if number == pieces { 0x40 } else { 0 };
            (e[11], e[12], e[13], e[26], e[27]) = (0x0f, 0, checksum(&entry[..11]), 0, 0);
            for (i, place) in places_in_piece().enumerate() {
                let at = (number - 1) * PIECE + i;
                if at <= length {
                    let unit = if at < length { units[at] } else { 0 };
                    e[place..place + 2].copy_from_slice(&unit.to_le_bytes());
                }
            }
            let place = places[pieces - number];
            self.change(place / 16, |bytes| bytes[32 * (place % 16) as usize..][..32].copy_from_slice(&e))?;
        }
        self.disk.flush()?;
        let place = places[pieces];
        self.change(place / 16, |bytes| bytes[32 * (place % 16) as usize..][..32].copy_from_slice(&entry))
    }

    /// Find room for so many entries in a row. Returns where they are: the sector, times 16,
    /// plus the number of the entry there.
    fn free_entries(&mut self, directory: Entry, count: usize) -> Result<[u64; MOST_ENTRIES], Error> {
        let mut places = [0; MOST_ENTRIES];
        let mut run = 0;
        let (mut maybe_orphans, mut orphans) = ([0; MOST_ENTRIES], 0);
        // Which of our places is the end of the directory, if we have got so far. Behind it,
        // there can be anything, also in further clusters.
        let mut end = None;
        let mut cluster = directory.first;
        for _ in 0..self.end {
            let start = self.sector_of(cluster)? * 16;
            let behind = start + self.sectors_per_cluster as u64 * 16;
            for place in start..behind {
                let kind = self.kind_of_entry(place)?;
                if end.is_none() && kind != 0 && kind != 0xe5 {
                    let is_piece = self.cache(place / 16)?[32 * (place % 16) as usize + 11] & 0x3f == 0x0f;
                    if is_piece && orphans < MOST_ENTRIES {
                        maybe_orphans[orphans] = place;
                        orphans += 1;
                    } else {
                        (orphans, run) = (0, 0);
                    }
                    continue;
                }
                // Nothing follows these pieces of a long name, so a power failure has left
                // them there. They must go: macOS does not show what comes after them.
                for orphan in &maybe_orphans[..orphans] {
                    self.set_kind_of_entry(*orphan, 0xe5)?;
                }
                if orphans > 0 {
                    (orphans, run) = (0, 0);
                }
                if end.is_none() && kind == 0 {
                    end = Some(run);
                }
                places[run] = place;
                run += 1;
                if run == count {
                    if let Some(end) = end {
                        // Move the end behind our places. Nobody sees any of this until
                        // somebody writes to the old end.
                        if place + 1 < behind {
                            self.set_kind_of_entry(place + 1, 0)?;
                        } else if let Some(next) = self.after(cluster)? {
                            self.clear(next)?;
                        }
                        for place in &places[end + 1..run.max(end + 1)] {
                            self.set_kind_of_entry(*place, 0xe5)?;
                        }
                        self.disk.flush()?;
                    }
                    return Ok(places);
                }
            }
            cluster = match self.after(cluster)? {
                Some(next) => next,
                None => self.extend(cluster)?,
            };
        }
        Err(Error::Damaged)
    }

    /// Where the pieces of the long name of this entry are, and how many there are. They can
    /// begin in an earlier cluster.
    fn pieces_of(&mut self, directory: Entry, entry: Entry) -> Result<([u64; MOST_ENTRIES], usize), Error> {
        let wanted = entry.place.map_or(0, |(sector, i)| sector * 16 + i as u64);
        let count = entry.pieces.min(MOST_ENTRIES);
        let mut last = [0; MOST_ENTRIES]; // the places before this one, the latest at the end
        let mut cluster = directory.first;
        for _ in 0..self.end {
            let start = self.sector_of(cluster)? * 16;
            for place in start..start + self.sectors_per_cluster as u64 * 16 {
                if place == wanted {
                    last.rotate_right(count);
                    return Ok((last, count));
                }
                last.rotate_left(1);
                last[MOST_ENTRIES - 1] = place;
            }
            cluster = self.after(cluster)?.ok_or(Error::Damaged)?;
        }
        Err(Error::Damaged)
    }

    /// The first byte of an entry: 0 for the end of the directory, or 0xe5 for nothing.
    fn kind_of_entry(&mut self, place: u64) -> Result<u8, Error> {
        Ok(self.cache(place / 16)?[32 * (place % 16) as usize])
    }

    fn set_kind_of_entry(&mut self, place: u64, kind: u8) -> Result<(), Error> {
        self.change(place / 16, |bytes| bytes[32 * (place % 16) as usize] = kind)
    }

    fn extend(&mut self, last: u32) -> Result<u32, Error> {
        let new = self.empty_cluster()?;
        self.link(last, new)?;
        Ok(new)
    }

    /// Everything also has a name in the old form, which has to be unique: like `LONGNA~1.TXT`.
    fn make_short_name(&mut self, directory: Entry, name: &str, entry: &mut [u8; 32])
        -> Result<(), Error>
    {
        let (base, extension) = name.rsplit_once('.').unwrap_or((name, ""));
        let clean = |part: &str, place: &mut [u8]| {
            let good = part.bytes().filter(|b| b.is_ascii_alphanumeric());
            for (to, from) in place.iter_mut().zip(good) {
                *to = from.to_ascii_uppercase();
            }
        };
        entry[..11].fill(b' ');
        clean(extension, &mut entry[8..11]);
        for number in 1..1_000_000u32 {
            let digits = number.ilog10() as usize + 1;
            entry[..8].fill(b' ');
            clean(base, &mut entry[..7 - digits]);
            let end = entry[..8].iter().position(|b| *b == b' ').unwrap_or(0);
            entry[end] = b'~';
            let mut rest = number;
            for place in entry[end + 1..=end + digits].iter_mut().rev() {
                *place = b'0' + (rest % 10) as u8;
                rest /= 10;
            }
            if !self.has_short_name(directory, entry)? {
                return Ok(());
            }
        }
        Err(Error::Full)
    }

    fn has_short_name(&mut self, directory: Entry, wanted: &[u8; 32]) -> Result<bool, Error> {
        let mut cluster = Some(directory.first);
        for _ in 0..self.end {
            let Some(c) = cluster else { return Ok(false) };
            let start = self.sector_of(c)?;
            for sector in start..start + self.sectors_per_cluster as u64 {
                for e in self.cache(sector)?.chunks_exact(32) {
                    match e[0] {
                        0 => return Ok(false),
                        0xe5 => {}
                        _ if e[11] & 0x3f != 0x0f && e[..11] == wanted[..11] => return Ok(true),
                        _ => {}
                    }
                }
            }
            cluster = self.after(c)?;
        }
        Err(Error::Damaged)
    }
}

/// Where the contents are, and how long they are.
fn set_contents(e: &mut [u8], first: u32, size: u32) {
    // We do not know the date, but it must be one: 1 January 1980.
    for date in [16, 18, 24] {
        e[date..date + 2].copy_from_slice(&0x21u16.to_le_bytes());
    }
    e[20..22].copy_from_slice(&((first >> 16) as u16).to_le_bytes());
    e[26..28].copy_from_slice(&(first as u16).to_le_bytes());
    e[28..32].copy_from_slice(&size.to_le_bytes());
}

/// If the old form is enough for this name, put it there.
fn simple_short_name(name: &str, entry: &mut [u8; 32]) -> bool {
    let (base, extension) = name.rsplit_once('.').unwrap_or((name, ""));
    let is_good = |part: &str, most: usize| {
        part.len() <= most
            && part.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b"_-".contains(&b))
    };
    if base.is_empty() || !is_good(base, 8) || !is_good(extension, 3) || name.ends_with('.') {
        return false;
    }
    entry[..11].fill(b' ');
    entry[..base.len()].copy_from_slice(base.as_bytes());
    entry[8..8 + extension.len()].copy_from_slice(extension.as_bytes());
    true
}

/// How many characters of a long name fit into an entry.
const PIECE: usize = 13;

/// Names that do not have the old form of 8 + 3 characters come in pieces of 13, the last
/// one first, right before the real entry.
struct LongName {
    units: [u16; 20 * PIECE],
    /// How many pieces are still missing. `None` if there is no long name.
    missing: Option<u8>,
    length: usize,
    checksum: u8,
}

impl LongName {
    fn new() -> LongName {
        LongName { units: [0; 20 * PIECE], missing: None, length: 0, checksum: 0 }
    }

    fn forget(&mut self) {
        self.missing = None;
    }

    fn add(&mut self, e: &[u8; 32]) {
        let number = e[0] & 0x1f;
        if e[0] & 0x40 != 0 && (1..=20).contains(&number) {
            self.missing = Some(number);
            self.length = number as usize * PIECE;
            self.checksum = e[13];
        }
        if self.missing != Some(number) || number == 0 || self.checksum != e[13] {
            return self.forget();
        }
        let start = (number as usize - 1) * PIECE;
        for (i, place) in places_in_piece().enumerate() {
            self.units[start + i] = u16_at(e, place);
        }
        self.missing = Some(number - 1);
    }

    /// The name, if all its pieces were there and belong to this entry.
    fn take(&mut self, e: &[u8; 32]) -> Option<(Name, usize)> {
        let complete = self.missing == Some(0);
        self.forget();
        if !complete || checksum(&e[..11]) != self.checksum {
            return None;
        }
        let units = &self.units[..self.length];
        let end = units.iter().position(|u| *u == 0).unwrap_or(units.len());
        let mut name = Name::empty();
        for c in char::decode_utf16(units[..end].iter().copied()) {
            name.push(c.unwrap_or(char::REPLACEMENT_CHARACTER));
        }
        Some((name, self.length / PIECE))
    }
}

/// Each piece of a long name has this of the short one, so that both belong together.
fn checksum(short: &[u8]) -> u8 {
    short.iter().fold(0u8, |sum, b| sum.rotate_right(1).wrapping_add(*b))
}

/// Where the characters of a piece are in its entry.
fn places_in_piece() -> impl Iterator<Item = usize> {
    (1..11).step_by(2).chain((14..26).step_by(2)).chain((28..32).step_by(2))
}

/// The old form: 8 characters and 3 more, filled up with spaces. Two bits say whether to
/// show them in small letters.
fn short_name(e: &[u8; 32]) -> Name {
    let mut name = Name::empty();
    let mut part = |bytes: &[u8], small: bool, dot: bool| {
        let length = bytes.iter().rposition(|b| *b != b' ').map_or(0, |i| i + 1);
        if dot && length > 0 {
            name.push('.');
        }
        for b in &bytes[..length] {
            let c = if b.is_ascii() { *b as char } else { char::REPLACEMENT_CHARACTER };
            name.push(if small { c.to_ascii_lowercase() } else { c });
        }
    };
    part(&e[..8], e[12] & 0x08 != 0, false);
    part(&e[8..11], e[12] & 0x10 != 0, true);
    name
}
