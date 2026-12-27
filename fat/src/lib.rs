//! Finds and reads files on a disk with the FAT32 file system. Not verified, but it does not
//! trust the disk either: nonsense there leads to an error, never to a panic or an endless
//! loop. The tests damage images in thousands of ways to check that.
//!
//! How FAT32 works: the disk is divided into clusters of some sectors each. A file is a
//! chain of clusters. The table that gives the format its name says, for each cluster, which
//! one comes next. A directory is a file with entries of 32 bytes.
#![no_std]
#![forbid(unsafe_code)]

pub const SECTOR: usize = 512;

/// A disk that can be read. `buffer` is any number of whole sectors.
pub trait Sectors {
    fn read(&mut self, first: u64, buffer: &mut [u8]) -> Result<(), Error>;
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
}

/// A file or directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    first: u32,
    /// In bytes. For directories, this is 0.
    pub size: u32,
    pub is_directory: bool,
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
            cached: Some(0), cache: b, position: None,
        })
    }

    pub fn root(&self) -> Entry {
        Entry { first: self.root, size: 0, is_directory: true }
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
                            let name = long.take(&e).unwrap_or_else(|| short_name(&e));
                            let first = (u16_at(&e, 20) as u32) << 16 | u16_at(&e, 26) as u32;
                            let is_directory = a & 0x10 != 0;
                            // A directory at the top says 0 for its parent.
                            let first = if is_directory && first == 0 { self.root } else { first };
                            let size = if is_directory { 0 } else { u32_at(&e, 28) };
                            if !f(&name, Entry { first, size, is_directory }) {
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

/// Names that do not have the old form of 8 + 3 characters come in pieces of 13, the last
/// one first, right before the real entry.
struct LongName {
    units: [u16; 20 * 13],
    /// How many pieces are still missing. `None` if there is no long name.
    missing: Option<u8>,
    length: usize,
    checksum: u8,
}

impl LongName {
    fn new() -> LongName {
        LongName { units: [0; 260], missing: None, length: 0, checksum: 0 }
    }

    fn forget(&mut self) {
        self.missing = None;
    }

    fn add(&mut self, e: &[u8; 32]) {
        let number = e[0] & 0x1f;
        if e[0] & 0x40 != 0 && (1..=20).contains(&number) {
            self.missing = Some(number);
            self.length = number as usize * 13;
            self.checksum = e[13];
        }
        if self.missing != Some(number) || number == 0 || self.checksum != e[13] {
            return self.forget();
        }
        let start = (number as usize - 1) * 13;
        let places = (1..11).step_by(2).chain((14..26).step_by(2)).chain((28..32).step_by(2));
        for (i, place) in places.enumerate() {
            self.units[start + i] = u16_at(e, place);
        }
        self.missing = Some(number - 1);
    }

    /// The name, if all its pieces were there and belong to this entry.
    fn take(&mut self, e: &[u8; 32]) -> Option<Name> {
        let complete = self.missing == Some(0);
        self.forget();
        let sum = e[..11].iter().fold(0u8, |sum, b| sum.rotate_right(1).wrapping_add(*b));
        if !complete || sum != self.checksum {
            return None;
        }
        let units = &self.units[..self.length];
        let end = units.iter().position(|u| *u == 0).unwrap_or(units.len());
        let mut name = Name::empty();
        for c in char::decode_utf16(units[..end].iter().copied()) {
            name.push(c.unwrap_or(char::REPLACEMENT_CHARACTER));
        }
        Some(name)
    }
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
