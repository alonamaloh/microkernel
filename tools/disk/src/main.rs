//! Reads and writes disk images with our file system, on the Mac. It uses the same verified library
//! as our file server.
use files::cache::Cached;
use files::disk::{Device, Runs, BLOCK};
use files::store::Problem;
use files::volume::{Reply, Volume};
use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::process::exit;
use files::Ghost;

const USAGE: &str = "usage:
  disk make IMAGE MEGABYTES FOLDER   make a new image with what is in this folder of the Mac
  disk list IMAGE [FOLDER]           show everything in a folder of the image, and below
  disk get IMAGE PATH TO             copy a file or a folder from the image to the Mac
  disk put IMAGE FROM PATH           copy a file or a folder from the Mac to the image
Never use an image while a system runs with it, except for `list` and `get` when nothing writes.";

struct Image {
    file: File,
    blocks: u64,
    /// If we may only read the image: what we would have written. After a power failure, the
    /// library wants to remove what is unfinished, and it must not notice that this does not happen.
    instead: Option<HashMap<u64, [u8; BLOCK]>>,
}

impl Device for Image {
    fn size(&self) -> u64 { self.blocks }

    fn read(&mut self, b: u64, to: &mut [u8; BLOCK]) -> bool {
        if let Some(data) = self.instead.as_ref().and_then(|m| m.get(&b)) {
            *to = *data;
            return true;
        }
        self.file.read_exact_at(to, b * BLOCK as u64).is_ok()
    }

    fn write(&mut self, b: u64, data: &[u8; BLOCK]) -> bool {
        match &mut self.instead {
            Some(m) => { m.insert(b, *data); true }
            None => self.file.write_all_at(data, b * BLOCK as u64).is_ok(),
        }
    }

    fn flush(&mut self) -> bool { self.instead.is_some() || self.file.sync_data().is_ok() }
}

impl Runs for Image {
    fn write_run(&mut self, b: u64, data: &Vec<u8>) -> bool {
        if self.instead.is_none() { return self.file.write_all_at(data, b * BLOCK as u64).is_ok(); }
        data.chunks(BLOCK).enumerate().all(|(i, c)| self.write(b + i as u64, c.try_into().unwrap()))
    }
}

type Disk = Cached<Image>;

/// With room for 8 MB of it in memory.
fn cached(file: File, blocks: u64, write: bool) -> Disk {
    let instead = if write { None } else { Some(HashMap::new()) };
    Cached::new(Image { file, blocks, instead }, 2000).unwrap_or_else(|| fail("the image cannot be written"))
}

fn fail(what: impl std::fmt::Display) -> ! {
    eprintln!("disk: {what}");
    exit(1)
}

fn good<T>(r: Result<T, Problem>) -> T {
    r.unwrap_or_else(|p| fail(match p {
        Problem::Disk => "the image cannot be read or written, or it is damaged",
        Problem::Full => "the image is full",
        Problem::Format => "this image does not have our file system",
    }))
}

fn mac<T>(r: std::io::Result<T>, path: &Path) -> T { r.unwrap_or_else(|e| fail(format!("{}: {e}", path.display()))) }

fn done(r: Reply, path: &str) {
    match r {
        Reply::Done => {}
        Reply::NotFound => fail(format!("{path}: there is no such file or folder")),
        Reply::BadName => fail(format!("{path}: this name is too long")),
        _ => fail(format!("{path}: this is not the right kind of file")),
    }
}

fn open(image: &str, write: bool) -> Volume<Disk> {
    let file = mac(OpenOptions::new().read(true).write(write).open(image), Path::new(image));
    let size = mac(file.metadata(), Path::new(image)).len() / BLOCK as u64;
    // We trust that nobody else has written to an image that looks like one of ours.
    good(Volume::open(cached(file, size, write), Ghost::assume_new_fallback(|| unreachable!())))
}

fn join(folder: &str, name: &str) -> String { if folder.is_empty() { name.into() } else { format!("{folder}/{name}") } }

fn put(v: &mut Volume<Disk>, from: &Path, to: &str) {
    if mac(from.metadata(), from).is_dir() {
        if !to.is_empty() && !matches!(good(v.look_at(to.as_bytes())), Reply::Is(None)) {
            done(good(v.make_folder(to.as_bytes(), false)), to);
        }
        let mut names: Vec<_> = mac(std::fs::read_dir(from), from).map(|e| mac(e, from).path()).collect();
        names.sort();
        for path in names {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            // The Mac's own notes about a folder.
            if name != ".DS_Store" { put(v, &path, &join(to, &name)); }
        }
    } else {
        let data = mac(std::fs::read(from), from);
        let mut new = good(v.begin(false));
        good(v.append(&mut new, &data, false));
        done(good(v.finish(&new, to.as_bytes())), to);
    }
}

/// What is directly in this folder: names, and the length of each file.
fn entries(v: &mut Volume<Disk>, folder: &str) -> Vec<(String, Option<u64>)> {
    let (mut all, mut after) = (vec![], None);
    loop {
        match good(v.next_at(folder.as_bytes(), &after)) {
            Ok(Some(e)) => {
                all.push((String::from_utf8_lossy(&e.name).into_owned(), e.size));
                after = Some(e.name);
            }
            Ok(None) => return all,
            Err(r) => done(r, folder),
        }
    }
}

fn list(v: &mut Volume<Disk>, folder: &str) {
    for (name, size) in entries(v, folder) {
        let path = join(folder, &name);
        match size {
            Some(size) => println!("{size:>12}  {path}"),
            None => {
                println!("              {path}/");
                list(v, &path);
            }
        }
    }
}

fn get(v: &mut Volume<Disk>, from: &str, to: &Path) {
    match good(v.look_at(from.as_bytes())) {
        Reply::Is(None) => {
            mac(std::fs::create_dir_all(to), to);
            for (name, _) in entries(v, from) {
                // Names on our disks can be anything. They must not lead out of this folder.
                if name.contains('/') || name == "." || name == ".." { fail(format!("{name}: the Mac cannot have this name")); }
                get(v, &join(from, &name), &to.join(&name));
            }
        }
        Reply::Is(Some(size)) => {
            let Reply::Data(data) = good(v.read_at(from.as_bytes(), 0, size as usize)) else { fail("this file has changed") };
            mac(std::fs::write(to, data), to);
        }
        other => done(other, from),
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(|a| a.as_str()).collect();
    match words[..] {
        ["make", image, megabytes, folder] => {
            let megabytes: u64 = megabytes.parse().unwrap_or_else(|_| fail(USAGE));
            let file = mac(OpenOptions::new().read(true).write(true).create(true).truncate(true).open(image), Path::new(image));
            mac(file.set_len(megabytes << 20), Path::new(image));
            let mut v = good(Volume::create(cached(file, (megabytes << 20) / BLOCK as u64, true)));
            put(&mut v, Path::new(folder), "");
        }
        ["list", image] => list(&mut open(image, false), ""),
        ["list", image, folder] => list(&mut open(image, false), folder.trim_matches('/')),
        ["get", image, from, to] => get(&mut open(image, false), from.trim_matches('/'), Path::new(to)),
        ["put", image, from, to] => put(&mut open(image, true), Path::new(from), to.trim_matches('/')),
        _ => fail(USAGE),
    }
}
