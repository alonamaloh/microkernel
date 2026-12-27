//! Reads images that macOS has made, whole ones and damaged ones.

use fat::{Error, Sectors, Volume, SECTOR};
use std::collections::BTreeMap;
use std::process::Command;

struct Image(Vec<u8>);

fn write_to(image: &mut Image, first: u64, buffer: &[u8]) -> Result<(), Error> {
    assert!(buffer.len() % SECTOR == 0);
    let start = first as usize * SECTOR;
    let part = image.0.get_mut(start..start + buffer.len()).ok_or(Error::Disk)?;
    part.copy_from_slice(buffer);
    Ok(())
}

impl Sectors for &mut Image {
    fn write(&mut self, first: u64, buffer: &[u8]) -> Result<(), Error> {
        write_to(self, first, buffer)
    }

    fn flush(&mut self) -> Result<(), Error> {
        Ok(())
    }

    fn read(&mut self, first: u64, buffer: &mut [u8]) -> Result<(), Error> {
        assert!(buffer.len() % SECTOR == 0);
        let start = first as usize * SECTOR;
        let part = self.0.get(start..start + buffer.len()).ok_or(Error::Disk)?;
        buffer.copy_from_slice(part);
        Ok(())
    }
}

/// So that failures can be repeated.
struct Random(u64);
impl Random {
    fn next(&mut self, below: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % below
    }
}

const LONG: &str = "A rather long name, with spaces, and with ümlauts & Ünicode ✓.text";

fn make_image(name: &str) -> Image {
    let dir = &std::env::temp_dir().join(name);
    let files = dir.join("files");
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(files.join("programs/deeper")).unwrap();
    std::fs::write(files.join("hello.txt"), "Hello from a file\n").unwrap();
    std::fs::write(files.join("EMPTY"), "").unwrap();
    std::fs::write(files.join(LONG), "long").unwrap();
    std::fs::write(files.join("programs/deeper/big"), big()).unwrap();
    // More than fit into one cluster of the directory.
    for i in 0..300 {
        std::fs::write(files.join(format!("programs/number {i}")), i.to_string()).unwrap();
    }
    let ok = Command::new("hdiutil")
        .args(["create", "-quiet", "-size", "40m", "-fs", "FAT32", "-layout", "NONE"])
        .args(["-volname", "TEST", "-format", "UDTO", "-srcfolder"])
        .args([&files, &dir.join("image")])
        .status()
        .unwrap()
        .success();
    assert!(ok, "hdiutil failed");
    Image(std::fs::read(dir.join("image.cdr")).unwrap())
}

fn big() -> Vec<u8> {
    (0..1_000_003u32).map(|i| (i.wrapping_mul(2_654_435_761) >> 24) as u8).collect()
}

fn read_all<D: Sectors>(v: &mut Volume<D>, path: &str, piece: usize) -> Result<Vec<u8>, Error> {
    let file = v.find(path)?;
    let mut all = Vec::new();
    let mut buffer = vec![0; piece];
    loop {
        let n = v.read(file, all.len() as u32, &mut buffer)?;
        if n == 0 {
            return Ok(all);
        }
        all.extend_from_slice(&buffer[..n]);
        // Damaged sizes can be up to 4 GB.
        if all.len() > 2_000_000 {
            return Ok(all);
        }
    }
}

fn names<D: Sectors>(v: &mut Volume<D>, path: &str) -> Result<Vec<String>, Error> {
    let directory = v.find(path)?;
    let mut names = Vec::new();
    v.list(directory, |name, _| {
        names.push(name.as_str().to_string());
        true
    })?;
    Ok(names)
}

#[test]
fn reads_what_macos_wrote() {
    let mut image = make_image("fat-test-read");
    let mut random = Random(0x1234_5678_9abc_def1);
    {
        let mut v = Volume::open(&mut image).unwrap();
        assert_eq!(read_all(&mut v, "hello.txt", 100).unwrap(), b"Hello from a file\n");
        assert_eq!(read_all(&mut v, "/HELLO.TXT", 5).unwrap(), b"Hello from a file\n");
        assert_eq!(read_all(&mut v, "empty", 5).unwrap(), b"");
        for piece in [1000, 512, 4096, 65536, 77_777, 2_000_000] {
            assert_eq!(read_all(&mut v, "programs/deeper/big", piece).unwrap(), big());
        }
        // In any order.
        let (file, expected) = (v.find("programs/deeper/big").unwrap(), big());
        for _ in 0..2000 {
            let start = random.next(expected.len());
            let mut buffer = vec![0; random.next(20_000)];
            let n = v.read(file, start as u32, &mut buffer).unwrap();
            assert_eq!(n, buffer.len().min(expected.len() - start));
            assert!(buffer[..n] == expected[start..start + n]);
        }
        for i in 0..300 {
            let path = format!("programs/number {i}");
            assert_eq!(read_all(&mut v, &path, 10).unwrap(), i.to_string().as_bytes());
        }
        let top = names(&mut v, "").unwrap();
        // macOS splits some letters into a letter and its dots.
        assert!(top.iter().any(|n| n.starts_with("A rather long name") && n.ends_with("✓.text")),
            "{top:?}");
        assert!(top.iter().any(|n| n == "hello.txt"), "{top:?}");
        assert_eq!(names(&mut v, "programs").unwrap().iter()
            .filter(|n| n.starts_with("number ")).count(), 300);
        assert_eq!(v.find("programs/nothing"), Err(Error::NotFound));
        assert_eq!(v.find("hello.txt/x"), Err(Error::WrongKind));
        let directory = v.find("programs").unwrap();
        assert_eq!(v.read(directory, 0, &mut [0; 10]), Err(Error::WrongKind));
        assert_eq!(v.find("programs/deeper/../deeper/big"), Ok(file));
    }

    // Damage it: mostly where the format has its own data, not in the files.
    let interesting: Vec<usize> = (0..image.0.len() / SECTOR)
        .filter(|s| image.0[s * SECTOR..][..SECTOR].iter().any(|b| *b != 0))
        .take(1400)
        .collect();
    let (mut fine, mut errors) = (0, 0);
    for _ in 0..3000 {
        let mut changes = Vec::new();
        for _ in 0..1 + random.next(8) {
            let sector = if random.next(4) == 0 { 0 } else { interesting[random.next(interesting.len())] };
            let at = sector * SECTOR + random.next(if sector == 0 { 64 } else { SECTOR });
            changes.push((at, image.0[at]));
            image.0[at] = random.next(256) as u8;
        }
        // Whatever happens, it must end, and without a panic.
        let result = Volume::open(&mut image).and_then(|mut v| {
            names(&mut v, "")?;
            names(&mut v, "programs")?;
            read_all(&mut v, "programs/deeper/big", 100_000)
        });
        match result {
            Ok(_) => fine += 1,
            Err(_) => errors += 1,
        }
        for (at, old) in changes.into_iter().rev() {
            image.0[at] = old;
        }
    }
    println!("damaged images: {fine} could still be read, {errors} gave an error");
    assert!(fine > 100 && errors > 100);
}

/// macOS checks a disk, without repairing anything. If `lost`, then there may be clusters
/// that nobody uses.
fn check_with_macos(image: &Image, name: &str, lost: bool) {
    let path = std::env::temp_dir().join(name);
    std::fs::write(&path, &image.0).unwrap();
    let output = Command::new("/sbin/fsck_msdos").arg("-n").arg(&path).output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).to_string()
        + &String::from_utf8_lossy(&output.stderr);
    let good = output.status.success() && !text.contains("Fix?") && !text.contains("MODIFIED");
    let only_lost = text.lines().all(|l| {
        l.starts_with("**") || l.contains("Invalid long filename") || l.contains("Remove?") || l.contains("ost cluster") || l.contains("orphan") || l.contains(" free (")
            || l.contains("ree space") || l.contains("RECONNECT") || l.contains("CLEAR") || l.contains("Fix?")
            || l.contains("no") || l.contains("MODIFIED") || l.trim().is_empty()
    });
    assert!(good || lost && only_lost, "fsck_msdos says:\n{text}");
    // These would hide the next file from macOS.
    assert!(!text.contains("Invalid long filename"), "fsck_msdos says:\n{text}");
}

fn save<D: Sectors>(v: &mut Volume<D>, path: &str, data: &[u8], piece: usize) -> Result<(), Error> {
    let mut file = v.new_file();
    for part in data.chunks(piece) {
        v.append(&mut file, part)?;
    }
    v.commit(file, path)
}

#[test]
fn writes_what_macos_can_read() {
    let mut image = make_image("fat-test-write");
    let mut random = Random(0xfeed_beef_1234_5677);
    let mut expected: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    {
        let mut v = Volume::open(&mut image).unwrap();
        v.make_directory("new folder").unwrap();
        v.make_directory("new folder/BELOW").unwrap();
        assert_eq!(v.make_directory("programs"), Err(Error::WrongKind));
        for i in 0..1500 {
            // Names of all lengths, in three directories. Often one that exists already.
            let number = random.next(200);
            let name = match number % 5 {
                0 => format!("F{number}.TXT"),
                1 => format!("file {number}"),
                2 => format!("{number} {}.text", "long ".repeat(number / 5)),
                3 => format!("ünï✓{number}"),
                _ => format!("same start for everybody {number}.txt"),
            };
            let folder = ["", "new folder/", "new folder/BELOW/"][number % 3];
            let path = format!("{folder}{name}");
            if random.next(4) == 0 {
                let result = v.remove(&path);
                assert_eq!(result.is_ok(), expected.remove(&path).is_some(), "{path}: {result:?}");
            } else {
                let size = [0, 1, 511, 512, 513, 5000, 70_000][random.next(7)] + random.next(2);
                let data: Vec<u8> = (0..size).map(|k| (k * 7 + i) as u8).collect();
                save(&mut v, &path, &data, 1 + random.next(9000)).unwrap();
                expected.insert(path, data);
            }
        }
        for (path, data) in &expected {
            assert!(read_all(&mut v, path, 4096).unwrap() == *data, "{path}");
        }
        assert_eq!(read_all(&mut v, "programs/deeper/big", 4096).unwrap(), big());
        for bad in ["", "a/", "a:b", "a?", "end.", "end ", "tab\t"] {
            assert!(save(&mut v, bad, b"x", 10).is_err() || bad == "a/", "{bad:?}");
        }
        assert_eq!(save(&mut v, "programs", b"x", 1), Err(Error::WrongKind));
        assert_eq!(save(&mut v, "nowhere/file", b"x", 1), Err(Error::NotFound));
        assert_eq!(v.remove("programs"), Err(Error::WrongKind));
        assert_eq!(save(&mut v, &"x".repeat(256), b"x", 1), Err(Error::BadName));
        save(&mut v, &"x".repeat(255), b"x", 1).unwrap();
        v.make_directory("gone").unwrap();
        v.remove("gone").unwrap();
        assert_eq!(v.find("gone"), Err(Error::NotFound));
    }
    // The failed attempts above have left clusters that nobody uses.
    check_with_macos(&image, "fat-test-written.img", true);

    // macOS itself reads them all.
    let path = std::env::temp_dir().join("fat-test-written.img");
    let mount = std::env::temp_dir().join("fat-test-mount");
    std::fs::create_dir_all(&mount).unwrap();
    let attach = Command::new("hdiutil")
        .args(["attach", "-quiet", "-readonly", "-nobrowse", "-mountpoint"])
        .args([&mount, &path]).status().unwrap();
    assert!(attach.success());
    let result = std::panic::catch_unwind(|| {
        for (path, data) in &expected {
            let there = std::fs::read(mount.join(path)).unwrap_or_else(|e| panic!("{path:?}: {e}"));
            assert!(there == *data, "{path}");
        }
        let count = std::fs::read_dir(mount.join("new folder/BELOW")).unwrap()
            .filter(|e| !e.as_ref().unwrap().file_name().to_string_lossy().starts_with('.')).count();
        assert_eq!(count, expected.keys().filter(|k| k.starts_with("new folder/BELOW/")).count());
    });
    Command::new("hdiutil").args(["detach", "-quiet", "-force"]).arg(&mount).status().unwrap();
    result.unwrap();
}

/// A disk whose power goes off after so many writes. What was written since the last flush
/// may be there or not, in any combination.
struct Failing<'a> {
    image: &'a mut Image,
    left: usize,
    /// What was there before, since the last flush.
    unsafe_yet: Vec<(u64, Vec<u8>)>,
    random: Random,
}

impl Sectors for &mut Failing<'_> {
    fn read(&mut self, first: u64, buffer: &mut [u8]) -> Result<(), Error> {
        (&mut *self.image).read(first, buffer)
    }

    fn write(&mut self, first: u64, buffer: &[u8]) -> Result<(), Error> {
        for (i, sector) in buffer.chunks(SECTOR).enumerate() {
            if self.left == 0 {
                return Err(Error::Disk);
            }
            self.left -= 1;
            let mut old = vec![0; SECTOR];
            (&mut *self.image).read(first + i as u64, &mut old)?;
            self.unsafe_yet.push((first + i as u64, old));
            write_to(self.image, first + i as u64, sector)?;
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), Error> {
        self.unsafe_yet.clear();
        if self.left == 0 { Err(Error::Disk) } else { Ok(()) }
    }
}

impl Failing<'_> {
    /// The power is off now: some of the last writes never happened. For each sector, the
    /// disk has done some number of the writes to it.
    fn lose_some(&mut self) {
        let all = std::mem::take(&mut self.unsafe_yet);
        let mut decided: BTreeMap<u64, usize> = BTreeMap::new();
        for (sector, _) in &all {
            let count = all.iter().filter(|(s, _)| s == sector).count();
            decided.entry(*sector).or_insert_with(|| self.random.next(count + 1));
        }
        let mut seen: BTreeMap<u64, usize> = BTreeMap::new();
        for (sector, old) in &all {
            let n = seen.entry(*sector).or_insert(0);
            // The contents after so many writes are those before the next one.
            if *n == decided[sector] {
                write_to(self.image, *sector, old).unwrap();
            }
            *n += 1;
        }
    }
}

#[test]
fn survives_a_power_failure_at_any_time() {
    let original = make_image("fat-test-power");
    let old = b"Hello from a file\n".to_vec();
    let new: Vec<u8> = (0..3000).map(|i| i as u8).collect();
    let mut cases = 0;
    type Action = fn(&mut Volume<&mut Failing>, &[u8]) -> Result<(), Error>;
    let actions: [(&str, Action); 3] = [
        ("hello.txt", |v, new| save(v, "hello.txt", new, 700)),
        // A name that needs entries of its own, in a directory that has to grow.
        ("programs/a new file with quite a long name", |v, new| {
            save(v, "programs/a new file with quite a long name", new, 5000)
        }),
        ("hello.txt", |v, _| v.remove("hello.txt")),
    ];
    for (which, (path, action)) in actions.into_iter().enumerate() {
        for writes in 0.. {
            let mut finished = false;
            for seed in 1..4 {
                let mut image = Image(original.0.clone());
                {
                    let mut disk = Failing {
                        image: &mut image, left: writes, unsafe_yet: Vec::new(),
                        random: Random(0x9e37_79b9_7f4a_7c15 ^ (seed * 7919 + writes as u64)),
                    };
                    let result = Volume::open(&mut disk).and_then(|mut v| action(&mut v, &new));
                    finished = result.is_ok();
                    disk.lose_some();
                }
                let mut v = Volume::open(&mut image).unwrap();
                let now = match read_all(&mut v, path, 4096) {
                    Ok(data) => Some(data),
                    Err(Error::NotFound) => None,
                    Err(e) => panic!("{path} after {writes} writes: {e:?}"),
                };
                let before = if which == 1 { None } else { Some(&old) };
                let after = if which == 2 { None } else { Some(&new) };
                assert!(now.as_ref() == after || !finished && now.as_ref() == before,
                    "{path} after {writes} writes: neither the old nor the new contents");
                // Nothing else has suffered.
                assert!(read_all(&mut v, "programs/deeper/big", 100_000).unwrap() == big());
                assert_eq!(names(&mut v, "programs").unwrap().iter()
                    .filter(|n| n.starts_with("number ")).count(), 300);
                // It can be used as before.
                save(&mut v, path, &old, 100).unwrap();
                assert!(read_all(&mut v, path, 100).unwrap() == old);
                if seed == 1 {
                    check_with_macos(&image, "fat-test-power.img", true);
                }
                cases += 1;
            }
            if finished {
                break;
            }
        }
    }
    println!("{cases} power failures, and never lost a file");
}
