//! Reads images that macOS has made, whole ones and damaged ones.

use fat::{Error, Sectors, Volume, SECTOR};
use std::path::Path;
use std::process::Command;

struct Image(Vec<u8>);

impl Sectors for &mut Image {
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

fn make_image(dir: &Path) -> Image {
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

fn read_all(v: &mut Volume<&mut Image>, path: &str, piece: usize) -> Result<Vec<u8>, Error> {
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

fn names(v: &mut Volume<&mut Image>, path: &str) -> Result<Vec<String>, Error> {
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
    let mut image = make_image(&std::env::temp_dir().join("fat-test"));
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
