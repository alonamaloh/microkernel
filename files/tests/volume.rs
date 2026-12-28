//! Files and folders next to a simple model of them, on a simulated disk that loses its power.
use files::cache::Cached;
use files::store::Problem;
use files::volume::{NewFile, Reply, Volume};
use std::collections::BTreeMap;

mod simulation;
use simulation::*;

/// `None` for a folder.
type Model = BTreeMap<Vec<String>, Option<Vec<u8>>>;

fn path_of(place: &[String]) -> Vec<u8> { place.join("/").into_bytes() }

fn data(random: &mut Random, most: usize) -> Vec<u8> {
    let (n, seed) = (random.next(most), random.next(251));
    (0..n).map(|i| (i * 7 + i / 1000 + seed) as u8).collect()
}

fn some_place(random: &mut Random, model: &Model) -> Vec<String> {
    let folders: Vec<_> = model.iter().filter(|(_, v)| v.is_none()).map(|(k, _)| k.clone()).collect();
    let mut place = folders[random.next(folders.len())].clone();
    if place.len() > 6 { place.pop(); }
    place.push(match random.next(12) {
        n if n < 10 => format!("name {n}"),
        10 => "ä long näme ".repeat(1 + random.next(10)),
        _ => "x".repeat(250 + random.next(10)),
    });
    place
}

fn write(v: &mut Volume<Cached<Disk>>, path: &[u8], data: &[u8], random: &mut Random) -> Result<Reply, Problem> {
    let mut new = v.begin(false)?;
    let mut rest = data;
    let mut result = Ok(Reply::Done);
    while !rest.is_empty() {
        let (now, later) = rest.split_at((1 + random.next(3000)).min(rest.len()));
        if let Err(e) = v.append(&mut new, now, false) { result = Err(e); break; }
        rest = later;
    }
    if result.is_ok() { result = v.finish(&new, path); }
    if !matches!(result, Ok(Reply::Done) | Err(Problem::Disk)) { v.clean(new.id)?; }
    result
}

/// One random change, to both. Returns what the model would be then, also if that failed.
fn change(v: &mut Volume<Cached<Disk>>, model: &mut Model, random: &mut Random, most: usize) -> (Model, Result<(), Problem>) {
    let place = if random.next(3) == 0 && model.len() > 1 {
        model.keys().nth(random.next(model.len())).unwrap().clone()
    } else { some_place(random, model) };
    let mut path = path_of(&place);
    if random.next(5) == 0 { path.insert(0, b'/'); path.push(b'/'); }
    let parent_is_folder = place.len() > 0 && model.get(&place[..place.len() - 1]) == Some(&None);
    let is_long = place.last().is_some_and(|n| n.len() > 255);
    let has_children = model.keys().any(|k| k.len() > place.len() && k.starts_with(&place));
    let mut new = model.clone();
    let (expected, result) = match random.next(5) {
        0 | 1 => {
            let data = data(random, most);
            let expected = if place.is_empty() { "kind" } else if !parent_is_folder { "missing" }
                else if model.get(&place) == Some(&None) { "kind" } else if is_long { "name" }
                else { new.insert(place, Some(data.clone())); "done" };
            (expected, write(v, &path, &data, random))
        }
        2 => {
            let expected = if place.is_empty() { "kind" } else if !parent_is_folder { "missing" }
                else if model.contains_key(&place) { "kind" } else if is_long { "name" }
                else { new.insert(place, None); "done" };
            (expected, v.make_folder(&path, false))
        }
        3 => {
            let to = if random.next(4) == 0 { let mut p = place.clone(); p.push("in there".into()); p } else { some_place(random, model) };
            let expected = if place.is_empty() { "kind" } else if !model.contains_key(&place) { "missing" }
                else if to.is_empty() { "kind" } else if model.get(&to[..to.len() - 1]) != Some(&None) { "missing" }
                else if model.contains_key(&to) || to.starts_with(&place) { "kind" }
                else if to.last().unwrap().len() > 255 { "name" }
                else {
                    for (k, d) in model.iter().filter(|(k, _)| k.starts_with(&place)) {
                        new.remove(k);
                        new.insert([&to[..], &k[place.len()..]].concat(), d.clone());
                    }
                    "done"
                };
            (expected, v.move_to(&path, &path_of(&to)))
        }
        _ => {
            let expected = if place.is_empty() { "kind" } else if !model.contains_key(&place) { "missing" }
                else if has_children { "kind" } else { new.remove(&place); "done" };
            (expected, v.remove(&path))
        }
    };
    match result {
        Ok(reply) => {
            let text = match reply {
                Reply::Done => "done", Reply::NotFound => "missing", Reply::WrongKind => "kind", Reply::BadName => "name", _ => "?",
            };
            assert_eq!(text, expected);
            *model = new.clone();
            (new, Ok(()))
        }
        Err(e) => (new, Err(e)),
    }
}

/// Everything on the disk.
fn all_of(v: &mut Volume<Cached<Disk>>) -> Model {
    let mut all = Model::new();
    let mut open = vec![vec![]];
    while let Some(place) = open.pop() {
        let place: Vec<String> = place;
        all.insert(place.clone(), None);
        let mut after = None;
        while let Ok(Some(found)) = v.next_at(&path_of(&place), &after).good() {
            assert!(after < Some(found.name.clone()));
            let mut inner = place.clone();
            inner.push(String::from_utf8(found.name.clone()).unwrap());
            match found.size {
                None => open.push(inner),
                Some(n) => {
                    let Reply::Data(data) = v.read_at(&path_of(&inner), 0, usize::MAX / 2).good() else { panic!() };
                    assert_eq!(data.len() as u64, n);
                    all.insert(inner, Some(data));
                }
            }
            after = Some(found.name);
        }
    }
    all
}

fn is_same(v: &mut Volume<Cached<Disk>>, model: &Model) -> bool { all_of(v) == *model }

/// The cache has a different size each time, also very small ones.
fn cached(disk: Disk) -> Cached<Disk> {
    let slots = [1, 7, 64, 300, 1000][disk.0.borrow().actions % 5];
    Cached::new(disk, slots).unwrap()
}

fn create(disk: Disk) -> Result<Volume<Cached<Disk>>, Problem> { Volume::create(cached(disk)) }

fn open(disk: Disk) -> Result<Volume<Cached<Disk>>, Problem> { Volume::open(cached(disk), nothing()) }

fn empty() -> Model { Model::from([(vec![], None)]) }

#[test]
fn like_the_model() {
    let mut random = Random(11);
    let disk = Disk::new(8000);
    let mut v = create(disk.clone()).ok().unwrap();
    let mut model = empty();
    for i in 0..3000 {
        change(&mut v, &mut model, &mut random, 20_000).1.good();
        let place = some_place(&mut random, &model);
        let (from, count) = (random.next(20_000), random.next(5000));
        match (v.read_at(&path_of(&place), from as u64, count).good(), model.get(&place)) {
            (Reply::NotFound, None) | (Reply::WrongKind, Some(None)) => {}
            (Reply::Data(d), Some(Some(all))) => {
                assert!(d == all[from.min(all.len())..(from + count).min(all.len())]);
            }
            _ => panic!(),
        }
        if i % 100 == 0 { assert!(is_same(&mut v, &model)); }
        if i % 500 == 0 { v = open(disk.clone()).ok().unwrap(); }
    }
    assert!(is_same(&mut v, &model) && model.len() > 30);
    // Remove everything. Then all space is free again: only the root and one block are in use.
    while model.len() > 1 {
        let place = model.keys().max_by_key(|k| k.len()).unwrap().clone();
        assert!(matches!(v.remove(&path_of(&place)).good(), Reply::Done));
        model.remove(&place);
    }
    // This commits what is left.
    v.make_folder(b"last", false).good();
    v = open(disk).ok().unwrap();
    assert_eq!((0..8000).filter(|b| v.table.store.used.get(*b)).count(), 3);
}

/// Several new files at the same time, while others change things.
#[test]
fn unfinished_files() {
    let mut random = Random(12);
    let disk = Disk::new(8000);
    let mut v = create(disk.clone()).ok().unwrap();
    let mut model = empty();
    let mut news: Vec<(NewFile, Vec<u8>)> = vec![];
    for i in 0..3000 {
        change(&mut v, &mut model, &mut random, 3000).1.good();
        if news.len() < 10 { news.push((v.begin(false).good(), vec![])); }
        let k = random.next(news.len());
        let more = data(&mut random, 5000);
        v.append(&mut news[k].0, &more, false).good();
        news[k].1.extend(more);
        if i % 5 == 0 {
            let (new, data) = news.swap_remove(random.next(news.len()));
            let place = vec![format!("name {}", random.next(10))];
            if model.get(&place) == Some(&None) || i % 25 == 0 {
                assert!(v.clean(new.id).good());
            } else {
                assert!(matches!(v.finish(&new, &path_of(&place)).good(), Reply::Done));
                model.insert(place, Some(data));
            }
        }
    }
    assert!(is_same(&mut v, &model));
    // Nobody finishes the others. After the next start, nothing of them is left.
    v = open(disk.clone()).ok().unwrap();
    assert!(is_same(&mut v, &model));
    let used = |v: &Volume<Cached<Disk>>| (0..8000).filter(|b| v.table.store.used.get(*b)).count();
    let bytes: usize = model.values().flatten().map(|d| d.len()).sum();
    v.make_folder(b"one more", false).good();
    v = open(disk).ok().unwrap();
    assert!(used(&v) < 30 + bytes / 4096 * 3, "{} blocks for {bytes} bytes", used(&v));
}

#[test]
fn a_full_disk() {
    let mut random = Random(13);
    let mut v = create(Disk::new(1000)).ok().unwrap();
    let mut model = empty();
    let mut full = 0;
    while full < 60 {
        match change(&mut v, &mut model, &mut random, 100_000).1 {
            Ok(()) => {}
            Err(e) => {
                assert!(e == Problem::Full);
                full += 1;
                assert!(is_same(&mut v, &model));
                // One can always remove something.
                let files: Vec<_> = model.iter().filter(|(_, d)| d.is_some()).map(|(k, _)| k.clone()).collect();
                for place in files.iter().filter(|_| random.next(3) == 0) {
                    assert!(matches!(v.remove(&path_of(place)).good(), Reply::Done));
                    model.remove(place);
                }
            }
        }
    }
    assert!(is_same(&mut v, &model));
}

#[test]
fn power_failures() {
    let mut random = Random(14);
    let (mut old, mut new) = (0, 0);
    for case in 0..600 {
        let disk = Disk::new(1500);
        let mut v = create(disk.clone()).ok().unwrap();
        let mut model = empty();
        for _ in 0..random.next(40) { change(&mut v, &mut model, &mut random, 8000).1.good(); }
        disk.0.borrow_mut().left = random.next(200);
        let next = loop {
            let (next, r) = change(&mut v, &mut model, &mut random, 8000);
            if let Err(e) = r { assert!(e == Problem::Disk); break next; }
        };
        disk.power_failure(&mut random);
        let mut v = open(disk.clone()).ok().unwrap_or_else(|| panic!("case {case}"));
        let found = all_of(&mut v);
        if found == model { old += 1; } else { assert!(found == next, "case {case}"); new += 1; model = next; }
        for _ in 0..5 { change(&mut v, &mut model, &mut random, 8000).1.good(); }
        let mut v = open(disk).ok().unwrap();
        assert!(is_same(&mut v, &model));
    }
    assert!(old > 100 && new > 5, "{old} {new}");
}
