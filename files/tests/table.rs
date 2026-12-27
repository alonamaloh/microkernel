//! The proofs say that the table does what it should, if disks are as `disk.rs` says. This runs
//! it, next to an ordinary table in memory, on a simulated disk that loses its power.
use files::disk::BLOCK;
use files::store::Problem;
use files::tree::Table;
use std::collections::BTreeMap;

mod simulation;
use simulation::*;

type Model = BTreeMap<Vec<u8>, Vec<u8>>;

fn all_of(table: &mut Table<Disk>) -> Result<Model, Problem> {
    let mut all = Model::new();
    let mut key = vec![];
    while let Some(e) = table.first(&key)? {
        key = e.key.clone();
        key.push(0); // the next possible key
        assert!(all.insert(e.key, e.value).is_none());
    }
    Ok(all)
}

fn some_key(random: &mut Random, kinds: usize) -> Vec<u8> {
    let n = random.next(kinds);
    let mut key = format!("key {}", n * 7919 % kinds).into_bytes();
    // Some are long, so that few fit into a block.
    if n % 3 == 0 { key.resize(10 + n % 254, b'x'); }
    key
}

fn change(table: &mut Table<Disk>, model: &mut Model, random: &mut Random, kinds: usize, removals: usize) -> Result<(), Problem> {
    let key = some_key(random, kinds);
    if random.next(100) < removals {
        table.set(&key, &None)?;
        model.remove(&key);
    } else {
        let value = vec![random.next(256) as u8; random.next(300)];
        table.set(&key, &Some(value.clone()))?;
        model.insert(key, value);
    }
    Ok(())
}

#[test]
fn like_a_table_in_memory() {
    let mut random = Random(1);
    let disk = Disk::new(4000);
    let mut table = Table::create(disk.clone(), 5).ok().unwrap();
    let mut model = Model::new();
    let mut highest = 0;
    for round in 0..40 {
        // It grows for a while, and then it shrinks until almost nothing is left.
        let removals = if round % 20 < 10 { 10 } else { 90 };
        for _ in 0..1000 {
            change(&mut table, &mut model, &mut random, 3000, removals).good();
            let key = some_key(&mut random, 3000);
            assert_eq!(table.get(&key).good(), model.get(&key).cloned());
        }
        highest = highest.max(table.height);
        assert!(all_of(&mut table).good() == model);
        table.commit(round).good();
        if round % 5 == 0 {
            table = Table::open(disk.clone(), nothing()).ok().unwrap();
            assert_eq!(table.store.root.next, round);
            assert!(all_of(&mut table).good() == model);
        }
    }
    assert!(highest >= 2);
    // Without entries, only one block is left, and the two for the root.
    for key in model.keys() { table.set(key, &None).good(); }
    table.commit(0).good();
    assert_eq!((0..4000).filter(|b| table.store.used.get(*b)).count(), 3);
}

#[test]
fn a_full_disk_changes_nothing() {
    let mut random = Random(2);
    let mut table = Table::create(Disk::new(60), 0).ok().unwrap();
    let mut model = Model::new();
    let (mut full, mut fine) = (0, 0);
    for i in 0..5000 {
        match change(&mut table, &mut model, &mut random, 3000, if full % 100 < 50 { 10 } else { 90 }) {
            Ok(()) => fine += 1,
            Err(e) => {
                assert!(e == Problem::Full);
                full += 1;
                assert!(all_of(&mut table).good() == model);
                table.commit(i).good(); // this gives us the released blocks
            }
        }
    }
    assert!(full > 50 && fine > 1000, "{full} {fine}");
    assert!(all_of(&mut table).good() == model);
}

#[test]
fn power_failures_at_any_time() {
    let mut random = Random(3);
    let (mut old, mut new, mut both) = (0, 0, 0);
    for case in 0..1500 {
        let disk = Disk::new(500);
        let mut table = Table::create(disk.clone(), 0).ok().unwrap();
        let mut model = Model::new();
        for i in 0..random.next(300) {
            change(&mut table, &mut model, &mut random, 300, 30).good();
            // Only this makes the old blocks free.
            if i % 20 == 0 { table.commit(1).good(); }
        }
        table.commit(1).good();
        let mut safe = model.clone();
        disk.0.borrow_mut().left = random.next(150);
        // Go on until the power fails.
        let mut n = 2;
        let pending = loop {
            let steps = random.next(8);
            if (0..steps).any(|_| change(&mut table, &mut model, &mut random, 300, 40).is_err()) { break None; }
            if table.commit(n).is_err() { break Some(model.clone()); }
            safe = model.clone();
            n += 1;
        };
        // After a failure, nothing works any more, and nothing changes.
        assert!(table.set(&vec![1], &None).is_err() && table.commit(9).is_err());
        disk.power_failure(&mut random);
        let mut table = Table::open(disk.clone(), nothing()).ok().unwrap_or_else(|| panic!("case {case}"));
        let found = all_of(&mut table).good();
        match pending {
            Some(p) if found == p && found == safe => both += 1,
            Some(p) if found == p => new += 1,
            _ => { assert!(found == safe, "case {case}"); old += 1; }
        }
        // And one can go on with it.
        let mut model = found;
        for _ in 0..20 { change(&mut table, &mut model, &mut random, 300, 40).good(); }
        table.commit(1).good();
        let mut table = Table::open(disk, nothing()).ok().unwrap();
        assert!(all_of(&mut table).good() == model);
    }
    assert!(old > 100 && new > 20, "{old} {new} {both}");
}

#[test]
fn nonsense_on_the_disk() {
    let mut random = Random(4);
    let disk = Disk::new(300);
    let mut table = Table::create(disk.clone(), 0).ok().unwrap();
    let mut model = Model::new();
    for _ in 0..400 {
        change(&mut table, &mut model, &mut random, 300, 10).good();
        table.commit(1).good();
    }
    table.commit(1).good();
    let good = disk.0.borrow().now.clone();
    let used: Vec<usize> = (0..300).filter(|b| table.store.used.get(*b as u64)).collect();
    for _ in 0..6000 {
        let disk = Disk::new(0);
        disk.0.borrow_mut().now = good.clone();
        let b = used[random.next(used.len())];
        for _ in 0..random.next(3) + 1 {
            disk.0.borrow_mut().now[b][random.next(BLOCK)] = random.next(256) as u8;
        }
        let is_same = disk.0.borrow().now[b] == good[b];
        match Table::open(disk, nothing()) {
            // Without the newest root, the one before that counts, if all of it is still there.
            Ok(mut t) => { assert!(is_same || b < 2, "block {b}"); all_of(&mut t).good(); }
            Err(e) => assert!(e == Problem::Format && !is_same),
        }
    }
    // The same while the table is open. Then we stop, and write nothing any more.
    for _ in 0..300 {
        let disk = Disk::new(0);
        disk.0.borrow_mut().now = good.clone();
        let mut table = Table::open(disk.clone(), nothing()).ok().unwrap();
        let b = used[random.next(used.len() - 2) + 2];
        let bit = random.next(8 * BLOCK);
        disk.0.borrow_mut().now[b][bit / 8] ^= 1 << (bit % 8);
        assert!(all_of(&mut table).is_err() && table.commit(1).is_err());
        assert!(disk.0.borrow().maybe.is_empty());
    }
}
