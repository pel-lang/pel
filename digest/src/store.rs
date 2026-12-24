use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::FileExt as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const MARK: &[u8; 8] = b"pelstore";
const HEAD: u64 = 28;
const SUM: u64 = 8;
const ROW: usize = 36;
const END: (Key, u32) = ([0; 16], 0);
const CHUNK: usize = 1 << 20;
const STEPS: u64 = 16;

pub type Key = [u8; 16];

pub fn room() -> u64 {
    size(std::env::var("PEL_CACHE_SIZE").ok().as_deref())
}

fn size(asked: Option<&str>) -> u64 {
    let gigabytes = asked.and_then(|n| n.parse::<u64>().ok());
    gigabytes.filter(|n| (1..=1024).contains(n)).unwrap_or(2) << 30
}

pub struct Store {
    folder: PathBuf,
    name: &'static str,
    limit: u64,
    files: Vec<File>,
    renewed: usize,
    index: HashMap<Key, (usize, u64, u32)>,
    fresh: Mutex<HashMap<Key, Vec<u8>>>,
}

pub fn quick(seed: u64, data: &[u8]) -> u64 {
    let mut hash = seed ^ data.len() as u64;
    let mut words = data.chunks_exact(8);
    let mut mix = |word: [u8; 8]| {
        hash =
            (hash.rotate_left(23) ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    };
    for word in &mut words {
        mix(word.try_into().expect("word"));
    }
    let mut last = [0; 8];
    last[..words.remainder().len()].copy_from_slice(words.remainder());
    mix(last);
    hash ^ hash >> 32
}

fn sum(key: &Key, body: &[u8]) -> [u8; SUM as usize] {
    quick(quick(0, key), body).to_le_bytes()
}

fn header(file: &File, at: u64, len: u64) -> Option<(Key, u32)> {
    if at + HEAD + SUM > len {
        return None;
    }
    let mut head = [0; HEAD as usize];
    file.read_exact_at(&mut head, at).ok()?;
    let size = u32::from_le_bytes(head[24..].try_into().expect("size"));
    let whole = head.starts_with(MARK) && at + HEAD + u64::from(size) + SUM <= len;
    whole.then(|| (head[8..24].try_into().expect("key"), size))
}

fn following(file: &File, mut at: u64) -> Option<u64> {
    let mut chunk = vec![0; CHUNK];
    loop {
        let read = file.read_at(&mut chunk, at).ok()?;
        if read < MARK.len() {
            return None;
        }
        let found = chunk[..read].windows(MARK.len()).position(|w| w == MARK);
        if let Some(skip) = found {
            return Some(at + skip as u64);
        }
        at += (read + 1 - MARK.len()) as u64;
    }
}

fn keys(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".keys");
    name.into()
}

fn complete(path: &Path) -> io::Result<()> {
    let file = File::open(path)?;
    let len = file.metadata()?.len();
    let mut rows = OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(keys(path))?;
    let have = rows.metadata()?.len();
    let mut last = [0; ROW];
    if have == 0 && len == 0 {
        return Ok(());
    }
    if have >= ROW as u64 && have.is_multiple_of(ROW as u64) {
        rows.read_exact_at(&mut last, have - ROW as u64)?;
        let at = u64::from_le_bytes(last[16..24].try_into().expect("place"));
        let size = u32::from_le_bytes(last[24..28].try_into().expect("size"));
        let key = last[..16].try_into().expect("key");
        if last == row(&key, at, size) && at.saturating_add(u64::from(size) + SUM) == len {
            return Ok(());
        }
    }
    let mut out = Vec::new();
    let mut add = |key, at, size| out.extend(row(&key, at, size));
    let known = listed(&keys(path), len, &mut add);
    let mut seen = known;
    records(&file, known, |key, at, size| {
        add(key, at, size);
        seen = at + u64::from(size) + SUM;
    });
    if seen < len && len >= SUM {
        out.extend(row(&END.0, len - SUM, END.1));
    }
    rows.set_len(0)?;
    rows.write_all(&out)
}

fn row(key: &Key, at: u64, size: u32) -> [u8; ROW] {
    let mut out = [0; ROW];
    out[..16].copy_from_slice(key);
    out[16..24].copy_from_slice(&at.to_le_bytes());
    out[24..28].copy_from_slice(&size.to_le_bytes());
    let check = quick(at, &out[..28]).to_le_bytes();
    out[28..].copy_from_slice(&check);
    out
}

fn listed(path: &Path, len: u64, mut with: impl FnMut(Key, u64, u32)) -> u64 {
    let mut known = 0;
    let rows = fs::read(path).unwrap_or_default();
    for data in rows.as_chunks::<ROW>().0 {
        let key = data[..16].try_into().expect("key");
        let at = u64::from_le_bytes(data[16..24].try_into().expect("place"));
        let size = u32::from_le_bytes(data[24..28].try_into().expect("size"));
        let end = at.saturating_add(u64::from(size) + SUM);
        if *data != row(&key, at, size) || end > len {
            break;
        }
        with(key, at, size);
        known = end;
    }
    known
}

fn records(file: &File, mut at: u64, mut with: impl FnMut(Key, u64, u32)) -> Option<()> {
    let len = file.metadata().ok()?.len();
    if at >= len {
        return None;
    }
    let mut next = header(file, at, len);
    loop {
        if let Some((key, size)) = next {
            let end = at + HEAD + u64::from(size) + SUM;
            next = header(file, end, len);
            if end == len || next.is_some() {
                with(key, at + HEAD, size);
                at = end;
                continue;
            }
        }
        at = following(file, at + 1)?;
        next = header(file, at, len);
    }
}

fn segments(folder: &Path, name: &str) -> Vec<(u64, PathBuf)> {
    let entries = fs::read_dir(folder).into_iter().flatten().flatten();
    let mut found = entries
        .filter_map(|entry| {
            let file = entry.file_name();
            let number = file.to_str()?.strip_prefix(name)?.strip_prefix('.')?;
            let digits = number.len() == 12 && number.bytes().all(|b| b.is_ascii_digit());
            digits.then(|| Some((number.parse().ok()?, entry.path())))?
        })
        .collect::<Vec<_>>();
    found.sort();
    found
}

impl Store {
    pub fn open(folder: &Path, name: &'static str, limit: u64) -> Self {
        let mut index = HashMap::new();
        let mut files = Vec::new();
        for (_, path) in segments(folder, name) {
            let Ok(file) = File::open(&path) else {
                continue;
            };
            let len = file.metadata().map_or(0, |m| m.len());
            let mut found = |key, at, size| {
                if (key, size) != END {
                    index.insert(key, (files.len(), at, size));
                }
            };
            let known = listed(&keys(&path), len, &mut found);
            records(&file, known, &mut found);
            files.push(file);
        }
        let mut young = 0;
        let mut renewed = files.len();
        while renewed > 0 {
            young += files[renewed - 1].metadata().map_or(0, |m| m.len());
            if young > limit / 2 {
                break;
            }
            renewed -= 1;
        }
        Self {
            folder: folder.into(),
            name,
            limit,
            files,
            renewed,
            index,
            fresh: Mutex::default(),
        }
    }

    pub fn get(&self, key: &Key) -> Option<Vec<u8>> {
        if let Some(body) = self.fresh.lock().expect("store").get(key) {
            return Some(body.clone());
        }
        let &(segment, at, size) = self.index.get(key)?;
        let mut body = vec![0; size as usize + SUM as usize];
        self.files[segment].read_exact_at(&mut body, at).ok()?;
        let found = body.split_off(size as usize);
        if found != sum(key, &body) {
            return None;
        }
        if segment < self.renewed {
            self.put(*key, body.clone());
        }
        Some(body)
    }

    pub fn put(&self, key: Key, body: Vec<u8>) {
        if body.len() as u64 <= self.limit / 8 {
            self.fresh.lock().expect("store").insert(key, body);
        }
    }

    pub fn save(&self) -> io::Result<()> {
        let fresh = std::mem::take(&mut *self.fresh.lock().expect("store"));
        if fresh.is_empty() {
            return Ok(());
        }
        fs::create_dir_all(&self.folder)?;
        let mut open = OpenOptions::new();
        open.create(true).truncate(false).write(true);
        let gate = open.open(self.folder.join(format!("{}.lock", self.name)))?;
        gate.lock()?;
        for (_, path) in segments(&self.folder, self.name) {
            let _ = complete(&path);
        }
        let mut out = Vec::new();
        let mut rows = Vec::new();
        for (key, body) in &fresh {
            out.extend(MARK);
            out.extend(key);
            out.extend((body.len() as u32).to_le_bytes());
            rows.push((*key, out.len() as u64, body.len() as u32));
            out.extend(body);
            out.extend(sum(key, body));
            if out.len() > CHUNK {
                self.append(&mut out, &mut rows)?;
            }
        }
        self.append(&mut out, &mut rows)
    }

    fn append(&self, out: &mut Vec<u8>, rows: &mut Vec<(Key, u64, u32)>) -> io::Result<()> {
        let sized =
            |(number, path): (u64, PathBuf)| Some((number, fs::metadata(&path).ok()?.len(), path));
        let held = segments(&self.folder, self.name)
            .into_iter()
            .filter_map(sized)
            .collect::<Vec<_>>();
        let mut total = held.iter().map(|s| s.1).sum::<u64>() + out.len() as u64;
        for (_, size, path) in &held {
            if total <= self.limit {
                break;
            }
            fs::remove_file(path)?;
            let _ = fs::remove_file(keys(path));
            total -= size;
        }
        let number = held
            .last()
            .map_or(0, |last| last.0 + u64::from(last.1 >= self.limit / STEPS));
        let path = self.folder.join(format!("{}.{number:012}", self.name));
        let mut file = OpenOptions::new().create(true).append(true).open(&path)?;
        let start = file.metadata()?.len();
        file.write_all(out)?;
        let rows = rows
            .drain(..)
            .flat_map(|(key, at, size)| row(&key, start + at, size));
        let rows = rows.collect::<Vec<_>>();
        let _ = OpenOptions::new()
            .create(true)
            .append(true)
            .open(keys(&path))
            .and_then(|mut file| file.write_all(&rows));
        out.clear();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("pel-store-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        path
    }

    fn open(path: &Path, limit: u64) -> Store {
        Store::open(path, "items", limit)
    }

    fn fill(path: &Path, from: u8, to: u8, limit: u64) {
        for n in from..to {
            let store = open(path, limit);
            store.put([n; 16], vec![n; 100]);
            store.save().unwrap();
        }
    }

    #[test]
    fn damaged_entries_are_ignored() {
        let path = folder("damage");
        fill(&path, 0, 5, 1 << 20);
        let whole = fs::read(path.join("items.000000000000")).unwrap();
        for at in 0..whole.len() {
            let mut data = whole.clone();
            data[at] ^= 0x41;
            fs::write(path.join("items.000000000000"), &data).unwrap();
            let store = open(&path, 1 << 20);
            let good = (0..5u8).filter(|&n| match store.get(&[n; 16]) {
                Some(body) => {
                    assert_eq!(body, vec![n; 100]);
                    true
                }
                None => false,
            });
            assert!(good.count() >= 3, "{at}");
        }
        for end in 0..whole.len() {
            fs::write(path.join("items.000000000000"), &whole[..end]).unwrap();
            fill(&path, 9, 10, 1 << 20);
            assert_eq!(
                open(&path, 1 << 20).get(&[9; 16]),
                Some(vec![9; 100]),
                "{end}"
            );
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn old_entries_leave_and_used_entries_stay() {
        let path = folder("limit");
        for n in 0..60u8 {
            let store = open(&path, 2000);
            if n > 0 {
                assert_eq!(store.get(&[0; 16]), Some(vec![0; 100]), "{n}");
            }
            store.put([n; 16], vec![n; 100]);
            store.put([255; 16], vec![0; 251]);
            store.save().unwrap();
        }
        assert!(held(&path) <= 2000);
        assert_eq!(open(&path, 2000).get(&[1; 16]), None);
        assert_eq!(open(&path, 2000).get(&[255; 16]), None);
        fs::remove_dir_all(path).unwrap();
    }

    fn held(path: &Path) -> u64 {
        segments(path, "items")
            .iter()
            .map(|s| fs::metadata(&s.1).unwrap().len())
            .sum()
    }

    fn pass(path: &Path, entries: u8, limit: u64) -> usize {
        let mut found = 0;
        for n in 0..entries {
            let store = open(path, limit);
            match store.get(&[n; 16]) {
                Some(_) => found += 1,
                None => store.put([n; 16], vec![n; 100]),
            }
            store.save().unwrap();
        }
        found
    }

    #[test]
    fn a_damaged_file_of_many_is_a_miss() {
        let path = folder("many");
        let limit = 136 * 32;
        fill(&path, 0, 12, limit);
        let files = segments(&path, "items");
        assert!(files.len() >= 4);
        let check = |hurt: &str, lost: usize| {
            let store = open(&path, limit);
            let mut missing = 0;
            for n in 0..12u8 {
                match store.get(&[n; 16]) {
                    Some(body) => assert_eq!(body, vec![n; 100], "{hurt}"),
                    None => missing += 1,
                }
            }
            assert!(missing <= lost, "{hurt}: {missing}");
            missing
        };
        assert_eq!(check("whole", 0), 0);
        for (_, file) in &files {
            let whole = fs::read(file).unwrap();
            let rows = fs::read(keys(file)).unwrap();
            let entries = whole.len() / 136;
            for at in 0..whole.len() {
                let mut data = whole.clone();
                data[at] ^= 0x41;
                fs::write(file, &data).unwrap();
                let body = (28..136).contains(&(at % 136));
                let lost = check(&format!("{file:?} changed at {at}"), 1);
                assert_eq!(lost, usize::from(body), "{file:?} changed at {at}");
                fs::remove_file(keys(file)).unwrap();
                assert!(check(&format!("{file:?} without index changed at {at}"), 2) >= 1);
                let gone = entries - at / 136;
                let most = entries.min(gone + usize::from(at % 136 != 0));
                fs::write(file, &whole[..at]).unwrap();
                let lost = check(&format!("{file:?} without index cut at {at}"), most);
                assert!((gone..=most).contains(&lost));
                fs::write(keys(file), &rows).unwrap();
                assert_eq!(check(&format!("{file:?} cut at {at}"), most), gone);
            }
            fs::remove_file(file).unwrap();
            assert_eq!(check("removed", entries), entries);
            fs::write(file, &whole).unwrap();
            for at in 0..rows.len() {
                let mut data = rows.clone();
                data[at] ^= 0x41;
                fs::write(keys(file), &data).unwrap();
                check(&format!("{file:?} index changed at {at}"), 0);
                fs::write(keys(file), &rows[..at]).unwrap();
                check(&format!("{file:?} index cut at {at}"), 0);
            }
            fs::write(keys(file), &rows).unwrap();
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn an_index_that_lies_is_a_miss() {
        let path = folder("lies");
        fill(&path, 0, 3, 1 << 20);
        let file = &segments(&path, "items")[0].1;
        let places = [28u64, 164, 300];
        for (key, at, size) in [
            (0u8, places[1], 100),
            (1, places[0], 100),
            (2, 29, 100),
            (2, 28, 99),
        ] {
            fs::write(keys(file), row(&[key; 16], at, size)).unwrap();
            let store = open(&path, 1 << 20);
            for n in 0..3u8 {
                assert!(store.get(&[n; 16]).is_none_or(|body| body == [n; 100]));
            }
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn an_index_left_behind_hides_nothing() {
        let path = folder("behind");
        fill(&path, 0, 8, 1 << 20);
        fs::remove_file(&segments(&path, "items")[0].1).unwrap();
        fill(&path, 20, 32, 1 << 20);
        let store = open(&path, 1 << 20);
        for n in 0..40u8 {
            let kept = (20..32).contains(&n).then(|| vec![n; 100]);
            assert_eq!(store.get(&[n; 16]), kept, "{n}");
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn a_torn_end_is_read_once() {
        let limit = 136 * 64;
        for (tail, k) in [1usize, 7, 8, 20, 36, 90]
            .iter()
            .flat_map(|&t| [(t, 0), (t, 2)])
        {
            let path = folder("torn");
            fill(&path, 0, 20, limit);
            let file = &segments(&path, "items")[k].1;
            let whole = fs::read(file).unwrap();
            let rows = fs::read(keys(file)).unwrap();
            fs::write(file, [&whole[..], &whole[..tail]].concat()).unwrap();
            fill(&path, 50, 51, limit);
            assert!(fs::read(keys(file)).unwrap().starts_with(&rows), "{tail}");
            let len = (whole.len() + tail) as u64;
            assert_eq!(listed(&keys(file), len, |_, _, _| {}), len, "{tail}");
            let time = || fs::metadata(keys(file)).unwrap().modified().unwrap();
            let before = time();
            std::thread::sleep(std::time::Duration::from_millis(5));
            fill(&path, 51, 52, limit);
            assert_eq!(time(), before, "{tail}");
            let store = open(&path, limit);
            assert!((0..20u8).all(|n| store.get(&[n; 16]) == Some(vec![n; 100])));
            fs::remove_dir_all(path).unwrap();
        }
    }

    #[test]
    fn a_file_that_was_cut_goes_on() {
        for left in [0usize, 1, 135, 136, 150, 136 * 4, 136 * 7 + 30] {
            let path = folder("cut");
            fill(&path, 1, 9, 1 << 20);
            let file = segments(&path, "items").remove(0).1;
            let whole = fs::read(&file).unwrap();
            fs::write(&file, &whole[..left]).unwrap();
            fill(&path, 20, 32, 1 << 20);
            let store = open(&path, 1 << 20);
            let there = |n: u8| store.get(&[n; 16]) == Some(vec![n; 100]);
            assert!((20..32).all(there), "{left}");
            assert!((1..1 + (left / 136) as u8).all(there), "{left}");
            fs::remove_dir_all(path).unwrap();
        }
    }

    #[test]
    fn a_cut_file_gets_its_index_once() {
        let limit = 136 * 64;
        for left in [1usize, 135, 136, 150, 136 * 3 + 8] {
            let path = folder("shorter");
            fill(&path, 1, 21, limit);
            let file = &segments(&path, "items")[1].1;
            let whole = fs::read(file).unwrap();
            fs::write(file, &whole[..left]).unwrap();
            fill(&path, 50, 51, limit);
            let time = || fs::metadata(keys(file)).unwrap().modified().unwrap();
            let before = time();
            std::thread::sleep(std::time::Duration::from_millis(5));
            fill(&path, 51, 52, limit);
            assert!(time() == before || left < SUM as usize, "{left}");
            let store = open(&path, limit);
            for n in 1..21u8 {
                assert!(store.get(&[n; 16]).is_none_or(|body| body == [n; 100]));
            }
            fs::remove_dir_all(path).unwrap();
        }
    }

    #[test]
    fn entries_are_kept_without_an_index() {
        let path = folder("unwritable");
        fill(&path, 0, 1, 1 << 20);
        let file = segments(&path, "items").remove(0).1;
        fs::remove_file(keys(&file)).unwrap();
        fs::create_dir(keys(&file)).unwrap();
        fill(&path, 1, 9, 1 << 20);
        let store = open(&path, 1 << 20);
        assert!((0..9u8).all(|n| store.get(&[n; 16]) == Some(vec![n; 100])));
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn files_without_index_get_one() {
        let path = folder("index");
        let limit = 136 * 64;
        fill(&path, 0, 20, limit);
        let files = segments(&path, "items");
        let rows = files
            .iter()
            .map(|f| fs::read(keys(&f.1)).unwrap())
            .collect::<Vec<_>>();
        assert!(rows.iter().all(|r| !r.is_empty() && r.len() % ROW == 0));
        let last = files.len() - 1;
        type Hurt<'a> = &'a dyn Fn(&Path, &[u8]);
        let hurt: [Hurt; 4] = [
            &|file, _| fs::remove_file(keys(file)).unwrap(),
            &|file, rows| fs::write(keys(file), &rows[..rows.len() - ROW]).unwrap(),
            &|file, rows| fs::write(keys(file), &rows[..rows.len() - 7]).unwrap(),
            &|file, rows| fs::write(keys(file), [rows, &[1; 5]].concat()).unwrap(),
        ];
        for (n, hurt) in hurt.iter().enumerate() {
            for (file, rows) in files.iter().zip(&rows) {
                hurt(&file.1, rows);
            }
            let n = n as u8;
            fill(&path, 40 + n, 41 + n, limit);
            for (k, (file, rows)) in files.iter().zip(&rows).enumerate() {
                let found = fs::read(keys(&file.1)).unwrap();
                assert!(if k == last {
                    found.starts_with(rows)
                } else {
                    found == *rows
                });
            }
        }
        let store = open(&path, limit);
        assert!((0..20u8)
            .chain(40..44)
            .all(|n| store.get(&[n; 16]) == Some(vec![n; 100])));
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn a_pass_that_fits_is_found_again() {
        let path = folder("pass");
        let limit = 136 * 100;
        assert_eq!(pass(&path, 90, limit), 0);
        for _ in 0..5 {
            assert_eq!(pass(&path, 90, limit), 90);
            assert!(held(&path) <= limit);
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn other_files_are_left_alone() {
        let path = folder("others");
        fs::create_dir_all(&path).unwrap();
        let names = [
            "items",
            "items.old",
            "items.lock",
            "items.1",
            "items.00000000000x",
            "itemsx.000000000000",
        ];
        for name in names {
            fs::write(path.join(name), "x").unwrap();
        }
        pass(&path, 200, 2000);
        for name in names.iter().filter(|n| **n != "items.lock") {
            assert_eq!(fs::read(path.join(name)).unwrap(), b"x", "{name}");
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn the_size_can_be_chosen() {
        for (asked, gigabytes) in [
            (None, 2),
            (Some("1"), 1),
            (Some("16"), 16),
            (Some("1024"), 1024),
        ] {
            assert_eq!(size(asked), gigabytes << 30);
        }
        for wrong in ["", "0", "-1", "1025", "4 GB", "18446744073709551616"] {
            assert_eq!(size(Some(wrong)), 2 << 30, "{wrong}");
        }
    }

    #[test]
    fn writers_do_not_lose_entries() {
        let path = folder("writers");
        std::thread::scope(|scope| {
            for n in 0..8u8 {
                let path = &path;
                scope.spawn(move || fill(path, n * 20, n * 20 + 20, 1 << 20));
            }
        });
        let store = open(&path, 1 << 20);
        assert!((0..160u8).all(|n| store.get(&[n; 16]).is_some()));
        fs::remove_dir_all(path).unwrap();
    }
}
