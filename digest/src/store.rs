use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::FileExt as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const MARK: &[u8; 8] = b"pelstore";
const HEAD: u64 = 28;
const SUM: u64 = 8;
const CHUNK: usize = 1 << 20;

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
    files: [Option<File>; 2],
    index: HashMap<Key, (usize, u64, u32)>,
    fresh: Mutex<HashMap<Key, Vec<u8>>>,
}

pub fn quick(seed: u64, data: &[u8]) -> u64 {
    let mut hash = seed ^ data.len() as u64;
    let mut words = data.chunks_exact(8);
    let mut mix = |word: [u8; 8]| {
        hash = (hash.rotate_left(23) ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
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

fn records(file: &File, mut with: impl FnMut(Key, u64, u32)) -> Option<()> {
    let len = file.metadata().ok()?.len();
    let mut at = 0;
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

impl Store {
    pub fn open(folder: &Path, name: &'static str, limit: u64) -> Self {
        let mut index = HashMap::new();
        let mut generation = 0;
        let files = [format!("{name}.old"), name.to_string()].map(|name| {
            let file = File::open(folder.join(name)).ok();
            if let Some(file) = &file {
                records(file, |key, at, size| {
                    index.insert(key, (generation, at, size));
                });
            }
            generation += 1;
            file
        });
        Self {
            folder: folder.into(),
            name,
            limit,
            files,
            index,
            fresh: Mutex::default(),
        }
    }

    pub fn get(&self, key: &Key) -> Option<Vec<u8>> {
        if let Some(body) = self.fresh.lock().expect("store").get(key) {
            return Some(body.clone());
        }
        let &(generation, at, size) = self.index.get(key)?;
        let mut body = vec![0; size as usize + SUM as usize];
        self.files[generation].as_ref()?.read_exact_at(&mut body, at).ok()?;
        let found = body.split_off(size as usize);
        if found != sum(key, &body) {
            return None;
        }
        if generation == 0 {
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
        let path = self.folder.join(self.name);
        let mut out = Vec::new();
        for (key, body) in &fresh {
            out.extend(MARK);
            out.extend(key);
            out.extend((body.len() as u32).to_le_bytes());
            out.extend(body);
            out.extend(sum(key, body));
            if out.len() > CHUNK {
                self.append(&path, &mut out)?;
            }
        }
        self.append(&path, &mut out)
    }

    fn append(&self, path: &Path, out: &mut Vec<u8>) -> io::Result<()> {
        if fs::metadata(path).is_ok_and(|m| m.len() > self.limit / 2) {
            fs::rename(path, self.folder.join(format!("{}.old", self.name)))?;
        }
        let mut file = OpenOptions::new().create(true).append(true).open(path)?;
        file.write_all(out)?;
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

    fn fill(path: &Path, from: u8, to: u8) {
        for n in from..to {
            let store = open(path, 1 << 20);
            store.put([n; 16], vec![n; 100]);
            store.save().unwrap();
        }
    }

    #[test]
    fn damaged_entries_are_ignored() {
        let path = folder("damage");
        fill(&path, 0, 5);
        let whole = fs::read(path.join("items")).unwrap();
        for at in 0..whole.len() {
            let mut data = whole.clone();
            data[at] ^= 0x41;
            fs::write(path.join("items"), &data).unwrap();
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
            fs::write(path.join("items"), &whole[..end]).unwrap();
            fill(&path, 9, 10);
            assert_eq!(open(&path, 1 << 20).get(&[9; 16]), Some(vec![9; 100]), "{end}");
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
        let size = |name| fs::metadata(path.join(name)).unwrap().len();
        assert!(size("items") + size("items.old") < 3000);
        assert_eq!(open(&path, 2000).get(&[1; 16]), None);
        assert_eq!(open(&path, 2000).get(&[255; 16]), None);
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn the_size_can_be_chosen() {
        for (asked, gigabytes) in [(None, 2), (Some("1"), 1), (Some("16"), 16), (Some("1024"), 1024)] {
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
                scope.spawn(move || fill(path, n * 20, n * 20 + 20));
            }
        });
        let store = open(&path, 1 << 20);
        assert!((0..160u8).all(|n| store.get(&[n; 16]).is_some()));
        fs::remove_dir_all(path).unwrap();
    }
}
