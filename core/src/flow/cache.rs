use super::solve::Known;
use super::{plain, Claim, Fact, Flow, Names};
use pel_digest::Hash;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs::{self, File, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

const SOURCES: [(&str, &str); 20] = [
    ("build.rs", include_str!("build.rs")),
    ("cache.rs", include_str!("cache.rs")),
    ("carry.rs", include_str!("carry.rs")),
    ("carry/range.rs", include_str!("carry/range.rs")),
    ("data.rs", include_str!("data.rs")),
    ("emit.rs", include_str!("emit.rs")),
    ("flow.rs", include_str!("../flow.rs")),
    ("infer.rs", include_str!("infer.rs")),
    ("linear.rs", include_str!("linear.rs")),
    ("proof.rs", include_str!("proof.rs")),
    ("proof/array.rs", include_str!("proof/array.rs")),
    ("proof/call.rs", include_str!("proof/call.rs")),
    ("proof/frame.rs", include_str!("proof/frame.rs")),
    ("sample.rs", include_str!("sample.rs")),
    ("scan.rs", include_str!("scan.rs")),
    ("solve.rs", include_str!("solve.rs")),
    ("spec.rs", include_str!("spec.rs")),
    ("system.rs", include_str!("system.rs")),
    ("tell.rs", include_str!("tell.rs")),
    ("contract.rs", include_str!("../contract.rs")),
];
const LIMIT: u64 = 128 << 20;
const MARK: &[u8; 8] = b"pelgoal1";
const HEAD: usize = 28;
const SUM: usize = 8;

type Key = [u8; 16];

pub(super) struct Store {
    folder: PathBuf,
    limit: u64,
    data: Vec<u8>,
    recent: usize,
    index: HashMap<Key, (usize, usize)>,
    fresh: Mutex<HashMap<Key, Vec<u8>>>,
}

fn sum(key: &Key, body: &[u8]) -> [u8; SUM] {
    let mut hash = Hash::new();
    hash.field(key);
    hash.field(body);
    hash.finish()[..SUM].try_into().expect("digest")
}

fn record(key: &Key, body: &[u8]) -> Vec<u8> {
    let mut out = MARK.to_vec();
    out.extend(key);
    out.extend((body.len() as u32).to_le_bytes());
    out.extend(body);
    out.extend(sum(key, body));
    out
}

fn scan(data: &[u8], base: usize, index: &mut HashMap<Key, (usize, usize)>) {
    let mut at = 0;
    while at + HEAD + SUM <= data.len() {
        let size = u32::from_le_bytes(data[at + 24..at + HEAD].try_into().expect("size")) as usize;
        let end = at + HEAD + size + SUM;
        let next = data.get(end..end + MARK.len());
        if data[at..].starts_with(MARK)
            && (end == data.len() || next.is_some_and(|m| m == &MARK[..]))
        {
            let key = data[at + 8..at + 24].try_into().expect("key");
            index.insert(key, (base + at + HEAD, size));
            at = end;
            continue;
        }
        let rest = &data[at + 1..];
        match rest.windows(MARK.len()).position(|w| w == &MARK[..]) {
            Some(skip) => at += 1 + skip,
            None => break,
        }
    }
}

impl Store {
    pub fn open(folder: &Path, limit: u64) -> Self {
        let mut data = fs::read(folder.join("goals.old")).unwrap_or_default();
        let recent = data.len();
        data.extend(fs::read(folder.join("goals")).unwrap_or_default());
        let mut index = HashMap::new();
        scan(&data[..recent], 0, &mut index);
        scan(&data[recent..], recent, &mut index);
        Self {
            folder: folder.into(),
            limit,
            data,
            recent,
            index,
            fresh: Mutex::default(),
        }
    }

    pub fn get(&self, key: &Key) -> Option<Vec<u8>> {
        if let Some(body) = self.fresh.lock().expect("goals").get(key) {
            return Some(body.clone());
        }
        let &(at, size) = self.index.get(key)?;
        let body = &self.data[at..at + size];
        if self.data[at + size..at + size + SUM] != sum(key, body) {
            return None;
        }
        if at < self.recent {
            self.put(*key, body.to_vec());
        }
        Some(body.to_vec())
    }

    pub fn put(&self, key: Key, body: Vec<u8>) {
        self.fresh.lock().expect("goals").insert(key, body);
    }

    pub fn save(&self) -> std::io::Result<()> {
        let fresh = std::mem::take(&mut *self.fresh.lock().expect("goals"));
        if fresh.is_empty() {
            return Ok(());
        }
        fs::create_dir_all(&self.folder)?;
        let gate = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(self.folder.join("goals.lock"))?;
        gate.lock()?;
        let path = self.folder.join("goals");
        if fs::metadata(&path).is_ok_and(|m| m.len() > self.limit / 2) {
            fs::rename(&path, self.folder.join("goals.old"))?;
        }
        let mut out = Vec::new();
        for (key, body) in &fresh {
            out.extend(record(key, body));
        }
        let mut file: File = OpenOptions::new().create(true).append(true).open(&path)?;
        file.write_all(&out)
    }
}

pub(super) struct Session {
    store: Store,
    salt: [u8; 32],
    again: BTreeSet<String>,
    pub reused: Mutex<BTreeSet<String>>,
    pub counts: Mutex<(usize, usize)>,
}

static SESSION: OnceLock<Session> = OnceLock::new();

pub fn open(folder: &Path, again: &[String]) {
    let mut hash = Hash::new();
    for (name, text) in SOURCES {
        hash.field(name.as_bytes());
        hash.field(text.as_bytes());
    }
    let _ = SESSION.set(Session {
        store: Store::open(folder, LIMIT),
        salt: hash.finish(),
        again: again.iter().cloned().collect(),
        reused: Mutex::default(),
        counts: Mutex::default(),
    });
}

pub fn close() -> String {
    let Some(session) = SESSION.get() else {
        return String::new();
    };
    let _ = session.store.save();
    let (hits, all) = *session.counts.lock().expect("goals");
    let mut out = format!("{hits} {all}\n");
    for name in session.reused.lock().expect("goals").iter() {
        out.push_str(name);
        out.push('\n');
    }
    out
}

pub(super) fn session() -> Option<&'static Session> {
    SESSION.get()
}

pub(super) fn parameters(text: &str, mut with: impl FnMut(&str, Option<usize>)) {
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let bytes = text.as_bytes();
    let (mut from, mut at) = (0, 0);
    while at < bytes.len() {
        if !word(bytes[at]) {
            at += 1;
            continue;
        }
        let start = at;
        while at < bytes.len() && word(bytes[at]) {
            at += 1;
        }
        if bytes[start] == b'v' && at > start + 1 {
            if let Ok(n) = text[start + 1..at].parse::<usize>() {
                with(&text[from..start], Some(n));
                from = at;
            }
        }
    }
    with(&text[from..], None);
}

pub(super) struct Question {
    key: Key,
    params: Vec<usize>,
    next: usize,
}

impl Question {
    pub fn new(
        salt: &[u8],
        specs: &HashMap<String, [u8; 32]>,
        flow: &Flow,
        (known, base, goal): (&Known, &[Fact], &Claim),
    ) -> Self {
        let names: Names = &plain;
        let mut text = known.texts(flow, names).join("\n");
        text.push_str("\n|-");
        for &fact in base {
            text.push('\n');
            text.push_str(&flow.state(fact, names));
        }
        write!(
            text,
            "\n==> {}\n{}\n",
            flow.announce(goal, names),
            known.mask
        )
        .expect("text");
        for (region, span) in &known.fixed {
            writeln!(text, "{} {span}", region.0).expect("text");
        }
        writeln!(text, "{:?} {:?}", flow.units, flow.fixed).expect("text");
        if text.contains("clean") {
            writeln!(text, "{:?}", flow.classes).expect("text");
        }
        let mut seen = BTreeSet::new();
        parameters(&text, |_, p| seen.extend(p));
        let params = seen.into_iter().collect::<Vec<_>>();
        let mut hash = Hash::new();
        hash.field(salt);
        let mut body = String::with_capacity(text.len());
        parameters(&text, |before, p| {
            body.push_str(before);
            if let Some(p) = p {
                let rank = params.binary_search(&p).expect("parameter");
                write!(body, "\u{1}{rank}\u{2}").expect("text");
            }
        });
        hash.field(body.as_bytes());
        let mut used = BTreeSet::new();
        for word in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if word.starts_with("spec_") {
                used.insert(word);
            }
        }
        for name in used {
            if let Some(digest) = specs.get(name) {
                hash.field(digest);
            }
        }
        Self {
            key: hash.finish()[..16].try_into().expect("key"),
            params,
            next: flow.params,
        }
    }

    fn encode(&self, answer: Option<&str>) -> Option<Vec<u8>> {
        let Some(script) = answer else {
            return Some(vec![0]);
        };
        let mut out = String::from("\u{1}");
        let mut whole = true;
        parameters(script, |before, p| {
            out.push_str(before);
            let Some(p) = p else { return };
            match self.params.binary_search(&p) {
                Ok(rank) => write!(out, "\u{1}{rank}\u{2}").expect("text"),
                Err(_) if p >= self.next => {
                    write!(out, "\u{1}+{}\u{2}", p - self.next).expect("text");
                }
                Err(_) => whole = false,
            }
        });
        whole.then(|| out.into_bytes())
    }

    fn decode(&self, body: &[u8]) -> Option<Option<String>> {
        if body == [0] {
            return Some(None);
        }
        let text = std::str::from_utf8(body).ok()?.strip_prefix('\u{1}')?;
        let mut pieces = text.split('\u{1}');
        let mut out = pieces.next()?.to_string();
        for piece in pieces {
            let (name, rest) = piece.split_once('\u{2}')?;
            let p = match name.strip_prefix('+') {
                Some(n) => self.next + n.parse::<usize>().ok()?,
                None => *self.params.get(name.parse::<usize>().ok()?)?,
            };
            write!(out, "v{p}{rest}").ok()?;
        }
        Some(Some(out))
    }
}

pub(super) fn definitions(flow: &Flow) -> HashMap<String, [u8; 32]> {
    let mut out = HashMap::<String, [u8; 32]>::new();
    for (name, text) in flow.described() {
        let mut hash = Hash::new();
        hash.field(text.as_bytes());
        for word in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if let Some(digest) = out.get(word) {
                hash.field(digest);
            }
        }
        out.insert(name, hash.finish());
    }
    out
}

impl Session {
    pub fn salt(&self) -> &[u8] {
        &self.salt
    }

    pub fn recall(&self, question: &Question, owner: &str) -> Option<Option<String>> {
        self.counts.lock().expect("goals").1 += 1;
        if self.again.contains(owner) || self.again.contains("*") {
            return None;
        }
        let answer = question.decode(&self.store.get(&question.key)?)?;
        self.counts.lock().expect("goals").0 += 1;
        self.reused.lock().expect("goals").insert(owner.into());
        Some(answer)
    }

    pub fn learn(&self, question: &Question, answer: Option<&str>) {
        if let Some(body) = question.encode(answer) {
            self.store.put(question.key, body);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("pel-goals-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        path
    }

    fn fill(path: &Path, limit: u64, from: u8, to: u8) {
        for n in from..to {
            let store = Store::open(path, limit);
            store.put([n; 16], vec![n; 100]);
            store.save().unwrap();
        }
    }

    #[test]
    fn every_source_is_in_the_key() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/flow");
        let mut found = BTreeSet::from(["flow.rs".to_string(), "contract.rs".to_string()]);
        let mut folders = vec![root.clone()];
        while let Some(folder) = folders.pop() {
            for entry in fs::read_dir(folder).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    folders.push(path);
                } else {
                    let name = path.strip_prefix(&root).unwrap();
                    found.insert(name.to_str().unwrap().to_string());
                }
            }
        }
        let known = SOURCES.iter().map(|s| s.0.to_string()).collect();
        assert_eq!(found, known);
    }

    #[test]
    fn damaged_entries_are_ignored() {
        let path = folder("damage");
        fill(&path, 1 << 20, 0, 5);
        let whole = fs::read(path.join("goals")).unwrap();
        for at in 0..whole.len() {
            let mut data = whole.clone();
            data[at] ^= 0x41;
            fs::write(path.join("goals"), &data).unwrap();
            let store = Store::open(&path, 1 << 20);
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
            fs::write(path.join("goals"), &whole[..end]).unwrap();
            fill(&path, 1 << 20, 9, 10);
            let store = Store::open(&path, 1 << 20);
            assert_eq!(store.get(&[9; 16]), Some(vec![9; 100]), "{end}");
        }
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn old_entries_leave_and_used_entries_stay() {
        let path = folder("limit");
        for n in 0..60u8 {
            let store = Store::open(&path, 2000);
            if n > 0 {
                assert_eq!(store.get(&[0; 16]), Some(vec![0; 100]), "{n}");
            }
            store.put([n; 16], vec![n; 100]);
            store.save().unwrap();
        }
        let size = |name| fs::metadata(path.join(name)).unwrap().len();
        assert!(size("goals") + size("goals.old") < 3000);
        assert_eq!(Store::open(&path, 2000).get(&[1; 16]), None);
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn writers_do_not_lose_entries() {
        let path = folder("writers");
        std::thread::scope(|scope| {
            for n in 0..8u8 {
                let path = &path;
                scope.spawn(move || fill(path, 1 << 20, n * 20, n * 20 + 20));
            }
        });
        let store = Store::open(&path, 1 << 20);
        assert!((0..160u8).all(|n| store.get(&[n; 16]).is_some()));
        fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn scripts_follow_their_parameters() {
        let ask = |params: &[usize], next| Question {
            key: [0; 16],
            params: params.to_vec(),
            next,
        };
        let (left, right) = (ask(&[3, 7], 9), ask(&[4, 12], 20));
        let body = left
            .encode(Some("have x \"v3 < v7\"; !v9. v9 vf v7x"))
            .unwrap();
        let found = right.decode(&body).unwrap();
        assert_eq!(found.unwrap(), "have x \"v4 < v12\"; !v20. v20 vf v7x");
        assert_eq!(left.encode(Some("v5")), None);
        assert_eq!(right.decode(&left.encode(None).unwrap()), Some(None));
        assert_eq!(right.decode(b"\x01\x019\x02"), None);
    }
}
