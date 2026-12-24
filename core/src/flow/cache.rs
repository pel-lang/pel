use super::solve::Known;
use super::{plain, Claim, Fact, Flow, Names};
use pel_digest::store::{room, Key, Store};
use pel_digest::Hash;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

const SOURCES: [(&str, &str); 37] = [
    ("build.rs", include_str!("build.rs")),
    ("bytes.rs", include_str!("bytes.rs")),
    ("cache.rs", include_str!("cache.rs")),
    ("carry.rs", include_str!("carry.rs")),
    ("carry/range.rs", include_str!("carry/range.rs")),
    ("checks.rs", include_str!("checks.rs")),
    ("closed.rs", include_str!("closed.rs")),
    ("data.rs", include_str!("data.rs")),
    ("emit.rs", include_str!("emit.rs")),
    ("emit/rooms.rs", include_str!("emit/rooms.rs")),
    ("flow.rs", include_str!("../flow.rs")),
    ("infer.rs", include_str!("infer.rs")),
    ("inline.rs", include_str!("inline.rs")),
    ("lane.rs", include_str!("lane.rs")),
    ("linear.rs", include_str!("linear.rs")),
    ("merge.rs", include_str!("merge.rs")),
    ("prefix.rs", include_str!("prefix.rs")),
    ("proof.rs", include_str!("proof.rs")),
    ("proof/array.rs", include_str!("proof/array.rs")),
    ("proof/blend.rs", include_str!("proof/blend.rs")),
    ("proof/call.rs", include_str!("proof/call.rs")),
    ("proof/split.rs", include_str!("proof/split.rs")),
    ("proof/frame.rs", include_str!("proof/frame.rs")),
    ("proof/glide.rs", include_str!("proof/glide.rs")),
    ("proof/system.rs", include_str!("proof/system.rs")),
    ("proof/turn.rs", include_str!("proof/turn.rs")),
    ("proof/local.rs", include_str!("proof/local.rs")),
    ("proof/rooms.rs", include_str!("proof/rooms.rs")),
    ("ring.rs", include_str!("ring.rs")),
    ("signed.rs", include_str!("signed.rs")),
    ("sample.rs", include_str!("sample.rs")),
    ("scan.rs", include_str!("scan.rs")),
    ("solve.rs", include_str!("solve.rs")),
    ("spec.rs", include_str!("spec.rs")),
    ("system.rs", include_str!("system.rs")),
    ("tell.rs", include_str!("tell.rs")),
    ("contract.rs", include_str!("../contract.rs")),
];
pub(super) const FRAMES: &str = "frames";

pub(super) struct Session {
    store: Store,
    salt: [u8; 32],
    again: BTreeSet<String>,
    pub reused: Mutex<BTreeSet<String>>,
    pub counts: Mutex<(usize, usize)>,
}

static SESSION: OnceLock<Session> = OnceLock::new();
static REFUSED: OnceLock<Vec<String>> = OnceLock::new();

pub fn open(folder: &Path, again: &[String]) {
    let frames = again
        .iter()
        .filter(|name| name.starts_with("spec_") || *name == FRAMES);
    let frames = REFUSED.get_or_init(|| frames.cloned().collect());
    if folder == Path::new("-") {
        return;
    }
    let mut hash = Hash::new();
    for name in frames {
        hash.field(name.as_bytes());
    }
    for (name, text) in SOURCES {
        hash.field(name.as_bytes());
        hash.field(text.as_bytes());
    }
    let _ = SESSION.set(Session {
        store: Store::open(folder, "goals", room() / 16),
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

pub(super) fn refused(name: &str) -> usize {
    let all = REFUSED.get().into_iter().flatten();
    all.filter(|n| *n == name).count()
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
        for claim in &known.late {
            text.push_str("\nlate ");
            text.push_str(&flow.announce(claim, names));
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

    #[test]
    fn every_source_is_in_the_key() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/flow");
        let mut found = BTreeSet::from(["flow.rs".to_string(), "contract.rs".to_string()]);
        let mut folders = vec![root.clone()];
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(folder).unwrap() {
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
