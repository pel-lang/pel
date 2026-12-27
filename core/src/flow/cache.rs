use super::solve::Known;
use super::{plain, Claim, Fact, Flow, Names};
use pel_digest::store::{room, Key, Store};
use pel_digest::Hash;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};

const SEARCH: [(&str, &str); 28] = [
    ("act.rs", include_str!("act.rs")),
    ("alone.rs", include_str!("alone.rs")),
    ("bytes.rs", include_str!("bytes.rs")),
    ("cache.rs", include_str!("cache.rs")),
    ("carry.rs", include_str!("carry.rs")),
    ("carry/range.rs", include_str!("carry/range.rs")),
    ("climb.rs", include_str!("climb.rs")),
    ("closed.rs", include_str!("closed.rs")),
    ("facts.rs", include_str!("facts.rs")),
    ("infer.rs", include_str!("infer.rs")),
    ("least.rs", include_str!("least.rs")),
    ("linear.rs", include_str!("linear.rs")),
    ("parts.rs", include_str!("parts.rs")),
    ("ring.rs", include_str!("ring.rs")),
    ("rounds.rs", include_str!("rounds.rs")),
    ("sample.rs", include_str!("sample.rs")),
    ("scan.rs", include_str!("scan.rs")),
    ("signed.rs", include_str!("signed.rs")),
    ("solve.rs", include_str!("solve.rs")),
    ("solve/joined.rs", include_str!("solve/joined.rs")),
    ("solve/lane.rs", include_str!("solve/lane.rs")),
    ("solve/sum.rs", include_str!("solve/sum.rs")),
    ("solve/zip.rs", include_str!("solve/zip.rs")),
    ("spec.rs", include_str!("spec.rs")),
    ("tell.rs", include_str!("tell.rs")),
    ("words.rs", include_str!("words.rs")),
    ("flow.rs", include_str!("../flow.rs")),
    ("contract.rs", include_str!("../contract.rs")),
];
const REST: [(&str, &str); 62] = [
    ("adopt.rs", include_str!("adopt.rs")),
    ("adopt/batches.rs", include_str!("adopt/batches.rs")),
    ("adopt/sure.rs", include_str!("adopt/sure.rs")),
    ("adopt/vector.rs", include_str!("adopt/vector.rs")),
    ("adopt/versions.rs", include_str!("adopt/versions.rs")),
    ("blocks.rs", include_str!("blocks.rs")),
    ("blocks/records.rs", include_str!("blocks/records.rs")),
    ("build.rs", include_str!("build.rs")),
    ("build/borrow.rs", include_str!("build/borrow.rs")),
    ("chain.rs", include_str!("chain.rs")),
    ("checks.rs", include_str!("checks.rs")),
    ("data.rs", include_str!("data.rs")),
    ("drive.rs", include_str!("drive.rs")),
    ("emit.rs", include_str!("emit.rs")),
    ("emit/rooms.rs", include_str!("emit/rooms.rs")),
    ("frame.rs", include_str!("frame.rs")),
    ("grow.rs", include_str!("grow.rs")),
    ("inline.rs", include_str!("inline.rs")),
    ("keep.rs", include_str!("keep.rs")),
    ("lane.rs", include_str!("lane.rs")),
    ("left.rs", include_str!("left.rs")),
    ("merge.rs", include_str!("merge.rs")),
    ("only.rs", include_str!("only.rs")),
    ("order.rs", include_str!("order.rs")),
    ("prefix.rs", include_str!("prefix.rs")),
    ("pages.rs", include_str!("pages.rs")),
    ("proof.rs", include_str!("proof.rs")),
    ("proof/array.rs", include_str!("proof/array.rs")),
    ("proof/batches.rs", include_str!("proof/batches.rs")),
    ("proof/blend.rs", include_str!("proof/blend.rs")),
    ("proof/call.rs", include_str!("proof/call.rs")),
    ("proof/crew.rs", include_str!("proof/crew.rs")),
    ("proof/fields.rs", include_str!("proof/fields.rs")),
    ("proof/foreign.rs", include_str!("proof/foreign.rs")),
    (
        "proof/foreign/sure.rs",
        include_str!("proof/foreign/sure.rs"),
    ),
    (
        "proof/foreign/vector.rs",
        include_str!("proof/foreign/vector.rs"),
    ),
    ("proof/frame.rs", include_str!("proof/frame.rs")),
    ("proof/glide.rs", include_str!("proof/glide.rs")),
    ("proof/library.rs", include_str!("proof/library.rs")),
    ("proof/local.rs", include_str!("proof/local.rs")),
    ("proof/manner.rs", include_str!("proof/manner.rs")),
    ("proof/calm.rs", include_str!("proof/calm.rs")),
    ("proof/vector.rs", include_str!("proof/vector.rs")),
    ("proof/rooms.rs", include_str!("proof/rooms.rs")),
    ("proof/split.rs", include_str!("proof/split.rs")),
    ("proof/system.rs", include_str!("proof/system.rs")),
    ("proof/turn.rs", include_str!("proof/turn.rs")),
    ("proof/wipe.rs", include_str!("proof/wipe.rs")),
    ("sieve.rs", include_str!("sieve.rs")),
    ("span.rs", include_str!("span.rs")),
    ("system.rs", include_str!("system.rs")),
    ("release.rs", include_str!("release.rs")),
    ("turn.rs", include_str!("turn.rs")),
    ("even.rs", include_str!("even.rs")),
    ("together.rs", include_str!("together.rs")),
    ("why.rs", include_str!("why.rs")),
    ("wipe.rs", include_str!("wipe.rs")),
    ("batches.thy", include_str!("../../proof/batches.thy")),
    ("foreign.thy", include_str!("../../proof/foreign.thy")),
    ("vectors.thy", include_str!("../../proof/vectors.thy")),
    ("halves.thy", include_str!("../../proof/halves.thy")),
    ("wipe.thy", include_str!("../../proof/wipe.thy")),
];
pub(super) const FRAMES: &str = "frames";

pub(super) struct Session {
    store: Store,
    salt: [u8; 32],
    whole: [u8; 32],
    again: BTreeSet<String>,
    pub reused: Mutex<BTreeSet<String>>,
    pub counts: Mutex<(usize, usize)>,
}

static SESSION: OnceLock<Session> = OnceLock::new();
static REFUSED: OnceLock<Vec<String>> = OnceLock::new();

type Source = (&'static str, &'static str);

fn salts(frames: &[String], search: &[Source], rest: &[Source]) -> ([u8; 32], [u8; 32]) {
    let digest = |mut hash: Hash, sources: &[Source]| {
        for (name, text) in sources {
            hash.field(name.as_bytes());
            hash.field(text.as_bytes());
        }
        hash.finish()
    };
    let mut first = Hash::new();
    for name in frames {
        first.field(name.as_bytes());
    }
    let salt = digest(first, search);
    let mut second = Hash::new();
    second.field(&salt);
    (salt, digest(second, rest))
}

pub fn open(folder: &Path, again: &[String]) {
    let frames = again
        .iter()
        .filter(|name| name.starts_with("spec_") || *name == FRAMES);
    let frames = REFUSED.get_or_init(|| frames.cloned().collect());
    if folder == Path::new("-") {
        return;
    }
    let mut other = frames.clone();
    other.extend(crate::switch::changed());
    let (salt, whole) = salts(&other, &SEARCH, &REST);
    let _ = SESSION.set(Session {
        store: Store::open(folder, "goals", room() / 16),
        salt,
        whole,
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

pub(super) type Answer = (usize, Option<String>);

#[derive(Default)]
pub(super) struct Memo {
    known: Mutex<HashMap<Key, Vec<u8>>>,
    spent: Mutex<HashMap<Key, usize>>,
    tired: AtomicBool,
}

impl Memo {
    pub(super) fn recall(&self, question: &Question) -> Option<Answer> {
        question.decode(self.known.lock().expect("goals").get(&question.key)?)
    }

    pub(super) fn learn(&self, question: &Question, answer: (usize, Option<&str>)) {
        if let Some(body) = question.encode(answer) {
            self.known.lock().expect("goals").insert(question.key, body);
        }
    }

    pub(super) fn spend(&self, question: &Question, purse: usize) {
        self.spent
            .lock()
            .expect("goals")
            .insert(question.key, purse);
    }

    pub(super) fn poor(&self, question: &Question, purse: usize) -> bool {
        let spent = self.spent.lock().expect("goals");
        spent.get(&question.key).is_some_and(|&n| purse <= n)
    }

    pub(super) fn tire(&self) {
        self.tired.fetch_or(true, Ordering::Relaxed);
    }

    pub(super) fn tired(&self) -> bool {
        self.tired.load(Ordering::Relaxed)
    }
}

impl Question {
    pub fn new(
        salt: &[u8],
        specs: &HashMap<String, [u8; 32]>,
        flow: &Flow,
        (known, base, goal): (&Known, &[Fact], &Claim),
        order: &[u8],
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
        if !flow.known.is_empty() {
            writeln!(text, "{:?}", flow.known).expect("text");
        }
        if !flow.sizes.is_empty() {
            writeln!(text, "{:?}", flow.sizes).expect("text");
        }
        if text.contains("clean") {
            writeln!(text, "{:?}", flow.classes).expect("text");
        }
        let mut seen = BTreeSet::new();
        parameters(&text, |_, p| seen.extend(p));
        let params = seen.into_iter().collect::<Vec<_>>();
        let mut hash = Hash::new();
        hash.field(salt);
        hash.field(order);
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

    fn encode(&self, (cost, answer): (usize, Option<&str>)) -> Option<Vec<u8>> {
        let mut out = format!("{cost} ");
        let Some(script) = answer else {
            return Some(out.into_bytes());
        };
        out.push('\u{1}');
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

    fn decode(&self, body: &[u8]) -> Option<Answer> {
        let (cost, text) = std::str::from_utf8(body).ok()?.split_once(' ')?;
        let cost = cost.parse().ok()?;
        if text.is_empty() {
            return Some((cost, None));
        }
        let text = text.strip_prefix('\u{1}')?;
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
        Some((cost, Some(out)))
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

    pub fn recall(&self, question: &Question, owner: &str) -> Option<Answer> {
        self.counts.lock().expect("goals").1 += 1;
        if self.again.contains(owner) || self.again.contains("*") {
            return None;
        }
        let found = self.store.get(&question.key);
        let found = found.or_else(|| self.store.get(&self.failed(question)));
        let answer = question.decode(&found?)?;
        self.counts.lock().expect("goals").0 += 1;
        self.reused.lock().expect("goals").insert(owner.into());
        Some(answer)
    }

    pub(super) fn learn(&self, question: &Question, answer: (usize, Option<&str>)) {
        if let Some(body) = question.encode(answer) {
            let script = answer.1.is_some_and(|s| !s.starts_with('\u{6}'));
            let key = if script {
                question.key
            } else {
                self.failed(question)
            };
            self.store.put(key, body);
        }
    }

    pub(super) fn arithmetic(&self, flow: &Flow) -> Key {
        let mut hash = Hash::new();
        hash.field(&self.salt);
        hash.field(b"arithmetic");
        hash.field(format!("{:?}", flow.nodes).as_bytes());
        hash.field(format!("{:?}", flow.free).as_bytes());
        hash.finish()[..16].try_into().expect("key")
    }

    pub(super) fn answers(&self, key: &Key) -> Option<Vec<u8>> {
        self.store.get(key).filter(|_| !self.again.contains("*"))
    }

    pub(super) fn keep(&self, key: Key, answers: Vec<u8>) {
        self.store.put(key, answers);
    }

    fn failed(&self, question: &Question) -> Key {
        let mut hash = Hash::new();
        hash.field(&question.key);
        hash.field(&self.whole);
        hash.finish()[..16].try_into().expect("key")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_source_is_in_a_key() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/flow");
        let mut found = BTreeSet::from(["flow.rs".into(), "contract.rs".into()]);
        for (name, source) in SEARCH.iter().chain(&REST) {
            if *name == "cache.rs" || !name.ends_with(".rs") {
                continue;
            }
            for path in source.split('"').filter(|s| s.ends_with(".thy")) {
                let file = path.rsplit('/').next().unwrap();
                found.insert(file.to_owned());
            }
        }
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
        let known = SEARCH
            .iter()
            .chain(&REST)
            .map(|s| s.0.to_string())
            .collect();
        assert_eq!(found, known);
    }

    fn own(text: &str) -> &str {
        text.split("#[cfg(test)]").next().unwrap()
    }

    fn words(text: &str) -> impl Iterator<Item = (&str, &str)> {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        text.split(move |c| !word(c))
            .filter(|w| !w.is_empty())
            .map(move |w| {
                let at = w.as_ptr() as usize - text.as_ptr() as usize;
                (&text[..at], w)
            })
    }

    fn functions(text: &str) -> BTreeSet<&str> {
        let named = words(own(text)).filter(|(before, _)| before.ends_with("fn "));
        named.map(|(_, name)| name).collect()
    }

    #[test]
    fn the_search_uses_only_files_of_its_key() {
        let foreign = [
            "all", "bytes", "entry", "field", "first", "insert", "lines", "push", "put", "repeat",
            "values",
        ];
        let ours = SEARCH.iter().flat_map(|s| functions(s.1));
        let ours = ours.collect::<BTreeSet<_>>();
        for (left, text) in REST {
            let theirs = functions(text);
            let module = left.split(['/', '.']).next().unwrap();
            let from = format!("use {module}::");
            let lines = include_str!("../flow.rs").lines();
            let handed = lines.filter_map(|line| line.split_once(&from));
            let handed = handed
                .flat_map(|(_, names)| words(names))
                .map(|(_, name)| name);
            let handed = handed.collect::<BTreeSet<_>>();
            for (name, search) in SEARCH {
                if name == "contract.rs" {
                    assert!(!search.contains("flow"));
                    continue;
                }
                let search = own(search);
                for (before, word) in words(search) {
                    let after = &search[before.len() + word.len()..];
                    let line = before.rsplit('\n').next().unwrap();
                    let path = word == module && after.starts_with("::");
                    let known = name == "flow.rs" && line.contains("use ");
                    let field = line.strip_prefix("    ").and_then(|l| l.split_once(": "));
                    let field = field.filter(|f| name == "flow.rs" && !f.1.contains(['(', '=']));
                    let field = field.map(|f| f.0.trim_start_matches("pub "));
                    let field = field.filter(|f| words(f).count() == 1);
                    if let Some(field) = field.filter(|&f| path && !known && f != "files") {
                        let read = format!(".{field}");
                        let mut others = SEARCH
                            .iter()
                            .filter(|s| !["flow.rs", "contract.rs"].contains(&s.0));
                        let reader = others.find(|s| own(s.1).contains(&read)).map(|s| s.0);
                        assert!(reader.is_none(), "{reader:?} reads {field} of {left}");
                    }
                    let fine = !path || known || field.is_some();
                    assert!(fine, "{name} uses {left}: {line}{word}");
                    let call = before.ends_with(['.', ':']) && after.starts_with('(');
                    let call = call && theirs.contains(word) && !ours.contains(word);
                    let own = ["flow.", "self.", "Flow::"]
                        .iter()
                        .any(|x| before.ends_with(x));
                    let call = call && (own || !foreign.contains(&word));
                    assert!(!call, "{name} calls {word} of {left}");
                    let statement = before.rsplit(';').next().unwrap().trim_start();
                    let named = |from: &str| {
                        before.ends_with(from) || statement.starts_with(&format!("use {from}{{"))
                    };
                    let taken = named("super::") || named("crate::flow::");
                    let named = taken && handed.contains(word);
                    assert!(!named, "{name} names {word} of {left}");
                }
            }
        }
    }

    #[test]
    fn no_rule_stands_twice() {
        let folder = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("proof");
        let files = std::fs::read_dir(folder)
            .unwrap()
            .map(|f| f.unwrap().path());
        let files = files.filter(|f| f.extension().is_some_and(|e| e == "thy"));
        let texts = files.map(|f| std::fs::read_to_string(f).unwrap());
        let texts = texts.chain([
            include_str!("signed.rs").into(),
            include_str!("proof.rs").into(),
        ]);
        let mut seen = std::collections::BTreeSet::new();
        for (k, text) in texts.enumerate() {
            let rows = text.lines().filter_map(|l| l.strip_prefix("theorem "));
            let names = rows
                .filter_map(|l| l.split_once(':'))
                .map(|l| l.0.to_string());
            for name in names
                .filter(|n| !n.contains('{'))
                .collect::<std::collections::BTreeSet<_>>()
            {
                assert!(
                    seen.insert(name.clone()),
                    "{name} stands twice, also in text {k}"
                );
            }
        }
    }

    #[test]
    fn only_found_scripts_outlive_a_change_of_the_rest() {
        let path = std::env::temp_dir().join(format!("pel-goals-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        let session = |frames: &[String], search, rest| {
            let (salt, whole) = salts(frames, &[("solve.rs", search)], &[("emit.rs", rest)]);
            Session {
                store: Store::open(&path, "goals", 1 << 20),
                salt,
                whole,
                again: BTreeSet::new(),
                reused: Mutex::default(),
                counts: Mutex::default(),
            }
        };
        let ask = |s: &Session, name: &str| {
            let mut hash = Hash::new();
            hash.field(s.salt());
            hash.field(name.as_bytes());
            Question {
                key: hash.finish()[..16].try_into().unwrap(),
                params: vec![],
                next: 0,
            }
        };
        let first = session(&[], "a", "b");
        first.learn(&ask(&first, "found"), (7, Some("arith")));
        first.learn(&ask(&first, "failed"), (8, None));
        first.learn(&ask(&first, "stopped"), (9, Some("\u{6}")));
        first.store.save().unwrap();
        let recall = |frames: &[String], search, rest| {
            let s = session(frames, search, rest);
            ["found", "failed", "stopped"].map(|name| s.recall(&ask(&s, name), "f"))
        };
        let found = Some((7, Some("arith".to_string())));
        let stopped = Some((9, Some("\u{6}".to_string())));
        let failed = Some((8, None));
        assert_eq!(recall(&[], "a", "b"), [found.clone(), failed, stopped]);
        assert_eq!(recall(&[], "a", "c"), [found, None, None]);
        assert_eq!(recall(&[], "c", "b"), [None, None, None]);
        assert_eq!(
            recall(&["spec_f_same".into()], "a", "b"),
            [None, None, None]
        );
        std::fs::remove_dir_all(path).unwrap();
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
            .encode((5, Some("have x \"v3 < v7\"; !v9. v9 vf v7x")))
            .unwrap();
        let found = right.decode(&body).unwrap();
        assert_eq!(found.0, 5);
        assert_eq!(found.1.unwrap(), "have x \"v4 < v12\"; !v20. v20 vf v7x");
        assert_eq!(left.encode((5, Some("v5"))), None);
        assert_eq!(
            right.decode(&left.encode((6, None)).unwrap()),
            Some((6, None))
        );
        assert_eq!(right.decode(b"5 \x01\x019\x02"), None);
    }
}
