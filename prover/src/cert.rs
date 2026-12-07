use crate::tactic::Goal;
use crate::Res;
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Pick(u8),
    Used(Vec<String>),
}

struct Frame {
    tape: Vec<Entry>,
    pos: usize,
    replay: bool,
}

#[derive(Default)]
struct Store {
    loaded: bool,
    old: BTreeMap<String, Vec<Entry>>,
    new: BTreeMap<String, Vec<Entry>>,
}

thread_local! {
    static FRAMES: RefCell<Vec<Frame>> = const { RefCell::new(vec![]) };
    static STORE: RefCell<Store> = RefCell::new(Store::default());
}

pub const SEARCH: [&str; 8] = ["auto", "close", "arith", "decide", "meson", "by", "taut", "direct"];

fn path() -> Option<String> {
    std::env::var("PEL_LABEL_CERT").ok()
}

fn parse(text: &str) -> BTreeMap<String, Vec<Entry>> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let mut words = line.split(' ');
        let Some(key) = words.next().filter(|k| !k.is_empty()) else { continue };
        let mut tape = vec![];
        let mut ok = true;
        for w in words {
            match w {
                "0" => tape.push(Entry::Pick(0)),
                "1" => tape.push(Entry::Pick(1)),
                _ => match w.strip_prefix("u:") {
                    Some("") => tape.push(Entry::Used(vec![])),
                    Some(l) => tape.push(Entry::Used(l.split(',').map(String::from).collect())),
                    None => ok = false,
                },
            }
        }
        if ok {
            out.insert(key.to_string(), tape);
        }
    }
    out
}

fn line(key: &str, tape: &[Entry]) -> String {
    let mut out = key.to_string();
    for e in tape {
        out += &match e {
            Entry::Pick(d) => format!(" {d}"),
            Entry::Used(l) => format!(" u:{}", l.join(",")),
        };
    }
    out
}

pub fn key(label: &str, script: &str) -> String {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in script.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{label}:{h:016x}")
}

pub fn on() -> bool {
    path().is_some()
}

pub fn find(key: &str) -> Option<Vec<Entry>> {
    let file = path()?;
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        if !s.loaded {
            s.loaded = true;
            s.old = parse(&std::fs::read_to_string(&file).unwrap_or_default());
        }
        s.new.get(key).or_else(|| s.old.get(key)).cloned()
    })
}

pub fn keep(key: &str, tape: Vec<Entry>) {
    let Some(file) = path() else { return };
    if tape.iter().any(|e| matches!(e, Entry::Used(l) if l.iter().any(|n| n.is_empty() || n.contains([' ', ',', '\n'])))) {
        return;
    }
    let text = STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.new.insert(key.to_string(), tape);
        let mut all = s.old.clone();
        all.extend(s.new.iter().map(|(k, v)| (k.clone(), v.clone())));
        all.iter().map(|(k, v)| line(k, v) + "\n").collect::<String>()
    });
    let run: String = STORE.with(|s| s.borrow().new.iter().map(|(k, v)| line(k, v) + "\n").collect());
    let tmp = format!("{file}.tmp");
    if std::fs::write(&tmp, text).is_ok() {
        let _ = std::fs::rename(&tmp, &file);
    }
    let _ = std::fs::write(format!("{file}.run"), run);
}

pub fn enter(tape: Option<Vec<Entry>>) {
    FRAMES.with(|f| {
        f.borrow_mut().push(match tape {
            Some(t) => Frame { tape: t, pos: 0, replay: true },
            None => Frame { tape: vec![], pos: 0, replay: false },
        })
    });
}

pub fn leave() -> Vec<Entry> {
    FRAMES.with(|f| f.borrow_mut().pop()).map(|f| f.tape).unwrap_or_default()
}

pub fn mark() -> usize {
    FRAMES.with(|f| f.borrow().last().map_or(0, |f| f.pos))
}

pub fn reset(m: usize) {
    FRAMES.with(|f| {
        if let Some(f) = f.borrow_mut().last_mut() {
            f.pos = m;
            if !f.replay {
                f.tape.truncate(m);
            }
        }
    });
}

fn next() -> Res<Option<Entry>> {
    FRAMES.with(|f| {
        let mut f = f.borrow_mut();
        let Some(f) = f.last_mut().filter(|f| f.replay) else { return Ok(None) };
        let e = f.tape.get(f.pos).cloned().ok_or("certificate: the tape ends here")?;
        f.pos += 1;
        Ok(Some(e))
    })
}

fn push(e: Entry) {
    FRAMES.with(|f| {
        if let Some(f) = f.borrow_mut().last_mut().filter(|f| !f.replay) {
            f.tape.push(e);
            f.pos += 1;
        }
    });
}

pub fn pick() -> Res<Option<u8>> {
    match next()? {
        None => Ok(None),
        Some(Entry::Pick(d)) => Ok(Some(d)),
        Some(_) => Err("certificate: a choice was expected here".into()),
    }
}

pub fn took(d: u8) {
    push(Entry::Pick(d));
}

pub fn used() -> Res<Option<Vec<String>>> {
    match next()? {
        None => Ok(None),
        Some(Entry::Used(l)) => Ok(Some(l)),
        Some(_) => Err("certificate: the facts of a search were expected here".into()),
    }
}

pub fn found(g: &Goal, th: &Thm) {
    let hyps = th.hyps();
    let mut names: Vec<String> = g.asms.iter().filter(|(_, t)| hyps.contains(t)).map(|(n, _)| n.clone()).collect();
    names.dedup();
    push(Entry::Used(names));
}
