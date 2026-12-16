mod choices;

pub use choices::Choices;
pub(crate) use choices::block;
use crate::tactic::Goal;
use crate::Res;
use pel_hol::term::{Kind, Name, Term};
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Pick(u8),
    Used(Vec<String>),
    Fails,
}

struct Frame {
    tape: Vec<Entry>,
    pos: usize,
    replay: bool,
}

#[derive(Default)]
struct Store {
    loaded: bool,
    context: Option<String>,
    old: BTreeMap<String, Vec<Entry>>,
    new: BTreeMap<String, Vec<Entry>>,
    shapes: BTreeMap<String, Shape>,
    wrote: Option<std::time::Instant>,
    dirty: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Shape {
    concl: u64,
    pattern: Option<u64>,
    hyps: Vec<u64>,
}

thread_local! {
    static DRIVER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SKIPPED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SETTING: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static FRAMES: RefCell<Vec<Frame>> = const { RefCell::new(vec![]) };
    static STORE: RefCell<Store> = RefCell::new(Store::default());
}

pub const SEARCH: [&str; 8] = ["auto", "close", "arith", "decide", "meson", "by", "taut", "direct"];

fn path() -> Option<String> {
    crate::request::var("PEL_LABEL_CERT").ok()
}

fn shapes(text: &str) -> BTreeMap<String, Shape> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let mut words = line.split(' ');
        let (Some(key), Some(concl), hyps) = (words.next().and_then(|k| k.strip_prefix('@')), words.next(), words.next().unwrap_or_default()) else { continue };
        let num = |w: &str| u64::from_str_radix(w, 16).ok();
        let (Some(concl), Some(hyps)) = (num(concl), hyps.split(',').filter(|w| !w.is_empty()).map(num).collect::<Option<Vec<u64>>>()) else { continue };
        let pattern = words.next().and_then(|s| s.strip_prefix('p')).and_then(num);
        out.insert(key.to_string(), Shape { concl, pattern, hyps });
    }
    out
}

fn parse(text: &str) -> BTreeMap<String, Vec<Entry>> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|l| !l.starts_with('@')) {
        let mut words = line.split(' ');
        let Some(key) = words.next().filter(|k| !k.is_empty()) else { continue };
        let mut tape = vec![];
        let mut ok = true;
        for w in words {
            match w {
                "0" => tape.push(Entry::Pick(0)),
                "1" => tape.push(Entry::Pick(1)),
                "x" => tape.push(Entry::Fails),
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
            Entry::Fails => " x".to_string(),
        };
    }
    out
}

pub fn script_hash(script: &str) -> u64 {
    script.bytes().fold(0xcbf29ce484222327, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}

pub fn key(label: &str, script: &str) -> String {
    format!("{label}:{:016x}", script_hash(script))
}

pub fn set(libraries: &[(&String, String)]) {
    use std::hash::{Hash, Hasher};
    let mut h = std::hash::DefaultHasher::new();
    for (_, text) in libraries.iter().filter(|_| on()) {
        text.hash(&mut h);
    }
    SETTING.with(|s| s.set(h.finish()));
}

pub fn setting() -> String {
    format!("{:016x}", SETTING.with(|s| s.get()))
}

pub fn on() -> bool {
    path().is_some()
}

pub(crate) fn bind(id: [u8; 32]) {
    choices::bind(id);
    STORE.with_borrow_mut(|s| s.context = Some(format!("@context={}", pel_digest::hex(&id))));
}

fn loaded(s: &mut Store, file: &str) {
    if !s.loaded {
        s.loaded = true;
        if std::env::var("PEL_FRESH").is_ok_and(|v| v == "1") {
            return;
        }
        let text = std::fs::read_to_string(file).unwrap_or_default();
        if s.context.as_ref().is_some_and(|c| text.lines().next() != Some(c)) {
            return;
        }
        s.old = parse(&text);
        s.shapes = shapes(&text);
    }
}

pub fn find(key: &str) -> Option<Vec<Entry>> {
    let file = path()?;
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        loaded(&mut s, &file);
        s.new.get(key).or_else(|| s.old.get(key)).cloned()
    })
}

fn common(a: &[u64], b: &[u64]) -> usize {
    let (mut i, mut j, mut n) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                n += 1;
                i += 1;
                j += 1;
            }
        }
    }
    n
}

fn closest<'a>(key: &str, shape: &Shape, saved: &'a BTreeMap<String, Shape>) -> Option<&'a String> {
    let script = key.rsplit_once(':')?.1;
    let mut best: Option<(bool, usize, usize, &String)> = None;
    for (k, sh) in saved {
        let exact = sh.concl == shape.concl;
        if !exact && (sh.pattern.is_none() || sh.pattern != shape.pattern) {
            continue;
        }
        if k == key || k.rsplit_once(':').map(|x| x.1) != Some(script) {
            continue;
        }
        let n = common(&sh.hyps, &shape.hyps);
        let all = sh.hyps.len() + shape.hyps.len() - n;
        let enough = if exact { 2 * n >= all } else { n > 0 && 4 * n >= 3 * all };
        if !enough {
            continue;
        }
        if best.is_none_or(|b| (exact && !b.0) || (exact == b.0 && n * b.2 > b.1 * all)) {
            best = Some((exact, n, all.max(1), k));
        }
    }
    best.map(|b| b.3)
}

pub fn near(key: &str, shape: &Shape) -> Option<Vec<Entry>> {
    let file = path()?;
    STORE.with(|s| {
        let mut s = s.borrow_mut();
        loaded(&mut s, &file);
        let k = closest(key, shape, &s.shapes)?;
        s.new.get(k).or_else(|| s.old.get(k)).cloned()
    })
}

pub(crate) struct Route {
    key: String,
    shape: Shape,
}

impl Route {
    pub(crate) fn active() -> bool {
        DRIVER.with(|d| d.get())
            && FRAMES.with_borrow(|stack| stack.len() > 1 && stack.last().is_some_and(|f| !f.replay))
            && crate::request::var("PEL_CERT_TOP").as_deref() != Ok("off")
            && crate::request::var("PEL_LABEL_GIVEN").is_err()
            && std::env::var("PEL_FRESH").as_deref() != Ok("1")
            && !crate::labels::giving()
            && crate::quick::focus().is_none()
            && on()
    }

    pub(crate) fn new(g: &Goal, post: &Term, name: &str) -> Self {
        let goal = Goal { asms: g.asms.clone(), concl: post.clone() };
        let (id, shape) = label_key(&goal, script_hash(&format!("route {name}")));
        Self { key: format!("r{id}"), shape }
    }

    pub(crate) fn prefer(&self) -> bool {
        let choice = find(&self.key).or_else(|| near(&self.key, &self.shape));
        if choice.as_deref() == Some(&[Entry::Pick(1)]) {
            SKIPPED.with(|s| s.set(true));
            crate::stats::count("reused search route");
            return true;
        }
        false
    }

    pub(crate) fn remember(&self) {
        keep_shaped(&self.key, vec![Entry::Pick(1)], Some(&self.shape));
    }
}

pub fn keep(key: &str, tape: Vec<Entry>) {
    keep_shaped(key, tape, None)
}

pub fn keep_shaped(key: &str, tape: Vec<Entry>, shape: Option<&Shape>) {
    if tape.iter().any(|e| matches!(e, Entry::Used(l) if l.iter().any(|n| n.is_empty() || n.contains([' ', ',', '\n'])))) {
        return;
    }
    let wait = STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.dirty = true;
        s.new.insert(key.to_string(), tape);
        if let Some(sh) = shape {
            s.shapes.insert(key.to_string(), sh.clone());
        }
        s.wrote.is_some_and(|w| w.elapsed().as_millis() < 500)
    });
    if !wait && !crate::request::compact_labels() {
        flush();
    }
}

pub fn finish(success: bool) {
    if !crate::request::compact_labels() {
        return flush();
    }
    if success && STORE.with_borrow(|s| s.context.is_some()) {
        flush();
    }
    STORE.take();
}

fn flush() {
    let Some(file) = path().filter(|_| STORE.with(|s| s.borrow().dirty)) else { return };
    let (text, run) = STORE.with(|s| {
        let mut s = s.borrow_mut();
        s.dirty = false;
        s.wrote = Some(std::time::Instant::now());
        let room = 4 * s.new.len().max(64);
        let mut all: BTreeMap<String, Vec<Entry>> = s.old.iter().filter(|(k, _)| !s.new.contains_key(*k)).take(room).map(|(k, v)| (k.clone(), v.clone())).collect();
        all.extend(s.new.iter().map(|(k, v)| (k.clone(), v.clone())));
        let shaped = |m: &BTreeMap<String, Vec<Entry>>| {
            let mut text = String::new();
            if let Some(context) = &s.context {
                text.push_str(context);
                text.push('\n');
            }
            for (k, v) in m {
                text.push_str(&line(k, v));
                text.push('\n');
            }
            for (k, sh) in s.shapes.iter().filter(|(k, _)| m.contains_key(*k)) {
                let pattern = sh.pattern.map_or_else(String::new, |n| format!(" p{n:x}"));
                text += &format!("@{k} {:x} {}{pattern}\n", sh.concl, sh.hyps.iter().map(|h| format!("{h:x}")).collect::<Vec<_>>().join(","));
            }
            text
        };
        (shaped(&all), shaped(&s.new))
    });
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

pub(crate) fn replaying() -> bool {
    FRAMES.with_borrow(|stack| stack.iter().any(|f| f.replay))
}

pub fn leave() -> Vec<Entry> {
    FRAMES.with(|f| f.borrow_mut().pop()).map(|f| f.tape).unwrap_or_default()
}

pub fn driver(on: bool) {
    DRIVER.with(|d| d.set(on));
}

pub(crate) fn used_hint() {
    SKIPPED.set(true);
}

pub fn skipped() -> bool {
    SKIPPED.with(|s| s.get())
}

pub(crate) fn asides() -> bool {
    DRIVER.with(|d| d.get()) && FRAMES.with(|f| f.borrow().len() == 1)
}

fn skips() -> bool {
    thread_local! {
        static SKIPS: bool = crate::request::var("PEL_CERT_TOP").map_or(true, |v| v != "off") && std::env::var("PEL_FAST").is_err();
    }
    SKIPS.with(|s| *s)
}

type Slots = (u64, Vec<Name>);

fn slots(t: &Term) -> Rc<Slots> {
    fn slot(n: Name, names: &mut Vec<Name>) -> u64 {
        let i = names.iter().position(|x| *x == n).unwrap_or_else(|| {
            names.push(n);
            names.len() - 1
        });
        mix(8, i as u64)
    }
    fn walk(t: &Term, names: &mut Vec<Name>) -> u64 {
        match t.kind() {
            Kind::App(_, n) if address(t) => {
                let at = crate::arith::dest_numeral(n).unwrap_or(0);
                slot(format!("+{at}").into(), names)
            }
            Kind::Var(n) if n.bytes().any(|b| b.is_ascii_digit()) => {
                let h = slot(n.clone(), names);
                mix(h, text_hash(n))
            }
            Kind::Var(n) => mix(1, text_hash(n)),
            Kind::Const(n) => mix(2, crate::labels::fnv(n)),
            Kind::Bound(i) => mix(3, *i as u64),
            Kind::App(f, x) => {
                let f = walk(f, names);
                mix(mix(4, f), walk(x, names))
            }
            Kind::Abs(_, b) => mix(5, walk(b, names)),
        }
    }
    if let Some(s) = KNOWN.with(|k| k.borrow().get(t).cloned()) {
        return s;
    }
    let mut names = vec![];
    let h = walk(t, &mut names);
    let s = Rc::new((h, names));
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        if k.len() > 50_000 {
            k.clear();
        }
        k.insert(t.clone(), s.clone());
    });
    s
}

#[derive(Default)]
struct SlotPrefix {
    seen: pel_hol::term::FxMap<Name, u64>,
    names: Vec<Name>,
    rows: Vec<(Term, u64, usize)>,
}

impl SlotPrefix {
    fn signature(&mut self, g: &Goal) -> u64 {
        let keep = self.rows.iter().zip(&g.asms).take_while(|((prior, ..), (_, t))| prior == t).count();
        self.rows.truncate(keep);
        let (mut h, count) = self.rows.last().map_or((11, 0), |(_, h, n)| (*h, *n));
        for name in self.names.drain(count..) {
            self.seen.remove(&name);
        }
        for t in g.asms[keep..].iter().map(|a| &a.1).chain([&g.concl]) {
            let s = slots(t);
            h = mix(h, s.0);
            for n in &s.1 {
                let next = self.names.len() as u64;
                let slot = self.seen.entry(n.clone()).or_insert_with(|| {
                    self.names.push(n.clone());
                    next
                });
                h = mix(h, *slot);
            }
            self.rows.push((t.clone(), h, self.names.len()));
        }
        self.rows.pop();
        if self.rows.len() > 4096 || self.names.len() > 16_384 {
            *self = Self::default();
        }
        h
    }
}

fn same_key(g: &Goal, script: &str) -> String {
    let h = SLOT_PREFIX.with_borrow_mut(|prefix| prefix.signature(g));
    key(&format!("s{h:016x}"), script)
}

pub fn aside(g: &Goal, script: &str, run: &mut dyn FnMut() -> Res<Thm>) -> Res<Thm> {
    if !on() || !asides() {
        return run();
    }
    let k = same_key(g, script);
    if crate::fragments::failed(&k) {
        used_hint();
        crate::stats::count("reused failed alternative");
        return Err("this way failed on a previous goal".into());
    }
    let known = find(&k);
    if known.as_deref() == Some(&[Entry::Fails]) {
        if skips() {
            SKIPPED.with(|s| s.set(true));
            crate::stats::count("cert skip");
            keep(&k, vec![Entry::Fails]);
            return Err("this way failed before on the same goal".into());
        }
    } else if let Some(tape) = known {
        enter(Some(tape.clone()));
        let got = run();
        leave();
        if got.is_ok() {
            crate::stats::count("cert aside");
            keep(&k, tape);
            return got;
        }
    }
    let was = crate::auto::late();
    let start = crate::auto::work();
    let fresh = crate::derive::counter();
    enter(None);
    let got = run();
    let tape = leave();
    if got.is_err() && !was && !crate::auto::late() {
        crate::fragments::remember_failure(&k, crate::auto::work() - start, crate::derive::counter() - fresh);
    }
    if crate::auto::work() - start >= 2_048 {
        match &got {
            Ok(_) => keep(&k, tape),
            Err(_) if !was && !crate::auto::late() => keep(&k, vec![Entry::Fails]),
            Err(_) => {}
        }
    }
    got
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

fn mix(a: u64, b: u64) -> u64 {
    (a.rotate_left(5) ^ b).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95)
}

fn text_hash(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    let mut digit = false;
    for b in s.bytes() {
        if b.is_ascii_digit() {
            if digit {
                continue;
            }
            digit = true;
            h ^= b'?' as u64;
        } else {
            digit = false;
            h ^= b as u64;
        }
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn address(t: &Term) -> bool {
    let Kind::App(f, n) = t.kind() else { return false };
    let Kind::App(plus, q) = f.kind() else { return false };
    matches!(plus.kind(), Kind::Const(p) if &**p == "+") && matches!(q.kind(), Kind::Var(v) if &**v == "q") && crate::arith::dest_numeral(n).is_some()
}

thread_local! {
    static NORM: RefCell<pel_hol::term::FxMap<Term, (u64, u64)>> = RefCell::new(Default::default());
    static KNOWN: RefCell<pel_hol::term::FxMap<Term, Rc<Slots>>> = RefCell::new(Default::default());
    static SLOT_PREFIX: RefCell<SlotPrefix> = RefCell::new(Default::default());
}

pub fn forget() {
    NORM.with(|m| *m.borrow_mut() = Default::default());
    KNOWN.with(|m| *m.borrow_mut() = Default::default());
    SLOT_PREFIX.set(SlotPrefix::default());
}

pub fn norm(t: &Term) -> u64 {
    hashes(t).0
}

pub(crate) fn pattern(t: &Term) -> u64 {
    hashes(t).1
}

fn hashes(t: &Term) -> (u64, u64) {
    if let Some(h) = NORM.with(|m| m.borrow().get(t).copied()) {
        return h;
    }
    let both = |x| (x, x);
    let h = match t.kind() {
        _ if address(t) => both(mix(9, 0)),
        Kind::Var(n) => both(mix(1, text_hash(n))),
        Kind::Const(n) => both(mix(2, text_hash(n))),
        Kind::Bound(i) => both(mix(3, *i as u64)),
        Kind::App(f, x) => {
            let a = hashes(f);
            let b = hashes(x);
            let pattern = if crate::arith::dest_numeral(t).is_some() {
                mix(10, 0)
            } else {
                mix(mix(4, a.1), b.1)
            };
            (mix(mix(4, a.0), b.0), pattern)
        }
        Kind::Abs(_, b) => {
            let body = hashes(b);
            (mix(5, body.0), mix(5, body.1))
        }
    };
    NORM.with(|m| {
        let mut m = m.borrow_mut();
        if m.len() > 200_000 {
            m.clear();
        }
        m.insert(t.clone(), h);
    });
    h
}

pub fn content(t: &Term) -> String {
    format!("#{:016x}", norm(t))
}

pub fn keeps(keep: &[String], name: &str, t: &Term) -> bool {
    keep.iter().any(|k| k == name) || keep.iter().any(|k| k.starts_with('#')) && keep.contains(&content(t))
}

pub fn label_key(g: &Goal, script: u64) -> (String, Shape) {
    let mut hyps: Vec<u64> = g.asms.iter().map(|(_, t)| norm(t)).collect();
    hyps.sort();
    let (concl, pattern) = hashes(&g.concl);
    let whole = hyps.iter().fold(mix(7, concl), |h, x| mix(h, *x));
    (format!("n{whole:016x}:{script:016x}"), Shape { concl, pattern: (pattern != concl).then_some(pattern), hyps })
}

pub fn narrow(g: &Goal, keep: &[String], named: &[String]) -> Goal {
    let ids: Vec<u64> = keep.iter().filter_map(|k| u64::from_str_radix(k.strip_prefix('#')?, 16).ok()).collect();
    Goal { asms: g.asms.iter().filter(|(n, t)| ids.contains(&norm(t)) || named.iter().any(|key| key == n)).cloned().collect(), concl: g.concl.clone() }
}

pub fn rewrote(g: &Goal, full: &mut dyn FnMut(&Goal) -> Res<Thm>, named: &[String]) -> Res<Thm> {
    match next()? {
        Some(Entry::Fails) => Err("this rewrite failed before".into()),
        Some(Entry::Used(keep)) => full(&narrow(g, &keep, named)).or_else(|_| full(g)),
        Some(_) => Err("certificate: the facts of a rewrite were expected here".into()),
        None => {
            let got = full(g);
            match &got {
                Ok(th) => found(g, th),
                Err(_) => push(Entry::Fails),
            }
            got
        }
    }
}

pub fn found(g: &Goal, th: &Thm) {
    let hyps = th.hyps();
    let mut names: Vec<String> = g.asms.iter().filter(|(_, t)| hyps.contains(t)).map(|(_, t)| content(t)).collect();
    names.sort();
    names.dedup();
    push(Entry::Used(names));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_search_publishes_only_after_a_successful_bound_request() {
        use std::fs;
        use std::time::{SystemTime, UNIX_EPOCH};
        let time = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("pel-compact-{time}-{}", std::process::id()));
        let file = path.to_str().unwrap();
        let recent = path.with_extension("run");
        fs::write(&path, "stable").unwrap();
        let request = |context: Option<[u8; 32]>, success| {
            crate::request::begin([
                ("PEL_LABEL_COMPACT".into(), Some("1".into())),
                ("PEL_LABEL_CERT".into(), Some(file.into())),
            ].into());
            if let Some(id) = context {
                bind(id);
            }
            keep("key", vec![Entry::Pick(1)]);
            assert_eq!(fs::read_to_string(&path).unwrap(), "stable");
            assert!(!recent.exists());
            finish(success);
            crate::request::finish();
            assert!(!STORE.with_borrow(|s| s.dirty));
        };
        request(Some([1; 32]), false);
        request(None, false);
        request(None, true);
        request(Some([2; 32]), true);
        let result = fs::read_to_string(&path).unwrap();
        assert_eq!(fs::read_to_string(&recent).unwrap(), result);
        assert!(result.starts_with(&format!("@context={}\n", pel_digest::hex(&[2; 32]))));
        assert_eq!(parse(&result)["key"], vec![Entry::Pick(1)]);
        fs::remove_file(path).unwrap();
        fs::remove_file(recent).unwrap();
    }

    #[test]
    fn replaying_covers_every_frame_inside_a_replayed_tape() {
        assert!(!replaying());
        enter(Some(vec![Entry::Pick(0)]));
        enter(None);
        assert!(replaying());
        leave();
        assert!(replaying());
        leave();
        enter(None);
        assert!(!replaying());
        leave();
    }

    #[test]
    fn recorded_search_requires_the_same_interface_context() {
        use std::fs;
        use std::time::{SystemTime, UNIX_EPOCH};
        let time = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("pel-advice-{time}-{}", std::process::id()));
        let file = path.to_str().unwrap();
        for (header, accept) in [("", false), ("@context=bb\n", false), ("@context=aa\n", true)] {
            fs::write(file, format!("{header}key 0 x\n@key 01 02,03 p04\n")).unwrap();
            let mut s = Store { context: Some("@context=aa".into()), ..Default::default() };
            loaded(&mut s, file);
            assert_eq!(s.old.contains_key("key"), accept);
            assert_eq!(s.shapes.contains_key("key"), accept);
            assert!(!s.old.contains_key("@context=aa"));
        }
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn signatures_match_fresh_slot_numbering_after_edits() -> Res<()> {
        use crate::syntax::term;
        let original = |g: &Goal| {
            let mut seen: pel_hol::term::FxMap<Name, u64> = Default::default();
            let mut h = 11;
            for t in g.asms.iter().map(|a| &a.1).chain([&g.concl]) {
                let s = slots(t);
                h = mix(h, s.0);
                for n in &s.1 {
                    let next = seen.len() as u64;
                    h = mix(h, *seen.entry(n.clone()).or_insert(next));
                }
            }
            h
        };
        let terms = ["p1 /\\ p2", "p1 /\\ p1", "p3 /\\ p1", "p4 /\\ p2", "p2 ==> p3"]
            .map(|s| term(s).unwrap());
        let mut prefix = SlotPrefix::default();
        let mut g = Goal { asms: Default::default(), concl: terms[0].clone() };
        for i in 0..80 {
            for t in &terms {
                g.concl = t.clone();
                assert_eq!(prefix.signature(&g), original(&g));
            }
            if i % 9 == 7 {
                let at = g.asms.len() / 2;
                g.asms.truncate(at);
            } else {
                g.asms.push((format!("h{i}"), terms[i % terms.len()].clone()));
            }
            if i % 4 == 0 {
                g.asms.reverse();
            }
            if i % 6 == 0 {
                g.asms[0].0 = format!("{}z", g.asms[0].0).into();
            }
            assert_eq!(prefix.signature(&g), original(&g));
            assert_eq!(same_key(&g, "tactic"), key(&format!("s{:016x}", original(&g)), "tactic"));
        }
        forget();
        SLOT_PREFIX.with_borrow(|p| assert!(p.rows.is_empty() && p.names.is_empty() && p.seen.is_empty()));
        Ok(())
    }

    #[test]
    fn numeric_hints_preserve_the_primary_fingerprint() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        for text in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
            script.load(text)?;
        }
        script.load("define BIT0 n = n + n;\ndefine BIT1 n = SUC (n + n);")?;
        let term = |n| -> Res<Term> {
            let x = crate::arith::mk_numeral(n)?;
            Term::eq(&x, &crate::arith::mk_numeral(0)?)
        };
        let one = hashes(&term(1)?);
        assert_ne!(one.1, hashes(&term(0)?).1);
        for n in [2, 8, 255, 256, 1 << 63, u128::MAX] {
            let x = term(n)?;
            let shape = hashes(&x);
            assert_ne!(one.0, shape.0);
            assert_eq!(one.1, shape.1);
            assert_eq!(shape.0, norm(&x));
            assert_ne!(shape.1, hashes(&crate::derive::unary("~", &x)?).1);
        }
        forget();
        assert_eq!(hashes(&term(1)?), one);
        Ok(())
    }

    #[test]
    fn approximate_hints_need_a_matching_script_pattern_and_context() {
        let input = shapes("@a:1 3 1,2,3,4 p5\n@b:1 4 1,2,3 p5\n@c:2 4 1,2,3,4 p5\n@d:1 4 1,2,3,4\n");
        let only = BTreeMap::from([("b:1".to_string(), input["b:1"].clone())]);
        let mut target = input["a:1"].clone();
        assert_eq!(closest("n:1", &target, &only), only.keys().next());
        assert_eq!(closest("n:2", &target, &only), None);
        target.hyps.push(5);
        assert_eq!(closest("n:1", &target, &only), None);
        target.hyps.pop();
        target.pattern = Some(4);
        assert_eq!(closest("n:1", &target, &only), None);
        target.pattern = None;
        assert_eq!(closest("n:1", &target, &only), None);
        assert_eq!(closest("a:1", &input["a:1"], &input).unwrap(), "b:1");
        assert_eq!(closest("n:1", &input["a:1"], &input).unwrap(), "a:1");
        assert!(input["d:1"].pattern.is_none());
    }
}
