use super::alone::{Asked, Lean, Reach};
use super::solve::Known;
use super::{plain, Claim, Fact, Flow, Names};
use pel_digest::store::{room, Key, Store};
use pel_digest::Hash;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

const SEARCH: &[(&str, &str)] = &[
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
    ("linear/quotients.rs", include_str!("linear/quotients.rs")),
    ("linear/trial.rs", include_str!("linear/trial.rs")),
    ("parts.rs", include_str!("parts.rs")),
    ("ring.rs", include_str!("ring.rs")),
    ("rounds.rs", include_str!("rounds.rs")),
    ("sample.rs", include_str!("sample.rs")),
    ("scan.rs", include_str!("scan.rs")),
    ("signed.rs", include_str!("signed.rs")),
    ("solve.rs", include_str!("solve.rs")),
    ("solve/byte_test.rs", include_str!("solve/byte_test.rs")),
    ("solve/digits.rs", include_str!("solve/digits.rs")),
    (
        "solve/digits/diagram.rs",
        include_str!("solve/digits/diagram.rs"),
    ),
    ("digits.thy", include_str!("../../proof/digits.thy")),
    ("logic/lib.rs", include_str!("../../../logic/src/lib.rs")),
    ("solve/joined.rs", include_str!("solve/joined.rs")),
    ("solve/lane.rs", include_str!("solve/lane.rs")),
    ("solve/modular.rs", include_str!("solve/modular.rs")),
    ("solve/sum.rs", include_str!("solve/sum.rs")),
    ("solve/zip.rs", include_str!("solve/zip.rs")),
    ("ratio.rs", include_str!("ratio.rs")),
    ("ratios.thy", include_str!("../../proof/ratios.thy")),
    ("spec.rs", include_str!("spec.rs")),
    ("tell.rs", include_str!("tell.rs")),
    ("words.rs", include_str!("words.rs")),
    ("flow.rs", include_str!("../flow.rs")),
    ("contract.rs", include_str!("../contract.rs")),
];
const REST: &[(&str, &str)] = &[
    ("adopt.rs", include_str!("adopt.rs")),
    ("adopt/agreement.rs", include_str!("adopt/agreement.rs")),
    ("adopt/batches.rs", include_str!("adopt/batches.rs")),
    ("adopt/cycles.rs", include_str!("adopt/cycles.rs")),
    ("adopt/guards.rs", include_str!("adopt/guards.rs")),
    ("adopt/interval.rs", include_str!("adopt/interval.rs")),
    ("adopt/sure.rs", include_str!("adopt/sure.rs")),
    ("adopt/through.rs", include_str!("adopt/through.rs")),
    ("adopt/vector.rs", include_str!("adopt/vector.rs")),
    ("adopt/versions.rs", include_str!("adopt/versions.rs")),
    ("blocks.rs", include_str!("blocks.rs")),
    ("blocks/fills.rs", include_str!("blocks/fills.rs")),
    ("blocks/records.rs", include_str!("blocks/records.rs")),
    ("build.rs", include_str!("build.rs")),
    ("build/borrow.rs", include_str!("build/borrow.rs")),
    ("build/dispatch.rs", include_str!("build/dispatch.rs")),
    ("chain.rs", include_str!("chain.rs")),
    ("checks.rs", include_str!("checks.rs")),
    ("data.rs", include_str!("data.rs")),
    ("entry.rs", include_str!("entry.rs")),
    ("drive.rs", include_str!("drive.rs")),
    ("emit.rs", include_str!("emit.rs")),
    ("emit/dispatch.rs", include_str!("emit/dispatch.rs")),
    ("emit/packed.rs", include_str!("emit/packed.rs")),
    ("emit/rooms.rs", include_str!("emit/rooms.rs")),
    ("frame.rs", include_str!("frame.rs")),
    ("grow.rs", include_str!("grow.rs")),
    ("grow/induction.rs", include_str!("grow/induction.rs")),
    (
        "grow/induction/potential.rs",
        include_str!("grow/induction/potential.rs"),
    ),
    ("inline.rs", include_str!("inline.rs")),
    ("keep.rs", include_str!("keep.rs")),
    ("lane.rs", include_str!("lane.rs")),
    ("left.rs", include_str!("left.rs")),
    ("merge.rs", include_str!("merge.rs")),
    ("only.rs", include_str!("only.rs")),
    ("order.rs", include_str!("order.rs")),
    ("order/interval.rs", include_str!("order/interval.rs")),
    ("placement.rs", include_str!("placement.rs")),
    ("prefix.rs", include_str!("prefix.rs")),
    ("pages.rs", include_str!("pages.rs")),
    ("proof.rs", include_str!("proof.rs")),
    ("proof/array.rs", include_str!("proof/array.rs")),
    ("proof/batches.rs", include_str!("proof/batches.rs")),
    ("behavior/calls.rs", include_str!("behavior/calls.rs")),
    (
        "behavior/calls/inline.rs",
        include_str!("behavior/calls/inline.rs"),
    ),
    (
        "behavior/calls/inline/choice.rs",
        include_str!("behavior/calls/inline/choice.rs"),
    ),
    (
        "behavior/calls/inline/preserved.rs",
        include_str!("behavior/calls/inline/preserved.rs"),
    ),
    ("behavior/dispatch.rs", include_str!("behavior/dispatch.rs")),
    ("behavior/tree.rs", include_str!("behavior/tree.rs")),
    (
        "behavior/traversal.rs",
        include_str!("behavior/traversal.rs"),
    ),
    ("behavior/literals.rs", include_str!("behavior/literals.rs")),
    ("behavior/stack.rs", include_str!("behavior/stack.rs")),
    ("behavior.rs", include_str!("behavior.rs")),
    ("behavior/sharing.rs", include_str!("behavior/sharing.rs")),
    ("proof/blend.rs", include_str!("proof/blend.rs")),
    ("proof/call.rs", include_str!("proof/call.rs")),
    ("proof/crew.rs", include_str!("proof/crew.rs")),
    ("proof/events.rs", include_str!("proof/events.rs")),
    ("proof/fields.rs", include_str!("proof/fields.rs")),
    ("proof/sparse.rs", include_str!("proof/sparse.rs")),
    ("proof/span.rs", include_str!("proof/span.rs")),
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
    ("proof/inherit.rs", include_str!("proof/inherit.rs")),
    ("proof/library.rs", include_str!("proof/library.rs")),
    ("proof/local.rs", include_str!("proof/local.rs")),
    ("proof/pattern.rs", include_str!("proof/pattern.rs")),
    ("proof/process.rs", include_str!("proof/process.rs")),
    (
        "proof/process/arguments.rs",
        include_str!("proof/process/arguments.rs"),
    ),
    ("proof/position.rs", include_str!("proof/position.rs")),
    ("proof/reduction.rs", include_str!("proof/reduction.rs")),
    (
        "proof/reduction/marks.rs",
        include_str!("proof/reduction/marks.rs"),
    ),
    (
        "proof/reduction/score.rs",
        include_str!("proof/reduction/score.rs"),
    ),
    (
        "proof/reduction/score/band.rs",
        include_str!("proof/reduction/score/band.rs"),
    ),
    ("proof/manner.rs", include_str!("proof/manner.rs")),
    ("proof/compact.rs", include_str!("proof/compact.rs")),
    ("proof/calm.rs", include_str!("proof/calm.rs")),
    ("proof/vector.rs", include_str!("proof/vector.rs")),
    ("proof/rooms.rs", include_str!("proof/rooms.rs")),
    ("proof/split.rs", include_str!("proof/split.rs")),
    ("proof/system.rs", include_str!("proof/system.rs")),
    ("proof/turn.rs", include_str!("proof/turn.rs")),
    ("proof/wipe.rs", include_str!("proof/wipe.rs")),
    ("reuse.rs", include_str!("reuse.rs")),
    ("scale.rs", include_str!("scale.rs")),
    ("separate.rs", include_str!("separate.rs")),
    ("separate/session.rs", include_str!("separate/session.rs")),
    ("sieve.rs", include_str!("sieve.rs")),
    ("span.rs", include_str!("span.rs")),
    ("system.rs", include_str!("system.rs")),
    ("release.rs", include_str!("release.rs")),
    ("turn.rs", include_str!("turn.rs")),
    ("even.rs", include_str!("even.rs")),
    ("together.rs", include_str!("together.rs")),
    ("why.rs", include_str!("why.rs")),
    ("wipe.rs", include_str!("wipe.rs")),
    ("addresses.thy", include_str!("../../proof/addresses.thy")),
    ("batches.thy", include_str!("../../proof/batches.thy")),
    ("events.thy", include_str!("../../proof/events.thy")),
    ("process.thy", include_str!("../../proof/process.thy")),
    ("argv.thy", include_str!("../../proof/argv.thy")),
    (
        "entry_arguments.thy",
        include_str!("../../proof/entry_arguments.thy"),
    ),
    ("foreign.thy", include_str!("../../proof/foreign.thy")),
    ("reductions.thy", include_str!("../../proof/reductions.thy")),
    ("packing.thy", include_str!("../../proof/packing.thy")),
    ("countshift.thy", include_str!("../../proof/countshift.thy")),
    ("pack_fixed.thy", include_str!("../../proof/pack_fixed.thy")),
    ("pack_tail.thy", include_str!("../../proof/pack_tail.thy")),
    (
        "pack_reserve.thy",
        include_str!("../../proof/pack_reserve.thy"),
    ),
    ("selectors.thy", include_str!("../../proof/selectors.thy")),
    ("unpack.thy", include_str!("../../proof/unpack.thy")),
    (
        "unpack_words.thy",
        include_str!("../../proof/unpack_words.thy"),
    ),
    (
        "pack_stores.thy",
        include_str!("../../proof/pack_stores.thy"),
    ),
    ("drop_masks.thy", include_str!("../../proof/drop_masks.thy")),
    (
        "pack_advance.thy",
        include_str!("../../proof/pack_advance.thy"),
    ),
    ("pack_probe.thy", include_str!("../../proof/pack_probe.thy")),
    ("pack_pairs.thy", include_str!("../../proof/pack_pairs.thy")),
    ("pack_setup.thy", include_str!("../../proof/pack_setup.thy")),
    ("pack_shift.thy", include_str!("../../proof/pack_shift.thy")),
    ("pack_unzip.thy", include_str!("../../proof/pack_unzip.thy")),
    (
        "pack_writes.thy",
        include_str!("../../proof/pack_writes.thy"),
    ),
    (
        "selector_lanes.thy",
        include_str!("../../proof/selector_lanes.thy"),
    ),
    (
        "pack_budget.thy",
        include_str!("../../proof/pack_budget.thy"),
    ),
    ("pack_gate.thy", include_str!("../../proof/pack_gate.thy")),
    ("pack_dense.thy", include_str!("../../proof/pack_dense.thy")),
    ("pack_masks.thy", include_str!("../../proof/pack_masks.thy")),
    (
        "selector_run.thy",
        include_str!("../../proof/selector_run.thy"),
    ),
    ("pack_mixed.thy", include_str!("../../proof/pack_mixed.thy")),
    ("pack_scan.thy", include_str!("../../proof/pack_scan.thy")),
    ("traversal.thy", include_str!("../../proof/traversal.thy")),
    (
        "traversal_client.thy",
        include_str!("../../proof/traversal_client.thy"),
    ),
    ("pack_route.thy", include_str!("../../proof/pack_route.thy")),
    ("pack_edit.thy", include_str!("../../proof/pack_edit.thy")),
    (
        "pack_classify.thy",
        include_str!("../../proof/pack_classify.thy"),
    ),
    ("pack_cycle.thy", include_str!("../../proof/pack_cycle.thy")),
    ("packed.thy", include_str!("../../proof/packed.thy")),
    ("marks.thy", include_str!("../../proof/marks.thy")),
    ("score_maps.thy", include_str!("../../proof/score_maps.thy")),
    (
        "score_bands.thy",
        include_str!("../../proof/score_bands.thy"),
    ),
    ("scores.thy", include_str!("../../proof/scores.thy")),
    ("vectors.thy", include_str!("../../proof/vectors.thy")),
    ("halves.thy", include_str!("../../proof/halves.thy")),
    ("span.thy", include_str!("../../proof/span.thy")),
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
    let (salt, whole) = salts(&other, SEARCH, REST);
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

enum Purpose {
    Invariant(usize),
    Lemmas,
}

pub(super) struct Limits<'a> {
    store: &'a Store,
    salt: [u8; 32],
    limit: usize,
}

impl Limits<'_> {
    pub(super) fn search(
        &self,
        question: &Question,
        terms: &[u8],
        search: impl FnOnce() -> Answer,
    ) -> Answer {
        let mut hash = Hash::new();
        hash.field(&self.salt);
        hash.field(&question.key);
        hash.field(terms);
        let key = hash.finish()[..16].try_into().expect("key");
        let saved = self
            .store
            .get(&key)
            .and_then(|b| b.strip_prefix(b"spent")?.try_into().ok());
        if let Some(cost) = saved.map(usize::from_be_bytes).filter(|n| *n > self.limit) {
            return (cost, None);
        }
        let found = search();
        if found.0 > self.limit
            && !crate::heap::gave()
            && found.1.as_deref() != Some(super::solve::FULL)
        {
            let mut bytes = b"spent".to_vec();
            bytes.extend(found.0.to_be_bytes());
            self.store.put(key, bytes);
        }
        found
    }
}

pub(super) struct Trials<'a> {
    store: &'a Store,
    salt: [u8; 32],
    specs: HashMap<String, [u8; 32]>,
    limit: usize,
}

impl Trials<'_> {
    fn saved(&self, key: &Key) -> Option<(bool, usize)> {
        let body = self.store.get(key)?;
        let (&found, bytes) = body.split_first()?;
        let cost = usize::from_be_bytes(bytes.try_into().ok()?);
        (found <= 1 && cost <= self.limit).then_some((found != 0, cost))
    }

    pub(super) fn check(
        &self,
        flow: &Flow,
        lean: &Lean,
        reach: &Reach,
        asked: Asked,
        search: impl FnOnce() -> (bool, usize),
    ) -> (bool, usize) {
        let key = Question::bounded(&self.salt, &self.specs, flow, asked, lean, reach);
        if let Some(found) = self.saved(&key) {
            return found;
        }
        let (found, cost) = search();
        if cost <= self.limit && !crate::heap::gave() {
            let mut body = vec![u8::from(found)];
            body.extend(cost.to_be_bytes());
            self.store.put(key, body);
        }
        (found, cost)
    }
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

#[derive(Clone, Copy)]
enum Outcome {
    Found,
    Open,
    Stopped,
}

type Input = (Known, Vec<Fact>, Claim);
type Prepared = (Reach, Vec<u8>, Question);

#[derive(Default)]
struct Forms {
    hits: usize,
    terms: Option<Flow>,
    jobs: Vec<Option<(Input, Arc<Prepared>)>>,
}

fn same_terms(a: &Flow, b: &Flow) -> bool {
    fn same<T>(left: &[Arc<T>], right: &[Arc<T>]) -> bool {
        left.len() == right.len() && left.iter().zip(right).all(|(x, y)| Arc::ptr_eq(x, y))
    }
    a.nodes == b.nodes
        && a.lists == b.lists
        && a.params == b.params
        && a.ids == b.ids
        && a.tabled == b.tabled
        && a.climbing == b.climbing
        && a.share == b.share
        && a.units == b.units
        && a.fixed == b.fixed
        && a.known == b.known
        && a.sizes == b.sizes
        && a.classes == b.classes
        && a.wide == b.wide
        && a.turned == b.turned
        && a.bare == b.bare
        && a.others == b.others
        && a.laned() == b.laned()
        && a.rooms == b.rooms
        && a.twins == b.twins
        && a.quiet == b.quiet
        && a.keeping == b.keeping
        && a.apart == b.apart
        && same(&a.specs, &b.specs)
        && same(&a.lemmas, &b.lemmas)
}

#[derive(Default)]
pub(super) struct Edits {
    forms: Mutex<Forms>,
    fine: bool,
    previous: HashSet<Key>,
    queries: AtomicUsize,
    hits: AtomicUsize,
    saved: Mutex<HashMap<Key, (usize, Outcome)>>,
}

impl Edits {
    pub(super) fn clear(&self) {
        self.saved.lock().expect("search").clear();
        *self.forms.lock().expect("terms") = Forms::default();
    }

    pub(super) fn prepare(&self, flow: &Flow, count: usize) {
        let mut forms = self.forms.lock().expect("terms");
        if forms
            .terms
            .as_ref()
            .is_none_or(|last| !same_terms(last, flow))
        {
            forms.jobs.clear();
            forms.terms = Some(flow.clone());
        }
        forms.hits = 0;
        forms.jobs.resize_with(count, || None);
    }

    pub(super) fn question(
        &self,
        index: usize,
        input: &Input,
        make: impl FnOnce() -> Prepared,
    ) -> Arc<Prepared> {
        let mut forms = self.forms.lock().expect("terms");
        if let Some((old, known)) = &forms.jobs[index] {
            if old == input {
                let known = known.clone();
                forms.hits += 1;
                return known;
            }
        }
        drop(forms);
        let prepared = Arc::new(make());
        self.forms.lock().expect("terms").jobs[index] = Some((input.clone(), prepared.clone()));
        prepared
    }

    pub(super) fn run<T>(&mut self, fine: bool, work: impl FnOnce(&Memo) -> T) -> T {
        let saved = self.saved.get_mut().expect("search");
        if fine != self.fine || saved.len() >= 16_384 || crate::heap::tight() {
            saved.clear();
            *self.forms.get_mut().expect("terms") = Forms::default();
        }
        self.fine = fine;
        self.previous.clear();
        self.previous.extend(saved.keys());
        *self.queries.get_mut() = 0;
        *self.hits.get_mut() = 0;
        let memo = Memo {
            edits: Some(Box::new(std::mem::take(self))),
            ..Memo::default()
        };
        let result = work(&memo);
        *self = *memo.edits.expect("editing a function");
        result
    }

    pub(super) fn metrics(&self) -> String {
        let forms = self.forms.lock().expect("terms");
        let hits = self.hits.load(Ordering::Relaxed);
        let count = self.queries.load(Ordering::Relaxed);
        format!(
            "{}/{} prepared goals, {hits}/{count} searches",
            forms.hits,
            forms.jobs.len()
        )
    }

    fn recall(&self, key: &Key) -> Option<(usize, Outcome)> {
        self.queries.fetch_add(1, Ordering::Relaxed);
        if !self.previous.contains(key) {
            return None;
        }
        let result = self.saved.lock().expect("search").get(key).copied()?;
        self.hits.fetch_add(1, Ordering::Relaxed);
        Some(result)
    }

    fn save(&self, key: Key, answer: (usize, Outcome)) {
        if !crate::heap::gave() {
            self.saved.lock().expect("search").insert(key, answer);
        }
    }

    pub(super) fn search(
        &self,
        question: &Question,
        terms: &[u8],
        purse: usize,
        search: impl FnOnce() -> Answer,
    ) -> Answer {
        use super::solve::{FULL, STOPPED};
        let mut hash = Hash::new();
        hash.field(&question.key);
        hash.field(terms);
        hash.field(&purse.to_be_bytes());
        let key = hash.finish()[..16].try_into().expect("key");
        if let Some((cost, outcome)) = self.recall(&key) {
            let text = match outcome {
                Outcome::Found => Some(String::new()),
                Outcome::Open => None,
                Outcome::Stopped => Some(STOPPED.to_string()),
            };
            return (cost, text);
        }
        let (cost, answer) = search();
        let outcome = match answer.as_deref() {
            None => Outcome::Open,
            Some(STOPPED) => Outcome::Stopped,
            Some(FULL) => return (cost, answer),
            text if question.encode((cost, text)).is_some() => Outcome::Found,
            _ => return (cost, answer),
        };
        self.save(key, (cost, outcome));
        (cost, answer)
    }

    pub(super) fn trial(
        &self,
        flow: &Flow,
        asked: Asked,
        purse: usize,
        search: impl FnOnce() -> (bool, usize),
    ) -> (bool, usize) {
        let lean = Lean::new(flow);
        let reach = Reach::of(&lean, asked);
        let key = Question::bounded(
            &purse.to_be_bytes(),
            &definitions(flow),
            flow,
            asked,
            &lean,
            &reach,
        );
        if let Some((cost, outcome)) = self.recall(&key) {
            return (matches!(outcome, Outcome::Found), cost);
        }
        let (found, cost) = search();
        let outcome = if found { Outcome::Found } else { Outcome::Open };
        self.save(key, (cost, outcome));
        (found, cost)
    }
}

#[derive(Default)]
pub(super) struct Memo {
    known: Mutex<HashMap<Key, Vec<u8>>>,
    spent: Mutex<HashMap<Key, usize>>,
    tired: AtomicBool,
    pub(super) edits: Option<Box<Edits>>,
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
    fn bounded(
        salt: &[u8],
        specs: &HashMap<String, [u8; 32]>,
        flow: &Flow,
        asked: Asked,
        lean: &Lean,
        reach: &Reach,
    ) -> Key {
        let mut order = reach.order(lean);
        order.extend(reach.terms(lean));
        Self::new(salt, specs, flow, asked, &order).key
    }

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
    fn inputs(&self, flow: &Flow, most: usize, purpose: Purpose) -> Option<[u8; 32]> {
        if !self.again.is_empty() {
            return None;
        }
        let mut hash = Hash::new();
        hash.field(&self.whole);
        hash.field(&most.to_be_bytes());
        match purpose {
            Purpose::Invariant(ascent) => {
                hash.field(b"invariant trial");
                hash.field(&ascent.to_be_bytes());
            }
            Purpose::Lemmas => hash.field(b"lemma search limit"),
        }
        hash.field(&self.arithmetic(flow));
        let graph = (
            &flow.lists,
            &flow.classes,
            &flow.wide,
            &flow.apart,
            flow.awake,
            flow.brisk,
        );
        hash.field(format!("{graph:?}").as_bytes());
        let rule = |hash: &mut Hash, lemma: &super::spec::Proved| {
            let shape = (
                &lemma.name,
                &lemma.kinds,
                lemma.words,
                lemma.induction,
                lemma.rule,
                lemma.keeps,
                lemma.joins,
                &lemma.requires,
                &lemma.ensures,
            );
            hash.field(format!("{shape:?}").as_bytes());
        };
        for def in &flow.specs {
            let support = (
                (&def.name, &def.kinds, def.result, &def.fields, def.words),
                (def.descent, &def.reach, &def.lens, &def.still),
                (&def.base, &def.step),
                &def.carry,
                def.fine,
                def.rules.len(),
            );
            hash.field(format!("{support:?}").as_bytes());
            for lemma in &def.rules {
                rule(&mut hash, lemma);
            }
        }
        for lemma in &flow.lemmas {
            if matches!(purpose, Purpose::Lemmas)
                || lemma.keeps.is_some()
                || lemma.joins.is_some()
                || lemma.locates()
            {
                rule(&mut hash, lemma);
            }
        }
        Some(hash.finish())
    }

    pub(super) fn limits(&self, flow: &Flow, limit: usize) -> Option<Limits<'_>> {
        if limit == usize::MAX {
            return None;
        }
        Some(Limits {
            store: &self.store,
            salt: self.inputs(flow, limit, Purpose::Lemmas)?,
            limit,
        })
    }

    pub(super) fn trials(&self, flow: &Flow, most: usize, ascent: usize) -> Option<Trials<'_>> {
        Some(Trials {
            store: &self.store,
            salt: self.inputs(flow, most, Purpose::Invariant(ascent))?,
            specs: definitions(flow),
            limit: most.saturating_add(ascent),
        })
    }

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
        for (name, source) in SEARCH.iter().chain(REST) {
            if *name == "cache.rs" || !name.ends_with(".rs") {
                continue;
            }
            for path in source.split('"').filter(|s| s.ends_with(".thy")) {
                let file = path.rsplit('/').next().unwrap();
                found.insert(file.to_owned());
            }
        }
        let logic = Path::new(env!("CARGO_MANIFEST_DIR")).join("../logic/src");
        let mut folders = vec![(&root, root.clone(), ""), (&logic, logic.clone(), "logic/")];
        while let Some((base, folder, prefix)) = folders.pop() {
            for entry in std::fs::read_dir(folder).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    folders.push((base, path, prefix));
                } else {
                    let name = path.strip_prefix(base).unwrap();
                    found.insert(format!("{prefix}{}", name.display()));
                }
            }
        }
        let known = SEARCH.iter().chain(REST).map(|s| s.0.to_string()).collect();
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
        for &(left, text) in REST {
            let theirs = functions(text);
            let module = left.split(['/', '.']).next().unwrap();
            let from = format!("use {module}::");
            let lines = include_str!("../flow.rs").lines();
            let handed = lines.filter_map(|line| line.split_once(&from));
            let handed = handed
                .flat_map(|(_, names)| words(names))
                .map(|(_, name)| name);
            let handed = handed.collect::<BTreeSet<_>>();
            for &(name, search) in SEARCH {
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

    fn opened(path: &Path) -> Session {
        Session {
            store: Store::open(path, "goals", 1 << 20),
            salt: [1; 32],
            whole: [2; 32],
            again: BTreeSet::new(),
            reused: Mutex::default(),
            counts: Mutex::default(),
        }
    }

    #[test]
    fn an_exhausted_lemma_search_only_skips_the_same_limited_attempt() {
        let path = std::env::temp_dir().join(format!("pel-limit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        let mut flow = Flow::default();
        let source =
            "lemma small(x: usize) requires x < 3 ensures x <= 3 {} fn f() -> usize { return 0; }";
        let parsed = crate::parse::parse(source).unwrap();
        flow.prove(&parsed.lemmas[0], false).unwrap();
        let question = Question {
            key: [3; 16],
            params: vec![],
            next: 0,
        };
        let first = opened(&path);
        let limit = first.limits(&flow, 40).unwrap();
        let stop = (45, None);
        assert_eq!(limit.search(&question, b"a", || stop.clone()), stop);
        let full = (46, Some(super::super::solve::FULL.to_owned()));
        assert_eq!(limit.search(&question, b"b", || full.clone()), full);
        first.store.save().unwrap();
        let mut next = opened(&path);
        let limit = next.limits(&flow, 40).unwrap();
        assert_eq!(limit.search(&question, b"a", || panic!("repeated")), stop);
        assert!(next.reused.lock().unwrap().is_empty());
        assert_eq!(*next.counts.lock().unwrap(), (0, 0));
        assert!(next.recall(&question, "checked_1").is_none());
        let success = || (39, Some("fresh".into()));
        assert_eq!(limit.search(&question, b"b", success), success());
        let longer = next.limits(&flow, 50).unwrap();
        assert_eq!(longer.search(&question, b"a", success), success());
        assert!(next.limits(&flow, usize::MAX).is_none());
        Arc::make_mut(&mut flow.lemmas[0]).requires.clear();
        let changed = next.limits(&flow, 40).unwrap();
        assert_eq!(changed.search(&question, b"a", success), success());
        next.again.insert("checked_1".into());
        assert!(next.limits(&flow, 40).is_none());
        std::fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn invariant_trials_are_exact_and_debit_the_original_work() {
        use crate::model::Cmp;
        let path = std::env::temp_dir().join(format!("pel-trials-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        let mut flow = Flow::default();
        let fact = Fact(
            flow.term(super::super::Node::Arg(0)),
            Cmp::Le,
            flow.constant(3),
        );
        let goal = Claim::from(fact);
        let known = Known::default();
        let asked = (&known, &[fact][..], &goal);
        let lean = Lean::new(&flow);
        let reach = Reach::of(&lean, asked);
        let first = opened(&path);
        let saved = first.trials(&flow, 40, 0).unwrap();
        let found = saved.check(&flow, &lean, &reach, asked, || (true, 23));
        assert_eq!(found, (true, 23));
        first.store.save().unwrap();
        let mut next = opened(&path);
        let saved = next.trials(&flow, 40, 0).unwrap();
        let hit = saved.check(&flow, &lean, &reach, asked, || panic!("searched again"));
        assert_eq!(hit, found);
        assert!(next.reused.lock().unwrap().is_empty());
        assert_eq!(*next.counts.lock().unwrap(), (0, 0));
        for trials in [next.trials(&flow, 41, 0), next.trials(&flow, 40, 1)] {
            let changed = trials
                .unwrap()
                .check(&flow, &lean, &reach, asked, || (false, 26));
            assert_eq!(changed, (false, 26));
        }
        let bare: Asked = (&known, &[], &goal);
        let less = Reach::of(&lean, bare);
        assert_eq!(
            saved.check(&flow, &lean, &less, bare, || (false, 27)),
            (false, 27)
        );
        assert_eq!(
            saved.check(&flow, &lean, &less, bare, || panic!("lost cost")),
            (false, 27)
        );
        let mut other = flow.clone();
        other.brisk = true;
        let quick = next.trials(&other, 40, 0).unwrap();
        let quick_lean = Lean::new(&other);
        let quick_reach = Reach::of(&quick_lean, asked);
        let decision = quick.check(&other, &quick_lean, &quick_reach, asked, || (false, 9));
        assert_eq!(decision, (false, 9));
        other.brisk = false;
        other.constant(9);
        let other_lean = Lean::new(&other);
        let other_reach = Reach::of(&other_lean, asked);
        let trial = next.trials(&other, 40, 0).unwrap();
        let decision = trial.check(&other, &other_lean, &other_reach, asked, || (true, 12));
        assert_eq!(decision, (true, 12));
        let key = Question::bounded(&saved.salt, &saved.specs, &flow, asked, &lean, &reach);
        let mut expensive = vec![1];
        expensive.extend(41usize.to_be_bytes());
        for damaged in [vec![], vec![2; 9], expensive] {
            next.store.put(key, damaged);
            assert_eq!(
                saved.check(&flow, &lean, &reach, asked, || (true, 8)),
                (true, 8)
            );
        }
        next.again.insert("checked_2".into());
        assert!(next.trials(&flow, 40, 0).is_none());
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
