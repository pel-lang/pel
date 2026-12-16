mod plan;

use crate::tactic::Goal;
use crate::Res;
use pel_hol::term::{Fx, FxMap, Term};
use pel_hol::thm::{Step, Thm};
use pel_hol::trace;
use plan::Plan;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

type Local = FxMap<usize, Thm>;

struct Entry {
    plan: Plan,
    fresh: usize,
    work: u64,
    hyps: Vec<u64>,
}

struct Group {
    plan: Plan,
    fresh: usize,
    work: u64,
}

#[derive(Clone, Default, PartialEq)]
pub(crate) struct Modified {
    pub regs: std::collections::BTreeSet<u128>,
    pub whole: std::collections::BTreeSet<String>,
    pub cells: BTreeMap<String, std::collections::BTreeSet<u128>>,
}

#[derive(Default)]
pub struct Fragments {
    loops: FxMap<u64, Modified>,
    loop_inputs: Option<[u8; 32]>,
    context: Option<[u8; 32]>,
    saved: FxMap<(u64, u64), Arc<Entry>>,
    failures: FxMap<u64, (u64, usize)>,
    arithmetic: FxMap<(u64, u64), Option<(u64, usize)>>,
    bytes: usize,
    groups: FxMap<(u64, u64), Arc<Group>>,
    groups_size: usize,
}

#[derive(Default)]
struct State {
    previous: Option<Fragments>,
    cache: Fragments,
    pending: Fragments,
    seen: FxMap<u64, u64>,
    roots: FxMap<u64, Thm>,
    local: Option<Local>,
    live: FxMap<(u64, u64), Live>,
    retained: u64,
}

thread_local! {
    static SESSION: RefCell<Option<State>> = const { RefCell::new(None) };
}

fn context(output: &str, libraries: &[(&String, String)], keys: &[String]) -> [u8; 32] {
    let body = std::path::Path::new(output).file_name().and_then(|s| s.to_str()).unwrap_or(output);
    let local = body.strip_suffix("_body.holproof").map(|id| format!("{id}_code.lib"));
    let mut code = libraries.iter().enumerate().filter_map(|(index, (path, _))| {
        let name = std::path::Path::new(path).file_name()?.to_str()?;
        (Some(name) == local.as_deref()).then_some(index)
    });
    let index = code.next().filter(|_| code.next().is_none());
    let mut hash = pel_digest::Hash::new();
    hash.field(body.as_bytes());
    hash.field(&crate::request::search().key());
    for (i, key) in keys.iter().enumerate() {
        hash.field(if Some(i) == index { b"" } else { key.as_bytes() });
    }
    hash.finish()
}

fn loop_inputs(output: &str, libraries: &[(&String, String)], keys: &[String]) -> Option<[u8; 32]> {
    let label = std::path::Path::new(output).file_name()?.to_str()?;
    let unit = label.strip_suffix("_body.holproof").or_else(|| label.strip_suffix("_operand.holproof"))?;
    if libraries.len() != keys.len() {
        return None;
    }
    let mut hash = pel_digest::Hash::new();
    hash.field(unit.as_bytes());
    hash.field(&crate::request::search().key());
    let mut code = false;
    let mut loading = false;
    for ((path, _), key) in libraries.iter().zip(keys) {
        let name = std::path::Path::new(path).file_name()?.to_str()?;
        let local = match name.strip_prefix(unit) {
            Some("_code.lib") => Some(&mut code),
            Some("_loading.lib") => Some(&mut loading),
            _ => None,
        };
        if let Some(seen) = local {
            if std::mem::replace(seen, true) || !label.ends_with("_body.holproof") {
                return None;
            }
        } else {
            hash.field(key.as_bytes());
        }
    }
    Some(hash.finish())
}

pub fn bind(output: &str, libraries: &[(&String, String)], keys: &[String]) {
    SESSION.with_borrow_mut(|state| {
        let Some(state) = state else { return };
        state.live.clear();
        state.retained = 0;
        let id = context(output, libraries, keys);
        if crate::request::search().loops {
            state.pending.loop_inputs = loop_inputs(output, libraries, keys);
        }
        crate::cert::bind(id);
        if state.cache.context != Some(id) {
            let next = Fragments { context: Some(id), ..Default::default() };
            state.previous = Some(std::mem::replace(&mut state.cache, next));
        }
    });
}

fn hash(x: impl Hash) -> u64 {
    let mut h = Fx::default();
    x.hash(&mut h);
    h.finish()
}

fn signature(t: &Thm) -> u64 {
    hash((t.concl(), t.hyps()))
}

pub(crate) fn failed(key: &str) -> bool {
    let Some((work, fresh)) = SESSION.with_borrow(|s| {
        let s = s.as_ref()?;
        let k = hash(key);
        s.pending.failures.get(&k).or_else(|| s.cache.failures.get(&k)).copied()
    }) else {
        return false;
    };
    crate::auto::tick(work);
    crate::derive::advance(fresh);
    remember_failure(key, work, fresh);
    true
}

pub(crate) fn remember_failure(key: &str, work: u64, fresh: usize) {
    SESSION.with_borrow_mut(|s| {
        let Some(s) = s else { return };
        if s.pending.failures.len() < 4096 && (64..=4_000_000).contains(&work) && fresh <= 65_536 {
            s.pending.failures.insert(hash(key), (work, fresh));
        }
    });
}

pub(crate) fn arithmetic_active() -> bool {
    SESSION.with_borrow(Option::is_some) && crate::cert::Route::active() && !crate::auto::late()
}

pub(crate) fn arithmetic_skip(key: (u64, u64)) -> bool {
    let Some((work, fresh)) = SESSION.with_borrow(|state| {
        let state = state.as_ref()?;
        if state.pending.arithmetic.contains_key(&key) {
            return None;
        }
        *state.cache.arithmetic.get(&key)?
    }) else { return false };
    crate::cert::used_hint();
    crate::auto::tick(work);
    crate::derive::advance(fresh);
    arithmetic_seen(key, Some((work, fresh)));
    crate::stats::count("reused arithmetic alternative");
    true
}

pub(crate) fn arithmetic_seen(key: (u64, u64), failure: Option<(u64, usize)>) {
    SESSION.with_borrow_mut(|state| {
        let Some(state) = state else { return };
        let entries = &mut state.pending.arithmetic;
        if entries.len() < 4096 || entries.contains_key(&key) {
            let hint = failure.filter(|(work, fresh)| (64..=4_000_000).contains(work) && *fresh <= 65_536);
            entries.entry(key).and_modify(|old| {
                if hint.is_none() {
                    *old = None;
                }
            }).or_insert(hint);
        }
    });
}

fn observed(t: &Thm, result: &Thm) {
    SESSION.with_borrow_mut(|s| {
        let Some(s) = s else { return };
        if s.roots.len() < 2048 {
            s.roots.insert(signature(result), result.clone());
        }
        if let (Some(local), Step::Sealed(i)) = (&mut s.local, result.step()) {
            if local.len() < 2048 {
                local.insert(*i, t.clone());
            }
        }
    });
}

impl Fragments {
    fn add(&mut self, key: (u64, u64), entry: Arc<Entry>) {
        let size = entry.plan.size() + entry.hyps.capacity() * 8 + 512;
        if size > 8 << 20 {
            return;
        }
        if self.bytes + size > 24 << 20 || self.saved.len() >= 256 {
            self.saved.clear();
            self.bytes = 0;
        }
        self.bytes += size;
        if let Some(old) = self.saved.insert(key, entry) {
            self.bytes -= old.plan.size() + old.hyps.capacity() * 8 + 512;
        }
    }

    pub fn scoped(&mut self, run: impl FnOnce() -> bool) -> bool {
        if !crate::cert::on()
            || crate::request::var("PEL_CERT_TOP").as_deref() == Ok("off")
            || crate::request::var("PEL_LABEL_GIVEN").is_ok()
            || crate::quick::focus().is_some()
            || crate::request::var("PEL_ADMIT").is_ok()
            || crate::labels::giving()
            || std::env::var("PEL_FRESH").as_deref() == Ok("1")
        {
            return run();
        }
        let old = SESSION.replace(Some(State {
            cache: std::mem::take(self),
            ..State::default()
        }));
        let observer = trace::observe(Some(observed));
        let ok = run();
        trace::observe(observer);
        let mut state = SESSION.replace(old).unwrap();
        if ok {
            state.cache.loops = state.pending.loops;
            state.cache.loop_inputs = state.pending.loop_inputs;
            state.cache.failures = state.pending.failures;
            state.cache.arithmetic = state.pending.arithmetic;
            state.cache.groups = state.pending.groups;
            state.cache.groups_size = state.pending.groups_size;
            for (key, value) in state.pending.saved {
                state.cache.add(key, value);
            }
        } else if let Some(previous) = state.previous {
            state.cache = previous;
        }
        *self = state.cache;
        ok
    }
}

#[derive(Default)]
pub(crate) struct Attempt {
    key: Option<(u64, u64)>,
    fresh: usize,
    work: u64,
    hit: bool,
}

pub(crate) fn begin(g: &Goal, script: u64, eligible: bool) -> Attempt {
    if !eligible || crate::labels::giving() {
        return Attempt::default();
    }
    SESSION.with_borrow_mut(|s| {
        let Some(s) = s else { return Attempt::default() };
        if s.local.is_some() {
            return Attempt::default();
        }
        s.local = Some(Local::default());
        Attempt {
            key: Some((script, hash(&g.concl))),
            fresh: crate::derive::counter(),
            work: crate::auto::work(),
            hit: false,
        }
    })
}

fn fits(g: &Goal, t: &Thm) -> bool {
    t.concl() == &g.concl && t.hyps().iter().all(|h| g.asms.iter().any(|(_, a)| a == h))
}

impl Attempt {
    pub(crate) fn reuse(&mut self, g: &Goal, thms: &BTreeMap<String, Thm>) -> Option<Thm> {
        let key = self.key?;
        let Some(entry) = SESSION.with_borrow(|s| s.as_ref()?.cache.saved.get(&key).cloned()) else {
            crate::stats::count("fragment new goal");
            return None;
        };
        if !entry.hyps.iter().all(|h| g.asms.iter().any(|(_, a)| hash(a) == *h)) {
            crate::stats::count("fragment assumption miss");
            return None;
        }
        let Some(inputs) = SESSION.with_borrow(|s| entry.plan.inputs(&s.as_ref()?.roots)) else {
            crate::stats::count("fragment seal miss");
            return None;
        };
        let start = std::time::Instant::now();
        crate::cert::used_hint();
        let th = entry.plan.run(thms, &inputs);
        let Some(proof) = th.ok().filter(|t| fits(g, t)) else {
            crate::stats::count("fragment missed");
            return None;
        };
        crate::auto::tick(entry.work.saturating_sub(crate::auto::work() - self.work));
        crate::derive::advance(entry.fresh);
        crate::stats::add("fragment reused", start.elapsed());
        self.hit = true;
        Some(proof)
    }

    pub(crate) fn finish(&mut self, g: &Goal, proved: &Res<Thm>) {
        let Some(key) = self.key.take() else { return };
        SESSION.with_borrow_mut(|s| {
            let Some(s) = s else { return };
            let Some(local) = s.local.take() else { return };
            if self.hit || local.len() == 2048 {
                return;
            }
            let Ok(th) = proved else { return };
            if !fits(g, th) {
                crate::stats::count("fragment context mismatch");
                return;
            }
            let work = crate::auto::work() - self.work;
            if !(256..=4_000_000).contains(&work) || crate::derive::counter() - self.fresh > 65_536 {
                return;
            }
            let start = std::time::Instant::now();
            let Some(plan) = Plan::of(th, &local) else {
                crate::stats::count("fragment unavailable");
                return;
            };
            let fresh = crate::derive::counter() - self.fresh;
            let hyps = th.hyps().iter().map(hash).collect();
            s.pending.add(key, Arc::new(Entry { plan, fresh, work, hyps }));
            crate::stats::add("fragment saved", start.elapsed());
        });
    }
}

fn assumptions(g: &Goal, list: &[Thm]) -> bool {
    if list.len() > 8 && (list.len() + g.asms.len()) * list.len() >= 512 {
        let mut known: FxMap<&Term, ()> = g.asms.iter().map(|(_, a)| (a, ())).collect();
        for th in list {
            if !th.hyps().iter().all(|h| known.contains_key(h)) {
                return false;
            }
            known.insert(th.concl(), ());
        }
        return true;
    }
    list.iter().enumerate().all(|(i, t)| {
        t.hyps()
            .iter()
            .all(|h| g.asms.iter().any(|(_, a)| a == h) || list[..i].iter().any(|p| p.concl() == h))
    })
}

struct Live {
    result: Thm,
    work: u64,
    fresh: usize,
}

pub(crate) fn script(g: &Goal, text: &str, run: impl FnOnce() -> Res<Thm>) -> Res<Thm> {
    if !crate::cert::asides() || !crate::request::compact_labels() || !SESSION.with_borrow(Option::is_some) || crate::auto::late() {
        return run();
    }
    let key = (crate::cert::script_hash(text), hash(&g.concl));
    let start = std::time::Instant::now();
    let ready = SESSION.with_borrow(|s| {
        let entry = s.as_ref()?.live.get(&key)?;
        if !fits(g, &entry.result) {
            return None;
        }
        Some((entry.result.clone(), entry.work, entry.fresh))
    });
    if let Some((result, work, fresh)) = ready {
        crate::cert::used_hint();
        crate::auto::tick(work);
        crate::derive::advance(fresh);
        crate::stats::add("live script hit", start.elapsed());
        return Ok(result);
    }
    let fresh = crate::derive::counter();
    let work = crate::auto::work();
    let result = run();
    let fresh = crate::derive::counter() - fresh;
    let work = crate::auto::work() - work;
    if let Ok(th) = &result {
        crate::stats::add("live script proved", start.elapsed());
        if fresh < 65536 && work > 0 && work < 200000 && fits(g, th) {
            SESSION.with_borrow_mut(|s| {
                let state = s.as_mut().unwrap();
                if state.live.len() < 1024 && state.retained + work < 2_000_000 {
                    state.retained += work;
                    state.live.insert(key, Live { result: th.clone(), work, fresh });
                }
            });
        }
    } else {
        crate::stats::add("live script failed", start.elapsed());
    }
    result
}

pub(crate) fn loop_key(name: &str, slot: usize, invariant: &Term, measure: &Term) -> u64 {
    hash((name, slot, invariant, measure))
}

pub(crate) fn modified(key: u64) -> Option<Modified> {
    let value = SESSION.with_borrow(|s| {
        let s = s.as_ref()?;
        let inputs = s.pending.loop_inputs?;
        let prior = s.previous.as_ref().unwrap_or(&s.cache);
        if prior.loop_inputs != Some(inputs) {
            return None;
        }
        prior.loops.get(&key).cloned()
    })?;
    crate::cert::used_hint();
    crate::stats::count("loop hint");
    Some(value)
}

pub(crate) fn remember_modified(key: u64, changes: &Modified) {
    if changes.regs.len() > 31 || changes.whole.len() + changes.cells.len() > 64
        || changes.whole.iter().chain(changes.cells.keys()).map(String::len).sum::<usize>() > 8192
        || changes.cells.values().any(|cells| cells.last().is_some_and(|&i| i >= 64))
        || changes.cells.values().map(|cells| cells.len()).sum::<usize>() > 256
    {
        return;
    }
    SESSION.with_borrow_mut(|s| {
        let Some(s) = s else { return };
        if s.pending.loop_inputs.is_some() && s.pending.loops.len() < 32 {
            s.pending.loops.insert(key, changes.clone());
            crate::stats::count("loop recorded");
        }
    });
}

pub(crate) fn defer_implications() -> bool {
    crate::request::compact_labels()
        && crate::cert::asides()
        && SESSION.with_borrow(Option::is_some)
        && crate::request::search().chain
}

pub(crate) fn derive(g: &Goal, family: &'static str, thms: &BTreeMap<String, Thm>, run: impl FnOnce() -> Vec<Thm>) -> Vec<Thm> {
    if !crate::cert::asides() || !SESSION.with_borrow(|s| s.as_ref().is_some_and(|s| s.local.is_none())) {
        return run();
    }
    let mut h = Fx::default();
    family.hash(&mut h);
    crate::cert::pattern(&g.concl).hash(&mut h);
    for (_, t) in &g.asms {
        crate::cert::pattern(t).hash(&mut h);
    }
    let id = h.finish();
    let Some((key, candidate)) = SESSION.with_borrow_mut(|s| {
        let state = s.as_mut().unwrap();
        if state.seen.len() >= 4096 && !state.seen.contains_key(&id) {
            return None;
        }
        let counter = state.seen.entry(id).or_insert(0);
        let key = (id, *counter);
        *counter += 1;
        state.local = Some(Local::default());
        let candidate = state.cache.groups.get(&key).cloned().and_then(|entry| {
            let inputs = entry.plan.inputs(&state.roots)?;
            Some((entry, inputs))
        });
        Some((key, candidate))
    }) else {
        return run();
    };
    let start = std::time::Instant::now();
    let work = crate::auto::work();
    let fresh = crate::derive::counter();
    let mut reused = None;
    if let Some((entry, inputs)) = candidate {
        crate::cert::used_hint();
        match entry.plan.run_many(thms, &inputs) {
            Ok(list) if assumptions(g, &list) => {
                crate::auto::tick(entry.work.saturating_sub(crate::auto::work() - work));
                crate::derive::advance(entry.fresh);
                if crate::stats::on() {
                    crate::stats::add(&format!("facts replayed {family}"), start.elapsed());
                }
                reused = Some((entry, list));
            }
            _ => crate::stats::count("facts changed"),
        }
    } else {
        crate::stats::count("facts missing");
    }
    let (out, prior) = match reused {
        Some((entry, list)) => (list, Some(entry)),
        None => {
            let list = run();
            if crate::stats::on() {
                crate::stats::add(&format!("facts explored {family}"), start.elapsed());
            }
            (list, None)
        }
    };
    let work = crate::auto::work() - work;
    let fresh = crate::derive::counter() - fresh;
    SESSION.with_borrow_mut(|s| {
        let state = s.as_mut().unwrap();
        let local = state.local.take().unwrap();
        if state.pending.groups.len() >= 256 {
            return;
        }
        let entry = if let Some(e) = prior {
            e
        } else {
            if !(128..=4_000_000).contains(&work) || fresh > 65_536 || local.len() >= 2048 || out.len() > 512 || !assumptions(g, &out) {
                crate::stats::count("facts unsupported");
                return;
            }
            let Some(plan) = Plan::of_many(&out, &local) else {
                crate::stats::count("facts too large");
                return;
            };
            Arc::new(Group { plan, work, fresh })
        };
        let size = entry.plan.size() + 512;
        if size <= 4 << 20 && size + state.pending.groups_size <= 12 << 20 {
            state.pending.groups_size += size;
            state.pending.groups.insert(key, entry);
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::term;
    use crate::tactic::Context;
    use std::collections::HashMap;

    fn session(cache: &mut Fragments, extra: &[(&str, &str)], f: impl FnOnce() -> bool) -> bool {
        let mut options = HashMap::from([("PEL_LABEL_CERT".into(), Some("unused".into()))]);
        for (key, value) in extra {
            options.insert(key.to_string(), Some(value.to_string()));
        }
        crate::request::begin(options);
        let ok = cache.scoped(f);
        crate::request::finish();
        ok
    }

    fn request(goal: &Term, extra: &Term) -> Goal {
        Goal {
            asms: vec![("used".into(), goal.clone()), ("other".into(), extra.clone())].into(),
            concl: goal.clone(),
        }
    }

    fn batch(cache: &mut Fragments, f: impl FnOnce() -> bool) -> bool {
        session(cache, &[], || {
            crate::cert::enter(None);
            crate::cert::driver(true);
            let ok = f();
            crate::cert::driver(false);
            crate::cert::leave();
            ok
        })
    }

    #[test]
    fn script_proofs_require_present_premises_and_a_live_request() -> Res<()> {
        use std::cell::Cell;
        let _ = Context::new()?;
        let t = term("T")?;
        let u = term("F")?;
        let goal = request(&t, &u);
        let mut missing = goal.clone();
        missing.asms = vec![("other".into(), u.clone())].into();
        let mut cache = Fragments::default();
        let calls = Cell::new(0);
        let prove = || {
            calls.set(calls.get() + 1);
            crate::derive::advance(3);
            Thm::assume(&t)
        };
        for i in 0..2 {
            assert!(session(&mut cache, &[("PEL_LABEL_COMPACT", "1")], || {
                crate::cert::enter(None);
                crate::cert::driver(true);
                let before = crate::auto::work();
                let fresh = crate::derive::counter();
                for _ in 0..2 {
                    let result = script(&goal, "assumption", prove).unwrap();
                    assert!(fits(&goal, &result));
                }
                assert_eq!(calls.get(), i + 1);
                assert_eq!(crate::derive::counter() - fresh, 6);
                assert_eq!(crate::auto::work() - before, 2);
                assert!(script(&missing, "assumption", || Err("missing".into())).is_err());
                assert!(script(&goal, "other", || Err("changed".into())).is_err());
                let other = request(&u, &t);
                assert!(script(&other, "assumption", || Err("new goal".into())).is_err());
                crate::cert::driver(false);
                crate::cert::leave();
                true
            }));
        }
        assert!(script(&goal, "assumption", || Err("finished".into())).is_err());
        Ok(())
    }

    #[test]
    fn fragment_context_tracks_effective_search_options() {
        let mut seen = std::collections::BTreeSet::new();
        let keys = crate::request::Search::OPTIONS;
        for mask in 0..1 << keys.len() {
            let options = keys.into_iter().enumerate().map(|(i, key)| {
                (key.to_owned(), Some(if mask & (1 << i) == 0 { "0".into() } else { "1".into() }))
            });
            crate::request::begin(options.collect());
            let current = context("unit_body.holproof", &[], &[]);
            crate::request::finish();
            assert!(seen.insert(current));
        }
    }

    #[test]
    fn deferred_implications_are_confined_to_compact_retriable_requests() {
        let mut cache = Fragments::default();
        for disabled in [None, Some(("PEL_LABEL_COMPACT", "0")), Some(("PEL_EDIT_CHAIN", "0")), Some(("PEL_CERT_TOP", "off")), Some(("PEL_LABEL_GIVEN", "proofs")), Some(("PEL_ADMIT", "1"))] {
            let mut options = vec![("PEL_LABEL_COMPACT", "1"), ("PEL_EDIT_CHAIN", "1")];
            options.extend(disabled);
            assert!(session(&mut cache, &options, || {
                assert!(!defer_implications());
                crate::cert::enter(None);
                assert!(!defer_implications());
                crate::cert::driver(true);
                assert_eq!(defer_implications(), disabled.is_none());
                crate::cert::enter(None);
                assert!(!defer_implications());
                crate::cert::leave();
                crate::cert::driver(false);
                crate::cert::leave();
                true
            }));
        }
        assert!(!defer_implications());
    }

    #[test]
    fn loop_changes_follow_the_measure_and_only_committed_imports() -> Res<()> {
        let _ = Context::new()?;
        let t = term("T")?;
        let u = term("F")?;
        let key = loop_key("run", 1, &t, &u);
        let mut cache = Fragments::default();
        let options = [("PEL_EDIT_LOOPS", "1")];
        let bind_run = |code: &str, contract: &str| {
            bind("run_body.holproof", &[(&"run_code.lib".into(), "code".into()), (&"run_face.lib".into(), "face".into())], &[code.into(), contract.into()]);
        };
        let mut changes = Modified::default();
        changes.regs.insert(5);
        changes.cells.entry("stack".into()).or_default().insert(7);
        assert!(session(&mut cache, &options, || {
            bind_run("first", "a");
            remember_modified(key, &changes);
            assert!(modified(key).is_none());
            true
        }));
        assert!(!session(&mut cache, &options, || {
            bind_run("second", "a");
            assert!(modified(key).as_ref() == Some(&changes));
            assert!(crate::cert::skipped());
            for other in [loop_key("run", 0, &t, &u), loop_key("run", 1, &u, &u), loop_key("run", 1, &t, &t)] {
                assert!(modified(other).is_none());
            }
            remember_modified(key, &Modified::default());
            false
        }));
        assert!(!session(&mut cache, &options, || {
            bind_run("first", "b");
            assert!(modified(key).is_none());
            remember_modified(key, &Modified::default());
            false
        }));
        assert!(session(&mut cache, &options, || {
            bind_run("third", "a");
            assert!(modified(key).as_ref() == Some(&changes));
            true
        }));
        assert!(cache.loops.is_empty());
        assert!(modified(key).is_none());
        Ok(())
    }

    #[test]
    fn loop_inputs_isolate_import_changes_and_allow_operand_generalization() {
        let scope = |kind, lib: &[(&str, &str)]| {
            let names = lib.iter().map(|(name, _)| name.to_string()).collect::<Vec<_>>();
            let libs = names.iter().map(|name| (name, String::new())).collect::<Vec<_>>();
            let keys = lib.iter().map(|(_, key)| key.to_string()).collect::<Vec<_>>();
            loop_inputs(kind, &libs, &keys)
        };
        let f = ("run_face.lib", "face");
        let other = ("callee_code.lib", "other");
        let local = ("run_code.lib", "first");
        let loading = ("run_loading.lib", "second");
        let id = scope("run_body.holproof", &[f, local, loading, other]);
        assert!(id.is_some());
        assert_eq!(id, scope("run_operand.holproof", &[f, other]));
        assert_eq!(id, scope("run_body.holproof", &[f, ("run_code.lib", "third"), other]));
        assert_ne!(id, scope("run_body.holproof", &[f, local, ("callee_code.lib", "changed")]));
        assert_ne!(id, scope("run_operand.holproof", &[other, f]));
        assert_ne!(id, scope("test_operand.holproof", &[f, other]));
        assert!(scope("run_operand.holproof", &[f, loading]).is_none());
        assert!(scope("run_body.holproof", &[local, local]).is_none());
        assert!(scope("run_face.holproof", &[other]).is_none());
        assert!(loop_inputs("run_body.holproof", &[], &["key".into()]).is_none());
    }

    #[test]
    fn loop_advice_has_a_fixed_budget_and_excludes_large_cells() {
        let mut cache = Fragments::default();
        assert!(session(&mut cache, &[("PEL_EDIT_LOOPS", "1")], || {
            bind("run_body.holproof", &[], &[]);
            let mut m = Modified::default();
            m.whole.insert("x".repeat(8193));
            remember_modified(80, &m);
            m.whole.clear();
            m.cells.entry("p".into()).or_default().insert(64);
            remember_modified(81, &m);
            m.cells.clear();
            for i in 0..5 {
                m.cells.insert(i.to_string(), (0..64).collect());
            }
            remember_modified(82, &m);
            for i in 0..48 {
                remember_modified(i, &Modified::default());
            }
            true
        }));
        assert_eq!(cache.loops.len(), 32);
        assert!(cache.loops.keys().all(|&i| i < 32));
    }

    #[test]
    fn groups_rebuild_ordered_facts_and_discard_failed_transactions() -> Res<()> {
        let _ = Context::new()?;
        let t = term("T")?;
        let g = request(&t, &t);
        let first = Thm::refl(&t)?;
        let second = Thm::assume(first.concl())?;
        let yes = vec![first.clone(), second.clone(), first.clone()];
        let no = vec![second.clone(), first.clone()];
        assert!(assumptions(&g, &yes));
        assert!(!assumptions(&g, &no));
        let mut cache = Fragments::default();
        let thms = BTreeMap::new();
        let solve = || {
            crate::auto::tick(321);
            crate::derive::advance(3);
            yes.clone()
        };
        assert!(!batch(&mut cache, || {
            derive(&g, "facts", &thms, solve);
            false
        }));
        assert!(cache.groups.is_empty());
        assert!(batch(&mut cache, || {
            derive(&g, "facts", &thms, solve);
            derive(&g, "facts", &thms, || {
                crate::auto::tick(200);
                no.clone()
            });
            true
        }));
        assert_eq!(cache.groups.len(), 1);
        let charge = cache.groups_size;
        assert!(charge > 0);
        for commit in [false, true] {
            assert_eq!(
                batch(&mut cache, || {
                    let fresh = crate::derive::counter();
                    let work = crate::auto::work();
                    let rebuilt = derive(&g, "facts", &thms, || panic!("lost ordered proof"));
                    assert_eq!(crate::derive::counter() - fresh, 3);
                    assert_eq!(crate::auto::work() - work, 321);
                    assert_eq!(rebuilt.len(), yes.len());
                    for (a, b) in rebuilt.iter().zip(&yes) {
                        assert_eq!(a.statement(), b.statement());
                        assert!(!std::ptr::eq(a.step(), b.step()));
                    }
                    assert!(std::ptr::eq(rebuilt[0].step(), rebuilt[2].step()));
                    assert!(derive(&g, "facts", &thms, Vec::new).is_empty());
                    assert!(derive(&g, "different", &thms, Vec::new).is_empty());
                    commit
                }),
                commit
            );
            assert_eq!(cache.groups_size, charge);
        }
        let stale = Plan::of_many(&no, &Local::default()).unwrap();
        Arc::get_mut(cache.groups.values_mut().next().unwrap()).unwrap().plan = stale;
        assert!(batch(&mut cache, || {
            assert!(derive(&g, "facts", &thms, Vec::new).is_empty());
            true
        }));
        assert!(cache.groups.is_empty());
        assert_eq!(cache.groups_size, 0);
        Ok(())
    }

    #[test]
    fn arithmetic_advice_is_transactional_and_cannot_decide_a_goal() {
        let mut cache = Fragments::default();
        let key = (3, 7);
        assert!(batch(&mut cache, || {
            assert!(!arithmetic_active());
            crate::cert::enter(None);
            assert!(arithmetic_active());
            arithmetic_seen(key, Some((512, 22)));
            assert!(!arithmetic_skip(key));
            crate::cert::leave();
            true
        }));
        assert!(!batch(&mut cache, || {
            crate::cert::enter(None);
            let start = crate::auto::work();
            let counter = crate::derive::counter();
            assert!(!arithmetic_skip((4, 7)));
            assert!(!arithmetic_skip((3, 8)));
            assert!(arithmetic_skip(key));
            assert!(crate::cert::skipped());
            assert_eq!(crate::auto::work(), start + 512);
            assert_eq!(crate::derive::counter(), counter + 22);
            assert!(!arithmetic_skip(key));
            arithmetic_seen(key, None);
            crate::cert::leave();
            false
        }));
        assert_eq!(cache.arithmetic[&key], Some((512, 22)));
        assert!(session(&mut cache, &[("PEL_CERT_TOP", "off")], || {
            assert!(!arithmetic_active());
            assert!(!arithmetic_skip(key));
            true
        }));
        assert!(batch(&mut cache, || {
            crate::cert::enter(Some(vec![]));
            assert!(!arithmetic_active());
            crate::cert::leave();
            crate::cert::enter(None);
            assert!(arithmetic_skip(key));
            arithmetic_seen(key, None);
            arithmetic_seen(key, Some((512, 22)));
            for i in 0..5000 {
                arithmetic_seen((i, 0), Some((512, 32)));
            }
            crate::cert::leave();
            true
        }));
        assert_eq!(cache.arithmetic.len(), 4096);
        assert_eq!(cache.arithmetic[&key], None);
        assert!(batch(&mut cache, || {
            crate::cert::enter(None);
            assert!(!arithmetic_skip(key));
            crate::cert::leave();
            true
        }));
        assert!(cache.arithmetic.is_empty());
    }

    #[test]
    fn large_groups_check_exact_hypotheses_before_inserting_each_conclusion() -> Res<()> {
        let _ = Context::new()?;
        let t = term("T")?;
        let g = request(&t, &t);
        let a = Thm::refl(&t)?;
        let b = Thm::assume(a.concl())?;
        let mut list = vec![Thm::assume(&t)?; 300];
        list.extend([a, b]);
        assert!(assumptions(&g, &list));
        list.swap(300, 301);
        assert!(!assumptions(&g, &list));
        list.insert(300, Thm::assume(&term("F")?)?);
        assert!(!assumptions(&g, &list));
        Ok(())
    }

    #[test]
    fn recipe_is_rebuilt_from_used_hypotheses_and_script() -> Res<()> {
        let _ = Context::new()?;
        let yes = term("T")?;
        let no = term("F")?;
        let g = request(&yes, &no);
        let mut cache = Fragments::default();
        let th = Thm::assume(&yes)?;
        assert!(session(&mut cache, &[], || {
            let mut attempt = begin(&g, 9, true);
            crate::derive::advance(4);
            crate::auto::tick(514);
            attempt.finish(&g, &Ok(th.clone()));
            true
        }));
        assert_eq!(cache.saved.len(), 1);
        assert!(session(&mut cache, &[], || {
            let new = request(&yes, &yes);
            let fresh = crate::derive::counter();
            let work = crate::auto::work();
            let mut attempt = begin(&new, 9, true);
            let rebuilt = attempt.reuse(&new, &BTreeMap::new()).unwrap();
            assert_eq!(rebuilt.statement(), th.statement());
            assert!(!std::ptr::eq(rebuilt.step(), th.step()));
            assert_eq!(crate::derive::counter(), fresh + 4);
            assert_eq!(crate::auto::work() - work, 514);
            attempt.finish(&new, &Ok(rebuilt));
            let mut stale = g.clone();
            stale.asms.remove(0);
            for (input, script, eligible) in [(&stale, 9, true), (&g, 1, true), (&g, 9, false)] {
                let mut attempt = begin(input, script, eligible);
                assert!(attempt.reuse(input, &BTreeMap::new()).is_none());
                attempt.finish(input, &Err("not attempted".into()));
            }
            true
        }));
        Ok(())
    }

    #[test]
    fn valid_hashes_cannot_replace_a_changed_assumption_or_conclusion() -> Res<()> {
        let _ = Context::new()?;
        let yes = term("T")?;
        let no = term("F")?;
        let assumed = Thm::assume(&no)?;
        let mut cache = Fragments::default();
        for wrong in [assumed, Thm::deduct(&Thm::assume(&yes)?, &Thm::assume(&no)?)?] {
            let mut g = request(&yes, &yes);
            if wrong.concl() != &no {
                g.concl = wrong.concl().clone();
            }
            let key = (1, hash(&g.concl));
            let plan = Plan::of(&wrong, &Local::default()).unwrap();
            cache.add(
                key,
                Arc::new(Entry {
                    plan,
                    fresh: 0,
                    work: 0,
                    hyps: vec![],
                }),
            );
            assert!(session(&mut cache, &[], || {
                let mut attempt = begin(&g, 1, true);
                assert!(attempt.reuse(&g, &BTreeMap::new()).is_none());
                attempt.finish(&g, &Err("stale".into()));
                true
            }));
        }
        Ok(())
    }

    #[test]
    fn rebinds_imports_and_seals_to_the_current_recording() -> Res<()> {
        use std::fs;
        use std::time::{SystemTime, UNIX_EPOCH};
        fn transferable<T: Send + Sync>() {}
        transferable::<Fragments>();
        let _ = Context::new()?;
        let time = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("pel-record-{time}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let tmp = dir.join("trace.part");
        let out = dir.join("trace");
        let x = Term::var("x", pel_hol::term::Type::bool())?;
        let identity = Thm::refl(&Term::abs(&x, &x)?)?;
        trace::record(&tmp, Default::default())?;
        let outer = trace::seal(&identity)?;
        let known = trace::external("identity", identity.concl())?;
        let lemma = Thm::trans(&outer, &known)?;
        let sealed = trace::seal(&lemma)?;
        let Step::Sealed(i) = sealed.step() else { unreachable!() };
        let local = Local::from_iter([(*i, lemma)]);
        let plan = Plan::of(&sealed, &local).unwrap();
        trace::finish(&out, &[("result".into(), sealed, true)])?;
        assert!(plan.inputs(&FxMap::default()).is_none());
        trace::record(&tmp, Default::default())?;
        let changed = trace::seal(&Thm::refl(&term("F")?)?)?;
        let mut roots = FxMap::from_iter([(signature(&changed), changed.clone())]);
        assert!(plan.inputs(&roots).is_none());
        let moved = trace::seal(&identity)?;
        roots.insert(signature(&moved), moved);
        let refs = plan.inputs(&roots).unwrap();
        assert!(plan.run(&BTreeMap::new(), &refs).is_err());
        let mut imports = BTreeMap::from([("identity".into(), changed)]);
        assert!(plan.run(&imports, &refs).is_err());
        imports.insert("identity".into(), identity.clone());
        let rebuilt = plan.run(&imports, &refs)?;
        assert_eq!(rebuilt.statement(), identity.statement());
        assert!(matches!(rebuilt.step(), Step::Sealed(3)));
        trace::finish(&out, &[("result".into(), rebuilt, true)])?;
        let proof = fs::read_to_string(&out).unwrap();
        fs::remove_dir_all(&dir).unwrap();
        assert!(proof.lines().any(|s| s.starts_with("seal 2 ")));
        assert!(proof.lines().any(|s| s.starts_with("seal 3 ")));
        assert!(!proof.contains("identity"));
        Ok(())
    }

    #[test]
    fn replacing_a_plan_releases_its_charge_and_growth_is_bounded() -> Res<()> {
        let _ = Context::new()?;
        let th = Thm::refl(&term("T")?)?;
        let plan = Plan::of(&th, &Local::default()).unwrap();
        let entry = Arc::new(Entry {
            plan,
            work: 600,
            fresh: 1,
            hyps: vec![3],
        });
        let mut cache = Fragments::default();
        cache.add((1, 2), entry.clone());
        let size = cache.bytes;
        for _ in 0..300 {
            cache.add((1, 2), entry.clone());
        }
        assert_eq!((cache.saved.len(), cache.bytes), (1, size));
        for n in 1..1000 {
            cache.add((0, n), entry.clone());
            assert!(cache.saved.len() <= 256);
            assert_eq!(cache.bytes, cache.saved.len() * size);
        }
        Ok(())
    }

    #[test]
    fn advice_follows_the_ordered_imports_except_for_the_edited_code() {
        let id = |target: &str, files: &[&str], hashes: &[&str]| {
            let names: Vec<_> = files.iter().map(|p| p.to_string()).collect();
            let libraries: Vec<_> = names.iter().map(|p| (p, String::new())).collect();
            let keys: Vec<_> = hashes.iter().map(|s| s.to_string()).collect();
            context(target, &libraries, &keys)
        };
        let target = "out/f_body.holproof";
        let names = &["base.lib", "in/f_code.lib", "g_face.lib", "g_code.lib"];
        let base = id(target, names, &["a", "b", "c", "d"]);
        assert_eq!(base, id("old/f_body.holproof", names, &["a", "e", "c", "d"]));
        for keys in [["a", "b", "d", "c"], ["a", "b", "x", "d"], ["x", "b", "c", "d"], ["a", "b", "c", "x"]] {
            assert_ne!(base, id(target, names, &keys));
        }
        assert_ne!(base, id("g_body.holproof", names, &["a", "b", "c", "d"]));
        let repeated = &["f_code.lib", "sub/f_code.lib"];
        assert_ne!(id(target, repeated, &["a", "b"]), id(target, repeated, &["a", "z"]));
        assert_ne!(id(target, repeated, &["a", "b"]), id(target, repeated, &["z", "b"]));
    }

    #[test]
    fn rejected_context_cannot_replace_installed_plans() {
        let mut cache = Fragments::default();
        let name = "g_face.lib".to_string();
        let imports = &[(&name, String::new())];
        for (key, previous, commit) in [("a", false, true), ("b", false, false), ("a", true, true), ("b", false, true), ("a", false, true)] {
            assert_eq!(session(&mut cache, &[], || {
                bind("out/f_body.holproof", imports, &[key.into()]);
                assert_eq!(failed("prior goal"), previous);
                remember_failure("prior goal", 500, 1);
                commit
            }), commit);
        }
    }

    #[test]
    fn failed_transactions_and_explicit_proofs_do_not_share_hints() -> Res<()> {
        let _ = Context::new()?;
        let t = term("T")?;
        let g = request(&t, &t);
        let mut cache = Fragments::default();
        assert!(!session(&mut cache, &[], || {
            let mut attempt = begin(&g, 2, true);
            crate::auto::tick(500);
            attempt.finish(&g, &Thm::assume(&t));
            remember_failure("bad", 451, 1);
            false
        }));
        assert!(cache.saved.is_empty() && cache.failures.is_empty());
        assert!(session(&mut cache, &[], || {
            remember_failure("old", 501, 1);
            remember_failure("tiny", 2, 0);
            assert!(failed("old") && !failed("tiny"));
            true
        }));
        assert_eq!(cache.failures.len(), 1);
        for setting in [("PEL_CERT_TOP", "off"), ("PEL_LABEL_GIVEN", "proofs")] {
            assert!(session(&mut cache, &[setting], || {
                assert!(!failed("old"));
                assert!(begin(&g, 2, true).key.is_none());
                true
            }));
        }
        assert!(session(&mut cache, &[], || {
            assert!(failed("old"));
            for n in 0..5000 {
                remember_failure(&n.to_string(), 65, 1);
            }
            true
        }));
        assert_eq!(cache.failures.len(), 4096);
        assert!(session(&mut cache, &[], || true));
        assert!(cache.failures.is_empty());
        Ok(())
    }
}
