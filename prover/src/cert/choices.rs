use super::{common, hashes, norm, Entry, Frame, FRAMES, DRIVER, SKIPPED};
use crate::tactic::{nested, Cmd, Goal};
use crate::Res;
use pel_hol::term::{FxMap, Kind, Term};
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::sync::Arc;

const BYTES: usize = 2 << 20;
const LIMIT: usize = 512;

struct Advice {
    work: u64,
    conclusion: u64,
    hyps: Vec<u64>,
    tape: Vec<Entry>,
}

#[derive(Default)]
struct Page {
    used: usize,
    entries: FxMap<(u64, u64), Arc<Advice>>,
}

#[derive(Default)]
pub struct Choices {
    context: Option<[u8; 32]>,
    request: Option<[u8; 32]>,
    saved: Page,
    pending: Page,
}

thread_local! {
    static SESSION: RefCell<Option<Choices>> = const { RefCell::new(None) };
}

pub(super) fn bind(id: [u8; 32]) {
    SESSION.with_borrow_mut(|s| {
        if let Some(state) = s {
            state.request = Some(id);
        }
    });
}

fn head(mut t: &Term) -> u64 {
    let mut arity = 0;
    while let Kind::App(f, _) = t.kind() {
        t = f;
        arity += 1;
    }
    super::mix(norm(t), arity)
}

fn context(g: &Goal) -> Vec<u64> {
    let mut hyps: Vec<_> = g.asms.iter().map(|(_, t)| norm(t)).collect();
    hyps.sort_unstable();
    hyps
}

impl Advice {
    fn compatible(&self, g: &Goal) -> bool {
        let hyps = context(g);
        let n = common(&self.hyps, &hyps);
        let all = self.hyps.len() + hyps.len() - n;
        if self.conclusion == hashes(&g.concl).0 {
            return 4 * n >= 3 * all;
        }
        n >= 4 && 10 * n >= 9 * all
    }

    fn weight(&self) -> usize {
        256 + 8 * self.hyps.capacity() + self.tape.capacity() * std::mem::size_of::<Entry>()
            + self.tape.iter().map(|e| match e {
                Entry::Used(l) => l.capacity() * std::mem::size_of::<String>() + l.iter().map(String::capacity).sum::<usize>(),
                _ => 0,
            }).sum::<usize>()
    }
}

impl Page {
    fn add(&mut self, key: (u64, u64), hint: Arc<Advice>) {
        let before = self.entries.get(&key).map_or(0, |old| old.weight());
        let weight = hint.weight();
        if weight > BYTES / 8 {
            return;
        }
        if self.used - before + weight > BYTES || self.entries.len() == LIMIT && before == 0 {
            self.entries.clear();
            self.used = 0;
        } else {
            self.used -= before;
        }
        self.used += weight;
        self.entries.insert(key, hint);
    }
}

impl Choices {
    pub fn scoped(&mut self, f: impl FnOnce() -> bool) -> bool {
        if !super::on() || crate::request::var("PEL_CERT_TOP").as_deref() == Ok("off")
            || crate::request::var("PEL_LABEL_GIVEN").is_ok() || crate::quick::focus().is_some()
            || std::env::var("PEL_FRESH").as_deref() == Ok("1") {
            return f();
        }
        let old = SESSION.replace(Some(std::mem::take(self)));
        let ok = f();
        *self = SESSION.replace(old).unwrap_or_default();
        let batch = std::mem::take(&mut self.pending);
        let request = self.request.take();
        if ok {
            if request != self.context {
                self.saved = Page::default();
                self.context = request;
            }
            for (key, hint) in batch.entries {
                self.saved.add(key, hint);
            }
        }
        ok
    }
}

fn recording() -> Option<usize> {
    if !DRIVER.with(|f| f.get()) || !SESSION.with_borrow(Option::is_some) {
        return None;
    }
    FRAMES.with_borrow(|stack| {
        let frame = stack.last()?;
        (stack.len() == 2 && !frame.replay).then_some(frame.pos)
    })
}

fn replay(advice: &Advice, run: &mut impl FnMut() -> Res<Thm>) -> Option<Thm> {
    super::enter(Some(advice.tape.clone()));
    let proved = run();
    let Frame { mut tape, pos, .. } = FRAMES.with_borrow_mut(|stack| stack.pop().unwrap());
    let th = proved.ok()?;
    tape.truncate(pos);
    FRAMES.with_borrow_mut(|stack| {
        let parent = stack.last_mut().unwrap();
        parent.pos += tape.len();
        parent.tape.append(&mut tape);
    });
    SKIPPED.with(|s| s.set(true));
    Some(th)
}

pub(crate) fn block(g: &Goal, cmds: &[Cmd], mut run: impl FnMut() -> Res<Thm>) -> Res<Thm> {
    let Some(start) = recording() else { return run() };
    let [cmd @ Cmd::Or(_, _, id)] = cmds else { return run() };
    let key = (*id, head(&g.concl));
    let hint = SESSION.with_borrow(|s| s.as_ref().filter(|s| s.context == s.request)?.saved.entries.get(&key).cloned());
    if let Some(hint) = hint.filter(|h| h.compatible(g) && !nested(cmd)) {
        if let Some(th) = replay(&hint, &mut run) {
            crate::stats::count("replayed choice block");
            return Ok(th);
        }
        crate::stats::count("missed choice block");
        if crate::auto::late() {
            SKIPPED.with(|s| s.set(true));
            return Err("certificate: advice exhausted the search budget".into());
        }
    }
    let before = crate::auto::work();
    let proved = run()?;
    let work = crate::auto::work() - before;
    let count = super::mark().saturating_sub(start);
    if work >= 16_384 && (1..=512).contains(&count) && g.asms.len() <= 2_048 && !nested(cmd) {
        SESSION.with_borrow_mut(|s| {
            let Some(session) = s else { return };
            if session.pending.entries.get(&key).is_some_and(|e| e.work >= work) {
                return;
            }
            let tape = FRAMES.with_borrow(|f| f.last().unwrap().tape[start..].to_vec());
            let hint = Advice { work, conclusion: norm(&g.concl), hyps: context(g), tape };
            session.pending.add(key, Arc::new(hint));
            crate::stats::count("saved choice block");
        });
    }
    Ok(proved)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cert::{driver, enter, leave, mark, pick, reset, took, Route};
    use crate::syntax::term;

    fn requested(extra: &[(&str, &str)]) {
        let mut options = std::collections::HashMap::from([("PEL_LABEL_CERT".into(), Some("unused".into()))]);
        for (name, value) in extra {
            options.insert(name.to_string(), Some(value.to_string()));
        }
        crate::request::begin(options);
    }

    fn session(cache: &mut Choices, options: &[(&str, &str)], apply: impl FnOnce() -> bool) -> bool {
        requested(options);
        driver(true);
        enter(None);
        enter(None);
        let ok = cache.scoped(apply);
        leave();
        leave();
        driver(false);
        crate::request::finish();
        ok
    }

    fn candidate(g: &Goal) -> Advice {
        Advice { work: 50_000, conclusion: norm(&g.concl), hyps: context(g), tape: vec![Entry::Pick(1)] }
    }

    fn choices() -> Vec<Cmd> {
        let way = || Box::new(Cmd::Tac("assumption".into(), vec![], 1));
        vec![Cmd::Or(way(), way(), 7)]
    }

    #[test]
    fn changed_interfaces_cannot_select_an_old_branch() -> Res<()> {
        let mut cache = Choices::default();
        let g = Goal { asms: Default::default(), concl: term("p /\\ q")? };
        let cmds = choices();
        for (id, previous, commit) in [(1, None, true), (2, None, false), (1, Some(1), true), (2, None, true), (1, None, true)] {
            assert_eq!(session(&mut cache, &[], || {
                bind([id; 32]);
                block(&g, &cmds, || {
                    assert_eq!(pick()?, previous);
                    took(1);
                    crate::auto::tick(20_000);
                    Thm::assume(&g.concl)
                }).unwrap();
                commit
            }), commit);
        }
        Ok(())
    }

    #[test]
    fn replay_selects_an_alternative_and_rebuilds_the_current_theorem() -> Res<()> {
        let mut cache = Choices::default();
        let first = Goal { asms: Default::default(), concl: term("p /\\ q")? };
        let cmds = choices();
        assert!(session(&mut cache, &[], || {
            let result = block(&first, &cmds, || {
                assert_eq!(pick()?, None);
                took(1);
                crate::auto::tick(20_000);
                Thm::assume(&first.concl)
            });
            assert_eq!(mark(), 1);
            result.is_ok()
        }));
        assert_eq!(cache.saved.entries.len(), 1);
        assert!(session(&mut cache, &[], || {
            took(0);
            let result = block(&first, &cmds, || {
                assert_eq!(pick()?, Some(1));
                Thm::assume(&first.concl)
            }).unwrap();
            assert_eq!(result.hyps(), std::slice::from_ref(&first.concl));
            assert_eq!(mark(), 2);
            reset(1);
            assert_eq!(mark(), 1);
            let other = Goal { asms: Default::default(), concl: term("q /\\ p").unwrap() };
            let current = block(&other, &cmds, || {
                assert_eq!(pick()?, None);
                Thm::assume(&other.concl)
            }).unwrap();
            assert_eq!(current.concl(), &other.concl);
            true
        }));
        Ok(())
    }

    #[test]
    fn failed_hint_cannot_supply_a_verdict_or_corrupt_the_outer_tape() -> Res<()> {
        let mut cache = Choices::default();
        let goal = Goal { asms: Default::default(), concl: term("F")? };
        let cmds = choices();
        let key = (7, head(&goal.concl));
        cache.saved.add(key, Arc::new(candidate(&goal)));
        let mut calls = 0;
        assert!(!session(&mut cache, &[], || {
            took(0);
            let result = block(&goal, &cmds, || {
                calls += 1;
                let choice = pick()?;
                assert_eq!(choice, (calls == 1).then_some(1));
                Err("still unproved".into())
            });
            assert_eq!(mark(), 1);
            result.is_ok()
        }));
        assert_eq!(calls, 2);
        let saved = cache.saved.entries.len();
        assert!(!session(&mut cache, &[], || {
            let mut other = choices();
            if let Cmd::Or(_, _, id) = &mut other[0] { *id += 1; }
            block(&goal, &other, || {
                took(0);
                crate::auto::tick(100_000);
                Thm::assume(&goal.concl)
            }).unwrap();
            SESSION.with_borrow(|s| assert_eq!(s.as_ref().unwrap().pending.entries.len(), 1));
            false
        }));
        assert_eq!(cache.saved.entries.len(), saved);
        assert!(cache.pending.entries.is_empty());
        Ok(())
    }

    #[test]
    fn explicit_scripts_and_clean_retries_do_not_use_suggestions() -> Res<()> {
        let mut cache = Choices::default();
        let goal = Goal { asms: Default::default(), concl: term("T")? };
        let cmds = choices();
        cache.saved.add((7, head(&goal.concl)), Arc::new(candidate(&goal)));
        for option in [("PEL_CERT_TOP", "off"), ("PEL_LABEL_GIVEN", "file")] {
            assert!(session(&mut cache, &[option], || {
                assert!(!Route::active());
                block(&goal, &cmds, || {
                    assert_eq!(pick()?, None);
                    Thm::assume(&goal.concl)
                }).is_ok()
            }));
        }
        assert!(session(&mut cache, &[], || {
            assert!(Route::active());
            enter(Some(vec![Entry::Pick(0)]));
            assert!(!Route::active());
            let ok = block(&goal, &cmds, || {
                assert_eq!(pick()?, Some(0));
                Thm::assume(&goal.concl)
            }).is_ok();
            leave();
            ok
        }));
        Ok(())
    }

    #[test]
    fn suggestions_are_bounded_and_reject_unrelated_assumptions() -> Res<()> {
        let mut p = Page::default();
        let goal = Goal { asms: vec![("x".into(), term("T")?)].into(), concl: term("T")? };
        let hint = Arc::new(candidate(&goal));
        let other = Goal { asms: vec![("x".into(), term("F")?)].into(), concl: goal.concl.clone() };
        assert!(!hint.compatible(&other));
        for i in 0..(LIMIT as u64 * 3) {
            p.add((i, 0), hint.clone());
            p.add((i, 0), hint.clone());
            assert!(p.entries.len() <= LIMIT);
            assert_eq!(p.used, p.entries.len() * hint.weight());
        }
        let mut huge = candidate(&goal);
        huge.tape = vec![Entry::Used(vec!["x".repeat(BYTES / 8)])];
        p.add((0, 1), Arc::new(huge));
        assert!(!p.entries.contains_key(&(0, 1)));
        assert!(p.used <= BYTES);
        Ok(())
    }
}
