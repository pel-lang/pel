use crate::simplex::{Answer, Conflict, Rat, Simplex};
use pel_hol::term::FxMap;
use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

const BYTES: usize = 8 << 20;
const ENTRIES: usize = 4096;

#[derive(Clone)]
struct Identity(Arc<()>);

impl PartialEq for Identity {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Identity {}

impl Hash for Identity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

type Row = (Vec<(usize, i128)>, i128);

#[derive(Eq, PartialEq, Hash)]
struct Extension {
    parent: Option<Identity>,
    base: usize,
    rows: Arc<Vec<Row>>,
}

#[derive(Clone)]
enum Saved {
    Open(Identity, Arc<[(usize, Rat)]>),
    Closed(Conflict),
}

#[derive(Clone)]
struct Result {
    saved: Saved,
    steps: u64,
}

#[derive(Default)]
struct Page {
    entries: FxMap<Extension, Result>,
    weight: usize,
}

#[derive(Default)]
pub struct Tableaux {
    recent: Page,
    previous: Page,
}

thread_local! {
    static WORKER: RefCell<Option<Tableaux>> = const { RefCell::new(None) };
}

impl Tableaux {
    pub fn scoped<T>(&mut self, f: impl FnOnce() -> T) -> T {
        let saved = WORKER.replace(Some(std::mem::take(self)));
        let result = f();
        *self = WORKER.replace(saved).unwrap_or_default();
        result
    }

    fn get(&self, key: &Extension) -> Option<Result> {
        self.recent.entries.get(key).or_else(|| self.previous.entries.get(key)).cloned()
    }

    fn put(&mut self, key: Extension, result: Result) -> bool {
        let weight = 512
            + key.rows.capacity() * std::mem::size_of::<Row>()
            + key.rows.iter().map(|(row, _)| row.capacity() * 32).sum::<usize>()
            + match &result.saved {
                Saved::Open(_, p) => std::mem::size_of_val(&**p),
                Saved::Closed(parts) => parts.capacity() * 32,
            };
        if weight > BYTES / 4 {
            return false;
        }
        if weight + self.recent.weight > BYTES || self.recent.entries.len() >= ENTRIES {
            self.previous = std::mem::take(&mut self.recent);
        }
        self.recent.weight += weight;
        self.recent.entries.insert(key, result);
        true
    }
}

#[derive(Clone, Default)]
pub(super) struct State {
    value: Simplex,
    pending: Vec<(usize, Arc<Vec<Row>>)>,
    identity: Option<Identity>,
    cached: Option<Arc<[(usize, Rat)]>>,
    count: usize,
}

fn solve(lp: &mut Simplex, base: usize, rows: &[Row], count: bool) -> Answer {
    for (n, (row, k)) in rows.iter().enumerate() {
        let answer = lp.assert(row, *k, base + n);
        if !matches!(answer, Answer::Open) {
            return answer;
        }
    }
    if count { lp.solve() } else { lp.restore() }
}

impl State {
    pub(super) fn natural(&self) -> bool {
        let valid = |(_, v): (usize, Rat)| v.d == 1 && v.n >= 0;
        match &self.cached {
            Some(values) => values.iter().copied().all(valid),
            None => self.value.coordinates().all(valid),
        }
    }

    pub(super) fn point(&self) -> HashMap<usize, Rat> {
        match &self.cached {
            Some(values) => values.iter().copied().collect(),
            None => self.value.point(),
        }
    }

    pub(super) fn extend(&mut self, rows: Vec<Row>) -> Answer {
        let base = self.count;
        self.count += rows.len();
        let key = Extension { parent: self.identity.take(), base, rows: Arc::new(rows) };
        let active = (base == 0 || key.parent.is_some()) && WORKER.with_borrow(Option::is_some);
        if active {
            if let Some(result) = WORKER.with_borrow(|c| c.as_ref()?.get(&key)) {
                crate::auto::tick(result.steps);
                return match result.saved {
                    Saved::Open(id, point) => {
                        crate::stats::count("reused simplex state");
                        self.pending.push((base, key.rows));
                        self.identity = Some(id);
                        self.cached = Some(point);
                        Answer::Open
                    }
                    Saved::Closed(parts) => {
                        crate::stats::count("reused simplex conflict");
                        Answer::Conflict(parts)
                    }
                };
            }
            crate::stats::count("simplex miss");
        }
        self.cached = None;
        for (at, prefix) in self.pending.drain(..) {
            crate::stats::count("simplex restored");
            if !matches!(solve(&mut self.value, at, &prefix, false), Answer::Open) {
                return Answer::Unknown;
            }
        }
        let before = crate::auto::work();
        let answer = solve(&mut self.value, base, &key.rows, true);
        if active {
            let steps = crate::auto::work() - before;
            let saved = match &answer {
                Answer::Open => {
                    let id = Identity(Arc::new(()));
                    self.identity = Some(id.clone());
                    Saved::Open(id, self.value.coordinates().collect())
                }
                Answer::Conflict(parts) => Saved::Closed(parts.clone()),
                Answer::Unknown => return answer,
            };
            if !WORKER.with_borrow_mut(|c| c.as_mut().is_some_and(|c| c.put(key, Result { saved, steps }))) {
                self.identity = None;
            }
        }
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extend(first: i128, next: i128) -> (State, Answer) {
        let mut root = State::default();
        assert!(matches!(root.extend(vec![(vec![(0, 1)], -first)]), Answer::Open));
        let mut suffix = root.clone();
        let answer = suffix.extend(vec![(vec![(0, -1)], next)]);
        assert_eq!(root.point()[&0], Rat::int(first));
        (root, answer)
    }

    #[test]
    fn natural_coordinates_are_checked_on_cold_and_reused_tableaux() {
        let mut cache = Tableaux::default();
        for cached in [false, true] {
            cache.scoped(|| {
                for (weight, offset, expected) in [(2, 1, false), (1, 1, true), (1, -1, false)] {
                    let mut state = State::default();
                    let rows = vec![(vec![(0, weight)], -offset), (vec![(0, -weight)], offset)];
                    assert!(matches!(state.extend(rows), Answer::Open));
                    assert_eq!(state.cached.is_some(), cached);
                    assert_eq!(state.natural(), expected);
                }
            });
        }
    }

    #[test]
    fn parent_identity_survives_workers_and_separates_equal_suffixes() {
        let mut cache = Tableaux::default();
        let (root, answer) = cache.scoped(|| extend(4, 3));
        let Answer::Conflict(parts) = answer else { panic!() };
        assert_eq!(cache.recent.entries.len(), 2);
        let (mut cache, hit, other, equal) = std::thread::spawn(move || {
            let hit = cache.scoped(|| extend(4, 3));
            let other = cache.scoped(|| extend(1, 3));
            let equal = cache.scoped(|| extend(4, 4));
            (cache, (hit.0.identity, hit.1), (other.0.identity, other.1), equal.1)
        }).join().unwrap();
        assert!(root.identity == hit.0);
        assert!(matches!(hit.1, Answer::Conflict(ref prior) if *prior == parts));
        assert!(root.identity != other.0);
        assert!(matches!(other.1, Answer::Open));
        assert!(matches!(equal, Answer::Open));
        assert_eq!(cache.recent.entries.len(), 5);
        assert!(WORKER.with_borrow(Option::is_none));
        cache.scoped(|| {
            let mut sibling = root.clone();
            assert!(matches!(sibling.extend(vec![(vec![(1, -1)], 3)]), Answer::Open));
        });
        assert_eq!(cache.recent.entries.len(), 6);
    }

    #[test]
    fn conflicts_keep_current_constraint_numbers_after_eviction() {
        let mut cache = Tableaux::default();
        for i in 0..5 * ENTRIES {
            let (root, answer) = cache.scoped(|| extend(i as i128 + 1, i as i128));
            assert!(root.identity.is_some());
            assert!(matches!(answer, Answer::Conflict(_)));
            for page in [&cache.previous, &cache.recent] {
                assert!(page.entries.len() <= ENTRIES && page.weight <= BYTES);
            }
        }
        cache.scoped(|| {
            for before in [0, 1, 2, 1, 0, 2] {
                let mut state = State::default();
                let mut rows = vec![(vec![], 0); 3];
                rows[before].1 = -1;
                let Answer::Conflict(parts) = state.extend(rows) else { panic!() };
                assert_eq!(parts, [(before, 1)]);
            }
        });
    }

    #[test]
    fn cached_pivots_cost_the_same_as_search_and_restore_only_once() {
        let mut cache = Tableaux::default();
        let run = |n| {
            let mut state = State::default();
            let start = crate::auto::work();
            let left = vec![(vec![(0, 1), (1, 1)], -4)];
            assert!(matches!(state.extend(left), Answer::Open));
            let middle = crate::auto::work();
            assert!(middle > start + 1);
            let right = vec![(vec![(0, -1)], n), (vec![(1, -1)], 1)];
            assert!(matches!(state.extend(right), Answer::Conflict(_)));
            let end = crate::auto::work();
            assert!(end > middle);
            (middle - start, end - middle)
        };
        let first = run(1);
        let second = run(2);
        assert_eq!(cache.scoped(|| run(1)), first);
        assert_eq!(cache.recent.entries.len(), 2);
        assert_eq!(cache.scoped(|| run(1)), first);
        assert_eq!(cache.scoped(|| run(2)), second);
        assert_eq!(cache.recent.entries.len(), 3);
        let start = crate::auto::work();
        let saved = crate::auto::step_limit(Some(start + first.0 + first.1 - 1));
        assert!(!crate::auto::late());
        assert_eq!(cache.scoped(|| run(1)), first);
        assert!(crate::auto::late());
        crate::auto::step_limit(saved);
        crate::auto::revive();
    }

    #[test]
    fn enabled_and_uncached_sequences_agree() {
        let mut cache = Tableaux::default();
        for n in 0..48 {
            let mut reference = State::default();
            let mut candidate = State::default();
            for step in 0..16 {
                let i = (n * 7 + step * 5) % 8;
                let j = (i + step % 7 + 1) % 8;
                let terms = if i < j { vec![(i, 1), (j, -1)] } else { vec![(j, -1), (i, 1)] };
                let row = vec![(terms, ((n + step) % 4) as i128 - 2)];
                let trusted = reference.extend(row.clone());
                let cached = cache.scoped(|| candidate.extend(row));
                match (trusted, cached) {
                    (Answer::Open, Answer::Open) => assert_eq!(candidate.point(), reference.point()),
                    (Answer::Conflict(a), Answer::Conflict(b)) => {
                        assert_eq!(a, b);
                        break;
                    }
                    (Answer::Unknown, Answer::Unknown) => break,
                    _ => panic!(),
                }
            }
        }
    }
}
