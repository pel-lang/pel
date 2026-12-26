use super::solve::{Known, Solver};
use super::{Claim, Flow, Item, Node};
use crate::model::{Reason, Signature};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Clause {
    Given,
    Requires(usize, usize),
    Ensures(usize, usize),
    Stated(usize, usize, usize),
}

#[derive(Clone, Debug, Default)]
pub(super) struct Sources {
    pub part: usize,
    pub needs: BTreeMap<(usize, usize), Clause>,
    pub inlined: BTreeMap<(usize, usize), usize>,
    pub stated: BTreeMap<(usize, usize), Clause>,
    pub globals: BTreeMap<usize, Clause>,
    pub kept: BTreeSet<(usize, usize)>,
}

pub(super) type Loose = BTreeSet<Clause>;
pub(super) type Places = BTreeSet<(usize, usize)>;

struct Job {
    place: (usize, usize),
    known: Known,
    goal: Claim,
}

impl Flow {
    pub(super) fn loosen(&self, open: &Places, given: &[usize], loose: &mut Loose) {
        let own = self.sources.part;
        loose.extend(open.iter().filter_map(|at| self.sources.needs.get(at)));
        loose.extend(given.iter().map(|&j| Clause::Requires(own, j)));
    }

    fn firm(&self, open: &Places, loose: &Loose) -> Flow {
        let mut out = self.clone();
        out.rich = true;
        let held = |c: Option<&Clause>| c.is_none_or(|c| !loose.contains(c));
        let mut at = 0..;
        let globals = &self.sources.globals;
        out.globals
            .retain(|_| held(globals.get(&at.next().unwrap_or(0))));
        let none = out.constant(0);
        for (k, block) in out.blocks.iter_mut().enumerate() {
            block.notes.clear();
            block.inferred.clear();
            let mut at = 0..;
            block.stated.retain(|_| {
                let place = (k, at.next().unwrap_or(0));
                let own = Clause::Stated(self.sources.part, place.0, place.1);
                match self.sources.stated.get(&place) {
                    Some(clause) => held(Some(clause)),
                    None => self.sources.kept.contains(&place) && held(Some(&own)),
                }
            });
            for (i, item) in block.items.iter_mut().enumerate() {
                let bare = match item {
                    Item::Need(_, why, _) => *why == Reason::Progress || open.contains(&(k, i)),
                    Item::Learned(..) => true,
                    _ => false,
                };
                if bare {
                    *item = Item::Test(none);
                }
            }
        }
        out.infer();
        out
    }

    fn duties_asked(&self, firm: &Flow, signature: &Signature) -> Vec<Job> {
        let mut jobs = Vec::new();
        let mask = signature.write_set().unwrap_or_default();
        let fixed = signature.buffers.iter();
        let fixed = fixed.filter(|b| !signature.writes(b.region));
        let fixed = fixed.map(|b| (b.region, signature.excludes(b.region)));
        let fixed = fixed.collect::<Vec<_>>();
        for &k in &self.order {
            let mut scope = BTreeSet::new();
            let mut at = Some(k);
            while let Some(j) = at {
                scope.extend(self.blocks[j].owned());
                at = self.blocks[j].above;
            }
            let scope = scope.into_iter().collect::<Vec<_>>();
            let mut known = firm.known(k, &scope);
            known.mask.clone_from(&mask);
            known.fixed.clone_from(&fixed);
            let memory = self.blocks[k].memory.into_iter();
            known.live = memory.filter(|&m| self.node(m) != Node::Memory).collect();
            let items = self.blocks[k].items.iter().zip(&firm.blocks[k].items);
            for (i, (item, held)) in items.enumerate() {
                match item {
                    Item::Need(_, why, claim) if *why != Reason::Progress => jobs.push(Job {
                        place: (k, i),
                        known: known.clone(),
                        goal: claim.clone(),
                    }),
                    Item::Write(x) => known.live.push(*x),
                    _ => {}
                }
                known.claims.extend(held.claim());
            }
        }
        jobs
    }

    pub(super) fn sieve(&self, signature: &Signature, open: &Places, loose: &Loose) -> Places {
        let firm = self.firm(open, loose);
        let jobs = self.duties_asked(&firm, signature);
        let base = firm.globals.clone();
        let next = AtomicUsize::new(0);
        let found = Mutex::new(Places::new());
        let source = Mutex::new(firm);
        let workers = super::proof::workers().min(jobs.len().div_ceil(8));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let flow = source.lock().expect("graph").clone();
                    let mut own = Vec::new();
                    crate::heap::begin();
                    while let Some(job) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                        if Solver::quickly(&flow, &job.known, &base, &job.goal) {
                            own.push(job.place);
                        }
                    }
                    found.lock().expect("places").extend(own);
                });
            }
        });
        found.into_inner().expect("places")
    }
}
