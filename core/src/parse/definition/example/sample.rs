use super::super::{Condition, Expr, Input, Word};
use super::input::Cells;
use super::{Argument, Frame, Generated, Guard, Issue, STEPS};
use crate::model::{Cmp, LONGEST};
use std::collections::BTreeSet;

mod entry;
mod search;
mod trace;

use search::{Search, Trace};

impl Generated {
    fn boundaries(&self, guards: &[(usize, Guard)]) -> Vec<u64> {
        let mut bases = vec![0; self.params.len()];
        let mut fuel = 4096usize;
        for _ in 0..self.params.len() {
            let values = self.sample(&bases, 0);
            let Ok(frame) = Frame::start(&self.params, &values) else {
                break;
            };
            let mut changed = false;
            for (_, guard) in guards {
                if fuel == 0 {
                    return bases;
                }
                fuel -= 1;
                let Guard::Test(_, Condition(a, cmp, b)) = guard else {
                    continue;
                };
                for (place, cmp, rhs) in [(a, *cmp, b), (b, cmp.reverse(), a)] {
                    if !matches!(cmp, Cmp::Ge | Cmp::Gt | Cmp::Eq) {
                        continue;
                    }
                    let at = self.params.iter().position(|param| match (param, place) {
                        (Input::Scalar(Word::Name(x, _)), Expr::Name(y)) => x == y,
                        (Input::Slice(s), Expr::Length(name)) => s.name == *name,
                        _ => false,
                    });
                    let Some(at) = at else { continue };
                    if let Ok(value) = frame.natural(rhs, &mut fuel) {
                        if let Ok(mut n) = u64::try_from(value) {
                            n = n.saturating_add(u64::from(cmp == Cmp::Gt));
                            if n > bases[at] {
                                bases[at] = n;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        bases
    }

    fn sample(&self, bases: &[u64], index: usize) -> Vec<Argument> {
        const EDGES: &[(u64, u64)] = &[
            (0, 0),
            (1, 1),
            (u64::MAX, 2),
            (1 << 63, 8),
            (2, 16),
            (64, 4),
            (63, 7),
            (255, 32),
            (8, 64),
            (16, 3),
            (32, 15),
            (u64::MAX - 1, 128),
        ];
        let group = index / EDGES.len();
        self.params
            .iter()
            .zip(bases)
            .enumerate()
            .map(|(i, (param, &base))| {
                let (n, len) = if group > self.params.len() {
                    let n = (index - (self.params.len() + 1) * EDGES.len()) as u64;
                    let n = n * (2 * i as u64 + 1);
                    (n, n)
                } else if group == 0 || group == i + 1 {
                    EDGES[index % EDGES.len()]
                } else {
                    (0, 0)
                };
                match param {
                    Input::Scalar(w) => {
                        let kind = w.shape();
                        let chosen = if n == 0 { base } else { n };
                        Argument::scalar(kind, chosen & kind.most()).unwrap()
                    }
                    Input::Slice(s) => {
                        let len = len.max(base).min(LONGEST / s.size.bytes() - 1);
                        let fill = n & (s.size.limit() - 1) as u64;
                        Argument::Slice(Cells::uniform(fill, len))
                    }
                }
            })
            .collect()
    }

    fn replay(&self, src: &str, guards: &[(usize, Guard)], report: &str) -> bool {
        let Some(line) = report.lines().next() else {
            return false;
        };
        let args = line.split_whitespace().skip(1).collect::<Vec<_>>();
        if 7 + args.iter().map(|s| 1 + s.len()).sum::<usize>() > 65536 {
            return false;
        }
        let Ok(values) = self.supplied(&args) else {
            return false;
        };
        let mut fuel = STEPS;
        let result = self.trial(guards, &values, &mut fuel);
        self.report(src, &values, result) == report
    }

    pub(in crate::parse::definition) fn witness(&self, src: &str) -> Result<String, String> {
        let guards =
            super::contract::requirements(&self.function, &self.header, &super::scan(src)?)?;
        if !self.function.example.is_empty() {
            let values = self.supplied(&[])?;
            let mut fuel = STEPS;
            let result = self.trial(&guards, &values, &mut fuel);
            if result.is_err() {
                return Err(format!(
                    "cannot retain the written example of '{}'",
                    self.function.name
                ));
            }
            return Ok(self.report(src, &values, result));
        }
        let mut found = String::new();
        self.explore(src, &guards, 96, Some(&mut found));
        if found.is_empty() {
            return Err(format!(
                "could not find a defined example of '{}' under the suggested bounds",
                self.function.name
            ));
        }
        Ok(found)
    }

    pub(super) fn samples(&self, src: &str, guards: &[(usize, Guard)], count: usize) -> String {
        self.explore(src, guards, count, None)
    }

    fn explore(
        &self,
        src: &str,
        guards: &[(usize, Guard)],
        count: usize,
        witness: Option<&mut String>,
    ) -> String {
        let mut fuel = [STEPS; 2];
        let (mut defined, mut outside, mut unknown) = (0, 0, 0);
        let mut first = None;
        let bases = self.boundaries(guards);
        let mut tried = BTreeSet::new();
        let mut search = Search::new();
        let mut seeds = (0..512).map(|i| self.sample(&bases, i));
        while tried.len() < count {
            let turn = tried.len() % 2;
            let next = [turn, 1 - turn].into_iter().find_map(|lane| {
                if fuel[lane] == 0 {
                    return None;
                }
                let values = if lane == 0 {
                    seeds.next()
                } else {
                    search.next()
                };
                values.map(|args| (lane, args))
            });
            let Some((lane, values)) = next else {
                break;
            };
            if !tried.insert(values.clone()) {
                continue;
            }
            let result = self.trial(guards, &values, &mut fuel[lane]);
            if result.is_ok() {
                if let Some(output) = witness {
                    let report = self.report(src, &values, result);
                    if self.replay(src, guards, &report) {
                        *output = report;
                    }
                    return String::new();
                }
            }
            match &result {
                Err(Issue::Undefined(..)) => {
                    let report = self.report(src, &values, result);
                    if !self.replay(src, guards, &report) {
                        return "inconclusive, could not replay the example input\n".into();
                    }
                    return format!("sample {} of {count}\n{report}", tried.len());
                }
                Err(Issue::Outside(_)) => outside += 1,
                Err(Issue::Inconclusive(_)) => unknown += 1,
                Ok(_) => defined += 1,
            }
            if tried.len() < count
                && fuel[1] != 0
                && search.fuel != 0
                && (lane == 1 || !search.pending())
            {
                if let Ok(frame) = Frame::start(&self.params, &values) {
                    let budget = search.fuel.min(2048);
                    let mut trace = Trace {
                        model: self,
                        values: &values,
                        search: &mut search,
                        nodes: vec![],
                        fuel: budget,
                        path: 1,
                    };
                    let _ = if result.is_ok() {
                        trace.body(frame)
                    } else {
                        trace.entry(&frame, guards)
                    };
                    trace.search.fuel -= budget - trace.fuel;
                }
            }
            if first.is_none() || (result.is_ok() && defined == 1) || fuel[lane] == 0 {
                first = Some(self.report(src, &values, result));
            }
            if self.params.is_empty() {
                break;
            }
        }
        let tried = tried.len();
        format!("tried {tried} of {count}, {defined} defined, {outside} outside requires, {unknown} inconclusive\n{}", first.unwrap_or_default())
    }
}
