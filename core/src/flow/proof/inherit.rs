use super::{plain, Claim, Fact, Flow, Known, Node, Slot, Term};
use crate::flow::{solve::choice, Path};
use crate::model::Cmp;
use std::collections::BTreeMap;
use std::fmt::Write;

struct Goal<'a> {
    flow: &'a Flow,
    known: &'a Known,
    claim: &'a Claim,
    index: usize,
}

impl Goal<'_> {
    fn free(&self, p: usize) -> bool {
        self.index != p
            && self.claim.parts().any(|Fact(a, _, b)| {
                self.flow.free[a.0].contains(&p) || self.flow.free[b.0].contains(&p)
            })
    }

    fn form(&self, c: &Claim, index: usize, values: &BTreeMap<usize, Term>) -> String {
        self.flow.announce(c, &|slot| match slot {
            Slot::Param(i) if i == index => "@".into(),
            Slot::Param(i) if values.contains_key(&i) => self.flow.show(values[&i], &plain),
            _ => plain(slot),
        })
    }

    fn matches(&self, claims: &[Claim], values: &BTreeMap<usize, Term>) -> bool {
        let mut expected = None;
        claims.iter().rev().any(|c| {
            let Some((p, lo, hi)) = c.bound else {
                return false;
            };
            if c.guards.len() != self.claim.guards.len() {
                return false;
            }
            if values.is_empty() {
                if self.claim.bound != Some((self.index, lo, hi)) {
                    return false;
                }
                if p == self.index {
                    return c == self.claim;
                }
            }
            let text = expected.get_or_insert_with(|| self.form(self.claim, self.index, values));
            *text == self.form(c, p, &BTreeMap::new())
        })
    }

    fn branch(&self, path: &Path) -> Option<String> {
        if path
            .facts
            .iter()
            .any(|f| self.known.claims.contains(&Claim::from(f.invert())))
        {
            return Some("{ arith }".into());
        }
        let mut values = BTreeMap::new();
        for &Fact(a, op, b) in &path.facts {
            let (Node::Param(p), Cmp::Eq) = (self.flow.node(a), op) else {
                continue;
            };
            if self.free(p) && !self.flow.free[b.0].contains(&self.index) {
                values.insert(p, b);
            }
        }
        if values.is_empty()
            || values
                .values()
                .any(|x| self.flow.free[x.0].iter().any(|p| values.contains_key(p)))
        {
            return None;
        }
        if !self.matches(&path.claims, &values) && !self.matches(&self.known.claims, &values) {
            return None;
        }
        let mut step = String::from("{ ");
        let mut names = Vec::new();
        for (i, (&p, &x)) in values.iter().enumerate() {
            let v = plain(Slot::Param(p));
            let rhs = self.flow.show(x, &plain);
            write!(step, "have via{i} \"{v} = {rhs}\" {{ assumption }}; ").ok()?;
            names.push(format!("via{i}"));
        }
        Some(format!(
            "{step}rewrite [{}]; assumption }}",
            names.join(", ")
        ))
    }
}

pub(super) fn proof(flow: &Flow, known: &Known, claim: &Claim) -> Option<String> {
    let (index, ..) = claim.bound?;
    let goal = Goal {
        flow,
        known,
        claim,
        index,
    };
    if goal.matches(&known.claims, &BTreeMap::new()) {
        return Some("assumption".into());
    }
    for paths in &known.cases {
        if paths.len() < 2 || paths.iter().any(|p| !p.inner.is_empty()) {
            continue;
        }
        if let Some(proofs) = paths
            .iter()
            .map(|p| goal.branch(p))
            .collect::<Option<Vec<_>>>()
        {
            let split = choice(flow, paths, &plain);
            return Some(format!(
                "have routes \"{split}\" {{ assumption }}; cases routes {}",
                proofs.join(" ")
            ));
        }
    }
    None
}
