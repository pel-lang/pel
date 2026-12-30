use super::{lands, nexts, BTreeSet, Claim, Fact, Reg, Scalar, Walk};
use crate::flow::solve::{Known, Solver};

impl Walk<'_> {
    pub(super) fn checks_only(&self, cycle: &BTreeSet<usize>, cursor: Reg) -> bool {
        if !self
            .flow
            .duties
            .iter()
            .any(|(_, claim)| claim.bound.is_some())
        {
            return false;
        }
        let mut trap = false;
        let mut seen = cycle.clone();
        let mut pending = cycle.iter().copied().collect::<Vec<_>>();
        while let Some(i) = pending.pop() {
            for to in nexts(self.steps, i) {
                if !seen.insert(to) {
                    continue;
                }
                trap |= self.steps[to] == Scalar::Break;
                if !self.live[to].contains(&cursor) {
                    continue;
                }
                if matches!(self.steps[to], Scalar::Jump(_)) {
                    pending.push(to);
                } else if self.heads.contains(&to) {
                    let tail = self.cycle(to);
                    pending.extend(tail.iter().copied());
                    seen.extend(tail);
                } else {
                    return false;
                }
            }
        }
        trap
    }

    pub(super) fn proves_guard(&mut self, at: usize, guard: Fact) -> bool {
        if !self.flow.bare
            || self.law.signature.has_writes()
            || !lands(self.steps, at)
                .is_some_and(|(to, _)| self.steps.get(to) == Some(&Scalar::Break))
        {
            return false;
        }
        let mut claims = self
            .flow
            .duties
            .iter()
            .filter(|(_, c)| c.bound.is_some())
            .map(|(_, c)| c.clone())
            .collect::<Vec<_>>();
        if claims.is_empty() {
            return false;
        }
        claims.extend(self.known.iter().copied().map(Claim::from));
        let known = Known {
            claims,
            ..Known::default()
        };
        let Some(proof) = Solver::new(self.flow).briefly(&known, &guard.into()) else {
            return false;
        };
        self.step_proofs.insert(at, vec![(guard, proof)]);
        true
    }
}
