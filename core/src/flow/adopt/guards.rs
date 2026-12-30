use super::{lands, nexts, BTreeSet, Claim, Cmp, Fact, Item, Logic, Node, Reg, Scalar, Walk};
use crate::flow::solve::{Known, Solver};
use crate::model::Reason;

impl Walk<'_> {
    pub(super) fn bounded_difference(&mut self, k: usize) {
        let word = match self.flow.blocks[k].via {
            Some(Fact(x, Cmp::Le | Cmp::Lt, _) | Fact(_, Cmp::Ge | Cmp::Gt, x)) => x,
            _ => return,
        };
        let Node::Bits(Logic::Minus, x, base) = self.flow.node(word) else {
            return;
        };
        let sum = self.flow.term(Node::Add(word, base));
        let restored = Fact(sum, Cmp::Eq, x);
        let max = self.flow.constant(u64::MAX);
        let fits = |t| self.flow.entails(&self.known, Fact(t, Cmp::Le, max));
        if !self.known.contains(&restored) && fits(x) && fits(sum) {
            let block = &mut self.flow.blocks[k];
            let need = Item::Need(block.line, Reason::Assertion, restored.into());
            block.items.push(need);
            self.known.push(restored);
        }
    }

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
