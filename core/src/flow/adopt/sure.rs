use super::{Cmp, Declaration, Fact, Flow, Logic, Node, Scalar, Stop, Term, Walk};
use crate::model::{Access, Region};

impl Flow {
    pub(in crate::flow) fn gulf(&self, law: &Declaration, x: Term) -> Option<[Region; 2]> {
        let Node::Bits(Logic::Minus, a, b) = self.node(x) else {
            return None;
        };
        let base = |x: Term| {
            let Node::Arg(slot) = self.node(x) else {
                return None;
            };
            let all = &law.signature.buffers;
            all.iter().find(|b| b.region.0 == slot)
        };
        let (a, b) = (base(a)?, base(b)?);
        let apart = a.region != b.region && !a.shade() && !b.shade();
        let written = [a, b].iter().any(|b| b.access == Access::Write);
        (apart && written).then_some([a.region, b.region])
    }
}

impl Walk<'_> {
    pub(super) fn distant(&mut self, x: Term) {
        let Some([a, b]) = self.flow.gulf(self.law, x) else {
            return;
        };
        let [first, second] = [a, b].map(|r| self.flow.extent(r));
        let zero = self.flow.constant(0);
        if self.flow.entails(&self.known, Fact(zero, Cmp::Lt, first)) {
            self.known.push(Fact(second, Cmp::Le, x));
        }
    }

    pub(super) fn always(&mut self, step: Scalar, stop: &Stop) -> bool {
        let Ok(test) = self.test(step, stop) else {
            return false;
        };
        let gap = [test.0, test.2]
            .iter()
            .any(|&x| self.flow.gulf(self.law, x).is_some());
        let forward = super::aligned() && matches!(step, Scalar::Zero(.., far) if far > 0);
        (gap || forward) && self.flow.entails(&self.known, test)
    }
}
