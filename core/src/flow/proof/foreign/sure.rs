use super::super::{Node, Simulation, Writer};
use super::{place, plain, word, JUMP, OPEN};
use crate::arm::scalar::Scalar;
use crate::arm::Insn;
use crate::flow::Logic;

impl Writer<'_> {
    pub(in crate::flow::proof) fn distances(&mut self, i: usize, only: Option<&str>) {
        let slots = 0..self.law.signature.slots();
        let mut lines = Vec::new();
        for (a, b) in slots
            .clone()
            .flat_map(|a| slots.clone().map(move |b| (a, b)))
        {
            let ids = &self.flow.ids;
            let all = [a, b].map(|i| ids.get(&Node::Arg(i)).copied());
            let [Some(x), Some(y)] = all else { continue };
            let Some(&x) = ids.get(&Node::Bits(Logic::Minus, x, y)) else {
                continue;
            };
            if only.is_some_and(|own| own != self.flow.show(x, &plain)) {
                continue;
            }
            let Some(pair) = self.flow.gulf(self.law, x) else {
                continue;
            };
            let [first, second] = pair.map(|r| self.law.signature.room(r));
            let [a, b] = [a, b].map(word);
            let gap = self.flow.show(x, &plain);
            lines.push(format!("have apart{i} \"{second} <= WSUB ({a}) ({b})\" {{ have limit \"{a} + {first} < WORD\" {{ apply span_end \"{a}\" \"{first}\" \"h\"; assumption }}; have limit2 \"{b} + {second} < WORD\" {{ apply span_end \"{b}\" \"{second}\" \"h\"; assumption }}; apply apart_room \"{a}\" \"{first}\" \"{b}\" \"{second}\" >> {{ assumption | {{ apply separate_reverse; assumption }} | arith }} }}"));
            lines.push(format!(
                "have apart{i} \"{second} <= {gap}\" {{ assumption }}"
            ));
        }
        for line in lines {
            self.line(line);
        }
    }

    pub(in crate::flow::proof) fn leapt(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
    ) -> Result<usize, String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let step = op.scalar().ok_or(OPEN)?;
        let turn = match step {
            Scalar::Test(_, far) => usize::try_from(far / 4).map_err(|_| OPEN)?,
            _ => return Err(OPEN.into()),
        };
        let far = at + 4 * turn;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        self.distances(i, None);
        if !matches!(op, Insn::Plain(_)) {
            self.skipped_plainly(m, op, i, (at, Some(far)))?;
            return Ok(i + turn);
        }
        let told = self.asked(m, step, &plan)?;
        let sign = if told.direct { "" } else { "~" };
        let (given, reads, truth) = told.read(told.direct, true);
        let (rule, cond, jump) = (told.rule, told.cond, told.off.cast_unsigned());
        let to = place(far);
        self.line(format!("have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} }}\n  apply {rule}{given} \"{jump}\" \"{to}\" {{ assumption }} {reads} {{ apply take_yes {truth} {JUMP} }}"));
        Ok(i + turn)
    }
}
