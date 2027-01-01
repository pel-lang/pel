use super::*;
use crate::arm::Trio;

pub(in crate::flow::proof) const RULES: &str = include_str!("../../../../proof/marks.thy");

pub(in crate::flow::proof) fn needed(flow: &Flow, code: &crate::flow::emit::Code) -> bool {
    !flow.specs.is_empty()
        && code
            .flat
            .iter()
            .any(|op| matches!(op, Insn::Vector(Vector::Three(Trio::Pairs, Size::Byte, ..))))
}

impl Counter<'_> {
    fn filtered(&mut self, vector: Term, base: u64) -> Option<String> {
        let Node::Lane(Act::And, size, [a, b, _]) = self.flow.node(vector) else {
            return None;
        };
        let weights = |x: Term| match self.flow.node(x) {
            Node::Lane(Act::Spread, Size::Double, [w, ..]) => Some(w),
            _ => None,
        };
        let (w, mask, join) = match (weights(a), weights(b)) {
            (Some(w), None) => (w, b, "mark_and"),
            (None, Some(w)) => (w, a, "mark_other"),
            _ => return None,
        };
        let mut at = None;
        let (predicate, compare) = self.mask(mask, &mut at, &mut 31)?;
        if at != Some(base) || self.predicate.get_or_insert_with(|| predicate.clone()) != &predicate
        {
            return None;
        }
        let f = self.call("j");
        let [mask, weights] = [mask, w].map(|x| self.flow.show(x, &plain));
        let (s, k, n) = (size as u8, size.bytes(), 16 / size.bytes());
        Some(format!(
            r#"apply mark_vector "\j. {f}" "\j. {predicate}" "{weights}" "{mask}"
    {{ assumption }} {{ assumption | arith }} {{ arith }}
    {{ intro; {compare} }}
    {{ apply {join} "{s}" "{k}" "{n}" >> {{ simp [pow2_num] | arith }} }}"#
        ))
    }

    fn packed_rows(&mut self, vector: Term, base: u64, rows: u64, depth: u8) -> Option<String> {
        if depth == 0 {
            return if rows == 2 {
                self.filtered(vector, base)
            } else {
                None
            };
        }
        let Node::Lane(Act::Pairs, Size::Byte, [a, b, _]) = self.flow.node(vector) else {
            return None;
        };
        let lanes = 8 >> depth;
        let width = 1 << (depth - 1);
        let previous = 2 * lanes;
        let full = rows * lanes == 16;
        let half = if full { rows / 2 } else { rows };
        let left = self.packed_rows(a, base, half, depth - 1)?;
        if !full {
            return Some(format!(
                r#"apply mark_lower "{width}" "{previous}" {{ arith }} {{ arith }} {{ arith }} {{ arith }}
    {{ {left} }}"#
            ));
        }
        let next = base + 8 * half;
        let right = self.packed_rows(b, next, half, depth - 1)?;
        Some(format!(
            r#"apply mark_full "{width}" "{previous}" "{half}" "{next}"
    {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ arith }}
    {{ {left} }} {{ {right} }}"#
        ))
    }
}

pub(super) fn proof(
    flow: &Flow,
    signature: &Signature,
    value: Term,
    answer: Term,
) -> Option<String> {
    let Node::Lane(Act::At, size @ (Size::Half | Size::Word | Size::Double), [v, lane, _]) =
        flow.node(value)
    else {
        return None;
    };
    let (mut counter, _) = Counter::from_spec(flow, signature, answer, 0)?;
    let rows = size.bytes();
    if flow.number(lane) != Some(0) {
        return None;
    }
    let packed = counter.packed_rows(v, 0, rows, 3)?;
    let f = counter.call("j");
    let test = counter.predicate?;
    let name = &flow.specs[counter.function].name;
    let s = size as u8;
    Some(format!(
        r#"  have marks "mark_steps (\j. {f}) (\j. {test})"
  {{ apply mark_recurrence {{ rewrite [{name}_unfold] }}
    {{ intro; rewrite [{name}_unfold, and_choice, or_choice, not_choice] >> {{ apply equal_choice }} }} }}
  apply mark_read "\j. {f}" "\j. {test}" "{s}" "{rows}"
  {{ assumption }} {{ simp [pow2_num] }} {{ arith }}
  {{ {packed} }}
"#
    ))
}
