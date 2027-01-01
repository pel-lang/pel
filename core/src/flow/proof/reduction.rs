pub(super) mod marks;
pub(super) mod score;
use super::{plain, Claim, Fact, Flow, Known, Node, Slot, Term};
use crate::arm::{Insn, Vector};
use crate::flow::act::Act;
use crate::model::{Cmp, Region, Signature, Size};

pub(super) const PACKED: &str = include_str!("../../../proof/packed.thy");
pub(super) const RULES: &str = include_str!("../../../proof/reductions.thy");

pub(super) fn needed(flow: &Flow, code: &super::Code) -> bool {
    score::needed(flow, code)
        || marks::needed(flow, code)
        || !flow.specs.is_empty()
            && code
                .flat
                .iter()
                .any(|op| matches!(op, Insn::Vector(Vector::AddAcross(Size::Byte, ..))))
}

struct Counter<'a> {
    flow: &'a Flow,
    signature: &'a Signature,
    function: usize,
    args: Vec<String>,
    index: usize,
    origin: Option<Term>,
    predicate: Option<String>,
    complement: bool,
    offsets: Vec<u64>,
    blocks: usize,
}

struct Range {
    start: String,
    end: String,
    proof: String,
}

impl<'a> Counter<'a> {
    fn from_spec(
        flow: &'a Flow,
        signature: &'a Signature,
        summary: Term,
        blocks: usize,
    ) -> Option<(Self, Term)> {
        let Node::Spec(function, list) = flow.node(summary) else {
            return None;
        };
        let index = flow.specs[function].descent?;
        let cursor = flow.actual_word(list, index)?;
        let counter = Self {
            flow,
            signature,
            function,
            index,
            args: flow.words(list, &plain),
            origin: None,
            predicate: None,
            complement: false,
            offsets: Vec::new(),
            blocks,
        };
        Some((counter, cursor))
    }

    fn declared_count(&self, n: &str) -> String {
        let mut args = self.args.clone();
        args[self.index] = n.into();
        self.flow.applied(self.function, &args)
    }

    fn call(&self, n: &str) -> String {
        let count = self.declared_count(n);
        if self.complement {
            format!("(DIFF {n} {count})")
        } else {
            count
        }
    }

    fn prefix_index(&self, at: u64) -> String {
        match self.origin {
            Some(start) if at == 0 => self.flow.show(start, &plain),
            Some(start) => format!("({} + {at})", self.flow.show(start, &plain)),
            None => at.to_string(),
        }
    }

    fn byte(region: Region, index: &str) -> String {
        let base = plain(Slot::Arg(region.0));
        format!("h ({base} + {index})")
    }

    fn read(&self, region: Region, at: u64) -> (String, String) {
        let base = plain(Slot::Arg(region.0));
        let len = self.signature.room(region);
        let simplify = if self.origin.is_none() && at == 0 {
            "unfold_at got [add_zero]; "
        } else {
            ""
        };
        let at = self.prefix_index(at);
        let address = format!("({base} + {at})");
        let step = format!(
            r#"have got "lane_at 0 (load 16 h {address}) i 0 = h ({base} + ({at} + i))"
              {{ apply lane_get "{base}" "{len}" >> {{ assumption | arith }} }}
              {simplify}assumption"#
        );
        (Self::byte(region, "j"), step)
    }

    fn operand(&self, x: Term, offset: &mut Option<u64>) -> Option<(String, String)> {
        match self.flow.node(x) {
            Node::Load(heap, region, at, Size::Quad)
                if matches!(self.flow.node(heap), Node::Memory) =>
            {
                let at = match self.origin {
                    None => self.flow.number(at)?,
                    Some(begin) => u64::try_from(self.flow.gain(begin, at)?).ok()?,
                };
                if offset.replace(at).is_some_and(|old| old != at) {
                    return None;
                }
                Some(self.read(region, at))
            }
            Node::Lane(Act::Spread, Size::Byte, [item, ..]) => Some((
                self.flow.show(item, &plain),
                "apply block_splat >> { assumption | arith }".into(),
            )),
            _ => None,
        }
    }

    fn mask(
        &self,
        x: Term,
        offset: &mut Option<u64>,
        fuel: &mut usize,
    ) -> Option<(String, String)> {
        *fuel = fuel.checked_sub(1)?;
        let Node::Lane(op, Size::Byte, [a, b, _]) = self.flow.node(x) else {
            return None;
        };
        if matches!(op, Act::And | Act::Or) {
            let (left, first) = self.mask(a, offset, fuel)?;
            let (right, second) = self.mask(b, offset, fuel)?;
            let (rule, connective) = if op == Act::And {
                ("and", r"/\")
            } else {
                ("or", r"\/")
            };
            return Some((
                format!("({left}) {connective} ({right})"),
                format!("apply block_{rule} {{ assumption }} {{ {first} }} {{ {second} }}"),
            ));
        }
        let (lhs, first) = self.operand(a, offset)?;
        let (rhs, second) = self.operand(b, offset)?;
        let (rule, test) = match op {
            Act::Equal => ("equal", format!("{lhs} = {rhs}")),
            Act::Above => ("above", format!("{rhs} < {lhs}")),
            Act::Least => ("least", format!("{rhs} <= {lhs}")),
            _ => return None,
        };
        Some((
            test,
            format!("apply block_{rule} {{ assumption }} {{ {first} }} {{ {second} }}"),
        ))
    }

    fn part(&mut self, x: Term) -> Option<Range> {
        self.blocks = self.blocks.checked_sub(1)?;
        let Node::Lane(op, Size::Byte, [a, b, _]) = self.flow.node(x) else {
            return None;
        };
        if op == Act::Add {
            let left = self.part(a)?;
            let right = self.part(b)?;
            return Some(Range {
                start: format!("({} + {})", left.start, right.start),
                end: format!("({} + {})", left.end, right.end),
                proof: format!("apply count_add {{ {} }} {{ {} }}", left.proof, right.proof),
            });
        }
        let mut offset = None;
        let (test, proof) = self.mask(x, &mut offset, &mut 31)?;
        if self.predicate.get_or_insert_with(|| test.clone()) != &test {
            return None;
        }
        let from = offset?;
        let to = from.checked_add(16)?;
        self.offsets.push(from);
        let from = self.prefix_index(from);
        let to = self.prefix_index(to);
        let v = self.flow.show(x, &plain);
        let f = self.call("j");
        Some(Range {
            start: self.call(&from),
            end: self.call(&to),
            proof: format!(
                r#"apply count_window "{v}" "\j. {f}" "\j. {test}" "{from}" "{to}"
          {{ assumption }} {{ arith }}
          {{ intro; {proof} }}"#
            ),
        })
    }
}

fn masked_sum(flow: &Flow, result: Term) -> Option<Term> {
    let Node::Mod(total, cap) = flow.node(result) else {
        return None;
    };
    let Node::Lane(Act::Sum, Size::Byte, [neg, ..]) = flow.node(total) else {
        return None;
    };
    let Node::Lane(Act::Sub, Size::Byte, [zero, mask, _]) = flow.node(neg) else {
        return None;
    };
    let Node::Lane(Act::Spread, Size::Byte, [z, ..]) = flow.node(zero) else {
        return None;
    };
    (flow.number(cap) == Some(256) && flow.number(z) == Some(0)).then_some(mask)
}

fn increment(flow: &Flow, value: Term) -> Option<(Term, Option<u64>)> {
    let (sum, width) = match flow.node(value) {
        Node::Bits(crate::flow::Logic::Minus, k, x) => (x, Some(flow.number(k)?)),
        _ => (value, None),
    };
    Some((masked_sum(flow, sum)?, width))
}

fn carried(flow: &Flow, known: &Known, total: Term) -> Option<Term> {
    known
        .claims
        .iter()
        .filter(|c| c.is_plain())
        .find_map(|claim| {
            let Fact(lhs, Cmp::Eq, rhs) = claim.goal else {
                return None;
            };
            let value = if lhs == total {
                rhs
            } else if rhs == total {
                lhs
            } else {
                return None;
            };
            let term = match flow.node(value) {
                Node::Add(a, _) if matches!(flow.node(a), Node::Spec(..)) => a,
                Node::Add(_, b) if matches!(flow.node(b), Node::Spec(..)) => b,
                _ => value,
            };
            matches!(flow.node(term), Node::Spec(..)).then_some(term)
        })
}

pub(super) fn proof(
    flow: &Flow,
    code: &super::Code,
    signature: &Signature,
    known: &Known,
    claim: &Claim,
) -> Option<String> {
    if !claim.is_plain() || !needed(flow, code) {
        return None;
    }
    let Fact(result, op, answer) = claim.goal;
    let value = match flow.node(result) {
        Node::Wrap(x) => x,
        _ => result,
    };
    if op == Cmp::Eq {
        if let Some(proof) = marks::proof(flow, signature, value, answer) {
            return Some(proof);
        }
    }
    if let Some(proof) = score::score(flow, signature, known, value, op) {
        return Some(proof);
    }
    let ((mask, width), summary, step) = match flow.node(value) {
        Node::Add(a, b) if matches!(op, Cmp::Eq | Cmp::Le) => {
            let (mask, total) = increment(flow, b)
                .map(|t| (t, a))
                .or_else(|| increment(flow, a).map(|t| (t, b)))?;
            (mask, carried(flow, known, total)?, true)
        }
        Node::Mod(..) if op == Cmp::Eq => ((masked_sum(flow, value)?, None), answer, false),
        _ => return None,
    };
    let blocks = 2 * (usize::from(u8::MAX) / 16) - 1;
    let (mut counter, cursor) = Counter::from_spec(flow, signature, summary, blocks)?;
    counter.complement = width.is_some();
    counter.origin = step.then_some(cursor);
    let range = counter.part(mask)?;
    counter.offsets.sort_unstable();
    let count = (counter.offsets.len() * 16) as u64;
    if width.is_some_and(|k| k != count)
        || (!step && flow.number(cursor) != Some(count))
        || !counter.offsets.iter().copied().eq((0..count).step_by(16))
    {
        return None;
    }
    let f = counter.call("j");
    let at = counter.prefix_index(0);
    let first = counter.call(&at);
    let last = counter.call(&counter.prefix_index(count));
    let test = counter.predicate.as_ref()?;
    let claimed = counter.declared_count("j");
    let predicate = if counter.complement {
        format!("~({test})")
    } else {
        test.clone()
    };
    let name = &flow.specs[counter.function].name;
    let mask = flow.show(mask, &plain);
    let Range { start, end, proof } = range;
    let mut tally = format!(
        r#"  have tally "counts_hits (\j. {claimed}) (\j. {predicate})"
  {{ unfold [counts_hits_def]; split >> {{ intro; rewrite [{name}_unfold, and_choice, or_choice, not_choice] >> {{ apply equal_choice }} }} }}"#
    );
    if step {
        let sum = format!("MOD (lane_sum 0 (lane_sub 0 (lane_spread 0 0 0 0) {mask} 0) 0 0) 256");
        let mut rest = String::new();
        if counter.complement {
            let a = counter.declared_count(&at);
            let b = counter.declared_count(&counter.prefix_index(count));
            tally.push_str(&format!(
                r#"
  have inverted "counts_hits (\j. {f}) (\j. {test})"
  {{ apply counts_opposite "\j. {claimed}" "\j. {test}"; assumption }}"#
            ));
            rest = format!(
                r#"
  have other "{a} + WSUB {count} ({sum}) = {b}"
  {{ apply count_rest "\j. {claimed}" "\j. {predicate}" "{at}" "{count}" "{sum}"
    {{ assumption }} {{ assumption }} {{ unfold [WORD_def]; arith }} }}
  have bounded "{b} <= {at} + {count}" {{ apply counts_limit "\j. {claimed}" "\j. {predicate}"; assumption }}"#
            );
        }
        return Some(format!(
            r#"{tally}
  have limits "{first} <= {last} /\ {last} <= {first} + {count}"
  {{ apply counts_interval "\j. {f}" "\j. {test}" "{at}"; assumption }}
  have step "{first} + {sum} = {last}"
  {{ apply count_difference "{mask}" "{start}" "{end}" "{first}" "{last}" "{count}"
    {{ {proof} }} {{ arith }} {{ cases limits; assumption }} {{ cases limits; assumption }} {{ arith }} }}{rest}
  cases limits; arith
"#
        ));
    }
    Some(format!(
        r#"{tally}
  have zero "{first} = 0" {{ rewrite [{name}_unfold] }}
  have bound "{last} <= {count}" {{ apply counts_limit "\j. {f}" "\j. {test}"; assumption }}
  apply count_finish "{mask}" "{start}" "{end}" {{ {proof} }} {{ arith }} {{ arith }}
"#
    ))
}
