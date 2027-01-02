use super::{plain, Fact, Flow, Known, Node, Size, Term, Writer};
use crate::flow::solve::READ_LIMIT;
use crate::flow::{Axiom, Logic};
use crate::model::Cmp;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt::Write;

struct Field {
    bytes: Vec<(u32, Term)>,
    value: String,
    steps: String,
}

impl Field {
    fn from_packed_bytes(flow: &Flow, x: Term, depth: usize) -> Option<Self> {
        if depth >= 8 {
            return None;
        }
        if let Node::Bits(Logic::Or, a, b) = flow.node(x) {
            let left = Self::from_packed_bytes(flow, a, depth + 1)?;
            let right = Self::from_packed_bytes(flow, b, depth + 1)?;
            let value = format!("(BOR {} {})", left.value, right.value);
            let addition = format!("{} + {}", left.value, right.value);
            let (mut low, high, rule) = if left.bytes[0].0 < right.bytes[0].0 {
                (left, right, "apart_sum")
            } else {
                (right, left, "sum_apart")
            };
            let shift = high.bytes[0].0;
            if low.bytes.last()?.0 + 8 > shift {
                return None;
            }
            let scale = 1u64 << shift;
            let quotient = high.sum(shift);
            low.steps.push_str(&high.steps);
            writeln!(low.steps, r#"  have joined "{value} = {addition}" {{ apply {rule} "{shift}" "{scale}" {{ simp [pow2_num] }} {{ simp }} {{ arith }} {{ apply arith_mod "{}" "{scale}" "{quotient}" "0" >> arith }} {{ arith }} }}"#, high.value).unwrap();
            low.value = value;
            low.bytes.extend(high.bytes);
            return Some(low);
        }
        let product = match flow.node(x) {
            Node::Wrap(y) => y,
            _ => x,
        };
        let (byte, scale) = match flow.node(product) {
            Node::Mul(y, scale) => (y, flow.number(scale)?),
            _ => (product, 1),
        };
        let shift = scale.trailing_zeros();
        if !scale.is_power_of_two()
            || shift > 56
            || !matches!(flow.node(byte), Node::Load(_, _, _, Size::Byte))
        {
            return None;
        }
        let name = format!("d{shift}");
        let raw = if scale == 1 {
            name
        } else {
            format!("({name} * {scale})")
        };
        let mut steps = String::new();
        let value = if product == x {
            raw
        } else {
            let modulus = 1u128 << 64;
            let value = format!("(MOD {raw} {modulus})");
            writeln!(steps, r#"  have exact "{value} = {raw}" {{ apply arith_mod "{raw}" "{modulus}" "0" "{raw}" >> arith }}"#).unwrap();
            value
        };
        Some(Self {
            bytes: vec![(shift, byte)],
            value,
            steps,
        })
    }

    fn sum(&self, offset: u32) -> String {
        self.bytes
            .iter()
            .map(|(i, _)| match i - offset {
                0 => format!("d{i}"),
                n => format!("d{i} * {}", 1u64 << n),
            })
            .collect::<Vec<_>>()
            .join(" + ")
    }

    fn limit(&self) -> u128 {
        1u128 << (self.bytes.last().unwrap().0 + 8)
    }

    fn prove(&self, name: &str) -> String {
        let mut args = String::new();
        let mut limits = String::new();
        for (i, _) in &self.bytes {
            write!(args, " d{i}").unwrap();
            write!(limits, "d{i} < 256 ==> ").unwrap();
        }
        let sum = self.sum(0);
        format!("\ntheorem {name}: !{args}. {limits}{} = {sum} /\\ {sum} < {}\nproof\n  intro\n{}  split >> arith\nqed\n", self.value, self.limit(), self.steps)
    }

    fn instantiate(&self, flow: &mut Flow, facts: &[Fact]) -> Option<(Term, String)> {
        let mut sum = flow.constant(0);
        let mut digits = String::new();
        for &(shift, byte) in &self.bytes {
            let bounded = facts.iter().any(|f| {
                f.0 == byte
                    && match (f.1, flow.node(f.2)) {
                        (Cmp::Le, Node::Num(255)) => true,
                        (Cmp::Eq, Node::Mod(_, n)) => flow.number(n) == Some(256),
                        _ => false,
                    }
            });
            if !bounded {
                return None;
            }
            let scale = flow.constant(1 << shift);
            let part = flow.term(Node::Mul(byte, scale));
            sum = flow.term(Node::Add(sum, part));
            write!(digits, " \"{}\"", flow.show(byte, &plain)).unwrap();
        }
        Some((sum, digits))
    }

    fn packed(&self, flow: &mut Flow) -> Option<Axiom> {
        let size = match self.bytes.len() {
            2 => Size::Half,
            4 => Size::Word,
            8 => Size::Double,
            _ => return None,
        };
        let Node::Load(memory, region, index, _) = flow.node(self.bytes[0].1) else {
            return None;
        };
        for (j, &(shift, byte)) in self.bytes.iter().enumerate() {
            let delta = flow.constant(j as u64);
            let i = flow.term(Node::Add(index, delta));
            if shift as usize != 8 * j
                || flow.node(byte) != Node::Load(memory, region, i, Size::Byte)
            {
                return None;
            }
        }
        let load = flow.term(Node::Load(memory, region, index, size));
        flow.word_row(load)
    }

    fn transfer(&self, flow: &mut Flow, sum: Term, steps: &mut String) -> Term {
        let Some(row) = self.packed(flow) else {
            return sum;
        };
        write!(
            steps,
            "; have row \"{}\" {{ {} }}",
            flow.state(row.fact, &plain),
            row.proof
        )
        .unwrap();
        let load = row.fact.0;
        let Node::Load(m, r, i, n) = flow.node(load) else {
            return load;
        };
        let Node::Store(_, s, j, y, size) = flow.node(m) else {
            return load;
        };
        if (r, i, n) != (s, j, size) {
            return load;
        }
        let stored = flow.state(Fact(load, Cmp::Eq, y), &plain);
        write!(
            steps,
            "; have written \"{stored}\" {{ apply packed_roundtrip; {READ_LIMIT} }}"
        )
        .unwrap();
        y
    }
}

pub(super) struct ByteFacts<'a> {
    pub facts: Cow<'a, Known>,
    shapes: BTreeMap<String, String>,
}

impl<'a> ByteFacts<'a> {
    pub(super) fn new(facts: &'a Known) -> Self {
        Self {
            facts: Cow::Borrowed(facts),
            shapes: BTreeMap::new(),
        }
    }

    pub(super) fn observe(&mut self, writer: &mut Writer, value: Term) {
        let (x, mask) = match writer.flow.node(value) {
            Node::Bits(op @ (Logic::And | Logic::Or | Logic::Xor), a, b)
                if writer.flow.number(b).is_some() =>
            {
                (a, Some((op, b)))
            }
            _ => (value, None),
        };
        if writer.code.flat.is_empty() || !matches!(writer.flow.node(x), Node::Bits(Logic::Or, ..))
        {
            return;
        }
        let facts = self.facts.facts();
        if facts.iter().any(|f| f.0 == x && f.1 == Cmp::Eq) {
            return;
        }
        let flow = &mut *writer.flow;
        let Some(field) = Field::from_packed_bytes(flow, x, 0) else {
            return;
        };
        let Some((sum, digits)) = field.instantiate(flow, &facts) else {
            return;
        };
        let name = self.shapes.entry(field.value.clone()).or_insert_with(|| {
            let name = format!("octets_{}_{}", writer.count, x.0);
            writer.lemmas.push_str(&field.prove(&name));
            name
        });
        let normalized = flow.state(Fact(x, Cmp::Eq, sum), &plain);
        let total = flow.show(sum, &plain);
        let limit = field.limit();
        let mut steps = format!(
            r#"have total "{normalized} /\ {total} < {limit}" {{ apply {name}{digits} >> arith }}; cases total"#
        );
        let target = field.transfer(flow, sum, &mut steps);
        let equality = Fact(x, Cmp::Eq, target);
        let bound = Fact(x, Cmp::Le, flow.constant((limit - 1) as u64));
        let [equal, fits] = [equality, bound].map(|f| flow.state(f, &plain));
        writer.line(format!(
            r#"have expanded "{equal} /\ {fits}" {{ {steps}; split >> arith }}; cases expanded"#
        ));
        self.facts
            .to_mut()
            .claims
            .extend([equality.into(), bound.into()]);
        if let Some((op, b)) = mask {
            let Some(&masked) = writer.flow.ids.get(&Node::Bits(op, target, b)) else {
                return;
            };
            let fact = Fact(value, Cmp::Eq, masked);
            let text = writer.flow.state(fact, &plain);
            writer.line(format!(
                r#"have word "{text}" {{ have field "{equal}" {{ assumption }}; rewrite [field] }}"#
            ));
            self.facts.to_mut().claims.push(fact.into());
        }
    }
}
