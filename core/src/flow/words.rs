use super::{plain, Axiom, Fact, Flow, Logic, Node, Term, CLOSE};
use crate::model::{Cmp, Size};

const HALF: u64 = 1 << 32;

impl Flow {
    pub(super) fn slid_from(&self, x: Term) -> (Vec<Term>, u64) {
        match self.node(x) {
            Node::Num(n) if n < HALF => (Vec::new(), n),
            Node::Add(a, b) => {
                let ((mut left, m), (right, n)) = (self.slid_from(a), self.slid_from(b));
                left.extend(right);
                left.sort_unstable();
                (left, m + n)
            }
            _ => (vec![x], 0),
        }
    }

    fn scale_of(&self, x: Term) -> Option<u64> {
        match self.node(x) {
            Node::Mul(_, n) => self.number(n).filter(|n| n.is_power_of_two() && *n > 1),
            Node::Bits(Logic::Or, a, b) => {
                self.disjoint(x)?;
                Some(self.scale_of(a)?.min(self.scale_of(b)?))
            }
            _ => None,
        }
    }

    fn disjoint(&self, x: Term) -> Option<(&'static str, u64, Term)> {
        let Node::Bits(Logic::Or, a, b) = self.node(x) else {
            return None;
        };
        let fits = |high: Term, low: Term| {
            let size = self.scale_of(high)?;
            (self.utmost(low) < size && self.utmost(high) < u64::MAX).then_some(size)
        };
        let first = fits(a, b).map(|size| ("sum_apart", size, a));
        first.or_else(|| fits(b, a).map(|size| ("apart_sum", size, b)))
    }

    fn quotient_of(&self, x: Term, size: u64, steps: &mut Vec<String>) -> Option<String> {
        match self.node(x) {
            Node::Mul(inner, n) => {
                let more = self.number(n)? / size;
                Some(format!("({} * {more})", self.show(inner, &plain)))
            }
            Node::Bits(Logic::Or, a, b) => {
                let [left, right] = [a, b].map(|x| self.show(x, &plain));
                let proof = self.sum_proof(x)?;
                let own = self.show(x, &plain);
                steps.push(format!(
                    "have own \"{own} = {left} + {right}\" {{ {proof} }}"
                ));
                let (p, q) = (
                    self.quotient_of(a, size, steps)?,
                    self.quotient_of(b, size, steps)?,
                );
                Some(format!("({p} + {q})"))
            }
            _ => None,
        }
    }

    fn sum_proof(&self, x: Term) -> Option<String> {
        let (rule, size, high) = self.disjoint(x)?;
        let bits = size.trailing_zeros();
        let mut steps = Vec::new();
        let whole = self.quotient_of(high, size, &mut steps)?;
        let text = self.show(high, &plain);
        steps.push(format!(
            "apply arith_mod \"{text}\" \"{size}\" \"{whole}\" \"0\" >> arith"
        ));
        let steps = steps.join("; ");
        Some(format!("apply {rule} \"{bits}\" \"{size}\" {{ simp [pow2_num] }} {{ simp }} {{ {CLOSE} }} {{ {steps} }} {{ {CLOSE} }}"))
    }

    pub(super) fn join_sum(&mut self, x: Term, told: bool) -> Option<(Fact, String)> {
        let Node::Bits(Logic::Or, a, b) = self.node(x) else {
            return None;
        };
        self.disjoint(x)?;
        let sum = self.term(Node::Add(a, b));
        let proof = match told {
            true => self.sum_proof(x)?,
            false => String::new(),
        };
        Some((Fact(x, Cmp::Eq, sum), proof))
    }

    fn digits(&self, x: Term, out: &mut Vec<(Term, u64)>) -> Option<()> {
        match self.node(x) {
            Node::Add(a, b) => {
                self.digits(a, out)?;
                self.digits(b, out)
            }
            Node::Mul(a, n) => {
                let unit = self.number(n)?;
                let bits = unit.trailing_zeros();
                let whole = unit.is_power_of_two() && bits.is_multiple_of(8);
                (whole && self.utmost(a) < 256).then(|| out.push((a, unit)))
            }
            _ => (self.utmost(x) < 256).then(|| out.push((x, 1))),
        }
    }

    fn digit(&self, x: Term, unit: u64) -> Option<(Term, String)> {
        let mut all = Vec::new();
        self.digits(x, &mut all)?;
        let mut units = all.iter().map(|d| d.1).collect::<Vec<_>>();
        units.sort_unstable();
        units.dedup();
        let own = all.iter().find(|d| d.1 == unit)?.0;
        if units.len() != all.len() || all.len() < 2 {
            return None;
        }
        let part = |high: bool| {
            let far = |n: u64| if high { n / unit / 256 } else { n };
            let some = all
                .iter()
                .filter(|d| if high { d.1 > unit } else { d.1 < unit });
            let some = some.map(|d| format!("{} * {}", self.show(d.0, &plain), far(d.1)));
            let some = some.collect::<Vec<_>>();
            match some.is_empty() {
                true => "0".to_string(),
                false => some.join(" + "),
            }
        };
        let [value, digit] = [x, own].map(|x| self.show(x, &plain));
        let (low, high) = (part(false), part(true));
        if unit == 1 {
            return Some((own, format!("have digit \"MOD {value} 256 = {digit}\" {{ apply arith_mod \"{value}\" \"256\" \"{high}\" \"{digit}\" >> {{ {CLOSE} }} }}")));
        }
        Some((own, format!("have digit \"MOD (DIV {value} {unit}) 256 = {digit}\" {{ apply one_digit \"{value}\" \"{unit}\" \"{low}\" \"{digit}\" \"{high}\" >> {{ {CLOSE} }} }}")))
    }

    pub(super) fn sized(&self, x: Term) -> Option<(u64, String)> {
        let Node::Bits(Logic::Or | Logic::Xor, ..) = self.node(x) else {
            return None;
        };
        let bits = u64::BITS - self.ceiling(x).leading_zeros();
        let text = self.show(x, &plain);
        let size = 1u64.checked_shl(bits)?;
        let proof = format!(
            "have sized \"{text} < {size}\" {{ {} }}",
            self.sized_by(x, bits)
        );
        Some((size - 1, proof))
    }

    fn sized_by(&self, x: Term, bits: u32) -> String {
        match self.node(x) {
            Node::Bits(op @ (Logic::Or | Logic::Xor), a, b) => {
                let rule = if op == Logic::Or {
                    "or_fits"
                } else {
                    "xor_fits"
                };
                let [a, b] = [a, b].map(|x| self.sized_by(x, bits));
                format!("apply {rule} \"{bits}\" {{ simp [pow2_num] }} {{ {a} }} {{ {b} }}")
            }
            Node::Load(memory, region, index, Size::Byte) if self.node(memory) == Node::Memory => {
                let (base, len) = (crate::arm::word(region.0), self.room(region));
                let at = self.show(index, &plain);
                let zero = if at == "0" {
                    "unfold_at part [add_zero]; "
                } else {
                    ""
                };
                let small = if bits == 8 { "assumption" } else { "arith" };
                format!("{CLOSE} | {{ have part \"h ({base} + {at}) < 256\" {{ apply typed_at \"{base}\" \"{len}\" >> {{ assumption | {CLOSE} }} }}; {zero}{{ {small} | arith }} }}")
            }
            _ => CLOSE.to_string(),
        }
    }

    pub(super) fn member(&mut self, both: Term) -> Vec<Axiom> {
        let Node::Bits(Logic::And, a, b) = self.node(both) else {
            return Vec::new();
        };
        let power = |x: Term| match self.node(x) {
            Node::Pow2(k) => Some((x, k, 64, "rewrite [reflexive]")),
            Node::Wrap(p) => match self.node(p) {
                Node::Pow2(k) => Some((p, k, 64, "apply bits_word")),
                _ => None,
            },
            Node::Mod(p, ring) if self.number(ring) == Some(HALF) => match self.node(p) {
                Node::Pow2(k) => Some((p, k, 32, "apply bits_low")),
                _ => None,
            },
            _ => None,
        };
        let found = power(a).map(|own| (a, b, own));
        let Some((a, all, (p, k, most, rule))) = found.or_else(|| power(b).map(|own| (b, a, own)))
        else {
            return Vec::new();
        };
        let (zero, two, most) = (self.constant(0), self.constant(2), self.constant(most));
        let high = self.term(Node::Div(all, p));
        let bit = self.term(Node::Mod(high, two));
        let given = [both, a, k, all].map(|x| format!("\"{}\"", self.show(x, &plain)));
        let given = given.join(" ");
        let ways = [
            ("bits_in", bit, both, Cmp::Ne),
            ("bits_out", bit, both, Cmp::Eq),
            ("bits_has", both, bit, Cmp::Ne),
            ("bits_lacks", both, bit, Cmp::Eq),
        ];
        let close = format!("{{ assumption | {CLOSE} }}");
        ways.map(|(name, from, to, cmp)| Axiom {
            guards: vec![Fact(k, Cmp::Lt, most), Fact(from, cmp, zero)],
            fact: Fact(to, cmp, zero),
            proof: format!(
                "apply {name} {given} {{ rewrite [reflexive] | apply band_comm }} {{ {rule} | {{ {rule}; {CLOSE} }} }} {close} {close}"
            ),
        })
        .into()
    }

    pub(super) fn borrow(&mut self, bit: Term) -> Option<Axiom> {
        let Node::Mod(high, two) = self.node(bit) else {
            return None;
        };
        let Node::Div(low, size) = self.node(high) else {
            return None;
        };
        let (sum, rule, most) = match self.node(low) {
            Node::Mod(sum, ring) if self.number(ring) == Some(HALF) => {
                (sum, "borrow_low", HALF - 1)
            }
            Node::Wrap(sum) => (sum, "borrow_word", u64::MAX),
            _ => return None,
        };
        let Node::Add(x, less) = self.node(sum) else {
            return None;
        };
        let size = self.number(size)?;
        if self.number(two) != Some(2)
            || self.number(less) != Some(most)
            || self.ceiling(x).min(self.utmost(x)) > size
        {
            return None;
        }
        let zero = self.constant(0);
        let text = self.show(x, &plain);
        let small = match self.sized(x) {
            Some((_, proof)) => format!("{proof}; arith"),
            None => CLOSE.to_string(),
        };
        Some(Axiom {
            guards: vec![Fact(bit, Cmp::Ne, zero)],
            fact: Fact(x, Cmp::Eq, zero),
            proof: format!("apply {rule} \"{text}\" \"{size}\" {{ {small} }} {{ {small} }} {{ assumption | {CLOSE} }}"),
        })
    }

    pub(super) fn in_word(&self, x: Term) -> String {
        match self.node(x) {
            Node::Bits(Logic::Or, ..) => "apply bor_word".to_string(),
            Node::Bits(Logic::Xor, ..) => "apply bxor_word".to_string(),
            _ => format!("rewrite [WORD_def]; {{ {} }}", self.sized_by(x, 64)),
        }
    }

    pub(super) fn vague(&self, x: Term, fact: &Fact) -> bool {
        let Some((most, _)) = self.sized(x).filter(|_| self.bare) else {
            return false;
        };
        fact.1 == Cmp::Le && !(fact.0 == x && self.number(fact.2) == Some(most))
    }

    pub(super) fn of_bytes(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Bits(Logic::Or | Logic::Xor, a, b) => self.of_bytes(a) && self.of_bytes(b),
            Node::Load(memory, _, _, Size::Byte) => self.node(memory) == Node::Memory,
            Node::Num(n) => n < 256,
            _ => false,
        }
    }

    pub(super) fn word_part(&mut self, x: Term) -> Option<Axiom> {
        let Node::Load(memory, region, index, Size::Byte) = self.node(x) else {
            return None;
        };
        let Node::Store(before, other, place, value, width) = self.node(memory) else {
            return None;
        };
        let width = width.bytes();
        let [(first, a), (second, b)] = [index, place].map(|x| self.slid_from(x));
        let j = a.checked_sub(b).filter(|j| *j < width)?;
        if !matches!(width, 2..=8) || region != other || first != second {
            return None;
        }
        let unit = self.constant(1 << (8 * j));
        let high = self.term(Node::Div(value, unit));
        let ring = self.constant(256);
        let mut part = self.term(Node::Mod(high, ring));
        let digit = self.digit(value, 1 << (8 * j));
        let base = self.term(Node::Arg(region.0));
        let [at, from] = [index, place].map(|i| {
            let spot = self.term(Node::Add(base, i));
            self.show(spot, &plain)
        });
        let heap = self.heap(before, region, &plain);
        let value = self.show(value, &plain);
        let own = match j {
            0 => format!("have own \"{width} = SUC {}\" {{ simp }}; have byte \"store {width} {heap} {from} {value} {from} = MOD {value} 256\" {{ apply stored_first \"{width}\" \"{}\"; assumption }}", width - 1, width - 1),
            _ => format!("note byte stored_{width}_{j} \"{heap}\" \"{from}\" \"{value}\""),
        };
        let turn = match j == 0 || format!("({from} + {j})") == at {
            true => String::new(),
            false => format!("; have at \"{from} + {j} = {at}\" {{ arith }}; unfold_at byte [at]"),
        };
        let mut last = "{ assumption | arith }".to_string();
        if let Some((own, proof)) = digit {
            part = own;
            last = format!("{proof}; unfold_at byte [digit]; {{ assumption | arith }}");
        }
        Some(Axiom {
            guards: Vec::new(),
            fact: Fact(x, Cmp::Eq, part),
            proof: format!("{own}{turn}; {last}"),
        })
    }

    pub(super) fn utmost(&self, x: Term) -> u64 {
        match self.node(x) {
            Node::Add(a, b) => self.utmost(a).saturating_add(self.utmost(b)),
            Node::Bits(Logic::Or | Logic::Xor, a, b) => {
                self.utmost(a).saturating_add(self.utmost(b))
            }
            Node::Mul(a, b) => self.utmost(a).saturating_mul(self.utmost(b)),
            _ => self.ceiling(x),
        }
    }

    pub(super) fn word_row(&mut self, x: Term) -> Option<Axiom> {
        let Node::Load(memory, region, index, size) = self.node(x) else {
            return None;
        };
        let width = size.bytes();
        if !matches!(width, 2 | 4 | 8) {
            return None;
        }
        let mut bytes = Vec::new();
        for j in 0..width {
            let j = self.constant(j);
            let at = self.term(Node::Add(index, j));
            let byte = Node::Load(memory, region, at, Size::Byte);
            bytes.push(*self.ids.get(&byte)?);
        }
        let mut sum = bytes[0];
        for (j, &byte) in bytes.iter().enumerate().skip(1) {
            let unit = self.constant(1 << (8 * j));
            let part = self.term(Node::Mul(byte, unit));
            sum = self.term(Node::Add(sum, part));
        }
        let heap = self.heap(memory, region, &plain);
        let place = |flow: &Self, x: Term| {
            let text = flow.show(x, &plain);
            let text = text.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
            let text = text.and_then(|t| t.strip_prefix(&heap)).map(str::trim);
            text.map(str::to_string)
        };
        let base = place(self, bytes[0])?;
        let (mut given, mut same) = (String::new(), String::new());
        for (j, &byte) in bytes.iter().enumerate() {
            given += &format!(" \"{}\"", self.show(byte, &plain));
            let (own, at) = (format!("({base} + {j})"), place(self, byte)?);
            same += &match j == 0 || own == at {
                true => " { rewrite [reflexive] }".to_string(),
                false => format!(" {{ have at \"{own} = {at}\" {{ arith }}; rewrite [at] }}"),
            };
        }
        let proof = format!("apply row_{width} \"{heap}\" \"{base}\"{given}{same} {{ arith }}");
        Some(Axiom {
            guards: Vec::new(),
            fact: Fact(x, Cmp::Eq, sum),
            proof,
        })
    }
}
