use super::{plain, Cmp, Fact, Flow, Logic, Node, Term, ARITH};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod diagram;

const INPUTS: usize = 7;
type Column = [u64; 1 << INPUTS];

#[derive(Default)]
struct Circuit {
    inputs: Vec<Term>,
    values: BTreeMap<Term, Column>,
    masks: BTreeSet<u64>,
    numbers: BTreeSet<u64>,
    gates: BTreeSet<&'static str>,
}

fn op(kind: Logic) -> Option<&'static str> {
    match kind {
        Logic::And => Some("and"),
        Logic::Or => Some("or"),
        Logic::Xor => Some("xor"),
        _ => None,
    }
}

impl Circuit {
    fn column(&mut self, flow: &Flow, x: Term, grow: bool) -> Option<Column> {
        if let Some(v) = self.values.get(&x) {
            return Some(*v);
        }
        if self.values.len() > 96 {
            return None;
        }
        let v = match flow.node(x) {
            Node::Num(n) => {
                self.numbers.insert(n);
                [n; 1 << INPUTS]
            }
            Node::Bits(kind, a, b) => {
                self.gates.insert(op(kind)?);
                let p = self.column(flow, a, grow)?;
                let q = self.column(flow, b, grow)?;
                std::array::from_fn(|i| match kind {
                    Logic::And => p[i] & q[i],
                    Logic::Or => p[i] | q[i],
                    Logic::Xor => p[i] ^ q[i],
                    _ => unreachable!(),
                })
            }
            Node::Mod(a, m) => {
                let n = flow.number(m).filter(|n| n.is_power_of_two())?;
                self.masks.insert(n);
                self.numbers.insert(n - 1);
                self.gates.insert("and");
                self.column(flow, a, grow)?.map(|v| v & (n - 1))
            }
            Node::Div(..) | Node::Arg(_) | Node::Param(_) | Node::Answer(_) | Node::Load(..)
                if grow && self.inputs.len() < INPUTS && flow.known_word(x) =>
            {
                let bit = self.inputs.len();
                self.inputs.push(x);
                std::array::from_fn(|i| if i & (1 << bit) == 0 { 0 } else { u64::MAX })
            }
            _ => return None,
        };
        self.values.insert(x, v);
        Some(v)
    }

    fn difference(&mut self, flow: &Flow, f: Fact, grow: bool) -> Option<Column> {
        if f.1 != Cmp::Eq {
            return None;
        }
        let a = self.column(flow, f.0, grow)?;
        let b = self.column(flow, f.2, grow)?;
        Some(std::array::from_fn(|i| a[i] ^ b[i]))
    }

    fn small(&self, flow: &mut Flow, facts: &[Fact], goal: Fact) -> Option<String> {
        if self.inputs.len() > 5 {
            return None;
        }
        let one = flow.constant(1);
        if !self
            .inputs
            .iter()
            .all(|&x| flow.entails(facts, Fact(x, Cmp::Le, one)))
        {
            return None;
        }
        let check = |Fact(a, op, b): Fact| -> Option<u32> {
            let left = self.values.get(&a)?;
            let right = self.values.get(&b)?;
            let mut ok = 0;
            for row in 0..1 << self.inputs.len() {
                let on = |v: &Column| (v[0] & !1) | (v[row] & 1);
                if op.test(on(left), on(right)) {
                    ok |= 1 << row;
                }
            }
            Some(ok)
        };
        let mut bad = (u32::MAX >> (32 - (1 << self.inputs.len()))) & !check(goal)?;
        let mut used = Vec::new();
        for &f in facts {
            if bad == 0 {
                break;
            }
            if let Some(allowed) = check(f) {
                if bad & !allowed != 0 {
                    bad &= allowed;
                    used.push(f);
                }
            }
        }
        if bad != 0 {
            return None;
        }
        let mut out = String::from("{\n");
        for (i, &x) in self.inputs.iter().enumerate() {
            let s = flow.show(x, &plain);
            writeln!(out, "have binary{i} \"{s} = 0 \\/ {s} = 1\" {{ arith }}").unwrap();
        }
        let text = used
            .iter()
            .chain([goal].iter())
            .map(|&f| flow.state(f, &plain))
            .collect::<Vec<_>>()
            .join(" ==> ");
        writeln!(out, "have evaluate \"{text}\" {{").unwrap();
        for i in 0..self.inputs.len() {
            write!(out, "cases binary{i} >> ").unwrap();
        }
        writeln!(out,"simp [and_byte,or_byte,xor_byte,anded_if,ored_if,xored_if,and_bit_def,or_bit_def,xor_bit_def] }}").unwrap();
        writeln!(
            out,
            "apply evaluate {} }}",
            format!(" {ARITH}").repeat(used.len())
        )
        .unwrap();
        Some(out)
    }

    fn project(&self, out: &mut String) {
        let mut rewrite = Vec::new();
        for &n in &self.masks {
            let m = n - 1;
            writeln!(out,"have mask{n} \"!a. MOD a {n} = BAND a {m}\" {{ intro; apply digit_mask \"{}\" \"{n}\" \"{m}\" \"a\" {{ arith }} {{ simp [pow2_num] }} {{ simp }} }}",n.trailing_zeros()).unwrap();
            rewrite.push(format!("mask{n}"));
        }
        if !rewrite.is_empty() {
            writeln!(out, "rewrite [{}]", rewrite.join(", ")).unwrap();
            rewrite.clear();
        }
        for &op in &self.gates {
            let upper = op.to_uppercase();
            writeln!(out,"have point{op} \"!a b. MOD (DIV (B{upper} a b) (pow2 bitpos)) 2 = {op}_bit (MOD (DIV a (pow2 bitpos)) 2) (MOD (DIV b (pow2 bitpos)) 2)\" {{ intro; apply digit_{op}; assumption }}").unwrap();
            rewrite.push(format!("point{op}"));
        }
        if self.numbers.contains(&u64::MAX) {
            writeln!(
                out,
                "have ones \"MOD (DIV {} (pow2 bitpos)) 2 = 1\" {{ apply digit_all; assumption }}",
                u64::MAX
            )
            .unwrap();
            rewrite.push("ones".into());
        }
        rewrite.push("digit_nil".into());
        writeln!(out, "rewrite [{}]", rewrite.join(", ")).unwrap();
    }
    fn reduce(&self, flow: &Flow, out: &mut String) {
        self.project(out);
        for (i, &x) in self.inputs.iter().enumerate() {
            let s = digit(flow, x);
            writeln!(
                out,
                "have val{i} \"{s} = 0 \\/ {s} = 1\" {{ apply bit_cases; apply digit_small }}"
            )
            .unwrap();
        }
    }

    fn branches(&self, out: &mut String, from: u32, to: u32) {
        let changes = self.numbers.iter().fold(0, |all, n| all | *n ^ (*n << 1));
        if let Some(pos) = (from + 1..to).find(|i| changes >> i & 1 != 0) {
            writeln!(out, "cases \"bitpos < {pos}\" {{").unwrap();
            self.branches(out, from, pos);
            writeln!(out, "}} {{").unwrap();
            self.branches(out, pos, to);
            writeln!(out, "}}").unwrap();
            return;
        }
        let mut constants = Vec::new();
        for &n in &self.numbers {
            if n == 0 || n == u64::MAX {
                continue;
            }
            let value = n >> from & 1;
            let law = if value == 0 {
                "digit_zeros"
            } else {
                "digit_ones"
            };
            writeln!(out,"have v{n} \"MOD (DIV {n} (pow2 bitpos)) 2 = {value}\" {{ apply {law} \"{n}\" \"{from}\" \"{}\" \"bitpos\" {{ arith }} {{ arith }} {{ simp [pow2_num] }} }}",to-from).unwrap();
            constants.push(format!("v{n}"));
        }
        if !constants.is_empty() {
            writeln!(out, "rewrite [{}]", constants.join(", ")).unwrap();
        }
        for i in 0..self.inputs.len() {
            write!(out, "cases val{i} >> ").unwrap();
        }
        writeln!(out, "simp [and_bit_def, or_bit_def, xor_bit_def]").unwrap();
    }
}

fn digit(flow: &Flow, x: Term) -> String {
    format!("MOD (DIV {} (pow2 bitpos)) 2", flow.show(x, &plain))
}

fn within(flow: &Flow, x: Term) -> String {
    match flow.node(x) {
        Node::Bits(kind @ (Logic::And | Logic::Or | Logic::Xor), a, b) => {
            let name = op(kind).unwrap();
            format!(
                "{{ note top b{name}_facts \"{}\" \"{}\"; arith }}",
                flow.show(a, &plain),
                flow.show(b, &plain)
            )
        }
        Node::Mod(a, m) if flow.number(m).is_some_and(|d| d != 0) => {
            format!(
                "{{ have pos \"0 < {}\" {{ arith }}; note top div_mod \"{}\" \"{}\"; arith }}",
                flow.show(m, &plain),
                flow.show(a, &plain),
                flow.show(m, &plain)
            )
        }
        _ => ARITH.to_owned(),
    }
}

pub(super) fn proof(flow: &mut Flow, known: &[Fact], goal: Fact) -> Option<String> {
    if goal.1 != Cmp::Eq
        || ![goal.0, goal.2].iter().any(|&t| {
            matches!(
                flow.node(t),
                Node::Bits(Logic::And | Logic::Or | Logic::Xor, ..) | Node::Mod(..)
            )
        })
    {
        return None;
    }
    columns(flow, known, goal).or_else(|| diagram::proof(flow, goal))
}

fn columns(flow: &mut Flow, known: &[Fact], goal: Fact) -> Option<String> {
    let mut circuit = Circuit::default();
    let mut bad = circuit.difference(flow, goal, true)?;
    let mut used = Vec::new();
    for &given in known {
        if bad.iter().all(|&v| v == 0) {
            break;
        }
        if given.1 != Cmp::Eq || used.len() >= 8 {
            continue;
        }
        let Some(delta) = circuit.difference(flow, given, false) else {
            continue;
        };
        if delta.iter().zip(bad).any(|(d, b)| d & b != 0) {
            for (b, d) in bad.iter_mut().zip(delta) {
                *b &= !d;
            }
            used.push(given);
        }
    }
    if circuit.gates.is_empty() || circuit.inputs.is_empty() {
        return None;
    }
    if bad.iter().any(|&v| v != 0) {
        return circuit.small(flow, known, goal);
    }
    let changes = circuit
        .numbers
        .iter()
        .fold(0, |all, n| all | *n ^ (*n << 1));
    if (changes | 1).count_ones() as usize * (1 << circuit.inputs.len()) > 128 {
        return None;
    }
    let mut out = String::from("{\n");
    for (i, &f) in used.iter().enumerate() {
        writeln!(out, "have fixed{i} \"{}\" {ARITH}", flow.state(f, &plain)).unwrap();
    }
    write!(out, "have agree \"!bitpos. bitpos < 64").unwrap();
    for &Fact(x, _, y) in used.iter().chain([goal].iter()) {
        write!(out, " ==> {} = {}", digit(flow, x), digit(flow, y)).unwrap();
    }
    writeln!(out, "\" {{ intro1; intro1").unwrap();
    circuit.reduce(flow, &mut out);
    circuit.branches(&mut out, 0, 64);
    writeln!(
        out,
        "}}\napply word_digits {} {} {{ intro; apply agree {{ assumption }}",
        within(flow, goal.0),
        within(flow, goal.2)
    )
    .unwrap();
    for i in 0..used.len() {
        writeln!(out, "{{ rewrite [fixed{i}] }}").unwrap();
    }
    writeln!(out, "}} }}").unwrap();
    Some(out)
}
