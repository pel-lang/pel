use super::{digit, within, Circuit, Fact, Flow, Logic, Node, Term};
use pel_logic::{Diagram, Id, Node as Leaf, Op, FULL, ZERO};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

struct Projection {
    dag: Diagram,
    indices: BTreeMap<Term, Id>,
    bits: Circuit,
}

fn gate(op: Op) -> &'static str {
    match op {
        Op::And => "and",
        Op::Or => "or",
        Op::Xor => "xor",
    }
}

impl Projection {
    fn build(flow: &Flow, goal: Fact, inputs: Vec<Term>) -> Option<Self> {
        let mut c = Projection {
            dag: Diagram::new(768),
            indices: BTreeMap::new(),
            bits: Circuit::default(),
        };
        for (i, &x) in inputs.iter().enumerate() {
            c.indices.insert(x, c.dag.input(i)?);
        }
        c.bits.inputs = inputs;
        if c.lower(flow, goal.0)? != c.lower(flow, goal.2)? || c.bits.gates.is_empty() {
            return None;
        }
        Some(c)
    }

    fn order(flow: &Flow, first: Term, second: Term) -> Option<Vec<Term>> {
        let mut pending = vec![second, first];
        let mut visited = BTreeSet::new();
        let mut order = Vec::new();
        while let Some(t) = pending.pop() {
            if !visited.insert(t) {
                continue;
            }
            match flow.node(t) {
                Node::Bits(Logic::And | Logic::Or | Logic::Xor, x, y) => pending.extend([y, x]),
                Node::Num(0 | u64::MAX) => {}
                _ => order.push(t),
            }
            if order.len() > 64 || visited.len() > 512 {
                return None;
            }
        }
        Some(order)
    }

    fn smallest(flow: &Flow, goal: Fact) -> Option<Self> {
        let mut orders = BTreeSet::new();
        for (a, b) in [(goal.0, goal.2), (goal.2, goal.0)] {
            let mut order = Self::order(flow, a, b)?;
            if order.len() < 3 {
                return Self::build(flow, goal, order);
            }
            let mut anchored = order.clone();
            anchored[1..].reverse();
            orders.insert(anchored);
            orders.insert(order.clone());
            order.reverse();
            orders.insert(order);
        }
        orders
            .into_iter()
            .filter_map(|vars| Self::build(flow, goal, vars))
            .min_by_key(|c| c.dag.steps().len() + c.dag.size())
    }

    fn lower(&mut self, flow: &Flow, x: Term) -> Option<Id> {
        if let Some(&v) = self.indices.get(&x) {
            return Some(v);
        }
        let id = match flow.node(x) {
            Node::Num(0) => ZERO,
            Node::Num(u64::MAX) => {
                self.bits.numbers.insert(u64::MAX);
                FULL
            }
            Node::Bits(kind @ (Logic::And | Logic::Or | Logic::Xor), a, b) => {
                let op = match kind {
                    Logic::And => Op::And,
                    Logic::Or => Op::Or,
                    Logic::Xor => Op::Xor,
                    _ => unreachable!(),
                };
                self.bits.gates.insert(gate(op));
                let x = self.lower(flow, a)?;
                let y = self.lower(flow, b)?;
                self.dag.apply(op, x, y)?
            }
            _ => {
                if self.bits.inputs.len() >= 64 {
                    return None;
                }
                let id = self.dag.input(self.bits.inputs.len())?;
                self.bits.inputs.push(x);
                id
            }
        };
        self.indices.insert(x, id);
        Some(id)
    }

    fn name(&self, flow: &Flow, id: Id) -> String {
        match self.dag.node(id) {
            Leaf::Mask(n) => (n & 1).to_string(),
            Leaf::Branch {
                var,
                no: ZERO,
                yes: FULL,
            } => digit(flow, self.bits.inputs[var]),
            Leaf::Branch { .. } => format!("branch{id}"),
        }
    }

    fn nodes(&self, flow: &Flow, out: &mut String) {
        for id in 2..self.dag.size() {
            let Leaf::Branch { var, no, yes } = self.dag.node(id) else {
                unreachable!()
            };
            let bit = digit(flow, self.bits.inputs[var]);
            let select = format!(
                "(if {bit} = 0 then {} else {})",
                self.name(flow, no),
                self.name(flow, yes)
            );
            if no == ZERO && yes == FULL {
                writeln!(
                    out,
                    "have input{id} \"{bit} = {select}\" {{ apply branch_bit; apply digit_small }}"
                )
                .unwrap();
            } else {
                writeln!(
                    out,
                    "obtain \"?branch{id}. branch{id} = {select}\" {{ exists \"{select}\"; simp }}"
                )
                .unwrap();
            }
        }
    }

    fn gates(&self, flow: &Flow, out: &mut String) {
        let mut rewrite = Vec::new();
        for (i, step) in self.dag.steps().iter().enumerate() {
            let op = gate(step.op);
            let ids = [step.x, step.y, step.result];
            let [a, b, w] = ids.map(|id| self.name(flow, id));
            writeln!(out, "have gate{i} \"{op}_bit ({a}) ({b}) = {w}\" {{").unwrap();
            let var = self.dag.top(step.x).min(self.dag.top(step.y));
            if var == usize::MAX {
                writeln!(out, "simp [{op}_bit_def] }}").unwrap();
            } else {
                let field = digit(flow, self.bits.inputs[var]);
                write!(
                    out,
                    "apply branch_apply \"{op}_bit\" \"{field} = 0\" \"{a}\" \"{b}\" \"{w}\""
                )
                .unwrap();
                for n in ids {
                    let (lo, hi) = self.dag.branches(n, var);
                    write!(
                        out,
                        " \"{}\" \"{}\"",
                        self.name(flow, lo),
                        self.name(flow, hi)
                    )
                    .unwrap();
                }
                for n in ids {
                    let solve = if self.dag.top(n) == var {
                        "assumption"
                    } else {
                        "apply branch_same"
                    };
                    write!(out, " {{ {solve} }}").unwrap();
                }
                writeln!(out, " {{ assumption }} {{ assumption }} }}").unwrap();
            }
            rewrite.push(format!("gate{i}"));
        }
        writeln!(out, "rewrite [{}]", rewrite.join(", ")).unwrap();
    }
}

pub(super) fn proof(flow: &Flow, goal: Fact) -> Option<String> {
    let c = Projection::smallest(flow, goal)?;
    let mut out = String::from("{\n");
    writeln!(
        out,
        "have agree \"!bitpos. bitpos < 64 ==> {} = {}\" {{ intro1; intro1",
        digit(flow, goal.0),
        digit(flow, goal.2)
    )
    .unwrap();
    c.bits.project(&mut out);
    c.nodes(flow, &mut out);
    c.gates(flow, &mut out);
    writeln!(
        out,
        "}}\napply word_digits {} {} {{ assumption }} }}",
        within(flow, goal.0),
        within(flow, goal.2)
    )
    .unwrap();
    Some(out)
}
