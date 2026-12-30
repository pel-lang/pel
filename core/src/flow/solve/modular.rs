use super::{plain, Cmp, Fact, Flow, Logic, Node, Term, ARITH};
use std::collections::BTreeMap;
use std::fmt::Write;

const WORD: u128 = 1 << 64;
const NODES: usize = 64;
const TERMS: usize = 12;
const LIMIT: usize = 32_768;
const SAME: &str = "{ assumption | simp }";
const RING: &str = "{ ring [] | arith }";

type Form = BTreeMap<Option<Term>, u64>;

enum Sum {
    Add,
    Minus(Term),
    Difference(Term),
}

struct Certificate<'a> {
    flow: &'a Flow,
    facts: &'a [Fact],
    max: Term,
    seen: BTreeMap<Term, Form>,
    script: String,
    steps: usize,
}

impl Certificate<'_> {
    fn bound(&self, t: Term) -> Option<&'static str> {
        if matches!(self.flow.node(t), Node::Bits(Logic::Minus, ..)) {
            return Some("{ apply minus_bounds }");
        }
        (self.flow.known_word(t) || self.flow.entails(self.facts, Fact(t, Cmp::Le, self.max)))
            .then_some(ARITH)
    }

    fn show(&self, t: Term) -> String {
        self.flow.show(t, &plain)
    }

    fn sum(&self, form: &Form) -> String {
        let mut parts = Vec::new();
        for (&atom, &n) in form {
            match atom {
                None => parts.push(n.to_string()),
                Some(t) if n == 1 => parts.push(self.show(t)),
                Some(t) => parts.push(format!("({} * {n})", self.show(t))),
            }
        }
        match parts.len() {
            0 => "0".to_string(),
            1 => parts.pop().unwrap(),
            _ => format!("({})", parts.join(" + ")),
        }
    }

    fn step(&mut self, raw: &str, form: &Form, proof: impl FnOnce() -> String) -> Option<()> {
        let sum = self.sum(form);
        if raw == sum {
            return Some(());
        }
        self.steps += 1;
        let name = self.steps;
        let proof = proof();
        writeln!(
            self.script,
            "have residue{name} \"MOD {raw} {WORD} = MOD {sum} {WORD}\" {{ {proof} }}"
        )
        .unwrap();
        (self.script.len() <= LIMIT && name <= NODES).then_some(())
    }

    fn combine(&mut self, raw: &str, left: &Form, right: &Form, op: Sum) -> Option<Form> {
        let minus = !matches!(op, Sum::Add);
        let mut out = left.clone();
        let mut extra = Form::new();
        for (&atom, &n) in right {
            let m = out.entry(atom).or_default();
            let (value, overflow) = if minus {
                m.overflowing_sub(n)
            } else {
                m.overflowing_add(n)
            };
            *m = value;
            if overflow {
                extra.insert(atom, 1);
            }
        }
        out.retain(|_, n| *n != 0);
        if out.len() > TERMS {
            return None;
        }
        let a = self.sum(left);
        let b = self.sum(right);
        let k = self.sum(&extra);
        let (rule, bound) = match op {
            Sum::Add => ("add", String::new()),
            Sum::Minus(y) => ("minus", self.bound(y)?.to_owned()),
            Sum::Difference(x) => ("diff", format!("{ARITH} {}", self.bound(x)?)),
        };
        self.step(raw, &out, || {
            format!("apply residue_{rule} \"{a}\" \"{b}\" \"{k}\" {SAME} {SAME} {RING} {bound}")
        })?;
        Some(out)
    }

    fn times(&mut self, raw: &str, x: Term, form: &Form, n: u64) -> Option<Form> {
        let mut out = Form::new();
        let mut extra = Form::new();
        for (&atom, &m) in form {
            let wide = u128::from(n) * u128::from(m);
            if wide > i128::MAX as u128 {
                let (p, q) = (n / 2, n - n / 2);
                let x_text = self.show(x);
                let low = format!("({x_text} * {p})");
                let high = format!("({x_text} * {q})");
                let left = self.times(&low, x, form, p)?;
                let right = if p == q {
                    left.clone()
                } else {
                    self.times(&high, x, form, q)?
                };
                let sum = self.combine(&format!("({low} + {high})"), &left, &right, Sum::Add)?;
                self.step(raw, &sum, || {
                    format!("apply residue_split \"{p}\" \"{q}\" {{ arith }} {SAME}")
                })?;
                return Some(sum);
            }
            if wide as u64 != 0 {
                out.insert(atom, wide as u64);
            }
            if wide >= WORD {
                extra.insert(atom, (wide / WORD) as u64);
            }
        }
        let a = self.sum(form);
        let k = self.sum(&extra);
        self.step(raw, &out, || {
            format!("apply residue_times \"{a}\" \"{k}\" {SAME} {RING}")
        })?;
        Some(out)
    }

    fn product(&mut self, raw: &str, t: Term, a: Term, b: Term, depth: usize) -> Option<Form> {
        if let Some(n) = self.flow.number(b) {
            let left = self.reduce(a, depth)?;
            return self.times(raw, a, &left, n);
        }
        for (x, y, rule) in [(a, b, "residue_factor"), (b, a, "residue_factor_left")] {
            if !matches!(
                self.flow.node(y),
                Node::Wrap(_) | Node::Bits(Logic::Minus, ..) | Node::Sub(..)
            ) {
                continue;
            }
            let factor = self.reduce(y, depth)?;
            let n = match factor.last_key_value() {
                Some((Some(_), _)) => continue,
                Some((None, &n)) => n,
                None => 0,
            };
            let left = self.reduce(x, depth)?;
            let product = format!("({} * {n})", self.show(x));
            let scaled = self.times(&product, x, &left, n)?;
            self.step(raw, &scaled, || {
                format!("apply {rule} \"{n}\" {SAME} {SAME}")
            })?;
            return Some(scaled);
        }
        Some(Form::from([(Some(t), 1)]))
    }

    fn atom(&self, x: Term) -> Term {
        let input = |t| matches!(self.flow.node(t), Node::Arg(_) | Node::Param(_));
        if !input(x) {
            return x;
        }
        let mut best = x;
        for &Fact(a, op, b) in self.facts {
            if op == Cmp::Eq && input(a) && input(b) && (x == a || x == b) {
                best = best.min(a).min(b);
            }
        }
        best
    }

    fn reduce(&mut self, t: Term, depth: usize) -> Option<Form> {
        if let Some(form) = self.seen.get(&t) {
            return Some(form.clone());
        }
        if self.seen.len() + depth >= NODES {
            return None;
        }
        let raw = self.show(t);
        if raw.len() > LIMIT / 4 {
            return None;
        }
        let next = depth + 1;
        let form = match self.flow.node(t) {
            Node::Num(0) => Form::new(),
            Node::Num(n) => Form::from([(None, n)]),
            Node::Wrap(x) => {
                let form = self.reduce(x, next)?;
                self.step(&raw, &form, || format!("apply residue_low; {SAME}"))?;
                form
            }
            Node::Add(x, y) | Node::Bits(Logic::Minus, x, y) | Node::Sub(x, y) => {
                let op = match self.flow.node(t) {
                    Node::Add(..) => Sum::Add,
                    Node::Bits(..) => Sum::Minus(y),
                    _ if self.flow.entails(self.facts, Fact(y, Cmp::Le, x))
                        && self.bound(x).is_some() =>
                    {
                        Sum::Difference(x)
                    }
                    _ => return Some(Form::from([(Some(t), 1)])),
                };
                let left = self.reduce(x, next)?;
                let right = self.reduce(y, next)?;
                self.combine(&raw, &left, &right, op)?
            }
            Node::Mul(x, y) => self.product(&raw, t, x, y, next)?,
            _ => {
                let form = Form::from([(Some(self.atom(t)), 1)]);
                self.step(&raw, &form, || "apply residue_copy; arith".to_string())?;
                form
            }
        };
        self.seen.insert(t, form.clone());
        Some(form)
    }
}

pub(super) fn proof(flow: &mut Flow, facts: &[Fact], Fact(x, op, y): Fact) -> Option<String> {
    if op != Cmp::Eq
        || ![x, y]
            .iter()
            .any(|&t| matches!(flow.node(t), Node::Wrap(_) | Node::Bits(Logic::Minus, ..)))
    {
        return None;
    }
    let mut cert = Certificate {
        max: flow.constant(u64::MAX),
        flow,
        facts,
        seen: BTreeMap::new(),
        script: String::new(),
        steps: 0,
    };
    let x_bound = cert.bound(x)?;
    let y_bound = cert.bound(y)?;
    let left = cert.reduce(x, 0)?;
    if left != cert.reduce(y, 0)? {
        return None;
    }
    let value = cert.sum(&left);
    write!(
        cert.script,
        "apply residue_equal \"{value}\" {SAME} {SAME} {x_bound} {y_bound}"
    )
    .unwrap();
    (cert.script.len() <= LIMIT).then_some(cert.script)
}
