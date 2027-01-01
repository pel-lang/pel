use super::*;
use crate::contracts::same;
use crate::ir::{Comparison, Iteration, Label, Slot};
use crate::range::{classify, increment::Addition, retain, transfer::Scalar};
use crate::tree::Unit;
use std::fmt::Write;

pub(super) struct Counter {
    slot: Slot,
    seed: Rc<Term>,
}

impl Counter {
    pub(super) fn returned(g: &Graph, exit: Label, entry: &Path) -> Option<Self> {
        let b = &g.blocks[exit];
        let ([load], End::Return(Some(v), None)) = (b.steps.as_slice(), b.end) else {
            return None;
        };
        let Op::Load(slot) = load.op else {
            return None;
        };
        let seed = entry.slots[slot].as_ref()?.term.clone();
        if !matches!(seed.node, Node::Literal(_) | Node::Length(_)) {
            return None;
        }
        (load.value == Some(v) && load.error.is_none() && g.places[slot].ty == WORD)
            .then_some(Self { slot, seed })
    }

    fn increment(
        &self,
        g: &Graph,
        action: Label,
        next: Label,
        path: &mut Path,
        out: &mut Output,
    ) -> Result<()> {
        let update = Addition::at(g, action, next).ok_or(UNSUPPORTED)?;
        let (fail, status) = update.overflow.ok_or(UNSUPPORTED)?;
        let fail = &g.blocks[fail];
        if update.slot != self.slot
            || !fail.steps.is_empty()
            || !matches!(fail.end, End::Fail(v) if v == status)
        {
            return Err(UNSUPPORTED);
        }
        counted::pure(path, g, update.prefix, out)?;
        if !update.by_one(|v| match path.get(v).ok()?.term.node {
            Node::Bound(1) => Some(Scalar::Slot(self.slot)),
            Node::Literal(n) => Some(Scalar::Literal(n)),
            _ => None,
        }) {
            return Err(UNSUPPORTED);
        }
        Ok(())
    }

    fn unit(
        &self,
        g: &Graph,
        it: Iteration,
        mut path: Path,
        hi: &Expr,
        out: &mut Output,
        name: &str,
    ) -> Result<(String, String)> {
        if !matches!(self.seed.node, Node::Literal(_)) {
            return Err(UNSUPPORTED);
        }
        path.slots[self.slot] = Some(Expr::new(WORD, Node::Bound(1)));
        let c = &g.contract;
        Ok(
            if let Ok((test, action)) = counted::predicate(g, it, &mut path, out) {
                self.increment(g, action, it.next, &mut path, out)?;
                let (data, op, key) = comparison(&test.term, &hi.term)?;
                let definition = format!(
                    "spec fn {name}(s: &[u8], x: u8, n: usize) -> usize {{
    if n == 0 {{ 0 }} else {{ {name}(s, x, n - 1) + if s[n - 1] {op} x {{ 1 }} else {{ 0 }} }}
}}
"
                );
                let count = format!(
                    "{name}({}, {}, {})",
                    data.display(c),
                    key.display(c),
                    hi.term.display(c)
                );
                (definition, count)
            } else {
                let selection = classify::classify(g, it).ok_or(UNSUPPORTED)?;
                let data = byte_input(&hi.term, selection.storage)?;
                self.increment(g, selection.action, it.next, &mut path, out)?;
                let pattern = crate::range::pattern::Pattern::select(&selection.members)
                    .ok_or(UNSUPPORTED)?;
                let mut condition = pattern
                    .intervals()
                    .map(|((op, value), end)| {
                        let cmp = operator(op);
                        let first = format!("s[n - 1] {cmp} {value}");
                        match end {
                            None => first,
                            Some(hi) => format!("({first} && s[n - 1] <= {hi})"),
                        }
                    })
                    .reduce(|left, right| format!("({left} || {right})"))
                    .ok_or(UNSUPPORTED)?;
                if pattern.inverted {
                    condition = format!("!({condition})");
                }
                let definition = format!(
                    "spec fn {name}(s: &[u8], n: usize) -> usize {{
    if n == 0 {{ 0 }} else {{ {name}(s, n - 1) + if {condition} {{ 1 }} else {{ 0 }} }}
}}
"
                );
                let count = format!("{name}({}, {})", data.display(c), hi.term.display(c));
                (definition, count)
            },
        )
    }

    fn weighted(
        &self,
        g: &Graph,
        it: Iteration,
        hi: &Term,
        name: &str,
    ) -> Result<(String, String)> {
        let table = classify::weighted(g, it).ok_or(UNSUPPORTED)?;
        let data = byte_input(hi, table.storage)?;
        if table.slot != self.slot
            || !matches!(self.seed.node, Node::Literal(_)) && !same(&self.seed, hi)
        {
            return Err(UNSUPPORTED);
        }
        let definition = weighted_definition(name, &table.increments)?;
        let c = &g.contract;
        let count = format!("{name}({}, {})", data.display(c), hi.display(c));
        Ok((definition, count))
    }

    pub(super) fn retain(
        &self,
        g: &Graph,
        it: Iteration,
        dest: Slot,
        hi: &Term,
    ) -> Result<Derived> {
        if !matches!(self.seed.node, Node::Literal(0))
            || !matches!(&hi.node, Node::Length(t) if matches!(t.node, Node::Input(i) if i == dest))
        {
            return Err(UNSUPPORTED);
        }
        let filter = retain::analyze(g, it).ok_or(UNSUPPORTED)?;
        if filter.count != self.slot || filter.storage != dest {
            return Err(UNSUPPORTED);
        }
        let name = fresh(g, "kept");
        let i = fresh(g, "i");
        let j = fresh(g, "j");
        let data = &g.contract.names[filter.storage];
        let op = operator(filter.comparison);
        let mut params = String::from("s: &[u8]");
        let mut call = data.clone();
        let mut prior = String::from("s");
        let (key, operand) = match filter.key {
            Scalar::Literal(n) => (n.to_string(), n.to_string()),
            Scalar::Slot(slot) => {
                let key = &g.contract.names[slot];
                let ty =
                    crate::contracts::page_type(g.sig.inputs[slot]).map_err(|_| UNSUPPORTED)?;
                write!(params, ", x: {ty}").unwrap();
                write!(call, ", {key}").unwrap();
                prior.push_str(", x");
                (key.clone(), String::from("x"))
            }
        };
        let mut result = Derived::new(vec![
            format!("result == old({name}({call}, {data}.len()))"),
            format!("forall {i} in 0..{data}.len(): old({data}[{i}]) {op} {key} ==> {data}[old({name}({call}, {i}))] == old({data}[{i}])"),
            format!("forall {j} in result..{data}.len(): {data}[{j}] == old({data}[{j}])"),
        ])?;
        result.definition = format!(
            "spec fn {name}({params}, n: usize) -> usize {{
    if n == 0 {{ 0 }} else {{
        {name}({prior}, n - 1) + if s[n - 1] {op} {operand} {{ 1 }} else {{ 0 }}
    }}
}}
"
        );
        Ok(result)
    }

    pub(super) fn claim(
        &self,
        g: &Graph,
        it: Iteration,
        path: Path,
        hi: &Expr,
        out: &mut Output,
    ) -> Result<Derived> {
        let c = &g.contract;
        let name = fresh(g, "counting");
        let (definition, count, weighted) = match self.unit(g, it, path, hi, out, &name) {
            Ok((definition, count)) => (definition, count, false),
            Err(UNSUPPORTED) => {
                let (definition, count) = self.weighted(g, it, &hi.term, &name)?;
                (definition, count, true)
            }
            Err(error) => return Err(error),
        };
        let zero = matches!(self.seed.node, Node::Literal(0));
        let total = if zero {
            count
        } else {
            format!("{} + {count}", self.seed.display(c))
        };
        let mut clauses = Vec::new();
        if weighted || !zero {
            clauses.push(format!("{total} <= {}", u64::MAX));
        }
        clauses.push(format!("result == {total}"));
        let mut result = Derived::new(clauses)?;
        result.definition = definition;
        Ok(result)
    }
}

fn fresh(g: &Graph, stem: &str) -> String {
    let mut name = stem.to_owned();
    while g.contract.names.contains(&name) || g.symbol() == name {
        name.push('_');
    }
    name
}

fn weighted_definition(name: &str, increments: &[u8; 256]) -> Result<String> {
    let mut arms = Vec::new();
    let mut gap = false;
    let mut next = 0;
    for run in increments.chunk_by(|a, b| a == b) {
        let low = next;
        next += run.len();
        let high = next - 1;
        let amount = run[0];
        if amount == 0 {
            gap = true;
            continue;
        }
        let op = if low == high {
            "=="
        } else {
            if gap {
                arms.push((low - 1, format!("s[n - 1] < {low} {{ 0 }}")));
                gap = false;
            }
            "<="
        };
        arms.push((high, format!("s[n - 1] {op} {high} {{ {amount} }}")));
    }
    if arms.is_empty() {
        return Err(UNSUPPORTED);
    }
    let mut definition = format!(
        "spec fn {name}(s: &[u8], n: usize) -> usize {{
    if n == 0 {{ 0 }}"
    );
    const ARMS_PER_BRANCH: usize = 16;
    let mut groups = arms.chunks(ARMS_PER_BRANCH).peekable();
    while let Some(group) = groups.next() {
        definition.push_str(" else ");
        if groups.peek().is_some() {
            let high = group.last().unwrap().0;
            write!(definition, "if s[n - 1] <= {high} ").unwrap();
        }
        writeln!(definition, "{{\n        {name}(s, n - 1) +").unwrap();
        for (i, (_, arm)) in group.iter().enumerate() {
            let branch = if i == 0 { "if" } else { "else if" };
            writeln!(definition, "            {branch} {arm}").unwrap();
        }
        definition.push_str("            else { 0 }\n    }");
    }
    definition.push_str("\n}\n");
    Ok(definition)
}

fn byte_input(hi: &Term, storage: Slot) -> Result<&Term> {
    let Node::Length(data) = &hi.node else {
        return Err(UNSUPPORTED);
    };
    if !matches!(data.node, Node::Input(i) if i == storage)
        || data.ty != Type::View(Unit::BYTE, false)
    {
        return Err(UNSUPPORTED);
    }
    Ok(data)
}

fn comparison<'a>(test: &'a Term, hi: &Term) -> Result<(&'a Term, &'static str, &'a Term)> {
    let (Node::Binary(op, a, b), Node::Length(extent)) = (&test.node, &hi.node) else {
        return Err(UNSUPPORTED);
    };
    let cmp = Comparison::from_binary(*op).ok_or(UNSUPPORTED)?;
    let (byte, key, cmp) = if matches!(a.node, Node::Index(..)) {
        (a, b, cmp)
    } else {
        (b, a, cmp.swap())
    };
    let Node::Index(data, at) = &byte.node else {
        return Err(UNSUPPORTED);
    };
    if !matches!(at.node, Node::Bound(0))
        || !matches!(data.node, Node::Input(_))
        || data.ty != Type::View(Unit::BYTE, false)
        || !same(data, extent)
        || !(matches!(key.node, Node::Literal(0..=255))
            || matches!(key.node, Node::Input(_)) && key.ty == Type::Number(Unit::BYTE))
    {
        return Err(UNSUPPORTED);
    }
    Ok((data, operator(cmp), key))
}

fn operator(cmp: Comparison) -> &'static str {
    match cmp {
        Comparison::Eq => "==",
        Comparison::Ne => "!=",
        Comparison::Lo => "<",
        Comparison::Ls => "<=",
        Comparison::Hi => ">",
        Comparison::Hs => ">=",
    }
}
