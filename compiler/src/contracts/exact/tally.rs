use super::*;
use crate::contracts::same;
use crate::ir::{Comparison, Iteration, Label, Slot};
use crate::range::{increment::Addition, transfer::Scalar};
use crate::tree::Unit;

pub(super) struct Counter {
    slot: Slot,
    seed: u64,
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
        let Node::Literal(seed) = entry.slots[slot].as_ref()?.term.node else {
            return None;
        };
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

    pub(super) fn claim(
        &self,
        g: &Graph,
        it: Iteration,
        mut path: Path,
        hi: &Expr,
        out: &mut Output,
    ) -> Result<Derived> {
        path.slots[self.slot] = Some(Expr::new(WORD, Node::Bound(1)));
        let (test, action) = counted::predicate(g, it, &mut path, out)?;
        self.increment(g, action, it.next, &mut path, out)?;
        let (data, op, key) = comparison(&test.term, &hi.term)?;
        let c = &g.contract;
        let mut name = String::from("counting");
        while c.names.contains(&name) || g.symbol() == name {
            name.push('_');
        }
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
        let clauses = if self.seed == 0 {
            vec![format!("result == {count}")]
        } else {
            let total = format!("{} + {count}", self.seed);
            vec![
                format!("{total} <= {}", u64::MAX),
                format!("result == {total}"),
            ]
        };
        let mut result = Derived::new(clauses)?;
        result.definition = definition;
        Ok(result)
    }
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
    let operator = match cmp {
        Comparison::Eq => "==",
        Comparison::Ne => "!=",
        Comparison::Lo => "<",
        Comparison::Ls => "<=",
        Comparison::Hi => ">",
        Comparison::Hs => ">=",
    };
    Ok((data, operator, key))
}
