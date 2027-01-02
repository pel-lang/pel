pub(super) mod boundary;
mod bounds;
mod calls;
pub(super) mod classifier;
mod counted;
mod facts;
pub(super) mod predicate;
mod reads;
mod signed;
mod tally;
mod updates;

use super::{Contract, Node, Term};
use crate::ir::{End, Graph, Op, Step, Value, WORD};
use crate::tree::{Binary, ResultType, Type, WordOp};
use reads::Cell;
use std::rc::Rc;
pub(super) use tally::chain;

const EXPRESSION_LIMIT: usize = 192;
const LIMIT: &str = "the exact result exceeds the expression or path budget";
const UNSUPPORTED: &str =
    "exact result needs a loop-free scalar or record computation, a first-match loop, a byte count, an in-place byte filter or a slice range update";
type Result<T> = std::result::Result<T, &'static str>;

#[derive(Clone)]
struct Expr {
    term: Rc<Term>,
    size: usize,
}

impl Expr {
    fn new(ty: Type, node: Node) -> Self {
        Self {
            term: Rc::new(Term { ty, node, line: 0 }),
            size: 1,
        }
    }

    fn word(n: u64) -> Self {
        Self::new(WORD, Node::Literal(n))
    }

    fn child(&self) -> Box<Term> {
        Box::new(self.term.as_ref().clone())
    }

    fn pair(
        &self,
        rhs: &Self,
        ty: Type,
        node: impl FnOnce(Box<Term>, Box<Term>) -> Node,
    ) -> Result<Self> {
        let size = self.size + rhs.size + 1;
        if size > EXPRESSION_LIMIT {
            return Err(LIMIT);
        }
        let mut result = Self::new(ty, node(self.child(), rhs.child()));
        result.size = size;
        Ok(result)
    }

    fn binary(&self, op: Binary, rhs: &Self, ty: Type) -> Result<Self> {
        self.pair(rhs, ty, |a, b| Node::Binary(op, a, b))
    }

    fn length(&self) -> Result<Self> {
        if !matches!(self.term.node, Node::Input(_))
            || !matches!(self.term.ty, Type::View(u, _) if u.integer())
        {
            return Err(UNSUPPORTED);
        }
        Ok(Self::new(WORD, Node::Length(self.child())))
    }

    fn truth(&self) -> Option<bool> {
        use Binary::*;
        match &self.term.node {
            Node::Literal(n) if self.term.ty == Type::Bool => Some(*n != 0),
            Node::Not(inner) => match inner.node {
                Node::Literal(n) if inner.ty == Type::Bool => Some(n == 0),
                _ => None,
            },
            Node::Binary(op, left, right) => {
                let (Node::Literal(a), Node::Literal(b)) = (&left.node, &right.node) else {
                    return None;
                };
                match op {
                    Eq => Some(a == b),
                    Ne => Some(a != b),
                    Le => Some(a <= b),
                    Lt => Some(a < b),
                    Ge => Some(a >= b),
                    Gt => Some(a > b),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn opposite(&self) -> Self {
        use Binary::*;
        let node = match &self.term.node {
            Node::Binary(op, a, b) if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) => {
                let reverse = match op {
                    Eq => Ne,
                    Ne => Eq,
                    Lt => Ge,
                    Le => Gt,
                    Gt => Le,
                    _ => Lt,
                };
                Node::Binary(reverse, a.clone(), b.clone())
            }
            _ => Node::Not(self.child()),
        };
        let mut result = Self::new(Type::Bool, node);
        result.size = self.size + 1;
        result
    }
}

struct Output<'a> {
    contract: &'a Contract,
    premises: Option<&'a Path>,
    clauses: Vec<String>,
    in_loop: bool,
    checks: Option<&'a mut bounds::Coverage>,
}

#[derive(Clone)]
struct Path {
    slots: Vec<Option<Expr>>,
    values: Vec<Option<Expr>>,
    cells: Vec<Option<Cell>>,
    guard: Option<Expr>,
    impossible: bool,
}

enum Checks<'a, 'b> {
    Prove(&'a mut Output<'b>),
    Predicate,
    Recover {
        status: Value,
        failed: &'a mut Vec<Path>,
    },
}

impl Checks<'_, '_> {
    fn check(&mut self, path: &mut Path, condition: Expr, code: u64) -> Result<()> {
        match self {
            Self::Prove(out)
                if out
                    .premises
                    .is_some_and(|p| facts::established(p, &condition.term)) =>
            {
                Ok(())
            }
            Self::Prove(out) => path.require(out, condition),
            Self::Predicate => {
                if facts::established(path, &condition.term)
                    || bounds::guaranteed(path.guard.as_ref().map(|g| &*g.term), &condition.term)
                {
                    Ok(())
                } else {
                    Err("slice bounds are not established on this path")
                }
            }
            Self::Recover { status, failed } => {
                let mut other = path.clone();
                if bounds::guaranteed(path.guard.as_ref().map(|g| &*g.term), &condition.term) {
                    other.impossible = true;
                } else {
                    other.enter(condition.opposite())?;
                    path.enter(condition)?;
                }
                other.values[*status] = Some(Expr::word(code));
                failed.push(other);
                Ok(())
            }
        }
    }
}

fn known(guard: &Term, test: &Term) -> Option<bool> {
    match &guard.node {
        Node::Binary(Binary::And, a, b) => known(a, test).or_else(|| known(b, test)),
        _ if guard == test => Some(true),
        _ if super::complementary(guard, test) => Some(false),
        _ => None,
    }
}

impl Path {
    fn new(g: &Graph) -> Self {
        Self {
            slots: vec![None; g.places.len()],
            values: vec![None; g.regs.len()],
            cells: vec![None; g.regs.len()],
            guard: None,
            impossible: false,
        }
    }

    fn get(&self, index: usize) -> Result<Expr> {
        self.values[index].clone().ok_or(UNSUPPORTED)
    }

    fn enter(&mut self, test: Expr) -> Result<()> {
        if let Some(truth) = test.truth() {
            self.impossible |= !truth;
            return Ok(());
        }
        self.guard = Some(match self.guard.as_ref() {
            Some(old) => {
                if let Some(value) = known(&old.term, &test.term) {
                    self.impossible |= !value;
                    return Ok(());
                }
                old.binary(Binary::And, &test, Type::Bool)?
            }
            None => test,
        });
        Ok(())
    }

    fn returns(
        &self,
        out: &mut Output,
        value: Option<Expr>,
        status: Option<Expr>,
        outputs: &[(usize, Expr)],
    ) -> Result<()> {
        let equation = |node, rhs| Expr::new(WORD, node).binary(Binary::Eq, &rhs, Type::Bool);
        let result = value.map(|v| equation(Node::Result, v)).transpose()?;
        let error = status.map(|e| equation(Node::Error, e)).transpose()?;
        let mut terms = result.into_iter().chain(error);
        let mut clause = terms.next().ok_or(UNSUPPORTED)?;
        let writes = outputs.iter().map(|(slot, dest)| {
            let value = self
                .slots
                .get(*slot)
                .and_then(Option::as_ref)
                .ok_or(UNSUPPORTED)?;
            dest.binary(Binary::Eq, value, Type::Bool)
        });
        for next in terms.map(Ok).chain(writes) {
            let next = next?;
            clause = match clause.binary(Binary::And, &next, Type::Bool) {
                Ok(both) => both,
                Err(_) => {
                    self.require(out, clause)?;
                    next
                }
            };
        }
        self.require(out, clause)
    }

    fn require(&self, out: &mut Output, clause: Expr) -> Result<()> {
        if out.checks.is_some() || self.impossible || clause.truth() == Some(true) {
            return Ok(());
        }
        if let Some(guard) = &self.guard {
            if known(&guard.term, &clause.term) == Some(true)
                || out.in_loop && counted::in_bounds(out.contract, &guard.term, &clause.term)
            {
                return Ok(());
            }
        }
        if out.in_loop {
            return Err(UNSUPPORTED);
        }
        let mut text = clause.term.display(out.contract);
        if let Some(guard) = &self.guard {
            text = format!("{} ==> {text}", guard.term.display(out.contract));
        }
        if !out.clauses.contains(&text) {
            if out.clauses.len() == 64 || text.len() > 4096 {
                return Err(LIMIT);
            }
            out.clauses.push(text);
        }
        Ok(())
    }

    fn step(&mut self, g: &Graph, s: &Step, out: &mut Output) -> Result<()> {
        match s.op {
            Op::Bind(p, v) if s.error.is_none() => {
                self.slots[p] = Some(self.get(v)?);
                return Ok(());
            }
            Op::Guard(v) if s.error.is_none() && !out.in_loop => {
                self.get(v)?;
                return Ok(());
            }
            Op::Assert(v) if s.error.is_none() => {
                return self.require(out, self.get(v)?);
            }
            _ => {}
        }
        self.value(g, s, &mut Checks::Prove(out))
    }

    fn value(&mut self, g: &Graph, s: &Step, checks: &mut Checks) -> Result<()> {
        use Binary::*;
        let id = s.value.ok_or(UNSUPPORTED)?;
        let ty = g.regs[id].ty;
        let result = match s.op {
            Op::Constant(n) => Expr::new(ty, Node::Literal(n)),
            Op::Load(p) => self.slots[p].clone().ok_or(UNSUPPORTED)?,
            Op::Len(v) => self.get(v)?.length()?,
            Op::Locate(v, i, access) if s.error.is_some() && !access.write => {
                let (cell, bounds) = Cell::locate(self.get(v)?, self.get(i)?, ty, access.extent)?;
                for bound in bounds {
                    checks.check(self, bound, 34)?;
                }
                self.cells[id] = Some(cell);
                return Ok(());
            }
            Op::Read(cell, lane) => {
                self.cells[cell]
                    .as_ref()
                    .ok_or(UNSUPPORTED)?
                    .read(g.regs[cell].ty, lane, ty)?
            }
            Op::Convert(v) => {
                self.convert(self.get(v)?, g.regs[v].ty, ty, s.error.is_some(), checks)?
            }
            Op::Signed(op, a, b) => self.signed(
                op,
                self.get(a)?,
                self.get(b)?,
                ty,
                s.error.is_some(),
                checks,
            )?,
            Op::Fits(v) if s.error.is_some() && ty.number() && g.regs[v].ty.number() => {
                let value = self.get(v)?;
                checks.check(
                    self,
                    value.binary(Le, &Expr::word(ty.maximum()), Type::Bool)?,
                    34,
                )?;
                value
            }
            Op::Zeros(op, v) if ty == WORD && g.regs[v].ty.number() => {
                let word = self.get(v)?;
                if word.size >= EXPRESSION_LIMIT {
                    return Err(LIMIT);
                }
                let mut result = Expr::new(WORD, Node::Zeros(op, word.child()));
                result.size = word.size + 1;
                result
            }
            Op::Not(v) if ty == Type::Bool => self.get(v)?.opposite(),
            Op::Binary(op, a, b) if g.regs[a].ty.number() && g.regs[b].ty.number() => {
                let (x, y) = (self.get(a)?, self.get(b)?);
                let value = x.binary(op, &y, ty)?;
                let guard = match op {
                    Add | Mul if matches!(checks, Checks::Recover { .. }) => {
                        let high = if op == Add {
                            WordOp::Carry
                        } else {
                            WordOp::High
                        };
                        Some(x.binary(Word(high), &y, WORD)?.binary(
                            Eq,
                            &Expr::word(0),
                            Type::Bool,
                        )?)
                    }
                    Add | Mul => Some(value.binary(Le, &Expr::word(u64::MAX), Type::Bool)?),
                    Sub => Some(y.binary(Le, &x, Type::Bool)?),
                    Div | Mod => Some(y.binary(Gt, &Expr::word(0), Type::Bool)?),
                    Shr | Shl => {
                        checks.check(self, y.binary(Lt, &Expr::word(64), Type::Bool)?, 75)?;
                        if op == Shl {
                            let max = Expr::word(u64::MAX).binary(Shr, &y, WORD)?;
                            Some(x.binary(Le, &max, Type::Bool)?)
                        } else {
                            None
                        }
                    }
                    Eq | Ne | Lt | Le | Gt | Ge | Band | Bor | Xor | Word(_) => None,
                    _ => return Err(UNSUPPORTED),
                };
                if let Some(check) = guard {
                    checks.check(self, check, if matches!(op, Div | Mod) { 33 } else { 75 })?;
                }
                value
            }
            _ => return Err(UNSUPPORTED),
        };
        self.values[id] = Some(result);
        Ok(())
    }
}

pub(crate) use bounds::Coverage;

pub(crate) fn covered(g: &Graph, functions: &[Graph]) -> Coverage {
    let mut checks = Coverage::default();
    if !g.iterations.is_empty()
        || g.contract.selected.is_some()
        || g.require_plain_image().is_err()
        || g.contract.post.is_empty()
            && !g.blocks.iter().flat_map(|b| &b.steps).any(|s| {
                matches!(
                    s.op,
                    Op::Locate(..) | Op::Read(..) | Op::Call(..) | Op::Len(..)
                )
            })
    {
        return checks;
    }
    if evaluate(g, functions, Some(&mut checks)).is_err() {
        return Coverage::default();
    }
    checks
}

#[derive(Default)]
pub(super) struct Derived {
    pub definition: String,
    pub clauses: Vec<String>,
}

impl Derived {
    fn new(clauses: Vec<String>) -> Result<Self> {
        if clauses.iter().any(|s| s.len() > 4096) {
            return Err(LIMIT);
        }
        Ok(Self {
            clauses,
            ..Self::default()
        })
    }
}

fn fresh(g: &Graph, stem: &str) -> String {
    let mut name = stem.to_owned();
    while g.contract.names.contains(&name) || g.symbol() == name {
        name.push('_');
    }
    name
}

fn comparison(g: &Graph) -> Result<Derived> {
    let pair = crate::range::predicate::comparison(g)
        .ok_or("exact Boolean result needs two immutable byte slices with an equal-length check and one comparison per byte pair")?;
    let [left, right] = g.contract.names.as_slice() else {
        return Err(UNSUPPORTED);
    };
    if g.places[0].name != *left || g.places[1].name != *right || left == right {
        return Err(UNSUPPORTED);
    }
    let name = fresh(g, "agrees");
    let n = fresh(g, "n");
    let byte = |input: &str, masks: &[(Binary, u8)]| {
        let mut text = format!("{input}[{n} - 1]");
        for (op, mask) in masks {
            let op = match op {
                Binary::Band => "&",
                Binary::Bor => "|",
                Binary::Xor => "^",
                _ => return Err(UNSUPPORTED),
            };
            text = format!("({text} {op} {mask})");
        }
        Ok(text)
    };
    let lhs = byte(left, &pair.masks[0])?;
    let rhs = byte(right, &pair.masks[1])?;
    let op = tally::operator(pair.cmp);
    let mut result = Derived::new(vec![
        format!("{left}.len() != {right}.len() ==> result == false"),
        format!(
            "{left}.len() == {right}.len() ==> result == {name}({left}, {right}, {right}.len())"
        ),
    ])?;
    result.definition = format!(
        "spec fn {name}({left}: &[u8], {right}: &[u8], {n}: usize) -> bool {{
    if {n} == 0 {{ true }} else {{
        {name}({left}, {right}, {n} - 1) && {lhs} {op} {rhs}
    }}
}}

"
    );
    Ok(result)
}

pub(super) fn clauses(g: &Graph, functions: &[Graph]) -> Result<Derived> {
    if g.sig.result == ResultType::Value(Type::Bool) {
        return comparison(g);
    }
    evaluate(g, functions, None)
}

fn evaluate(g: &Graph, functions: &[Graph], checks: Option<&mut Coverage>) -> Result<Derived> {
    let sig = &g.sig;
    let counted = !g.iterations.is_empty();
    if g.iterations.len() > 1
        || !(g.exact_signature(counted || checks.is_none())
            || !counted && checks.is_none() && g.signed_signature())
        || (functions.is_empty() || counted) && g.calls().next().is_some()
    {
        return Err(UNSUPPORTED);
    }
    if g.regs.len() > 512 || g.places.len() > 128 {
        return Err(LIMIT);
    }
    let mut writers = sig
        .inputs
        .iter()
        .enumerate()
        .filter_map(|(i, ty)| matches!(ty, Type::View(_, true)).then_some(i));
    let writer = writers.next();
    if writer.is_some() && (!counted || writers.next().is_some()) {
        return Err(UNSUPPORTED);
    }
    if counted
        && !matches!(
            (sig.result, writer),
            (ResultType::Value(WORD), _) | (ResultType::Status, Some(_))
        )
    {
        return Err(UNSUPPORTED);
    }
    let mut entry = Path::new(g);
    for (i, &ty) in sig.inputs.iter().enumerate() {
        entry.slots[i] = Some(Expr::new(ty, Node::Input(i)));
    }
    let mut out = Output {
        contract: &g.contract,
        premises: None,
        clauses: Vec::new(),
        in_loop: counted,
        checks,
    };
    if let [it] = g.iterations[..] {
        return counted::clauses(g, it, entry, &mut out, writer);
    }
    calls::run(g, functions, entry, &mut out, &[])?;
    Derived::new(out.clauses)
}
