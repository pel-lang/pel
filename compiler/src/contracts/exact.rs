mod counted;
mod reads;
use reads::Cell;
mod updates;

use super::{Contract, Node, Term};
use crate::ir::{End, Graph, Op, Step, Value, WORD};
use crate::tree::{Binary, Effects, ResultType, Type, WordOp};
use std::rc::Rc;

const LIMIT: &str = "the exact result exceeds the expression or path budget";
const UNSUPPORTED: &str =
    "exact result needs a pure word computation, a first-match loop or a single prefix update";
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
        if size > 192 {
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
    clauses: Vec<String>,
    in_loop: bool,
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
    Recover {
        status: Value,
        failed: &'a mut Vec<Path>,
    },
}

impl Checks<'_, '_> {
    fn check(&mut self, path: &mut Path, condition: Expr, code: u64) -> Result<()> {
        match self {
            Self::Prove(out) => path.require(out, condition),
            Self::Recover { status, failed } => {
                let mut other = path.clone();
                other.enter(condition.opposite())?;
                other.values[*status] = Some(Expr::word(code));
                failed.push(other);
                path.enter(condition)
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
    fn get(&self, index: usize) -> Result<Expr> {
        self.values[index].clone().ok_or(UNSUPPORTED)
    }

    fn enter(&mut self, test: Expr) -> Result<()> {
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

    fn require(&self, out: &mut Output, clause: Expr) -> Result<()> {
        if self.impossible {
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
            Op::Fits(v) if s.error.is_some() && ty.number() && g.regs[v].ty.number() => {
                let value = self.get(v)?;
                checks.check(
                    self,
                    value.binary(Le, &Expr::word(ty.maximum()), Type::Bool)?,
                    34,
                )?;
                value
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

pub(super) fn clauses(g: &Graph) -> Result<Vec<String>> {
    let sig = &g.sig;
    if !sig.public
        || sig.effects != Effects::Pure
        || sig.result != ResultType::Value(WORD)
        || sig.output.is_some()
        || sig.cleanup.is_some()
        || sig.by_address.contains(&true)
        || sig.inputs.len() != sig.parameters.len()
        || sig.inputs.iter().zip(&sig.parameters).any(|(&ty, p)| {
            ty != p.ty || !(ty == WORD || matches!(ty, Type::View(u, _) if u.integer()))
        })
        || !g.cleanup.is_empty()
        || g.iterations.len() > 1
        || g.interface.is_some()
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
    if writer.is_some() && (g.iterations.is_empty() || writers.next().is_some()) {
        return Err(UNSUPPORTED);
    }
    let mut entry = Path {
        slots: vec![None; g.places.len()],
        values: vec![None; g.regs.len()],
        cells: vec![None; g.regs.len()],
        guard: None,
        impossible: false,
    };
    for (i, &ty) in sig.inputs.iter().enumerate() {
        entry.slots[i] = Some(Expr::new(ty, Node::Input(i)));
    }
    let mut out = Output {
        contract: &g.contract,
        clauses: Vec::new(),
        in_loop: !g.iterations.is_empty(),
    };
    if let [it] = g.iterations[..] {
        return counted::clauses(g, it, entry, &mut out, writer);
    }
    let mut work = vec![(0, entry)];
    let mut visits = 0;
    let mut returns = 0;
    while let Some((index, mut path)) = work.pop() {
        visits += 1;
        if visits > 128 || returns >= 32 {
            return Err(LIMIT);
        }
        let block = &g.blocks[index];
        let checked = match block.end {
            End::Branch(test, yes, no) => {
                crate::ir::checked_success(block, test).map(|s| (s, yes, no))
            }
            _ => None,
        };
        let n = block.steps.len() - if checked.is_some() { 3 } else { 0 };
        for step in &block.steps[..n] {
            if step.error.is_some() {
                return Err(UNSUPPORTED);
            }
            path.step(g, step, &mut out)?;
        }
        if let Some((step, yes, no)) = checked {
            let fail = &g.blocks[no];
            let ty = g.regs[step.value.ok_or(UNSUPPORTED)?].ty;
            let supported = match step.op {
                Op::Binary(
                    Binary::Add
                    | Binary::Sub
                    | Binary::Mul
                    | Binary::Div
                    | Binary::Mod
                    | Binary::Shl
                    | Binary::Shr,
                    _,
                    _,
                ) => ty == WORD,
                Op::Locate(..) | Op::Fits(_) => true,
                _ => false,
            };
            let status = step.error.ok_or(UNSUPPORTED)?;
            if !supported || g.regs[status].ty != WORD {
                return Err(UNSUPPORTED);
            }
            if fail.steps.is_empty() && matches!(fail.end, End::Fail(v) if v == status) {
                path.step(g, step, &mut out)?;
                work.push((yes, path));
            } else {
                if !matches!(fail.steps.as_slice(), [Step { op: Op::Bind(_, v), error: None, value: None, .. }] if *v == status)
                    || !matches!(fail.end, End::Jump(_))
                {
                    return Err(UNSUPPORTED);
                }
                let mut failed = Vec::new();
                path.value(
                    g,
                    step,
                    &mut Checks::Recover {
                        status,
                        failed: &mut failed,
                    },
                )?;
                if failed.is_empty() {
                    return Err(UNSUPPORTED);
                }
                path.values[status] = Some(Expr::word(0));
                work.push((yes, path));
                work.extend(failed.into_iter().rev().map(|p| (no, p)));
            }
            continue;
        }
        match block.end {
            End::Jump(next) => work.push((next, path)),
            End::Branch(test, yes, no) => {
                let guard = path.get(test)?;
                let mut other = path.clone();
                other.enter(guard.opposite())?;
                path.enter(guard)?;
                work.push((no, other));
                work.push((yes, path));
            }
            End::Return(Some(v), None) => {
                let result = Expr::new(WORD, Node::Result);
                path.require(
                    &mut out,
                    result.binary(Binary::Eq, &path.get(v)?, Type::Bool)?,
                )?;
                returns += 1;
            }
            _ => return Err(UNSUPPORTED),
        }
    }
    if returns == 0 {
        return Err(UNSUPPORTED);
    }
    Ok(out.clauses)
}
