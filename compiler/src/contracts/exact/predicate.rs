use super::facts;
mod projection;

use super::{Checks, Expr, Node, Path, Result, Term, LIMIT};
use crate::calling::Abi;
use crate::contracts::Contract;
use crate::ir::{Actual, End, Graph, Label, Module, Op, Slot, Step, WORD};
use crate::tree::{Binary, Effects, ResultType, Type};
use std::collections::BTreeSet;

const UNSUPPORTED: &str =
    "exact predicate needs pure scalar expressions, bounded immutable reads and finite branches";

pub(in crate::contracts) fn eligible(g: &Graph) -> bool {
    g.sig.result == ResultType::Value(Type::Bool)
        && (g.sig.inputs.iter().all(|ty| ty.number())
            || g.iterations.is_empty() && g.sig.inputs.iter().all(supported_input))
}

fn supported_input(ty: &Type) -> bool {
    matches!(ty, Type::Number(u) | Type::View(u, false) if u.unsigned())
}

enum Decision {
    Value(Expr),
    Branch(Expr, Box<Decision>, Box<Decision>),
}

fn split(mut path: Path, test: &Expr) -> Result<(Path, Path)> {
    let mut other = path.clone();
    facts::assume(&mut path, test.clone(), true)?;
    facts::assume(&mut other, test.clone(), false)?;
    Ok((path, other))
}

impl Decision {
    fn branch(test: Expr, yes: Self, no: Self) -> Self {
        Self::Branch(test, Box::new(yes), Box::new(no))
    }

    fn short_circuit(test: Expr, op: Binary, rhs: Self) -> Result<Self> {
        if let Self::Value(value) = rhs {
            return Ok(Self::Value(test.binary(op, &value, Type::Bool)?));
        }
        let or = op == Binary::Or;
        let skip = Self::Value(Expr::new(Type::Bool, Node::Literal(u64::from(or))));
        Ok(if or {
            Self::branch(test, skip, rhs)
        } else {
            Self::branch(test, rhs, skip)
        })
    }

    fn resume(
        self,
        path: Path,
        depth: usize,
        next: &mut impl FnMut(Path, Expr, usize) -> Result<Self>,
    ) -> Result<Self> {
        match self {
            Self::Value(value) => next(path, value, depth),
            Self::Branch(test, yes, no) => {
                let (path, other) = split(path, &test)?;
                let left = yes.resume(path, depth + 1, next)?;
                let right = no.resume(other, depth + 1, next)?;
                Ok(Self::branch(test, left, right))
            }
        }
    }

    fn inputs(&self, inputs: &mut BTreeSet<usize>) -> Result<()> {
        fn used(t: &Term, inputs: &mut BTreeSet<usize>) -> Result<()> {
            match &t.node {
                Node::Input(i) => {
                    inputs.insert(*i);
                }
                Node::Binary(_, a, b) | Node::Index(a, b) | Node::Packed(a, b, ..) => {
                    used(a, inputs)?;
                    used(b, inputs)?;
                }
                Node::Literal(_) => {}
                Node::Not(a) | Node::Length(a) => used(a, inputs)?,
                _ => return Err(UNSUPPORTED),
            }
            Ok(())
        }
        match self {
            Self::Value(x) => used(&x.term, inputs),
            Self::Branch(test, yes, no) => {
                used(&test.term, inputs)?;
                yes.inputs(inputs)?;
                no.inputs(inputs)
            }
        }
    }

    fn render(&self, terms: &Contract, indent: &str) -> String {
        match self {
            Self::Value(x) => {
                let text = x.term.display(terms);
                let mut line = indent.to_owned();
                let mut column = indent.len();
                for word in text.split(' ') {
                    if column > indent.len() {
                        if column > 64 && (line.ends_with(" &&") || line.ends_with(" ||")) {
                            line.push('\n');
                            line.push_str(indent);
                            column = indent.len();
                        } else {
                            line.push(' ');
                            column += 1;
                        }
                    }
                    line.push_str(word);
                    column += word.len();
                }
                line
            }
            Self::Branch(test, yes, no) => {
                let deeper = format!("{indent}    ");
                format!(
                    "{indent}if {} {{\n{}\n{indent}}} else {{\n{}\n{indent}}}",
                    test.term.display(terms),
                    yes.render(terms, &deeper),
                    no.render(terms, &deeper)
                )
            }
        }
    }
}

struct Evaluation<'m> {
    module: &'m Module,
    remaining: usize,
}

fn supported(g: &Graph) -> Result<()> {
    if g.sig.effects != Effects::Pure
        || g.require_plain_image().is_err()
        || g.interface.is_some()
        || g.sig.output.is_some()
        || g.sig.cleanup.is_some()
        || g.sig.by_address.contains(&true)
        || !g.cleanup.is_empty()
        || !g.iterations.is_empty()
        || g.contract.selected.is_some()
        || !g.sig.inputs.iter().all(supported_input)
    {
        return Err(UNSUPPORTED);
    }
    if g.regs.len() > 512 || g.blocks.len() > 128 || g.places.len() > 128 {
        return Err(LIMIT);
    }
    Ok(())
}

impl Evaluation<'_> {
    fn apply(
        &mut self,
        path: &Path,
        target: usize,
        args: &[Actual],
        depth: usize,
    ) -> Result<Decision> {
        let g = self.module.graphs.get(target).ok_or(UNSUPPORTED)?;
        supported(g)?;
        if g.sig.result != ResultType::Value(WORD) || g.sig.inputs.len() != args.len() {
            return Err(UNSUPPORTED);
        }
        let mut frame = Path::new(g);
        frame.guard = path.guard.clone();
        for (i, arg) in args.iter().enumerate() {
            let Actual::Value(v) = arg else {
                return Err(UNSUPPORTED);
            };
            frame.slots[i] = Some(path.get(*v)?);
        }
        self.run(g, frame, (0, 0), None, depth + 1)
    }

    fn step(g: &Graph, path: &mut Path, step: &Step) -> Result<()> {
        match step.op {
            Op::Bind(p, v) if step.error.is_none() => {
                path.slots[p] = Some(path.get(v)?);
                return Ok(());
            }
            Op::Guard(v) if step.error.is_none() => {
                if !facts::established(path, &path.get(v)?.term) {
                    return Err("helper precondition is not established on this path");
                }
                return Ok(());
            }
            Op::Locate(..) => return path.value(g, step, &mut Checks::Predicate),
            _ => {}
        }
        let id = step.value.ok_or(UNSUPPORTED)?;
        let ty = g.regs[id].ty;
        if ty != Type::Bool && !supported_input(&ty) {
            return Err(UNSUPPORTED);
        }
        let result = match &step.op {
            Op::Constant(n) => Expr::new(ty, Node::Literal(*n)),
            Op::Load(_) | Op::Len(_) | Op::Read(..) => {
                return path.value(g, step, &mut Checks::Predicate)
            }
            Op::Not(v) if ty == Type::Bool => path.get(*v)?.opposite(),
            Op::Binary(op, a, b) if g.regs[*a].ty.number() && g.regs[*b].ty.number() => {
                let value = path.get(*a)?.binary(*op, &path.get(*b)?, ty)?;
                facts::interval(path, &value.term)?;
                value
            }
            _ => return Err(UNSUPPORTED),
        };
        path.values[id] = Some(result);
        Ok(())
    }

    fn run(
        &mut self,
        g: &Graph,
        mut path: Path,
        start: (Label, usize),
        stop: Option<(Label, Slot)>,
        depth: usize,
    ) -> Result<Decision> {
        if depth > 32 {
            return Err(LIMIT);
        }
        let (mut index, mut offset) = start;
        loop {
            self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
            if let Some((join, slot)) = stop {
                if index == join {
                    return Ok(Decision::Value(
                        path.slots[slot].clone().ok_or(UNSUPPORTED)?,
                    ));
                }
            }
            let block = &g.blocks[index];
            let checked = match block.end {
                End::Branch(v, yes, no) => {
                    crate::ir::checked_success(block, v).map(|s| (s, yes, no))
                }
                _ => None,
            };
            let end = block.steps.len() - if checked.is_some() { 3 } else { 0 };
            let steps = block.steps.get(offset..end).ok_or(UNSUPPORTED)?;
            for (i, step) in steps.iter().enumerate() {
                if step.error.is_some() {
                    return Err(UNSUPPORTED);
                }
                let Op::Call(id, args) = &step.op else {
                    Self::step(g, &mut path, step)?;
                    continue;
                };
                let slot = step.value.ok_or(UNSUPPORTED)?;
                if g.regs[slot].ty != WORD {
                    return Err(UNSUPPORTED);
                }
                let result = self.apply(&path, *id, args, depth)?;
                if let Decision::Value(value) = result {
                    path.values[slot] = Some(value);
                } else {
                    let next = (index, offset + i + 1);
                    return result.resume(path, depth, &mut |mut path, value, depth| {
                        path.values[slot] = Some(value);
                        self.run(g, path, next, stop, depth)
                    });
                }
            }
            offset = 0;
            if let Some((step, next, failed)) = checked {
                if !matches!(g.blocks[failed].end, End::Fail(v) if Some(v) == step.error)
                    || !g.blocks[failed].steps.is_empty()
                {
                    return Err(UNSUPPORTED);
                }
                Self::step(g, &mut path, step)?;
                index = next;
                continue;
            }
            match block.end {
                End::Jump(next) => index = next,
                End::Return(Some(v), None) if stop.is_none() => {
                    return Ok(Decision::Value(path.get(v)?))
                }
                End::Branch(v, yes, no) => {
                    let test = path.get(v)?;
                    if let Some(truth) = test.truth() {
                        index = if truth { yes } else { no };
                        continue;
                    }
                    if let Some(&(op, dest)) = g.short_circuits.get(&index) {
                        let and = op == Binary::And;
                        let (next, join) = if and { (yes, no) } else { (no, yes) };
                        let mut rhs = path.clone();
                        facts::assume(&mut rhs, test.clone(), and)?;
                        let rhs = self.run(g, rhs, (next, 0), Some((join, dest)), depth + 1)?;
                        let result = Decision::short_circuit(test, op, rhs)?;
                        if let Decision::Value(value) = result {
                            path.slots[dest] = Some(value);
                            index = join;
                        } else {
                            return result.resume(path, depth, &mut |mut path, value, depth| {
                                path.slots[dest] = Some(value);
                                self.run(g, path, (join, 0), stop, depth)
                            });
                        }
                    } else {
                        if stop.is_some() {
                            return Err(UNSUPPORTED);
                        }
                        let (path, other) = split(path, &test)?;
                        let left = self.run(g, path, (yes, 0), None, depth + 1)?;
                        let right = self.run(g, other, (no, 0), None, depth + 1)?;
                        return Ok(Decision::branch(test, left, right));
                    }
                }
                _ => return Err(UNSUPPORTED),
            }
        }
    }
}

pub(in crate::contracts) fn derive(
    m: &Module,
    g: &Graph,
    symbol: &str,
    abi: Abi,
    stack: u64,
    fixed: &[String],
) -> Result<String> {
    supported(g)?;
    if !fixed.is_empty() && g.sig.inputs.iter().any(|ty| !ty.number()) {
        return Err("--specialize needs a predicate with unsigned inputs");
    }
    if !fixed.is_empty() && (!g.contract.pre.is_empty() || !g.contract.post.is_empty()) {
        return Err("--specialize needs a predicate without written clauses");
    }
    let mut path = Path::new(g);
    for (i, &ty) in g.sig.inputs.iter().enumerate() {
        path.slots[i] = Some(Expr::new(ty, Node::Input(i)));
    }
    for test in &g.contract.pre {
        facts::assume(&mut path, facts::formula(test)?, true)?;
    }
    let mut evaluation = Evaluation {
        module: m,
        remaining: 160,
    };
    let body = evaluation.run(g, path, g.body, None, 0)?;
    projection::page(m, g, symbol, abi, body, stack, fixed)
}
