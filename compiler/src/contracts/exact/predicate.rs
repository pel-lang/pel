use super::facts;
mod projection;

use super::{Expr, Node, Path, Result, Term, LIMIT};
use crate::calling::Abi;
use crate::contracts::Contract;
use crate::ir::{Actual, End, Graph, Label, Module, Op, Slot, Step, WORD};
use crate::tree::{Binary, Effects, ResultType, Type};
use std::collections::BTreeSet;

const UNSUPPORTED: &str = "exact predicate needs pure scalar expressions and finite branches";

pub(in crate::contracts) fn eligible(g: &Graph) -> bool {
    g.sig.result == ResultType::Value(Type::Bool) && g.sig.inputs.iter().all(|ty| ty.number())
}

enum Decision {
    Value(Expr),
    Branch(Expr, Box<Decision>, Box<Decision>),
}

impl Decision {
    fn value(self) -> Result<Expr> {
        if let Self::Value(value) = self {
            Ok(value)
        } else {
            Err(UNSUPPORTED)
        }
    }

    fn inputs(&self, inputs: &mut BTreeSet<usize>) -> Result<()> {
        fn used(t: &Term, inputs: &mut BTreeSet<usize>) -> Result<()> {
            match &t.node {
                Node::Input(i) => {
                    inputs.insert(*i);
                }
                Node::Binary(_, a, b) => {
                    used(a, inputs)?;
                    used(b, inputs)?;
                }
                Node::Literal(_) => {}
                Node::Not(a) => used(a, inputs)?,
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
        || !g
            .sig
            .inputs
            .iter()
            .all(|ty| matches!(ty, Type::Number(u) if u.unsigned()))
    {
        return Err(UNSUPPORTED);
    }
    if g.regs.len() > 512 || g.blocks.len() > 128 || g.places.len() > 128 {
        return Err(LIMIT);
    }
    Ok(())
}

impl Evaluation<'_> {
    fn apply(&mut self, path: &Path, target: usize, args: &[Actual], depth: usize) -> Result<Expr> {
        let g = &self.module.graphs[target];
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
        self.run(g, frame, (0, 0), None, depth + 1)?.value()
    }

    fn step(&mut self, g: &Graph, path: &mut Path, step: &Step, depth: usize) -> Result<()> {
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
            _ => {}
        }
        let id = step.value.ok_or(UNSUPPORTED)?;
        let ty = g.regs[id].ty;
        if !matches!(ty, Type::Bool) && !matches!(ty, Type::Number(u) if u.unsigned()) {
            return Err(UNSUPPORTED);
        }
        let result = match &step.op {
            Op::Call(id, args) if step.error.is_none() => self.apply(path, *id, args, depth)?,
            Op::Constant(n) => Expr::new(ty, Node::Literal(*n)),
            Op::Load(p) => path.slots[*p].clone().ok_or(UNSUPPORTED)?,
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
            for step in block.steps.get(offset..end).ok_or(UNSUPPORTED)? {
                if step.error.is_some() {
                    return Err(UNSUPPORTED);
                }
                self.step(g, &mut path, step, depth)?;
            }
            offset = 0;
            if let Some((step, next, failed)) = checked {
                if !matches!(g.blocks[failed].end, End::Fail(v) if Some(v) == step.error)
                    || !g.blocks[failed].steps.is_empty()
                {
                    return Err(UNSUPPORTED);
                }
                self.step(g, &mut path, step, depth)?;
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
                    if let Some(&(op, dest)) = g.short_circuits.get(&index) {
                        let and = op == Binary::And;
                        let (next, join) = if and { (yes, no) } else { (no, yes) };
                        let mut rhs = path.clone();
                        facts::assume(&mut rhs, test.clone(), and)?;
                        let val = self
                            .run(g, rhs, (next, 0), Some((join, dest)), depth + 1)?
                            .value()?;
                        path.slots[dest] = Some(test.binary(op, &val, Type::Bool)?);
                        index = join;
                    } else {
                        if stop.is_some() {
                            return Err(UNSUPPORTED);
                        }
                        let mut other = path.clone();
                        facts::assume(&mut path, test.clone(), true)?;
                        facts::assume(&mut other, test.clone(), false)?;
                        let left = self.run(g, path, (yes, 0), None, depth + 1)?;
                        let right = self.run(g, other, (no, 0), None, depth + 1)?;
                        return Ok(Decision::Branch(test, Box::new(left), Box::new(right)));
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
) -> Result<String> {
    supported(g)?;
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
    projection::page(m, g, symbol, abi, body, stack)
}
