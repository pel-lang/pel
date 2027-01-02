mod unit;

use crate::ir::{checked_success, Actual, End, Graph, Label, Lane, Module, Op, Slot, Step, Value};
use crate::tree::{Binary, ResultType, Type, Unit};
use std::collections::BTreeSet;
use std::fmt::Write;
pub use unit::lower;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone)]
enum Term {
    Number(u64),
    Word(String),
    Length,
    Slice,
    Part(String, String),
    Address(String),
}

impl Term {
    fn word(&self) -> Result<String> {
        match self {
            Self::Number(n) => Ok(n.to_string()),
            Self::Length => Ok("room.len()".into()),
            Self::Word(s) => Ok(s.clone()),
            _ => Err("expected a scalar value".into()),
        }
    }
    fn region(&self) -> Result<String> {
        match self {
            Self::Slice => Ok("room".into()),
            Self::Part(start, end) => Ok(format!("room[{start}..{end}]")),
            _ => Err("expected the local byte array or a slice of it".into()),
        }
    }
}

#[derive(Clone, Copy)]
struct Loop {
    next: Label,
    exit: Option<Label>,
}

struct Model<'a> {
    graph: &'a Graph,
    module: &'a Module,
    room: Option<Slot>,
    size: Option<usize>,
    declared: BTreeSet<Slot>,
    values: Vec<Option<Term>>,
    emitted: BTreeSet<Label>,
    text: String,
    depth: usize,
    read: bool,
    write: bool,
}

fn scalar(ty: Type) -> bool {
    matches!(ty, Type::Number(Unit::BYTE | Unit::WORD) | Type::Bool)
}

fn byte(lane: Lane) -> bool {
    lane.unit == Unit::BYTE && lane.order.is_none() && lane.offset == 0
}

impl Model<'_> {
    fn line(&mut self, text: impl std::fmt::Display) {
        writeln!(self.text, "{:width$}{text}", "", width = self.depth * 4).unwrap();
    }
    fn reject(&mut self, test: impl std::fmt::Display, status: impl std::fmt::Display) {
        if self.size.is_some() {
            self.line(format_args!("if {test} {{ return 1; }}"));
        } else if matches!(self.graph.sig.result, ResultType::Fallible(_)) {
            self.line(format_args!("if {test} {{ return (0, {status}); }}"));
        } else {
            self.line(format_args!("if {test} {{ return {status}; }}"));
        }
    }
    fn within_room(&self, v: Value) -> Result<bool> {
        Ok(match self.term(v)? {
            Term::Length => true,
            Term::Number(k) => self.size.is_some_and(|n| *k <= n as u64),
            _ => false,
        })
    }
    fn term(&self, v: Value) -> Result<&Term> {
        self.values[v]
            .as_ref()
            .ok_or_else(|| "unsupported cross-block dependency".into())
    }
    fn word(&self, v: Value) -> Result<String> {
        self.term(v)?.word()
    }
    fn local(&self, slot: Slot) -> String {
        let p = &self.graph.places[slot];
        format!("s{slot}_{}", p.name)
    }
    fn variable(&mut self, v: Value, expr: &str) -> Term {
        self.line(format_args!("let t{v} = {expr};"));
        Term::Word(format!("t{v}"))
    }

    fn binary(&mut self, op: Binary, lhs: Value, rhs: Value) -> Result<String> {
        let a = self.word(lhs)?;
        let b = self.word(rhs)?;
        let token = match op {
            Binary::Add => {
                self.reject(format_args!("{a} > 18446744073709551615 - {b}"), 75);
                "+"
            }
            Binary::Sub => {
                self.reject(format_args!("{a} < {b}"), 75);
                "-"
            }
            Binary::Div | Binary::Mod => {
                self.reject(format_args!("{b} == 0"), 33);
                if op == Binary::Div {
                    "/"
                } else {
                    "%"
                }
            }
            Binary::Lt => "<",
            Binary::Le => "<=",
            Binary::Gt => ">",
            Binary::Ge => ">=",
            Binary::Eq => "==",
            Binary::Ne => "!=",
            _ => return Err("unsupported static Linux arithmetic".into()),
        };
        Ok(format!("{a} {token} {b}"))
    }

    fn effect(&mut self, op: &Op) -> Result<()> {
        match *op {
            Op::LocalArray(slot, size) if Some(slot) == self.room && Some(size) == self.size => {}
            Op::Bind(slot, v) if scalar(self.graph.places[slot].ty) => {
                let x = self.word(v)?;
                let name = self.local(slot);
                let binding = if self.declared.insert(slot) {
                    if self.graph.places[slot].mutable {
                        "let mut "
                    } else {
                        "let "
                    }
                } else {
                    ""
                };
                self.line(format_args!("{binding}{name} = {x};"));
            }
            Op::Write(addr, lane, v) if byte(lane) => {
                let Term::Address(index) = self.term(addr)?.clone() else {
                    return Err("expected a byte address".into());
                };
                let x = self.word(v)?;
                self.line(format_args!("room[{index}] = {x};"));
            }
            _ => return Err("unsupported statement in static Linux entry".into()),
        }
        Ok(())
    }

    fn value(&mut self, op: &Op, v: Value) -> Result<Term> {
        let ty = self.graph.regs[v].ty;
        if !scalar(ty) && !matches!(ty, Type::View(Unit::BYTE, _) | Type::Cell(Unit::BYTE, _)) {
            return Err("static Linux values are usize, bool and bytes".into());
        }
        let expr = match *op {
            Op::Constant(n) if ty == Type::Bool => return Ok(Term::Word((n != 0).to_string())),
            Op::Constant(n) => return Ok(Term::Number(n)),
            Op::Load(slot) if Some(slot) == self.room => return Ok(Term::Slice),
            Op::Load(slot) if scalar(ty) && self.declared.contains(&slot) => {
                let name = self.local(slot);
                if !self.graph.places[slot].mutable {
                    return Ok(Term::Word(name));
                }
                name
            }
            Op::Len(data) => match self.term(data)? {
                Term::Slice => {
                    return Ok(match self.size {
                        Some(n) => Term::Number(n as u64),
                        None => Term::Length,
                    })
                }
                Term::Part(lo, hi) => format!("{hi} - {lo}"),
                _ => return Err("expected a byte slice".into()),
            },
            Op::Part(data, start, end) if matches!(self.term(data)?, Term::Slice) => {
                let lo = self.word(start)?;
                let hi = self.word(end)?;
                if !matches!(self.term(start)?, Term::Number(0)) && start != end {
                    self.reject(format_args!("{lo} > {hi}"), 34);
                }
                if !self.within_room(end)? {
                    self.reject(format_args!("{hi} > room.len()"), 34);
                }
                return Ok(Term::Part(lo, hi));
            }
            Op::Locate(data, at, span)
                if span.extent == 1 && matches!(self.term(data)?, Term::Slice) =>
            {
                let index = self.word(at)?;
                if !matches!((self.term(at)?,self.size),(Term::Number(k),Some(n)) if *k < n as u64)
                {
                    self.reject(format_args!("{index} >= room.len()"), 34);
                }
                return Ok(Term::Address(index));
            }
            Op::Read(addr, lane) if byte(lane) => {
                let Term::Address(index) = self.term(addr)? else {
                    return Err("expected a byte address".into());
                };
                format!("room[{index}]")
            }
            Op::Fits(a) if ty == Type::Number(Unit::BYTE) => {
                let x = self.word(a)?;
                if !matches!(self.term(a)?, Term::Number(0..=255)) {
                    self.reject(format_args!("{x} > 255"), 34);
                }
                return Ok(self.term(a)?.clone());
            }
            Op::Binary(op, a, b) => self.binary(op, a, b)?,
            Op::Not(a) if ty == Type::Bool => format!("!{}", self.word(a)?),
            Op::Input(fd, slice) | Op::Output(fd, slice) => {
                let helper = if matches!(*op, Op::Input(..)) {
                    self.read = true;
                    "receive"
                } else {
                    self.write = true;
                    "send"
                };
                let good = matches!(self.term(fd)?, Term::Number(0..=2147483647));
                let fd = self.word(fd)?;
                if !good {
                    self.reject(format_args!("{fd} > 2147483647"), 9);
                }
                let view = self.term(slice)?.region()?;
                self.line(format_args!("let (t{v}, e{v}) = {helper}({fd}, {view});"));
                self.reject(format_args!("e{v} != 0"), format_args!("e{v}"));
                return Ok(Term::Word(format!("t{v}")));
            }
            _ => {
                return Err(format!(
                    "unsupported operation in static Linux entry: {op:?}"
                ))
            }
        };
        Ok(self.variable(v, &expr))
    }

    fn call(&mut self, step: &Step, id: usize, inputs: &[Actual], forward: bool) -> Result<()> {
        let name = unit::symbol(id, &self.module.graphs[id]);
        let fields = inputs
            .iter()
            .map(|actual| {
                let Actual::Value(arg) = *actual else {
                    return Err("static Linux arguments must be scalar values or byte views".into());
                };
                let value = self.term(arg)?;
                if scalar(self.graph.regs[arg].ty) {
                    value.word()
                } else {
                    value.region()
                }
            })
            .collect::<Result<Vec<_>>>()?;
        let destination = match (step.value, step.error) {
            (Some(v), None) => format!("t{v}"),
            (Some(v), Some(code)) => format!("(t{v}, e{code})"),
            (None, Some(code)) => format!("e{code}"),
            (None, None) => return Err("missing result from a static Linux helper".into()),
        };
        self.line(format_args!(
            "let {destination} = {name}({});",
            fields.join(", ")
        ));
        if let Some(code) = step.error {
            self.values[code] = Some(Term::Word(format!("e{code}")));
            if !forward {
                self.reject(format_args!("e{code} != 0"), format_args!("e{code}"));
            }
        }
        if let Some(v) = step.value {
            self.values[v] = Some(Term::Word(format!("t{v}")));
        }
        Ok(())
    }

    fn finish(&mut self, value: Option<Value>, status: Option<Value>) -> Result<()> {
        if self.size.is_some() {
            let status = status.ok_or("expected an exit status")?;
            match self.term(status)? {
                Term::Number(n) => self.line(format!("return {};", usize::from(*n != 0))),
                value => {
                    let code = value.word()?;
                    self.reject(format_args!("{code} != 0"), 1);
                    self.line("return 0;");
                }
            }
            return Ok(());
        }
        let result = match (value, status) {
            (Some(v), Some(code)) => format!("({}, {})", self.word(v)?, self.word(code)?),
            (Some(v), None) => self.word(v)?,
            (None, Some(code)) => self.word(code)?,
            (None, None) => return Err("missing static Linux result".into()),
        };
        self.line(format_args!("return {result};"));
        Ok(())
    }

    fn step(&mut self, step: &Step, forward: bool) -> Result<()> {
        if let Op::Call(id, ref inputs) = step.op {
            self.call(step, id, inputs, forward)
        } else if let Some(v) = step.value {
            let term = self.value(&step.op, v)?;
            self.values[v] = Some(term);
            Ok(())
        } else {
            self.effect(&step.op)
        }
    }

    fn path(
        &mut self,
        mut at: Label,
        stop: Option<Label>,
        scope: Option<Loop>,
        mut opening: bool,
    ) -> Result<()> {
        if self.depth > 96 {
            return Err("static Linux control flow is too deeply nested".into());
        }
        let g = self.graph;
        loop {
            if !opening {
                if Some(at) == stop {
                    return Ok(());
                }
                if let Some(region) = scope {
                    if at == region.next {
                        self.line("continue;");
                        return Ok(());
                    }
                    if Some(at) == region.exit {
                        self.line("break;");
                        return Ok(());
                    }
                }
                if let Some(&exit) = g.structure.loops.get(&at) {
                    self.line("loop {");
                    self.depth += 1;
                    self.path(at, Some(at), Some(Loop { next: at, exit }), true)?;
                    self.depth -= 1;
                    self.line("}");
                    let Some(after) = exit else {
                        return Ok(());
                    };
                    at = after;
                    continue;
                }
            }
            opening = false;
            if !self.emitted.insert(at) {
                return Err("static Linux entry has an unstructured edge".into());
            }
            let block = &g.blocks[at];
            let test = match block.end {
                End::Branch(c, _, _) => checked_success(block, c),
                _ => None,
            };
            let counted = g.iterations.iter().find(|it| it.enter == at);
            let count = block.steps.len()
                - if test.is_some() {
                    2
                } else if counted.is_some() {
                    1
                } else {
                    0
                };
            for step in &block.steps[..count] {
                let forward = matches!(block.end, End::Return(v, Some(e)) if v == step.value && Some(e) == step.error)
                    && matches!(step.op, Op::Call(..));
                if step.error.is_some()
                    && !forward
                    && (!g.sig.result.fails() || !test.is_some_and(|s| std::ptr::eq(s, step)))
                {
                    return Err(format!(
                        "line {}: static Linux needs direct error propagation",
                        step.line
                    ));
                }
                self.step(step, forward)
                    .map_err(|e| format!("line {}: {e}", step.line))?;
            }
            if let Some(it) = counted {
                let End::Jump(head) = block.end else {
                    return Err("expected a counted loop".into());
                };
                let End::Branch(_, entry, exit) = g.blocks[head].end else {
                    return Err("expected a loop bound".into());
                };
                if entry != it.first
                    || !matches!(block.steps.last().map(|s| &s.op), Some(Op::Bind(i, low)) if *i == it.cursor && *low == it.low)
                {
                    return Err("expected a counted loop index".into());
                }
                let name = self.local(it.cursor);
                let lo = self.word(it.low)?;
                let hi = self.word(it.high)?;
                self.declared.insert(it.cursor);
                self.line(format_args!("for {name} in {lo}..{hi} {{"));
                self.depth += 1;
                self.path(
                    entry,
                    Some(it.next),
                    Some(Loop {
                        next: it.next,
                        exit: Some(exit),
                    }),
                    false,
                )?;
                self.depth -= 1;
                self.line("}");
                at = exit;
                continue;
            }
            match block.end {
                End::Jump(next) => at = next,
                End::Branch(_, ok, err) if test.is_some() => {
                    let bad = &g.blocks[err];
                    if !bad.steps.is_empty()
                        || !matches!(bad.end, End::Fail(code) if Some(code) == test.unwrap().error)
                    {
                        return Err("static Linux entry needs a direct failure exit".into());
                    }
                    at = ok;
                }
                End::Branch(v, yes, no) => {
                    let join = *g
                        .structure
                        .joins
                        .get(&at)
                        .ok_or("expected a structured condition")?;
                    let cond = self.word(v)?;
                    let (left, right, test) = if join == Some(yes) {
                        (no, yes, format!("!{cond}"))
                    } else {
                        (yes, no, cond)
                    };
                    self.line(format_args!("if {test} {{"));
                    self.depth += 1;
                    self.path(left, join, scope, false)?;
                    self.depth -= 1;
                    if Some(right) != join {
                        let before = self.text.len();
                        self.line("} else {");
                        let start = self.text.len();
                        self.depth += 1;
                        self.path(right, join, scope, false)?;
                        self.depth -= 1;
                        if self.text.len() == start {
                            self.text.truncate(before);
                        }
                    }
                    self.line("}");
                    let Some(next) = join else { return Ok(()) };
                    at = next;
                }
                End::Return(value, status) => return self.finish(value, status),
                _ => return Err("expected a status return from the static Linux entry".into()),
            }
        }
    }
}
