mod division;
mod native;
mod transfer;
use super::machine::*;
use super::Support;
use crate::calling::{Abi, Argument, Cleanup, Moves, Parameters, Pass, Plan};
use crate::ir::{Actual, End, Graph, Lane, Module, Op, Payload, Slot, Step, Value};
use crate::range::{Choices, SliceCheck};
use crate::tree::{Binary, Endian, ResultType, Type, Unit, WordOp};
use std::collections::{BTreeMap, BTreeSet};

type Words = [Arg; 2];
const EMPTY: Words = [Num(0); 2];

fn single(value: Arg) -> Words {
    [value, Num(0)]
}

fn pair(ty: Type) -> bool {
    matches!(ty, Type::View(..) | Type::Buffer(_) | Type::Edit(_))
}

fn width(ty: Type) -> usize {
    ty.scalar_unit().map_or(8, Unit::width)
}

fn words(b: &mut Body, ty: Type) -> Words {
    [Var(b.reg()), if pair(ty) { Var(b.reg()) } else { Num(0) }]
}

fn target(arg: Arg) -> Reg {
    let Var(r) = arg else { unreachable!() };
    r
}

#[derive(Clone, Copy)]
enum Location {
    Unused,
    Local(Words),
    Memory(Arg),
}

struct Writer<'a, 'c> {
    module: &'a Module,
    g: &'a Graph,
    choices: &'c Choices,
    support: &'c mut Support<'a>,
    b: Body,
    locations: Vec<Location>,
    outputs: Vec<Arg>,
    values: Vec<Words>,
    assume: bool,
    plan: Plan,
    cleanup: Cleanup,
    moves: Moves,
    copies: Arg,
    exits: Vec<Label>,
    exit_values: Words,
    count: Reg,
}

pub(super) fn function<'a>(
    module: &'a Module,
    i: usize,
    params: &[Parameters],
    choices: &Choices,
    support: &mut Support<'a>,
    abi: Abi,
    assume: bool,
) -> Result<Body, String> {
    let g = &module.graphs[i];
    let memory = &module.memory;
    let mut plan = Plan::new(module, i, params, abi)?;
    let parameters = &params[i];
    let cleanup = Cleanup::new(g, memory, parameters, &mut plan);
    let moves = Moves::plan(g, memory, parameters, &mut plan);
    let mut b = Body::new(g.symbol(), g.sig.public);
    for _ in 1..g.blocks.len() {
        b.block();
    }
    let exits = cleanup.tails.iter().map(|_| b.block()).collect();
    let exit_values = [Var(b.reg()), Var(b.reg())];
    let count = b.reg();
    let values = g.regs.iter().map(|r| words(&mut b, r.ty)).collect();
    let copies = b.space(plan.bytes);
    let mut writer = Writer {
        module,
        g,
        choices,
        support,
        b,
        locations: Vec::new(),
        outputs: Vec::new(),
        values,
        assume,
        plan,
        cleanup,
        moves,
        copies,
        exits,
        exit_values,
        count,
    };
    writer.prepare(parameters);
    for (id, block) in g.blocks.iter().enumerate() {
        writer.b.at = id;
        for (index, step) in block.steps.iter().enumerate() {
            writer.step((id, index), step);
        }
        writer.finish(id, block.end);
    }
    writer.tails();
    Ok(writer.b)
}

impl Writer<'_, '_> {
    fn prepare(&mut self, params: &Parameters) {
        let sig = &self.g.sig;
        let mut inputs = vec![EMPTY; sig.inputs.len()];
        for arg in &params.inputs {
            match *arg {
                Argument::Field(i) => {
                    inputs[i][0] = self.b.argument();
                    if !sig.by_address[i] && pair(sig.inputs[i]) {
                        inputs[i][1] = self.b.argument();
                    }
                }
                Argument::Record(first, _, _) => inputs[first][0] = self.b.argument(),
            }
        }
        if let Some(row) = params.output {
            let base = self.b.argument();
            for &(_, _, off) in &self.module.memory.frames[row].fields {
                self.outputs.push(self.b.offset(base, off));
            }
        } else if let Some(layout) = &sig.output {
            self.outputs = layout.leaves.iter().map(|_| self.b.argument()).collect();
        }
        let frames = self
            .plan
            .storage
            .iter()
            .map(|(&s, &n)| (s, self.b.space(n)))
            .collect::<BTreeMap<_, _>>();
        let mut addressed = BTreeSet::new();
        for step in self.g.blocks.iter().flat_map(|b| &b.steps) {
            if let Op::Call(_, args) = &step.op {
                for arg in args {
                    if let Actual::Out(p) | Actual::Edit(p) = *arg {
                        addressed.insert(p);
                    }
                }
            }
        }

        for (i, p) in self.g.places.iter().enumerate() {
            let initialize =
                i < sig.inputs.len() && params.locations[i].is_none() && !sig.by_address[i];
            let location = if let Some(&Some((base, offset))) = params.locations.get(i) {
                Location::Memory(self.b.offset(inputs[base][0], offset))
            } else if let Some(out) = self.moves.out(i) {
                Location::Memory(self.outputs[out])
            } else if let Some(src) = self.moves.from(i) {
                self.locations[src]
            } else if let Some(&(root, offset)) = self.plan.fields.get(&i) {
                Location::Memory(self.b.offset(frames[&root], offset))
            } else if p.address.is_some() {
                Location::Memory(Var(self.b.reg()))
            } else if matches!(p.ty, Type::Record(..)) {
                Location::Unused
            } else if sig.by_address.get(i) == Some(&true) {
                Location::Memory(inputs[i][0])
            } else {
                if p.ty.owned() || addressed.contains(&i) {
                    Location::Memory(self.b.space(if pair(p.ty) { 16 } else { 8 }))
                } else {
                    Location::Local(words(&mut self.b, p.ty))
                }
            };
            self.locations.push(location);
            if initialize {
                self.store(i, inputs[i]);
            }
        }
    }

    fn ptr(&self, p: Slot) -> Arg {
        let Location::Memory(a) = self.locations[p] else {
            panic!("missing location of p{p} in {}", self.g.symbol())
        };
        a
    }

    fn v(&self, id: Value) -> Arg {
        self.values[id][0]
    }

    fn assign(&mut self, dst: Words, src: Words) {
        for (d, x) in dst.into_iter().zip(src) {
            if let Var(r) = d {
                self.b.set(r, Expr::Copy(x));
            }
        }
    }

    fn scalar_read(&mut self, x: Arg, ty: Type) -> Arg {
        if ty == Type::Bool {
            self.b.value(Expr::Flag(Test(Cc::Ne, x, Num(0)), 1))
        } else {
            x
        }
    }

    fn read(&mut self, p: Slot) -> Words {
        match self.locations[p] {
            Location::Unused => unreachable!(),
            Location::Local(words) => words,
            Location::Memory(base) => {
                let ty = self.g.places[p].ty;
                let x = self.b.load(base, 0, width(ty));
                if pair(ty) {
                    [x, self.b.load(base, 8, 8)]
                } else {
                    single(self.scalar_read(x, ty))
                }
            }
        }
    }

    fn write(&mut self, base: Arg, ty: Type, value: Words) {
        self.b.store(base, 0, width(ty), value[0]);
        if pair(ty) {
            self.b.store(base, 8, 8, value[1]);
        }
    }

    fn store(&mut self, p: Slot, value: Words) {
        match self.locations[p] {
            Location::Unused => unreachable!(),
            Location::Local(dst) => self.assign(dst, value),
            Location::Memory(base) => self.write(base, self.g.places[p].ty, value),
        }
    }

    fn take(&mut self, p: Slot) -> Words {
        let old = self.read(p);
        self.store(p, EMPTY);
        old
    }

    fn actual(&mut self, a: Actual) -> Words {
        match a {
            Actual::Transfer(p) => self.take(p),
            Actual::Value(v) => self.values[v],
            Actual::Edit(p) | Actual::Out(p) => single(self.ptr(p)),
        }
    }

    fn arguments(
        &mut self,
        at: (usize, usize),
        args: &[Actual],
        layout: crate::tree::ForeignArgs,
    ) -> Vec<Arg> {
        let mut result = Vec::new();
        let passes = self
            .plan
            .calls
            .remove(&at)
            .unwrap_or_else(|| (0..args.len()).map(Pass::Field).collect());
        for pass in passes {
            match pass {
                Pass::Field(i) => {
                    let val = self.actual(args[i]);
                    result.push(val[0]);
                    if layout.pointer(i) {
                        continue;
                    }
                    if match args[i] {
                        Actual::Transfer(_) => true,
                        Actual::Value(v) => pair(self.g.regs[v].ty),
                        _ => false,
                    } {
                        result.push(val[1]);
                    }
                }
                Pass::Address(p) => result.push(self.ptr(p)),
                Pass::Snapshot { row, offset, first } => {
                    let base = self.b.offset(self.copies, offset);
                    for ((_, ty, off), &arg) in self.module.memory.frames[row]
                        .fields
                        .iter()
                        .zip(&args[first..])
                    {
                        let ptr = self.b.offset(base, *off);
                        let val = self.actual(arg);
                        self.write(ptr, *ty, val);
                    }
                    result.push(base);
                }
            }
        }
        result
    }

    fn release(&mut self, p: Slot, count: Arg) {
        let Type::View(u, _) = self.g.view(p) else {
            unreachable!()
        };
        let target = self.support.heap.release(u);
        let ptr = self.ptr(p);
        if count == Num(1) {
            self.b.call(&target, vec![ptr], &[]);
        } else {
            let callee = format!("pel.dispose.{target}");
            self.support.disposals.insert(target);
            self.b.call(&callee, vec![ptr, count], &[]);
        }
    }

    fn binary(&mut self, op: Binary, a: Arg, b: Arg, d: Reg, error: Option<Reg>) {
        use Binary::*;
        let kind = match op {
            Eq | Ne | Lt | Le | Gt | Ge => {
                let cond = match op {
                    Eq => Cc::Eq,
                    Ne => Cc::Ne,
                    Lt => Cc::Lo,
                    Le => Cc::Ls,
                    Gt => Cc::Hi,
                    Ge => Cc::Hs,
                    _ => unreachable!(),
                };
                self.b.set(d, Expr::Flag(Test(cond, a, b), 1));
                return;
            }
            Add | Word(WordOp::WrapAdd) => Alu::Add,
            Sub | Word(WordOp::WrapSub) => Alu::Sub,
            Mul | Word(WordOp::WrapMul) => Alu::Mul,
            Word(WordOp::High) => Alu::High,
            Word(WordOp::Carry) => Alu::Carry,
            Div | Mod => Alu::Div,
            Shl => Alu::Lsl,
            Shr => Alu::Lsr,
            Band => Alu::And,
            Bor => Alu::Or,
            Xor => Alu::Xor,
            _ => unreachable!(),
        };
        if op == Mod {
            let q = self.b.math(Alu::Div, a, b);
            self.b.set(d, Expr::SubProduct(a, q, b));
        } else {
            self.b.set(d, Expr::Math(kind, a, b));
        }
        let Some(e) = error else { return };
        let test = match op {
            Add => Test(Cc::Lo, Var(d), a),
            Sub => Test(Cc::Lo, a, b),
            Mul => {
                let high = self.b.math(Alu::High, a, b);
                Test(Cc::Ne, high, Num(0))
            }
            Div | Mod => Test(Cc::Eq, b, Num(0)),
            Shr => Test(Cc::Hs, b, Num(64)),
            Shl => {
                let back = self.b.math(Alu::Lsr, Var(d), b);
                let large = self.b.value(Expr::Flag(Test(Cc::Hs, b, Num(64)), 1));
                let lost = self.b.value(Expr::Flag(Test(Cc::Ne, back, a), 1));
                let bad = self.b.math(Alu::Or, large, lost);
                Test(Cc::Ne, bad, Num(0))
            }
            _ => unreachable!(),
        };
        self.b.set(
            e,
            Expr::Flag(test, if matches!(op, Div | Mod) { 33 } else { 75 }),
        );
    }

    fn check_either(&mut self, d: Reg, first: Test, second: Test) {
        let p = self.b.value(Expr::Flag(first, 34));
        let q = self.b.value(Expr::Flag(second, 34));
        self.b.set(d, Expr::Math(Alu::Or, p, q));
    }

    fn stride(&self, v: Value) -> usize {
        let Type::View(u, _) = self.g.regs[v].ty else {
            unreachable!()
        };
        self.module.memory.stride(u)
    }

    fn ordered(&mut self, value: Arg, lane: Lane) -> Arg {
        if lane.order == Some(Endian::Big) && lane.unit != Unit::BYTE {
            self.b.value(Expr::Reverse(value, lane.unit.width()))
        } else {
            value
        }
    }

    fn step(&mut self, at: (usize, usize), s: &Step) {
        let out = s.value.map(|v| self.values[v]).unwrap_or(EMPTY);
        let d = || target(out[0]);
        let mut err = s.error.map(|e| target(self.v(e)));
        if s.error.is_some_and(|e| self.choices.removed.contains(&e)) {
            self.b.set(err.take().unwrap(), Expr::Copy(Num(0)));
        }
        let e = || err.unwrap();
        match s.op {
            Op::Constant(n) => self.b.set(d(), Expr::Copy(Num(n))),
            Op::Bytes(ref data) => {
                let id = self.support.bytes[data.as_slice()];
                self.b.set(d(), Expr::Static(id));
                self.b.set(
                    target(out[1]),
                    Expr::Copy(Num(data.as_slice().len() as u64)),
                );
            }
            Op::Project(p) => {
                let (cell, offset) = self.g.places[p].address.unwrap();
                self.b.set(
                    target(self.ptr(p)),
                    Expr::Pointer(Offset(self.v(cell), offset)),
                );
            }
            Op::Load(p) => {
                let val = self.read(p);
                self.assign(out, val);
            }
            Op::Bind(p, v) => self.store(p, self.values[v]),
            Op::Adopt(_) => {}
            Op::New(p) | Op::Vacant(p) => self.store(p, EMPTY),
            Op::Move(p, q) => {
                if self.moves.from(q) != Some(p) {
                    let val = self.take(p);
                    self.store(q, val);
                }
            }
            Op::Install(dst, src) => {
                self.release(dst, Num(1));
                let val = self.take(src);
                self.store(dst, val);
            }
            Op::Resize(p, n) => {
                let Type::View(unit, _) = self.g.view(p) else {
                    unreachable!()
                };
                let stride = self.module.memory.stride(unit);
                let name = if s.error.is_some_and(|status| self.choices.fresh(status)) {
                    self.support.heap.allocate()
                } else {
                    self.support.heap.resize(unit)
                };
                self.b.call(
                    &name,
                    vec![self.ptr(p), self.v(n), Num(stride as u64)],
                    &[e()],
                );
            }
            Op::Release(_) => {
                if let Some(runs) = self.cleanup.locals.remove(&at) {
                    for run in runs.iter().rev() {
                        self.release(run.start, Num(run.len() as u64));
                    }
                }
            }
            Op::Drop(p) => self.release(p, Num(1)),
            Op::Len(v) => self.b.set(d(), Expr::Copy(self.values[v][1])),

            Op::Part(v, lo, hi) => {
                let [base, n] = self.values[v];
                let (a, z) = (self.v(lo), self.v(hi));
                if let Some(e) = err {
                    let end = Test(Cc::Hi, z, n);
                    let order = Test(Cc::Hi, a, z);
                    match self.choices.slices.get(&s.error.unwrap()) {
                        Some(SliceCheck::End) => self.b.set(e, Expr::Flag(end, 34)),
                        Some(SliceCheck::Order) => self.b.set(e, Expr::Flag(order, 34)),
                        None => self.check_either(e, end, order),
                    }
                }
                let addr = self.b.index(base, a, self.stride(v));
                self.b.set(d(), Expr::Copy(addr));
                self.b.set(target(out[1]), Expr::Math(Alu::Sub, z, a));
            }
            Op::Locate(v, i, region) => {
                let [base, n] = self.values[v];
                let index = self.v(i);
                if let Some(e) = err {
                    if region.extent == 1 {
                        self.b.set(e, Expr::Flag(Test(Cc::Hs, index, n), 34));
                    } else {
                        let left = self.b.math(Alu::Sub, n, index);
                        self.check_either(
                            e,
                            Test(Cc::Hi, index, n),
                            Test(Cc::Lo, left, Num(region.extent as u64)),
                        );
                    }
                }
                let ptr = self.b.index(base, index, self.stride(v));
                self.b.set(d(), Expr::Copy(ptr));
            }
            Op::Read(cell, lane) => {
                let x = self.b.load(self.v(cell), lane.offset, lane.unit.width());
                let x = self.scalar_read(x, lane.unit.value_type());
                let y = self.ordered(x, lane);
                self.b.set(d(), Expr::Copy(y));
            }
            Op::Write(cell, lane, v) => {
                let val = self.ordered(self.v(v), lane);
                self.b
                    .store(self.v(cell), lane.offset, lane.unit.width(), val);
            }
            Op::Fits(v) => {
                if let Some(e) = err {
                    let max = self.g.regs[s.value.unwrap()].ty.maximum();
                    self.b
                        .set(e, Expr::Flag(Test(Cc::Hi, self.v(v), Num(max)), 34));
                }
                self.b.set(d(), Expr::Copy(self.v(v)));
            }
            Op::Binary(op, x, y) => {
                if let Some(&q) = s
                    .error
                    .filter(|_| err.is_none())
                    .and_then(|e| self.choices.quotients.get(&e))
                {
                    self.divide(op, self.v(x), self.v(y), d(), q);
                } else {
                    self.binary(op, self.v(x), self.v(y), d(), err);
                }
            }
            Op::Not(v) => self
                .b
                .set(d(), Expr::Flag(Test(Cc::Eq, self.v(v), Num(0)), 1)),
            Op::Guard(_) if self.assume => {}
            Op::Guard(v) | Op::Assert(v) => self.b.require(Test(Cc::Ne, self.v(v), Num(0))),
            Op::Input(fd, v) | Op::Output(fd, v) => {
                let name = if matches!(s.op, Op::Input(..)) {
                    "read"
                } else {
                    "write"
                };
                self.support.io.insert(name);
                let [base, n] = self.values[v];
                self.b.call(
                    &format!("pel.{name}"),
                    vec![self.v(fd), base, n],
                    &[d(), e()],
                );
            }
            Op::Publish(ref values) => {
                for (i, field) in values.iter().enumerate() {
                    let val = match *field {
                        Payload::Value(v) => self.values[v],
                        Payload::Owner(p) if self.moves.placed(p, i) => continue,
                        Payload::Owner(p) => self.take(p),
                    };
                    let ty = self.g.sig.output.as_ref().unwrap().leaves[i].ty;
                    self.write(self.outputs[i], ty, val);
                }
            }
            Op::Foreign(ref args) if self.g.interface.as_ref().unwrap().abi.native().is_some() => {
                let args = self.arguments(at, args, self.g.interface.as_ref().unwrap().args);
                self.native(args, s.value.map(|_| d()), err);
            }
            Op::Call(_, ref args) | Op::Foreign(ref args) => {
                let callee = match s.op {
                    Op::Call(id, _) => self.module.graphs[id].symbol(),
                    _ => self.g.interface.as_ref().unwrap().name.as_str(),
                };
                let inputs = self.arguments(at, args, Default::default());
                let outputs = s
                    .value
                    .map(|_| d())
                    .into_iter()
                    .chain(err)
                    .collect::<Vec<_>>();
                let site = matches!(s.op, Op::Call(..)).then_some(at);
                self.b.call_at(callee, inputs, &outputs, 8, site);
            }
        }
    }

    fn complete(&mut self, values: Words) {
        let result = match self.g.sig.physical_result() {
            ResultType::Status => vec![values[1]],
            ResultType::Value(_) => vec![values[0]],
            ResultType::Fallible(_) => values.to_vec(),
        };
        self.b.end(Exit::Return(result));
    }

    fn leave(&mut self, id: usize, count: usize) {
        self.b.set(self.count, Expr::Copy(Num(count as u64)));
        self.b.end(Exit::Jump(self.exits[id]));
    }

    fn finish(&mut self, label: Label, end: End) {
        let values = match end {
            End::Jump(to) => {
                if let Some(&op) = self.choices.transfers.get(&label) {
                    self.transfer(op, to);
                    return;
                }
                self.b.end(Exit::Jump(to));
                return;
            }
            End::Branch(v, y, n) => {
                self.b.end(Exit::If(Test(Cc::Ne, self.v(v), Num(0)), y, n));
                return;
            }
            End::Return(v, e) => [v, e].map(|a| a.map_or(Num(0), |r| self.v(r))),
            End::Fail(code) => [Num(0), self.v(code)],
            End::Open => unreachable!(),
        };
        if let Some(edge) = self.cleanup.exits.get(&label).copied() {
            self.assign(self.exit_values, values);
            self.leave(edge.id, edge.count);
        } else if matches!(end, End::Fail(_)) && !self.g.sig.result.fails() {
            self.b.end(Exit::Trap);
        } else {
            self.complete(values);
        }
    }

    fn tails(&mut self) {
        for (i, tail) in std::mem::take(&mut self.cleanup.tails)
            .into_iter()
            .enumerate()
        {
            self.b.at = self.exits[i];
            let count = tail.count.map_or(Var(self.count), |n| Num(n as u64));
            self.release(tail.first, count);
            if let Some(next) = tail.next {
                self.leave(next.id, next.count);
            } else {
                if !self.g.sig.result.fails() {
                    self.b.require(Test(Cc::Eq, self.exit_values[1], Num(0)));
                }
                self.complete(self.exit_values);
            }
        }
    }
}
