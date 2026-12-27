mod abi;
mod cleanup;
mod destruction;
mod moves;
use crate::ir::*;
use crate::tree::*;
pub use abi::Abi;
use abi::{Argument, Parameters, Pass, Plan};
use cleanup::{Cleanup, Source};
use moves::Moves;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Address {
    #[default]
    Native,
    LoadIndex,
    Index,
    LoadOffset,
    Offset,
}

#[derive(Default)]
pub struct Options<'a> {
    pub entry: Option<&'a str>,
    pub assume_inputs: bool,
    pub hooks: bool,
    pub ranges: bool,
    pub address: Address,
    pub abi: Abi,
    pub linux: bool,
}

fn runtime(options: &Options<'_>) -> String {
    let mut text = String::from(include_str!("runtime.ll"));
    for op in ["read", "write"] {
        text.push_str(&include_str!("io.ll").replace("OP", op));
    }
    if options.hooks {
        for op in ["realloc", "free", "read", "write"] {
            text = text.replace(&format!("@{op}("), &format!("@pel_{op}("));
        }
    }
    text.replace(
        "errno_address",
        if options.linux {
            "__errno_location"
        } else {
            "__error"
        },
    )
}

fn suffix(memory: &crate::storage::Memory, unit: Unit) -> String {
    memory
        .managed(unit)
        .map_or_else(String::new, |i| format!(".{i}"))
}

fn output(ty: ResultType) -> &'static str {
    match ty {
        ResultType::Fallible(_) => "%Result",
        _ => "i64",
    }
}

fn sort(ty: Type) -> &'static str {
    match ty {
        Type::View(_, _) | Type::Buffer(_) => "%View",
        Type::Edit(_) => "ptr",
        _ => "i64",
    }
}

fn stride(module: &Module, ty: Type) -> usize {
    match ty {
        Type::View(u, _) | Type::Buffer(u) | Type::Edit(u) => module.memory.stride(u),
        _ => unreachable!(),
    }
}

fn byte_data<'a>(graphs: &'a [Graph], text: &mut String) -> BTreeMap<&'a [u8], usize> {
    let mut ids = BTreeMap::new();
    for g in graphs {
        if !matches!(g.data, StaticData::Local(_)) {
            continue;
        }
        for step in g.blocks.iter().flat_map(|b| &b.steps) {
            let Op::Bytes(bytes) = &step.op else { continue };
            let bytes = bytes.as_slice();
            let id = ids.len();
            ids.entry(bytes).or_insert_with(|| {
                write!(
                    text,
                    "@pel.bytes.{id} = private unnamed_addr constant [{} x i8] c\"",
                    bytes.len()
                )
                .unwrap();
                for b in bytes {
                    write!(text, "\\{b:02X}").unwrap();
                }
                text.push_str("\", align 1\n");
                id
            });
        }
    }
    ids
}

struct Writer<'a> {
    text: &'a mut String,
    bytes: &'a BTreeMap<&'a [u8], usize>,
    g: &'a Graph,
    module: &'a Module,
    assumption: bool,
    params: &'a Parameters,
    plan: Plan,
    cleanup: &'a Cleanup,
    moves: Moves,
    disposals: &'a mut std::collections::BTreeSet<String>,
    address: Address,
    choices: &'a crate::range::Choices,
    fresh: usize,
}

impl Writer<'_> {
    fn line(&mut self, text: impl AsRef<str>) {
        writeln!(self.text, "  {}", text.as_ref()).unwrap();
    }

    fn temp(&mut self, rhs: impl AsRef<str>) -> String {
        let tag = format!("%t{}", self.fresh);
        self.fresh += 1;
        self.line(format!("{tag} = {}", rhs.as_ref()));
        tag
    }

    fn pair(&mut self, v: Value, e: Value, rhs: String) {
        let both = self.temp(rhs);
        self.line(format!("%v{v} = extractvalue %Result {both}, 0"));
        self.line(format!("%v{e} = extractvalue %Result {both}, 1"));
    }

    fn descriptor(&mut self, name: &str, base: &str, len: &str) {
        let first = self.temp(format!("insertvalue %View poison, ptr {base}, 0"));
        self.line(format!("{name} = insertvalue %View {first}, i64 {len}, 1"));
    }

    fn compare(&mut self, v: Value, pred: &str, a: Value, b: Value) {
        let flag = self.temp(format!("icmp {pred} i64 %v{a}, %v{b}"));
        self.line(format!("%v{v} = zext i1 {flag} to i64"));
    }

    fn error(&mut self, e: Value, fail: &str, code: u32) {
        self.line(format!("%v{e} = select i1 {fail}, i64 {code}, i64 0"));
    }

    fn binary(&mut self, v: Value, e: Option<Value>, op: Binary, a: Value, b: Value) {
        use Binary::*;
        match op {
            Eq | Ne | Lt | Le | Gt | Ge => {
                let pred = match op {
                    Eq => "eq",
                    Ne => "ne",
                    Lt => "ult",
                    Le => "ule",
                    Gt => "ugt",
                    Ge => "uge",
                    _ => unreachable!(),
                };
                self.compare(v, pred, a, b);
            }
            Add | Sub | Mul if e.is_some() => {
                let name = match op {
                    Add => "uadd",
                    Sub => "usub",
                    Mul => "umul",
                    _ => unreachable!(),
                };
                let result = self.temp(format!(
                    "call {{i64, i1}} @llvm.{name}.with.overflow.i64(i64 %v{a}, i64 %v{b})"
                ));
                self.line(format!("%v{v} = extractvalue {{i64, i1}} {result}, 0"));
                let overflow = self.temp(format!("extractvalue {{i64, i1}} {result}, 1"));
                self.error(e.unwrap(), &overflow, 75);
            }
            Shl | Shr => {
                let large = self.temp(format!("icmp uge i64 %v{b}, 64"));
                let shift = self.temp(format!("and i64 %v{b}, 63"));
                let name = if op == Shl { "shl" } else { "lshr" };
                self.line(format!("%v{v} = {name} i64 %v{a}, {shift}"));
                let fail = if op == Shl {
                    let roundtrip = self.temp(format!("lshr i64 %v{v}, {shift}"));
                    let lost = self.temp(format!("icmp ne i64 %v{a}, {roundtrip}"));
                    self.temp(format!("or i1 {large}, {lost}"))
                } else {
                    large
                };
                self.error(e.unwrap(), &fail, 75);
            }
            Div | Mod => {
                let zero = self.temp(format!("icmp eq i64 %v{b}, 0"));
                let safe = self.temp(format!("select i1 {zero}, i64 1, i64 %v{b}"));
                let name = if op == Div { "udiv" } else { "urem" };
                self.line(format!("%v{v} = {name} i64 %v{a}, {safe}"));
                self.error(e.unwrap(), &zero, 33);
            }
            Band | Bor | Xor | Add | Sub | Mul => {
                let name = match op {
                    Band => "and",
                    Bor => "or",
                    Xor => "xor",
                    Add => "add",
                    Sub => "sub",
                    Mul => "mul",
                    _ => unreachable!(),
                };
                self.line(format!("%v{v} = {name} i64 %v{a}, %v{b}"));
            }
            And | Or => unreachable!(),
        }
    }

    fn element(
        &mut self,
        dest: Value,
        a: Value,
        i: Value,
        access: Footprint,
        error: Option<Value>,
    ) {
        let base = self.temp(format!("extractvalue %View %v{a}, 0"));
        if let Some(e) = error {
            let n = self.temp(format!("extractvalue %View %v{a}, 1"));
            let bad = if access.extent == 1 {
                self.temp(format!("icmp uge i64 %v{i}, {n}"))
            } else {
                let past = self.temp(format!("icmp ugt i64 %v{i}, {n}"));
                let left = self.temp(format!("sub i64 {n}, %v{i}"));
                let short = self.temp(format!("icmp ult i64 {left}, {}", access.extent));
                self.temp(format!("or i1 {past}, {short}"))
            };
            self.error(e, &bad, 34);
        }
        let stride = stride(self.module, self.g.regs[a].ty);
        let mut location = format!("%v{i}");
        let mut unit = stride;
        let selected = error.is_none()
            && match self.address {
                Address::Native => false,
                Address::LoadIndex | Address::LoadOffset => !access.write,
                Address::Index | Address::Offset => true,
            };
        if selected {
            if matches!(self.address, Address::Offset | Address::LoadOffset) {
                location = self.temp(format!("mul i64 {location}, {stride}"));
                unit = 1;
            }
            location = self.temp(format!(r#"call i64 asm "", "=r,0"(i64 {location})"#));
        }
        self.line(format!(
            "%v{dest} = getelementptr [{unit} x i8], ptr {base}, i64 {location}"
        ));
    }

    fn access(&mut self, cell: Value, lane: Lane, load: Option<Value>, store: Option<Value>) {
        let ptr = if lane.offset == 0 {
            format!("%v{cell}")
        } else {
            self.temp(format!(
                "getelementptr i8, ptr %v{cell}, i64 {}",
                lane.offset
            ))
        };
        self.integer_field(&ptr, lane.unit, lane.order, load, store);
    }

    fn store_field(&mut self, ptr: &str, unit: Unit, load: Option<Value>, store: Option<Value>) {
        self.integer_field(ptr, unit, None, load, store);
    }

    fn ordered(&mut self, value: String, w: usize, order: Option<Endian>) -> String {
        if order == Some(Endian::Big) && w > 8 {
            self.temp(format!("call i{w} @llvm.bswap.i{w}(i{w} {value})"))
        } else {
            value
        }
    }

    fn integer_field(
        &mut self,
        ptr: &str,
        unit: Unit,
        order: Option<Endian>,
        load: Option<Value>,
        store: Option<Value>,
    ) {
        let w = unit.width() * 8;
        let align = if order.is_some() { 1 } else { unit.width() };
        if let Some(x) = store {
            let value = if w < 64 {
                self.temp(format!("trunc i64 %v{x} to i{w}"))
            } else {
                format!("%v{x}")
            };
            let value = self.ordered(value, w, order);
            self.line(format!("store i{w} {value}, ptr {ptr}, align {align}"));
        } else {
            let v = load.unwrap();
            let input = format!("load i{w}, ptr {ptr}, align {align}");
            if w == 64 {
                let value = if order == Some(Endian::Big) {
                    let val = self.temp(input);
                    format!("call i64 @llvm.bswap.i64(i64 {val})")
                } else {
                    input
                };
                self.line(format!("%v{v} = {value}"));
            } else {
                let raw = self.temp(input);
                let value = self.ordered(raw, w, order);
                self.line(format!("%v{v} = zext i{w} {value} to i64"));
            }
        }
    }

    fn owner_suffix(&self, p: Slot) -> String {
        let Type::View(unit, _) = self.g.view(p) else {
            unreachable!()
        };
        suffix(&self.module.memory, unit)
    }

    fn release(&mut self, p: Slot) {
        let suffix = self.owner_suffix(p);
        self.line(format!("call void @pel.release{suffix}(ptr %p{p})"));
    }

    fn dispose(&mut self, first: Slot, count: String) {
        let suffix = self.owner_suffix(first);
        self.line(format!(
            "call void @pel.dispose{suffix}(ptr %p{first}, i64 {count})"
        ));
        self.disposals.insert(suffix);
    }

    fn local_cleanup(&mut self, at: (Label, usize)) {
        if let Some(runs) = self.cleanup.locals.get(&at) {
            for run in runs.iter().rev() {
                if run.len() == 1 {
                    self.release(run.start);
                } else {
                    self.dispose(run.start, run.len().to_string());
                }
            }
        }
    }

    fn transfer(&mut self, p: Slot, q: Slot) {
        let d = self.temp(format!("load %View, ptr %p{p}, align 8"));
        self.line(format!("store %View {d}, ptr %p{q}, align 8"));
        self.line(format!("store %View zeroinitializer, ptr %p{p}, align 8"));
    }

    fn direct(&mut self, s: &Step, e: Value) {
        let v = || s.value.unwrap();
        match s.op {
            Op::Binary(op, a, b) => {
                use Binary::*;
                let opcode = match op {
                    Add => "add",
                    Sub => "sub",
                    Mul => "mul",
                    Shl => "shl",
                    Shr => "lshr",
                    Div => "udiv",
                    Mod => "urem",
                    _ => unreachable!(),
                };
                self.line(format!("%v{} = {opcode} i64 %v{a}, %v{b}", v()));
            }
            Op::Fits(a) => self.line(format!("%v{} = add i64 0, %v{a}", v())),
            Op::Part(a, l, h) => {
                let ptr = self.temp(format!("extractvalue %View %v{a}, 0"));
                let p = self.temp(format!(
                    "getelementptr [{} x i8], ptr {ptr}, i64 %v{l}",
                    stride(self.module, self.g.regs[a].ty)
                ));
                let n = self.temp(format!("sub i64 %v{h}, %v{l}"));
                self.descriptor(&format!("%v{}", v()), &p, &n);
            }
            Op::Locate(a, i, access) => self.element(v(), a, i, access, None),
            _ => unreachable!(),
        }
        self.line(format!("%v{e} = add i64 0, 0"));
    }
    fn take_argument(&mut self, p: Slot) -> String {
        let owner = self.temp(format!("load %View, ptr %p{p}, align 8"));
        self.line(format!("store %View zeroinitializer, ptr %p{p}, align 8"));
        owner
    }

    fn field_argument(&mut self, arg: Actual) -> String {
        match arg {
            Actual::Value(r) if matches!(self.g.regs[r].ty, Type::View(..)) => {
                let p = self.temp(format!("extractvalue %View %v{r}, 0"));
                let n = self.temp(format!("extractvalue %View %v{r}, 1"));
                format!("ptr {p}, i64 {n}")
            }
            Actual::Value(r) => format!("i64 %v{r}"),
            Actual::Transfer(p) => format!("%View {}", self.take_argument(p)),
            Actual::Edit(p) | Actual::Out(p) => format!("ptr %p{p}"),
        }
    }

    fn snapshot(&mut self, args: &[Actual], row: usize, offset: usize) -> String {
        let pointer = self.temp(format!("getelementptr i8, ptr %copies, i64 {offset}"));
        let frame = &self.module.memory.frames[row];
        for ((_, ty, off), &arg) in frame.fields.iter().zip(args) {
            let target = self.temp(format!("getelementptr i8, ptr {pointer}, i64 {off}"));
            match (ty, arg) {
                (Type::Number(unit), Actual::Value(r)) => {
                    self.store_field(&target, *unit, None, Some(r))
                }
                (_, Actual::Value(r)) => self.line(format!(
                    "store {} %v{r}, ptr {target}, align 8",
                    sort(self.g.regs[r].ty)
                )),
                (_, Actual::Transfer(p)) => {
                    let owner = self.take_argument(p);
                    self.line(format!("store %View {owner}, ptr {target}, align 8"));
                }
                _ => unreachable!(),
            }
        }
        format!("ptr {pointer}")
    }

    fn arguments(&mut self, at: (usize, usize), args: &[Actual]) -> Vec<String> {
        let Some(passes) = self.plan.calls.get(&at) else {
            return args.iter().map(|&a| self.field_argument(a)).collect();
        };
        (0..passes.len())
            .map(|i| match self.plan.calls[&at][i] {
                Pass::Field(j) => self.field_argument(args[j]),
                Pass::Address(p) => format!("ptr %p{p}"),
                Pass::Snapshot { first, row, offset } => self.snapshot(&args[first..], row, offset),
            })
            .collect()
    }

    fn step(&mut self, at: (usize, usize), s: &Step) {
        if let Some(e) = s.error.filter(|e| self.choices.removed.contains(e)) {
            self.direct(s, e);
            return;
        }
        let g = self.g;
        let v = || s.value.unwrap();
        let e = || s.error.unwrap();
        match s.op {
            Op::Constant(n) => self.line(format!("%v{} = add i64 0, {n}", v())),
            Op::Bytes(ref data) => {
                let bytes = data.as_slice();
                let id = self.bytes[bytes];
                self.descriptor(
                    &format!("%v{}", v()),
                    &format!("@pel.bytes.{id}"),
                    &bytes.len().to_string(),
                );
            }
            Op::Project(p) => {
                let (cell, offset) = g.places[p].address.unwrap();
                self.line(format!(
                    "%p{p} = getelementptr i8, ptr %v{cell}, i64 {offset}"
                ));
            }
            Op::Load(p) => match g.view(p) {
                Type::Number(unit) => self.store_field(&format!("%p{p}"), unit, Some(v()), None),
                ty => self.line(format!("%v{} = load {}, ptr %p{p}, align 8", v(), sort(ty))),
            },
            Op::Bind(p, r) => match g.view(p) {
                Type::Number(unit) => self.store_field(&format!("%p{p}"), unit, None, Some(r)),
                ty => self.line(format!("store {} %v{r}, ptr %p{p}, align 8", sort(ty))),
            },
            Op::Adopt(p) if self.params.locations[p].is_some() => {}
            Op::Adopt(p) => self.line(format!("store %View %a{p}, ptr %p{p}, align 8")),
            Op::New(p) | Op::Vacant(p) => {
                self.line(format!("store %View zeroinitializer, ptr %p{p}, align 8"))
            }
            Op::Move(p, q) if self.moves.from(q) == Some(p) => {}
            Op::Move(p, q) => self.transfer(p, q),
            Op::Install(dest, src) => {
                self.release(dest);
                self.transfer(src, dest);
            }
            Op::Resize(p, n) if self.choices.fresh(e()) => self.line(format!(
                "%v{} = call i64 @pel.change(ptr %p{p}, %View zeroinitializer, i64 %v{n}, i64 {})",
                e(),
                stride(self.module, g.view(p))
            )),
            Op::Resize(p, n) => self.line(format!(
                "%v{} = call i64 @pel.resize{}(ptr %p{p}, i64 %v{n}, i64 {})",
                e(),
                self.owner_suffix(p),
                stride(self.module, g.view(p))
            )),
            Op::Release(_) => self.local_cleanup(at),
            Op::Drop(p) => self.release(p),
            Op::Len(a) => self.line(format!("%v{} = extractvalue %View %v{a}, 1", v())),
            Op::Part(a, l, h) => {
                let base = self.temp(format!("extractvalue %View %v{a}, 0"));
                let n = self.temp(format!("extractvalue %View %v{a}, 1"));
                let past = self.temp(format!("icmp ugt i64 %v{h}, {n}"));
                let rev = self.temp(format!("icmp ugt i64 %v{l}, %v{h}"));
                let bad = self.temp(format!("or i1 {past}, {rev}"));
                self.error(e(), &bad, 34);
                let off = self.temp(format!(
                    "getelementptr [{} x i8], ptr {base}, i64 %v{l}",
                    stride(self.module, g.regs[a].ty)
                ));
                let len = self.temp(format!("sub i64 %v{h}, %v{l}"));
                self.descriptor(&format!("%v{}", v()), &off, &len);
            }
            Op::Locate(a, i, access) => self.element(v(), a, i, access, s.error),
            Op::Read(addr, lane) => self.access(addr, lane, s.value, None),
            Op::Write(addr, lane, x) => self.access(addr, lane, None, Some(x)),
            Op::Fits(a) => {
                let bad = self.temp(format!("icmp ugt i64 %v{a}, {}", g.regs[v()].ty.maximum()));
                self.error(e(), &bad, 34);
                self.line(format!("%v{} = add i64 0, %v{a}", v()));
            }
            Op::Binary(op, a, b) => self.binary(v(), s.error, op, a, b),
            Op::Not(a) => self.line(format!("%v{} = xor i64 %v{a}, 1", v())),
            Op::Guard(a) | Op::Assert(a) => {
                let test = self.temp(format!("icmp ne i64 %v{a}, 0"));
                let check = if self.assumption && matches!(s.op, Op::Guard(_)) {
                    "llvm.assume"
                } else {
                    "pel.guard"
                };
                self.line(format!("call void @{check}(i1 {test})"));
            }
            Op::Input(fd, x) | Op::Output(fd, x) => {
                let name = if matches!(s.op, Op::Input(..)) {
                    "read"
                } else {
                    "write"
                };
                self.pair(
                    v(),
                    e(),
                    format!("call %Result @pel.{name}(i64 %v{fd}, %View %v{x})"),
                );
            }
            Op::Publish(ref fields) => {
                for (i, x) in fields.iter().enumerate() {
                    match x {
                        Payload::Value(r) => {
                            if let Type::Number(unit) = g.sig.output.as_ref().unwrap().leaves[i].ty
                            {
                                self.store_field(&format!("%o{i}"), unit, None, Some(*r));
                            } else {
                                self.line(format!(
                                    "store {} %v{r}, ptr %o{i}, align 8",
                                    sort(g.regs[*r].ty)
                                ));
                            }
                        }
                        Payload::Owner(p) if self.moves.placed(*p, i) => {}
                        Payload::Owner(p) => {
                            let value = self.temp(format!("load %View, ptr %p{p}, align 8"));
                            self.line(format!("store %View {value}, ptr %o{i}, align 8"));
                            self.line(format!("store %View zeroinitializer, ptr %p{p}, align 8"));
                        }
                    }
                }
            }
            Op::Call(_, ref args) | Op::Foreign(ref args) => {
                let (callee, result) = match s.op {
                    Op::Call(id, _) => {
                        let callee = &self.module.graphs[id];
                        (callee.symbol(), callee.sig.physical_result())
                    }
                    _ => (g.interface.as_ref().unwrap().name.as_str(), g.sig.result),
                };
                let params = self.arguments(at, args);
                let attrs = if matches!(s.op, Op::Foreign(_)) {
                    " nobuiltin"
                } else {
                    ""
                };
                let call = format!(
                    "call {} @{}({}){attrs}",
                    output(result),
                    callee,
                    params.join(", ")
                );
                match result {
                    ResultType::Value(_) if s.value.is_none() => self.line(call),
                    ResultType::Value(_) => self.line(format!("%v{} = {call}", v())),
                    ResultType::Status => self.line(format!("%v{} = {call}", e())),
                    ResultType::Fallible(_) => self.pair(v(), e(), call),
                }
            }
        }
    }

    fn ret(&mut self, v: &str, e: &str) {
        match self.g.sig.physical_result() {
            ResultType::Status => self.line(format!("ret i64 {e}")),
            ResultType::Value(_) => self.line(format!("ret i64 {v}")),
            ResultType::Fallible(_) => {
                let first = self.temp(format!("insertvalue %Result poison, i64 {v}, 0"));
                let pair = self.temp(format!("insertvalue %Result {first}, i64 {e}, 1"));
                self.line(format!("ret %Result {pair}"));
            }
        }
    }

    fn exit(&mut self, end: End, unwind: Slot) {
        let (value, code) = match end {
            End::Return(v, e) => (v, e),
            End::Fail(e) => (None, Some(e)),
            _ => unreachable!(),
        };
        for (var, n) in [("result", value), ("status", code)] {
            let r = n.map_or_else(|| String::from("0"), |id| format!("%v{id}"));
            self.line(format!("store i64 {r}, ptr %exit.{var}, align 8"));
        }
        self.line(format!("br label %leave{unwind}"));
    }

    fn tails(&mut self) {
        if self.cleanup.tails.is_empty() {
            return;
        }
        for (id, tail) in self.cleanup.tails.iter().enumerate().rev() {
            writeln!(self.text, "leave{id}:").unwrap();
            let count = tail.paths[0].1;
            if tail.paths.iter().any(|&(_, n)| n != count) {
                let mut phi = String::from("phi i64 ");
                for (i, &(src, n)) in tail.paths.iter().enumerate() {
                    if i > 0 {
                        phi.push_str(", ");
                    }
                    let label = match src {
                        Source::Block(b) => format!("b{b}"),
                        Source::Tail(t) => format!("leave{t}"),
                    };
                    write!(phi, "[ {n}, %{label} ]").unwrap();
                }
                let length = self.temp(phi);
                self.dispose(tail.first, length);
            } else if count == 1 {
                self.release(tail.first);
            } else {
                self.dispose(tail.first, count.to_string());
            }
            if let Some(p) = tail.next.map(|edge| edge.id) {
                self.line(format!("br label %leave{p}"));
            } else {
                self.line("br label %complete");
            }
        }
        writeln!(self.text, "complete:").unwrap();
        let value = self.temp("load i64, ptr %exit.result, align 8");
        let error = self.temp("load i64, ptr %exit.status, align 8");
        if !self.g.sig.result.fails() {
            let pass = self.temp(format!("icmp eq i64 {error}, 0"));
            self.line(format!("call void @pel.guard(i1 {pass})"));
        }
        self.ret(&value, &error);
    }

    fn finish(&mut self, end: End) {
        match end {
            End::Open => unreachable!(),
            End::Jump(b) => self.line(format!("br label %b{b}")),
            End::Branch(c, y, n) => {
                let bit = self.temp(format!("icmp ne i64 %v{c}, 0"));
                self.line(format!("br i1 {bit}, label %b{y}, label %b{n}"));
            }
            End::Return(x, code) => {
                let val =
                    |r: Option<usize>| r.map_or_else(|| String::from("0"), |id| format!("%v{id}"));
                self.ret(&val(x), &val(code));
            }
            End::Fail(s) if self.g.sig.result.fails() => self.ret("0", &format!("%v{s}")),
            End::Fail(_) => {
                self.line("call void @llvm.trap()");
                self.line("unreachable");
            }
        }
    }

    fn function(&mut self, shared: bool) {
        let g = self.g;
        writeln!(
            self.text,
            "\ndefine {} {{\nentry:",
            signature(g, self.params, shared)
        )
        .unwrap();
        if self.plan.bytes != 0 {
            self.line(format!(
                "%copies = alloca [{} x i8], align 8",
                self.plan.bytes
            ));
        }
        for (&root, &bytes) in &self.plan.storage {
            writeln!(self.text, "  %frame{root} = alloca [{bytes} x i8], align 8").unwrap();
        }
        if let Some(id) = self.params.output {
            for (i, (_, _, offset)) in self.module.memory.frames[id].fields.iter().enumerate() {
                writeln!(
                    self.text,
                    "  %o{i} = getelementptr i8, ptr %destination, i64 {offset}"
                )
                .unwrap();
            }
        }
        for (i, p) in g.places.iter().enumerate() {
            if let Some(&Some((base, offset))) = self.params.locations.get(i) {
                self.line(format!(
                    "%p{i} = getelementptr i8, ptr %arg{base}, i64 {offset}"
                ));
                continue;
            }
            if let Some(out) = self.moves.out(i) {
                self.line(format!("%p{i} = getelementptr i8, ptr %o{out}, i64 0"));
                continue;
            }
            if let Some(src) = self.moves.from(i) {
                self.line(format!("%p{i} = getelementptr i8, ptr %p{src}, i64 0"));
                continue;
            }
            if let Some(&(base, offset)) = self.plan.fields.get(&i) {
                self.line(format!(
                    "%p{i} = getelementptr i8, ptr %frame{base}, i64 {offset}"
                ));
                continue;
            }
            if p.address.is_some()
                || g.data == StaticData::Local(i)
                || matches!(p.ty, Type::Record(..))
                || g.sig.by_address.get(i) == Some(&true)
            {
                continue;
            }
            self.line(format!("%p{i} = alloca {}, align 8", sort(p.ty)));
            if i >= g.sig.inputs.len() || p.ty.owned() {
                continue;
            }
            if matches!(p.ty, Type::View(..)) {
                self.descriptor(&format!("%arg{i}"), &format!("%a{i}"), &format!("%n{i}"));
                self.line(format!("store %View %arg{i}, ptr %p{i}, align 8"));
            } else {
                self.line(format!("store i64 %a{i}, ptr %p{i}, align 8"));
            }
        }
        if !self.cleanup.tails.is_empty() {
            self.line("%exit.result = alloca i64, align 8");
            self.line("%exit.status = alloca i64, align 8");
        }
        self.line("br label %b0");
        for (i, b) in g.blocks.iter().enumerate() {
            writeln!(self.text, "b{i}:").unwrap();
            for (j, s) in b.steps.iter().enumerate() {
                self.step((i, j), s);
            }
            if let Some(edge) = self.cleanup.exits.get(&i) {
                self.exit(b.end, edge.id);
            } else {
                self.finish(b.end);
            }
        }
        self.tails();
        self.text.push_str("}\n");
    }
}

fn signature(g: &Graph, params: &Parameters, shared: bool) -> String {
    let scope = if g.sig.public {
        ""
    } else if shared {
        "hidden "
    } else {
        "internal "
    };
    let mut args = Vec::new();
    for &parameter in &params.inputs {
        let arg = match parameter {
            Argument::Record(i, _, _) => format!("ptr %arg{i}"),
            Argument::Field(i) => match g.sig.inputs[i] {
                Type::View(..) => format!("ptr %a{i}, i64 %n{i}"),
                Type::Buffer(_) => format!("%View %a{i}"),
                _ if g.sig.by_address[i] => format!("ptr %p{i}"),
                _ => format!("i64 %a{i}"),
            },
        };
        args.push(arg);
    }
    if params.output.is_some() {
        args.push("ptr %destination".into());
    } else if let Some(layout) = &g.sig.output {
        args.extend((0..layout.leaves.len()).map(|i| format!("ptr %o{i}")));
    }

    format!(
        "{scope}{} @{}({})",
        output(g.sig.physical_result()),
        g.symbol(),
        args.join(", ")
    )
}

pub(crate) struct Encoding {
    pub(crate) selection: crate::range::Selection,
    preamble: String,
    parameters: Vec<Parameters>,
    called: Vec<bool>,
    entry: Option<usize>,
}

impl Encoding {
    pub(crate) fn new(module: &Module, options: &Options<'_>) -> Result<Self, String> {
        let preamble = runtime(options);
        let parameters = module
            .graphs
            .iter()
            .map(|f| Parameters::new(&f.sig, &module.memory, options.abi))
            .collect();
        let mut called = vec![false; module.graphs.len()];
        for g in &module.graphs {
            for id in g.calls() {
                called[id] = true;
            }
        }
        let entry = if let Some(entry) = options.entry {
            let index = module
                .entry(entry)
                .ok_or_else(|| format!("unknown entry '{entry}'"))?;
            let sig = &module.graphs[index].sig;
            if !sig.inputs.is_empty() || sig.result != ResultType::Status {
                return Err("program entry must have no parameters and return error".into());
            }
            Some(index)
        } else {
            None
        };
        Ok(Self {
            selection: crate::range::Selection::new(module, options.ranges),
            parameters,
            called,
            entry,
            preamble,
        })
    }

    pub(crate) fn render(
        &self,
        module: &Module,
        options: &Options<'_>,
        range: std::ops::Range<usize>,
    ) -> Result<String, String> {
        let shared = range.len() != module.graphs.len();
        let parameters = &self.parameters;
        let mut text = self.preamble.clone();
        destruction::emit(&module.memory, &module.graphs[range.clone()], &mut text);
        let mut disposals = std::collections::BTreeSet::new();
        let bytes = byte_data(&module.graphs[range.clone()], &mut text);
        if shared {
            let needed = module.graphs[range.clone()]
                .iter()
                .flat_map(|g| g.calls())
                .filter(|id| !range.contains(id))
                .collect::<std::collections::BTreeSet<_>>();
            for id in needed {
                let proto = signature(&module.graphs[id], &parameters[id], true);
                writeln!(text, "declare {proto}").unwrap();
            }
        }
        for i in range.clone() {
            let g = &module.graphs[i];
            if let Some(external) = &g.interface {
                let types = g
                    .sig
                    .inputs
                    .iter()
                    .map(|ty| {
                        if matches!(ty, Type::View(..)) {
                            "ptr, i64"
                        } else {
                            "i64"
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    text,
                    "declare {} @{}({types})",
                    output(g.sig.result),
                    external.name
                )
                .unwrap();
            }
            let assumption = options.assume_inputs
                && g.sig.public
                && !self.called[i]
                && options.entry != Some(g.symbol());
            let mut plan = Plan::new(module, i, parameters, options.abi)?;
            let cleanup = Cleanup::new(g, &module.memory, &parameters[i], &mut plan);
            Writer {
                moves: Moves::plan(g, &module.memory, &parameters[i], &mut plan),
                cleanup: &cleanup,
                disposals: &mut disposals,
                text: &mut text,
                bytes: &bytes,
                module,
                g,
                assumption,
                params: &parameters[i],
                plan,
                address: options.address,
                choices: &self.selection.bodies[i],
                fresh: 0,
            }
            .function(shared);
        }
        for suffix in disposals {
            text.push_str(&include_str!("dispose.ll").replace("@TYPE@", &suffix));
        }
        if let Some(index) = self.entry.filter(|i| range.contains(i)) {
            let entry = module.graphs[index].symbol();
            if module.host_functions().next().is_some() {
                writeln!(&mut text, "\ndefine i64 @pel_entry() {{\nentry:\n  %status = call i64 @{entry}()\n  ret i64 %status\n}}").unwrap();
            } else {
                writeln!(&mut text,"\ndefine i32 @main() {{\nentry:\n  %status = call i64 @{entry}()\n  %ok = icmp eq i64 %status, 0\n  %rc = select i1 %ok, i32 0, i32 1\n  ret i32 %rc\n}}").unwrap();
            }
        }
        Ok(text)
    }
}

pub fn emit(module: &Module, options: &Options<'_>) -> Result<String, String> {
    Encoding::new(module, options)?.render(module, options, 0..module.graphs.len())
}
