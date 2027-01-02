use crate::tree::{Binary, Effects, Endian, ResultType, Type, Unit, ZeroCount};
use std::cmp::Ordering;
use std::fmt::Write;

pub type Value = usize;
pub type Slot = usize;
pub type Label = usize;
pub const WORD: Type = Type::Number(Unit::WORD);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Comparison {
    Eq,
    Ne,
    Lo,
    Hs,
    Hi,
    Ls,
    Lt,
    Ge,
    Gt,
    Le,
}

impl Comparison {
    pub(crate) fn from_binary(op: Binary) -> Option<Self> {
        Some(match op {
            Binary::Eq => Self::Eq,
            Binary::Ne => Self::Ne,
            Binary::Lt => Self::Lo,
            Binary::Le => Self::Ls,
            Binary::Gt => Self::Hi,
            Binary::Ge => Self::Hs,
            _ => return None,
        })
    }

    pub fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lo => Self::Hs,
            Self::Hs => Self::Lo,
            Self::Hi => Self::Ls,
            Self::Ls => Self::Hi,
            Self::Lt => Self::Ge,
            Self::Ge => Self::Lt,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
        }
    }

    pub fn swap(self) -> Self {
        match self {
            Self::Eq | Self::Ne => self,
            Self::Lo => Self::Hi,
            Self::Hs => Self::Ls,
            Self::Hi => Self::Lo,
            Self::Ls => Self::Hs,
            Self::Lt => Self::Gt,
            Self::Ge => Self::Le,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
        }
    }

    fn matches(self, unsigned: Ordering, signed: Ordering) -> bool {
        match self {
            Self::Eq => unsigned.is_eq(),
            Self::Ne => unsigned.is_ne(),
            Self::Lo => unsigned.is_lt(),
            Self::Hs => unsigned.is_ge(),
            Self::Hi => unsigned.is_gt(),
            Self::Ls => unsigned.is_le(),
            Self::Lt => signed.is_lt(),
            Self::Ge => signed.is_ge(),
            Self::Gt => signed.is_gt(),
            Self::Le => signed.is_le(),
        }
    }

    pub fn test(self, a: u64, b: u64) -> bool {
        self.matches(a.cmp(&b), (a as i64).cmp(&(b as i64)))
    }

    pub fn assuming(self, known: Self) -> Option<bool> {
        use Ordering::{Equal, Greater, Less};
        let orders = [
            (Equal, Equal),
            (Less, Less),
            (Greater, Greater),
            (Less, Greater),
            (Greater, Less),
        ];
        let mut possible = orders
            .into_iter()
            .filter(|&(u, s)| known.matches(u, s))
            .map(|(u, s)| self.matches(u, s));
        let first = possible.next()?;
        possible.all(|v| v == first).then_some(first)
    }
}

impl Unit {
    pub fn width(self) -> usize {
        match self {
            Self::WORD | Self::I64 => 8,
            Self::INT | Self::I32 => 4,
            Self::HALF | Self::I16 => 2,
            Self::BOOL | Self::BYTE | Self::I8 => 1,
            _ => unreachable!(),
        }
    }

    pub(crate) fn truncate(self, n: u64) -> u64 {
        let shift = 64 - self.width() * 8;
        if self.signed() {
            (((n << shift) as i64) >> shift) as u64
        } else {
            (n << shift) >> shift
        }
    }

    pub fn value_type(self) -> Type {
        if let Some(child) = self.inner() {
            Type::Buffer(child)
        } else if self == Unit::BOOL {
            Type::Bool
        } else if let Some(id) = self.base_record() {
            Type::Record(id, crate::tree::Mode::Owned)
        } else {
            Type::Number(self)
        }
    }
}

impl Type {
    pub fn maximum(self) -> u64 {
        match self {
            Self::Number(u) if u.unsigned() => u64::MAX >> (64 - u.width() * 8),
            _ => u64::MAX,
        }
    }

    pub fn scalar(self) -> bool {
        self.scalar_unit().is_some()
    }
    pub fn number(self) -> bool {
        matches!(self, Self::Number(_))
    }
    pub fn owned(self) -> bool {
        matches!(self, Self::Buffer(_))
    }
}

impl ResultType {
    pub fn value(self) -> Option<Type> {
        match self {
            Self::Value(t) | Self::Fallible(t) => Some(t),
            Self::Void | Self::Status => None,
        }
    }
    pub fn fails(self) -> bool {
        matches!(self, Self::Fallible(_) | Self::Status)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub symbol: String,
    pub cleanup: Option<String>,
    pub public: bool,
    pub inputs: Vec<Type>,
    pub by_address: Vec<bool>,
    pub parameters: Vec<crate::layout::Layout>,
    pub output: Option<crate::layout::Layout>,
    pub result: ResultType,
    pub effects: Effects,
}

impl Signature {
    pub fn physical_result(&self) -> ResultType {
        if self.output.is_some() {
            if self.result.fails() {
                ResultType::Status
            } else {
                ResultType::Value(WORD)
            }
        } else {
            self.result
        }
    }
}

#[derive(Debug)]
pub struct Place {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub parent: Option<Slot>,
    pub reborrow: Option<Value>,
    pub address: Option<(Value, usize)>,
    pub home: Option<(Slot, usize)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Origin {
    pub parent: Slot,
    pub via: Option<Value>,
}

#[derive(Debug, Clone, Copy)]
pub enum Actual {
    Value(Value),
    Edit(Slot),
    Out(Slot),
    Transfer(Slot),
}

#[derive(Debug, Clone, Copy)]
pub enum Payload {
    Value(Value),
    Owner(Slot),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lane {
    pub unit: Unit,
    pub offset: usize,
    pub order: Option<Endian>,
}

#[derive(Debug, Clone, Copy)]
pub struct Footprint {
    pub write: bool,
    pub extent: usize,
}

#[derive(Debug)]
pub enum Op {
    Constant(u64),
    Bytes(crate::tree::Bytes),
    Load(Slot),
    Project(Slot),
    Install(Slot, Slot),
    Bind(Slot, Value),
    LocalArray(Slot, usize),
    New(Slot),
    Vacant(Slot),
    Adopt(Slot),
    Resize(Slot, Value),
    Move(Slot, Slot),
    Take(Slot, Slot),
    Drop(Slot),
    Release(Slot),
    Len(Value),
    Part(Value, Value, Value),
    LeView(Value),
    Locate(Value, Value, Footprint),
    Read(Value, Lane),
    Write(Value, Lane, Value),
    Fits(Value),
    Convert(Value),
    Signed(Binary, Value, Value),
    Binary(Binary, Value, Value),
    Not(Value),
    Zeros(ZeroCount, Value),
    Guard(Value),
    Assert(Value),
    Input(Value, Value),
    Output(Value, Value),
    Call(usize, Vec<Actual>),
    Foreign(Vec<Actual>),
    Publish(Vec<Payload>),
}

#[derive(Debug)]
pub struct Step {
    pub line: usize,
    pub op: Op,
    pub value: Option<Value>,
    pub error: Option<Value>,
}

#[derive(Clone, Copy, Debug)]
pub enum End {
    Open,
    Jump(Label),
    Branch(Value, Label, Label),
    Return(Option<Value>, Option<Value>),
    Fail(Value),
}

pub(crate) fn checked_success(b: &Block, test: Value) -> Option<&Step> {
    let [.., checked, zero, eq] = b.steps.as_slice() else {
        return None;
    };
    let Op::Binary(Binary::Eq, a, b) = eq.op else {
        return None;
    };
    (checked.error == Some(a)
        && matches!(zero.op, Op::Constant(0))
        && zero.value == Some(b)
        && eq.value == Some(test))
    .then_some(checked)
}

#[derive(Debug)]
pub struct Block {
    pub steps: Vec<Step>,
    pub end: End,
    pub unwind: Option<Slot>,
}

#[derive(Debug)]
pub struct Register {
    pub ty: Type,
    pub from: Option<Slot>,
    pub(crate) assignment_base: bool,
}

#[derive(Debug)]
pub struct Interface {
    pub name: String,
    pub abi: crate::tree::ForeignAbi,
    pub args: crate::tree::ForeignArgs,
    pub policy: Option<String>,
    pub stack: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StaticData {
    Absent,
    Callee,
    Local(Slot),
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Iteration {
    pub enter: Label,
    pub first: Label,
    pub next: Label,
    pub cursor: Slot,
    pub low: Value,
    pub high: Value,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct InputCheck {
    pub clause: usize,
    pub iteration: Iteration,
    pub exit: Label,
}

#[derive(Debug, Default)]
pub(crate) struct Structure {
    pub joins: std::collections::BTreeMap<Label, Option<Label>>,
    pub loops: std::collections::BTreeMap<Label, Option<Label>>,
}

#[derive(Debug)]
pub struct Graph {
    pub(crate) structure: Structure,
    pub(crate) workers: Option<[usize; 2]>,
    pub(crate) uses_parallel: bool,
    pub(crate) short_circuits: std::collections::BTreeMap<Label, (Binary, Slot)>,
    pub(crate) input_checks: std::collections::BTreeMap<Label, InputCheck>,
    pub(crate) iterations: Vec<Iteration>,
    pub(crate) data: StaticData,
    pub(crate) local_bytes: usize,
    pub(crate) uses_local_array: bool,
    pub(crate) uses_le_view: bool,
    pub interface: Option<Interface>,
    pub sig: Signature,
    pub file_line: usize,
    pub body: (Label, usize),
    pub places: Vec<Place>,
    pub(crate) alternatives: std::collections::BTreeMap<Slot, Vec<Origin>>,
    pub regs: Vec<Register>,
    pub blocks: Vec<Block>,
    pub cleanup: std::collections::BTreeMap<Slot, Option<Slot>>,
    pub(crate) obligations: crate::regions::Obligations,
    pub(crate) captures: crate::regions::Captures,
    pub contract: crate::contracts::Contract,
}

#[derive(Debug)]
pub struct Module {
    pub graphs: Vec<Graph>,
    pub memory: crate::storage::Memory,
    pub(crate) specializations: std::collections::BTreeMap<usize, Vec<Type>>,
}

impl Graph {
    pub fn adapter(&self) -> Option<&str> {
        let i = self.interface.as_ref()?;
        (i.policy.is_none() && i.abi.native().is_none()).then_some(i.name.as_str())
    }

    pub fn parallel_workers(&self) -> Option<[usize; 2]> {
        self.workers
    }

    pub fn parallel_io(&self) -> bool {
        self.workers.is_some() && self.sig.effects == Effects::Io
    }

    pub fn require_plain_image(&self) -> Result<(), String> {
        if self.uses_parallel {
            return Err("parallel execution is outside the sequential machine model".into());
        }
        if self.uses_le_view {
            return Err("le_view is outside the machine page model".into());
        }
        if self.uses_local_array {
            return Err("local arrays are outside the machine page model".into());
        }
        if self.data != StaticData::Absent {
            return Err("static byte storage is outside the machine page model".into());
        }
        Ok(())
    }

    pub(crate) fn calls(&self) -> impl Iterator<Item = usize> + '_ {
        self.blocks.iter().flat_map(|b| &b.steps).filter_map(|s| {
            if let Op::Call(f, _) = s.op {
                Some(f)
            } else {
                None
            }
        })
    }
    pub fn view(&self, place: Slot) -> Type {
        let p = &self.places[place];
        match p.ty {
            Type::Buffer(u) => Type::View(u, p.mutable),
            Type::Edit(u) => Type::View(u, true),
            ty => ty,
        }
    }

    pub fn root(&self, mut p: Slot) -> Slot {
        while let Some(parent) = self.places[p].parent {
            p = parent;
        }
        p
    }

    pub fn roots(&self, p: Slot) -> impl Iterator<Item = Slot> + '_ {
        let root = self.root(p);
        let choices = self.alternatives.get(&root);
        choices.is_none().then_some(root).into_iter().chain(
            choices
                .into_iter()
                .flatten()
                .map(|origin| self.root(origin.parent)),
        )
    }

    pub(crate) fn may_alias(&self, a: Slot, b: Slot) -> bool {
        self.roots(a).any(|x| self.roots(b).any(|y| x == y))
    }

    pub fn symbol(&self) -> &str {
        &self.sig.symbol
    }

    pub fn has_counted_loop(&self) -> bool {
        !self.iterations.is_empty()
    }

    pub(crate) fn word_signature(&self) -> bool {
        self.exact_signature(false)
    }

    pub(crate) fn exact_signature(&self, narrow: bool) -> bool {
        self.primitive_signature(narrow, false)
    }

    pub(crate) fn signed_signature(&self) -> bool {
        self.regs.iter().any(|v| v.ty.signed()) && self.primitive_signature(true, true)
    }

    fn primitive_signature(&self, narrow: bool, signed: bool) -> bool {
        let sig = &self.sig;
        let numeric = |ty: Type| ty == WORD || narrow && ty.number() && (signed || !ty.signed());
        self.interface.is_none()
            && sig.effects == Effects::Pure
            && sig.result != ResultType::Void
            && sig.result.value().is_none_or(numeric)
            && sig.output.is_none()
            && sig.cleanup.is_none()
            && self.cleanup.is_empty()
            && !sig.by_address.contains(&true)
            && sig.inputs.len() == sig.parameters.len()
            && sig.inputs.iter().zip(&sig.parameters).all(|(&ty, p)| {
                ty == p.ty
                    && (numeric(ty)
                        || narrow && ty == Type::Bool
                        || matches!(ty, Type::View(u, _) if u.unsigned() || signed && u.signed()))
            })
    }

    pub fn local_entry(&self) -> Option<String> {
        if !self.word_signature() && !self.signed_signature() {
            return None;
        }
        self.local_label()
    }

    pub(crate) fn record_signature(&self) -> bool {
        let sig = &self.sig;
        let numeric = |ty| matches!(ty,Type::Number(unit) if unit.unsigned());
        let writes = sig.by_address.contains(&true);
        let aggregate = sig
            .parameters
            .iter()
            .any(|p| matches!(p.ty, Type::Record(..) | Type::ScalarRef(..)));
        self.interface.is_none()
            && self.contract.selected.is_none()
            && !sig.public
            && sig.effects == Effects::Pure
            && sig.cleanup.is_none()
            && self.cleanup.is_empty()
            && sig
                .inputs
                .iter()
                .all(|&t| numeric(t) || matches!(t, Type::View(u, false) if u.unsigned()))
            && match &sig.output {
                Some(layout) => {
                    !writes
                        && sig.result == ResultType::Value(layout.ty)
                        && matches!(layout.ty, Type::Record(..))
                        && !layout.leaves.is_empty()
                        && layout.leaves.iter().all(|p| numeric(p.ty))
                }
                None => {
                    aggregate
                        && matches!(
                            sig.result,
                            ResultType::Value(WORD)
                                | ResultType::Status
                                | ResultType::Fallible(WORD)
                        )
                }
            }
    }

    pub fn retained_entry(&self) -> Option<String> {
        if self.interface.is_none()
            && self.sig.effects == Effects::Pure
            && (self.sig.result == ResultType::Value(Type::Bool)
                || self.exact_signature(true)
                || self.record_signature())
        {
            return self.local_label();
        }
        self.local_entry()
    }

    pub fn local_label(&self) -> Option<String> {
        if self.interface.is_some()
            || self.sig.public
            || self.symbol() == "pel_local.main"
            || self.contract.selected.is_some()
        {
            return None;
        }
        crate::object::local_label(self.symbol())
    }

    pub(crate) fn body_symbol(&self) -> String {
        format!("pel_body_{}", self.symbol())
    }

    pub fn info(&self) -> String {
        let mut out = String::new();
        writeln!(
            out,
            "fn {} at {}: {:?} {:?}",
            self.symbol(),
            self.file_line,
            self.sig.result,
            self.sig.effects
        )
        .unwrap();
        for (i, p) in self.places.iter().enumerate() {
            writeln!(out, "  p{i} {} {:?} parent {:?}", p.name, p.ty, p.parent).unwrap();
            if let Some(origins) = self.alternatives.get(&i) {
                writeln!(out, "    alternatives {origins:?}").unwrap();
            }
        }
        for (p, parent) in &self.cleanup {
            writeln!(out, "  leave {p} Release({p}) -> {parent:?}").unwrap();
        }
        for (i, b) in self.blocks.iter().enumerate() {
            writeln!(out, "  b{i}").unwrap();
            for s in &b.steps {
                let result = s
                    .value
                    .map_or_else(String::new, |v| format!("v{v} {:?} = ", self.regs[v].ty));
                let status = s
                    .error
                    .map_or_else(String::new, |v| format!(" status v{v}"));
                writeln!(out, "    {} {result}{:?}{status}", s.line, s.op).unwrap();
            }
            writeln!(out, "    {:?} unwind {:?}", b.end, b.unwind).unwrap();
        }
        out
    }
}

impl Module {
    pub fn local_instance(&self, id: usize) -> Option<(&str, String)> {
        let name = self.graphs.get(id)?.symbol().strip_prefix("pel_local.")?;
        let Some((base, _)) = name.split_once('.') else {
            return Some((name, String::new()));
        };
        let arguments = self.specializations.get(&id)?;
        let mut suffix = String::from("[");
        for (i, ty) in arguments.iter().enumerate() {
            if i > 0 {
                suffix.push(',');
            }
            suffix.push_str(ty.scalar_unit()?.scalar_name()?);
        }
        suffix.push(']');
        Some((base, suffix))
    }

    pub fn reachable(&self, entry: Option<usize>) -> Vec<bool> {
        let Some(root) = entry else {
            return vec![true; self.graphs.len()];
        };
        let mut live = vec![false; self.graphs.len()];
        let mut pending = vec![root];
        for (i, g) in self.graphs.iter().enumerate() {
            if g.sig.public {
                pending.push(i);
            }
        }
        while let Some(i) = pending.pop() {
            if !live[i] {
                live[i] = true;
                pending.extend(self.graphs[i].calls());
            }
        }
        live
    }

    pub fn foreign_functions(&self) -> impl Iterator<Item = (&Graph, &Interface)> {
        self.graphs.iter().filter_map(|g| {
            let target = g.interface.as_ref()?;
            target.policy.is_none().then_some((g, target))
        })
    }

    pub fn host_functions(&self) -> impl Iterator<Item = (&Graph, &str)> {
        self.graphs.iter().filter_map(|g| Some((g, g.adapter()?)))
    }

    pub fn obligations(&self) -> String {
        let mut text = String::from("open machine obligations v1\n");
        for g in &self.graphs {
            let Some(i) = &g.interface else {
                writeln!(text, "open body {}", g.symbol()).unwrap();
                if let Some(c) = &g.contract.selected {
                    writeln!(text, "policy {}\n{}", c.text.len(), c.text).unwrap();
                }
                continue;
            };
            let Some(policy) = &i.policy else {
                if let Some(abi) = i.abi.native() {
                    writeln!(
                        text,
                        "open native {abi} {} {} pointers={} variadic_from={}",
                        i.name,
                        g.symbol(),
                        i.args.pointers,
                        i.args.variadic.unwrap_or(0)
                    )
                    .unwrap();
                } else {
                    writeln!(text, "open host {} {}", i.name, g.symbol()).unwrap();
                }
                continue;
            };
            writeln!(text, "open binding {} {}", i.name, g.symbol()).unwrap();
            for (name, ty) in g.contract.names.iter().zip(&g.sig.inputs) {
                match *ty {
                    Type::View(unit, writable) => {
                        let access = if writable { "exclusive" } else { "shared" };
                        writeln!(text, "argument {name} {access} {} bytes", unit.width()).unwrap();
                    }
                    WORD => writeln!(text, "argument {name} word").unwrap(),
                    _ => unreachable!(),
                }
            }
            writeln!(text, "policy {}\n{}", policy.len(), policy).unwrap();
        }
        for caller in &self.graphs {
            for (b, block) in caller.blocks.iter().enumerate() {
                for (s, step) in block.steps.iter().enumerate() {
                    if let Op::Call(callee, _) = step.op {
                        let target = &self.graphs[callee];
                        let symbol = target
                            .interface
                            .as_ref()
                            .map_or_else(|| target.symbol(), |i| &i.name);
                        writeln!(
                            text,
                            "open call {} b{b}.{s} line {} to {symbol}",
                            caller.symbol(),
                            step.line
                        )
                        .unwrap();
                    }
                }
            }
        }
        text
    }

    pub fn info(&self) -> String {
        self.graphs
            .iter()
            .map(Graph::info)
            .collect::<Vec<_>>()
            .join("\n")
    }
    pub fn entry(&self, name: &str) -> Option<usize> {
        if name == "main" {
            self.graphs
                .iter()
                .position(|f| f.symbol() == "pel_local.main")
        } else {
            self.find(name)
        }
    }

    pub fn find(&self, name: &str) -> Option<usize> {
        self.graphs
            .iter()
            .position(|f| f.sig.public && f.symbol() == name)
    }
}
