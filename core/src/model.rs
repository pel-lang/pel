mod expansion;
mod import;
mod loops;
mod pattern;
mod signature;
mod view;
use crate::parse::{Claim, Condition, Expr, Function, Guard, Line, Stmt};
pub use signature::{
    address, Beside, Buffer, Count, Region, Returned, Scalar, Signature, DIRECT, GHOST, GHOSTS,
    INPUTS, LIT, LONGEST, MAPPINGS, PARAMETERS, REGISTERS, SHADES, STREAMS, TABLES, WORDS,
};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum Width {
    Bool,
    Byte,
    Half,
    Long,
    Word,
    Enum(usize),
    Vector(Size),
    Signed(Size),
}

impl Width {
    fn tag(self) -> Option<Self> {
        match self {
            Self::Enum(_) | Self::Bool | Self::Vector(_) => Some(self),
            _ => None,
        }
    }
    pub fn size(self) -> Option<Size> {
        match self {
            Self::Byte => Some(Size::Byte),
            Self::Half => Some(Size::Half),
            Self::Long => Some(Size::Word),
            Self::Word => Some(Size::Double),
            Self::Signed(size) => Some(size),
            Self::Bool | Self::Enum(_) | Self::Vector(_) => None,
        }
    }
    pub fn most(self, enums: &[std::sync::Arc<crate::parse::Enumeration>]) -> u64 {
        match self {
            Self::Bool => 1,
            Self::Enum(k) => enums[k].variants.len() as u64 - 1,
            Self::Byte => u8::MAX.into(),
            Self::Half => u16::MAX.into(),
            Self::Long => u32::MAX.into(),
            Self::Word | Self::Vector(_) | Self::Signed(_) => u64::MAX,
        }
    }
    pub fn narrow(self) -> Option<Size> {
        let signed = matches!(self, Self::Signed(_));
        self.size().filter(|&s| s != Size::Double && !signed)
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Ge,
    Le,
    Gt,
}

impl Cmp {
    pub fn reverse(self) -> Self {
        match self {
            Self::Eq | Self::Ne => self,
            Self::Ge => Self::Le,
            Self::Lt => Self::Gt,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
        }
    }
    pub fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Ge => Self::Lt,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
        }
    }
    pub fn test<T: Ord>(self, a: T, b: T) -> bool {
        match self {
            Self::Eq => a == b,
            Self::Ne => a != b,
            Self::Lt => a < b,
            Self::Ge => a >= b,
            Self::Le => a <= b,
            Self::Gt => a > b,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(pub usize);

#[derive(Copy, Clone, Default, Debug, PartialEq, Eq, Hash)]
pub enum Version {
    #[default]
    Entry,
    Loop,
    Stored(usize),
    Final,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct View {
    pub region: Region,
    pub version: Version,
    pub start: Id,
    pub length: Id,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Size {
    Byte,
    Half,
    Word,
    Double,
    Quad,
}

impl Size {
    pub fn bytes(self) -> u64 {
        1 << self as u8
    }
    pub fn reason(self) -> Reason {
        match self {
            Self::Byte => Reason::Byte,
            _ => Reason::Narrowing,
        }
    }
    pub fn limit(self) -> u128 {
        1u128
            .checked_shl(8 * self.bytes() as u32)
            .unwrap_or(u128::MAX)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Part {
    Element,
    Wide(Size),
    Named(usize, Size),
    Field(u64, Size),
    Lanes(Size),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Unit {
    pub stride: u64,
    pub record: Option<usize>,
    pub signed: bool,
}

impl Unit {
    pub const BYTE: Self = Self {
        stride: 1,
        record: None,
        signed: false,
    };

    pub fn of(size: Size) -> Self {
        Self {
            stride: size.bytes(),
            record: None,
            signed: false,
        }
    }

    pub fn part(self, part: Part) -> Result<(u64, Size), String> {
        match (self.record, part) {
            (None, Part::Element) => Ok((
                0,
                match self.stride {
                    1 => Size::Byte,
                    2 => Size::Half,
                    4 => Size::Word,
                    _ => Size::Double,
                },
            )),
            (None, Part::Wide(size)) if self == Self::BYTE => Ok((0, size)),
            (None, Part::Named(_, size)) if self == Self::BYTE || self.stride == size.bytes() => {
                Ok((0, size))
            }
            (Some(_), Part::Field(offset, size)) => Ok((offset, size)),
            (None, Part::Lanes(size)) if self == Self::BYTE || self.stride == size.bytes() => {
                Ok((0, Size::Quad))
            }
            (None, Part::Lanes(_)) => Err("the elements have another size than the lanes".into()),
            (Some(_), _) => Err("name a field of this struct".into()),
            _ => Err("a slice of wide elements is read and written by index".into()),
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Num(u64),
    Variant(Width, u64),
    Argument(usize),
    Answer(Width),
    Decoded,
    Reply,
    Same(View, View),
    Find(View, Id),
    Decide(Test),
    And(Test, Id),
    Read(Version, Region, Id, Size),
    Index,
    Carried(usize, Option<Width>),
    Bound,
    Plus(Id, Id),
    Times(Id, Id),
    Minus(Id, Id),
}

#[derive(Copy, Clone, Debug)]
pub struct Store {
    pub parent: Version,
    pub region: Region,
    pub index: Id,
    pub value: Id,
    pub size: Size,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Test(pub Id, pub Cmp, pub Id);

impl Test {
    pub fn invert(self) -> Self {
        Self(self.0, self.1.invert(), self.2)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub length: usize,
    pub initial: Vec<Id>,
    pub bounds: Vec<Test>,
    pub assumptions: Vec<Test>,
    pub unit_step: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Enter,
    Traverse {
        entry: Box<Self>,
        header: Header,
        step: Box<Self>,
        finish: Box<Self>,
    },
    Next(Vec<Id>, Version),
    Return(Id, Version),
    Tail(Vec<Id>),
    Resume(Vec<Id>, Box<Self>),
    Case(Test, Box<Self>, Box<Self>),
}

impl Outcome {
    pub(crate) fn calls(&self) -> bool {
        match self {
            Self::Tail(_) | Self::Resume(..) => true,
            Self::Case(_, a, b) => a.calls() || b.calls(),
            Self::Traverse {
                entry,
                step,
                finish,
                ..
            } => entry.calls() || step.calls() || finish.calls(),
            _ => false,
        }
    }
    pub(crate) fn resumes(&self) -> bool {
        match self {
            Self::Resume(..) => true,
            Self::Case(_, a, b) => a.resumes() || b.resumes(),
            Self::Traverse {
                entry,
                step,
                finish,
                ..
            } => entry.resumes() || step.resumes() || finish.resumes(),
            _ => false,
        }
    }
    pub(crate) fn writes_on_advance(&self) -> bool {
        match self {
            Self::Next(_, Version::Stored(_)) => true,
            Self::Case(_, left, right) => left.writes_on_advance() || right.writes_on_advance(),
            _ => false,
        }
    }
    pub(crate) fn enters(&self) -> bool {
        match self {
            Self::Enter => true,
            Self::Case(_, left, right) => left.enters() || right.enters(),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Access,
    Range,
    Length,
    Disjoint,
    Byte,
    Narrowing,
    Addition,
    Multiplication,
    Subtraction,
    Assertion,
    Precondition,
    Postcondition,
    Progress,
    Invariant,
    Division,
    Shift,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Phase {
    #[default]
    Entry,
    Step,
    Finish,
    Resume,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Quantifier {
    pub lo: Id,
    pub hi: Id,
    pub guards: usize,
}

#[derive(Clone, Debug)]
pub struct Obligation {
    pub phase: Phase,
    pub(crate) arguments: Vec<Id>,
    pub range: Option<Quantifier>,
    pub line: usize,
    pub why: Reason,
    pub(crate) published: bool,
    pub assumptions: Vec<Test>,
    pub goal: Test,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

#[derive(Clone, Debug)]
pub(crate) struct Reduction {
    pub rule: crate::fold::Rule,
    pub view: View,
    pub named: bool,
}

#[derive(Clone, Debug)]
pub struct Graph<E> {
    pub name: String,
    pub enums: Vec<std::sync::Arc<crate::parse::Enumeration>>,
    pub result: Width,
    pub signature: Signature,
    pub values: Vec<Value>,
    pub stores: Vec<Store>,
    pub requires: Vec<Test>,
    pub(crate) laws: Vec<Obligation>,
    pub(crate) derived: Option<Test>,
    pub(crate) titles: HashMap<usize, String>,
    pub(crate) fields: HashMap<Test, String>,
    pub(crate) reduction: Option<Reduction>,
    pub checks: Vec<Obligation>,
    pub(crate) library: Library,
    pub effect: E,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Given {
    pub slot: usize,
    pub bytes: Option<(u64, Size)>,
    pub value: u64,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Library {
    pub example: Vec<Given>,
    pub candidates: Vec<Vec<Given>>,
    pub lines: Vec<usize>,
    pub definitions: String,
    pub functions: Vec<(String, String)>,
    pub clauses: Vec<String>,
    pub needs: Vec<String>,
    pub demand: Option<crate::flow::sample::Demand>,
}

impl Graph<Outcome> {
    pub(crate) fn mixed(&self) -> bool {
        self.effect.straight()
            && self.values.iter().any(|x| match *x {
                Value::Read(Version::Final, region, _, size) => {
                    let mut stores = self.stores.iter();
                    stores.any(|s| s.region == region && s.size != size)
                }
                _ => false,
            })
    }
}

impl Outcome {
    fn straight(&self) -> bool {
        match self {
            Self::Return(..) => true,
            Self::Case(_, yes, no) => yes.straight() && no.straight(),
            _ => false,
        }
    }
}

pub type Model = Graph<Outcome>;
pub type Declaration = Graph<()>;

impl<E> Graph<E> {
    pub fn limit(&self, width: Width) -> Option<u64> {
        match width {
            Width::Word | Width::Vector(_) | Width::Signed(_) => None,
            Width::Byte => Some(1 << 8),
            Width::Half => Some(1 << 16),
            Width::Long => Some(1 << 32),
            Width::Bool => Some(2),
            Width::Enum(k) => Some(self.enums[k].variants.len() as u64),
        }
    }
    pub fn value(&self, id: Id) -> Value {
        self.values[id.0]
    }
    pub fn store(&self, v: Version) -> Option<Store> {
        match v {
            Version::Stored(i) => Some(self.stores[i]),
            Version::Entry | Version::Loop | Version::Final => None,
        }
    }
    pub(crate) fn cursor_offset(&self, index: Id) -> Option<u64> {
        match self.value(index) {
            Value::Index => Some(0),
            Value::Plus(cursor, gap) if self.value(cursor) == Value::Index => match self.value(gap)
            {
                Value::Num(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn base(&self, mut v: Version) -> Version {
        while let Some(s) = self.store(v) {
            v = s.parent;
        }
        v
    }
    pub fn writes(&self, mut v: Version) -> Vec<Store> {
        let mut writes = Vec::new();
        while let Some(store) = self.store(v) {
            writes.push(store);
            v = store.parent;
        }
        writes.reverse();
        writes
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Scalar(Id),
    Mutable(Id),
    Length(Id),
    Snapshot((Region, Version)),
}
type Env = BTreeMap<String, Binding>;

#[derive(Default, Clone)]
struct State {
    phase: Phase,
    arguments: Vec<Id>,
    range: Option<Quantifier>,
    version: Version,
    names: Env,
    path: Vec<Test>,
    loop_vars: Option<Rc<loops::Bindings>>,
    mutables: Vec<String>,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Runtime,
    Ghost,
    Entry,
}

#[derive(Clone)]
enum Task<'a> {
    Statement(&'a Line),
    Reset(Env),
    BackEdge(Rc<(Env, Vec<Task<'a>>)>),
}

enum Decision<'a> {
    Take(bool),
    Branch(usize, &'a Condition, Rc<Self>, Rc<Self>),
}

impl<'a> Decision<'a> {
    fn build(g: &'a Guard, yes: Rc<Self>, no: Rc<Self>) -> Rc<Self> {
        match g {
            Guard::Test(line, t) => Rc::new(Self::Branch(*line, t, yes, no)),
            Guard::And(a, b) => Self::build(a, Self::build(b, yes, no.clone()), no),
            Guard::Or(a, b) => Self::build(a, yes.clone(), Self::build(b, yes, no)),
            Guard::Not(x) => Self::build(x, no, yes),
            Guard::Do(..) => unreachable!("a conditional call needs a control graph"),
        }
    }
}

struct Builder<'a> {
    function: &'a Function,
    import: Option<&'a Declaration>,
    entry: Env,
    ids: HashMap<Value, Id>,
    values: Vec<Value>,
    stores: Vec<Store>,
    checks: Vec<Obligation>,
    line: usize,
    forks: usize,
    pending: Option<loops::Pending<'a>>,
    edges: Vec<loops::Edge>,
    derived: Option<Test>,
    titles: HashMap<usize, String>,
    fields: HashMap<Test, String>,
}

impl<'a> Builder<'a> {
    fn constant(&self, x: Value) -> Option<u64> {
        let number = |id: Id| match self.values[id.0] {
            Value::Num(n) => Some(n),
            _ => None,
        };
        match x {
            Value::Plus(a, b) => number(a)?.checked_add(number(b)?),
            Value::Times(a, b) => number(a)?.checked_mul(number(b)?),
            Value::Minus(a, b) => number(a)?.checked_sub(number(b)?),
            _ => None,
        }
    }
    fn term(&mut self, x: Value) -> Id {
        let x = self.constant(x).map_or(x, Value::Num);
        *self.ids.entry(x).or_insert_with(|| {
            let id = Id(self.values.len());
            self.values.push(x);
            id
        })
    }
    fn need(&mut self, state: &State, why: Reason, goal: Test) -> Result<(), String> {
        if self.checks.len() >= 2048 {
            return Err("too many obligations".into());
        }
        self.checks.push(Obligation {
            phase: state.phase,
            arguments: state.arguments.clone(),
            range: state.range,
            line: self.line,
            why,
            published: false,
            assumptions: state.path.clone(),
            goal,
        });
        Ok(())
    }
    fn label(&mut self, part: Part, bounds: Test) {
        if let Part::Named(k, _) = part {
            let name = self.function.fields[k].clone();
            self.fields.entry(bounds).or_insert(name);
        }
    }
    fn element(
        &mut self,
        s: &State,
        region: Region,
        index: Id,
        part: Part,
    ) -> Result<(Id, Size), String> {
        let unit = self.function.signature.unit(region);
        let (offset, size) = unit.part(part)?;
        if unit == Unit::BYTE {
            let bounds = self.access(s, region, index, size)?;
            self.label(part, bounds);
            return Ok((index, size));
        }
        self.number(index)?;
        let limit = self.count(region);
        let bounds = Test(index, Cmp::Lt, limit);
        self.label(part, bounds);
        self.need(s, Reason::Access, bounds)?;
        let index = match self.values[index.0] {
            Value::Num(i) => Value::Num(
                i.checked_mul(unit.stride)
                    .and_then(|i| i.checked_add(offset))
                    .ok_or("an index exceeds the address space")?,
            ),
            _ if unit.stride == 1 => self.values[index.0],
            _ => Value::Times(index, self.term(Value::Num(unit.stride))),
        };
        let index = self.term(index);
        if offset == 0 || matches!(self.values[index.0], Value::Num(_)) {
            return Ok((index, size));
        }
        let offset = self.term(Value::Num(offset));
        Ok((self.term(Value::Plus(index, offset)), size))
    }
    fn count(&mut self, region: Region) -> Id {
        let known = self.function.signature.known(region);
        let size = self.function.signature.size(region);
        if let Some(n) = known {
            return self.term(Value::Num(n));
        }
        let mut count = self.term(Value::Argument(size.slot));
        if size.times != 1 {
            let times = self.term(Value::Num(size.times));
            count = self.term(Value::Times(count, times));
        }
        if size.plus != 0 {
            let plus = self.term(Value::Num(size.plus));
            count = self.term(Value::Plus(count, plus));
        }
        count
    }
    fn access(&mut self, s: &State, region: Region, index: Id, size: Size) -> Result<Test, String> {
        self.number(index)?;
        let limit = self.count(region);
        let bounds = if size == Size::Byte {
            Test(index, Cmp::Lt, limit)
        } else {
            let end = match self.values[index.0] {
                Value::Num(i) if i <= u64::MAX - size.bytes() => {
                    self.term(Value::Num(i + size.bytes()))
                }
                _ => {
                    let n = self.term(Value::Num(size.bytes()));
                    self.term(Value::Plus(index, n))
                }
            };
            Test(end, Cmp::Le, limit)
        };
        self.need(s, Reason::Access, bounds)?;
        Ok(bounds)
    }
    fn bind(&self, state: &mut State, name: &str, x: Binding) -> Result<(), String> {
        if name == "result"
            || self.function.signature.buffer(name).is_some()
            || state.names.contains_key(name)
        {
            return Err(format!("reserved or repeated binding '{name}'"));
        }
        state.names.insert(name.to_owned(), x);
        Ok(())
    }
    fn region(&self, s: &State, name: &str, mode: Mode) -> Result<(Region, Version), String> {
        if let Some(buffer) = self.function.signature.buffer(name) {
            let version = if mode == Mode::Entry || buffer.access == Access::Read {
                Version::Entry
            } else {
                s.version
            };
            return Ok((buffer.region, version));
        }
        if let Some(Binding::Length(_)) = s.names.get(name) {
            return Err(format!(
                "accessing page data in '{name}' needs a memory proof"
            ));
        }
        if let Some(Binding::Snapshot(v)) = s.names.get(name) {
            if mode == Mode::Ghost {
                return Ok(*v);
            }
            return Err(format!(
                "snapshot '{name}' is only available in proof expressions at this point"
            ));
        }
        Err(format!("expected a byte range, found '{name}'"))
    }
    fn tag(&self, x: Id) -> Option<Width> {
        match self.values[x.0] {
            Value::Argument(k) => self.function.signature.scalar(k).and_then(Width::tag),
            Value::Answer(width) => width.tag(),
            Value::Same(..) | Value::Decide(_) | Value::And(..) => Some(Width::Bool),
            Value::Reply => self.import.and_then(|i| i.result.tag()),
            Value::Variant(k, _) => Some(k),
            Value::Carried(_, tag) => tag,
            _ => None,
        }
    }
    fn number(&self, x: Id) -> Result<(), String> {
        if self.tag(x).is_some() {
            return Err("expected a number, found an enum".into());
        }
        Ok(())
    }
    fn sum(&mut self, x: Id, y: Id) -> Id {
        if matches!(self.values[x.0], Value::Num(_)) && !matches!(self.values[y.0], Value::Num(_)) {
            self.term(Value::Plus(y, x))
        } else {
            self.term(Value::Plus(x, y))
        }
    }
    fn expr(&mut self, s: &State, e: &Expr, mode: Mode) -> Result<Id, String> {
        let v = match e {
            Expr::Num(n) => Value::Num(*n),
            Expr::Predicate(c) => {
                if mode == Mode::Runtime {
                    return Err("a comparison is not a number".into());
                }
                let t = self.test(s, c, mode)?;
                if t.1 == Cmp::Eq && self.values[t.2 .0] == Value::Variant(Width::Bool, 1) {
                    return Ok(t.0);
                }
                Value::Decide(t)
            }
            Expr::Variant(k, tag) => Value::Variant(*k, *tag),
            Expr::Name(n) => {
                let local = s.names.get(n);
                let bound =
                    matches!(local, Some(Binding::Scalar(id)) if self.values[id.0] == Value::Bound);
                let value = if mode == Mode::Entry && !bound {
                    self.entry.get(n)
                } else {
                    local
                };
                if let Some(Binding::Scalar(id) | Binding::Mutable(id)) = value {
                    return Ok(*id);
                }
                return Err(format!("expected a scalar in scope, found '{n}'"));
            }
            Expr::Slice(..) => return Err("expected a scalar, found a slice".into()),
            Expr::Record(..) => return Err("expected a scalar, found a struct".into()),
            Expr::Lane(..) => return Err("vectors need a control graph".into()),
            Expr::Find(source, value) => {
                if mode == Mode::Runtime {
                    return Err(
                        "bind the result of find before using it in a guard or a loop".into(),
                    );
                }
                let view = self.view(s, source, mode)?.ok_or("expected a byte slice")?;
                let needle = self.expr(s, value, mode)?;
                self.number(needle)?;
                Value::Find(view, needle)
            }
            Expr::Matches(name, offset, bytes) => {
                return self.pattern(s, name, offset, bytes, mode)
            }
            Expr::At(n, i, size) => {
                let (region, v) = self.region(s, n, mode)?;
                let index = self.expr(s, i, mode)?;
                let (index, size) = self.element(s, region, index, *size)?;
                Value::Read(v, region, index, size)
            }
            Expr::Length(n) => {
                if let Some(Binding::Length(id)) = s.names.get(n) {
                    return Ok(*id);
                }
                let (region, _) = self.region(s, n, mode)?;
                return Ok(self.count(region));
            }
            Expr::Binary(..) => {
                return Err("this operator needs a control graph".into());
            }
            Expr::Spec(..) => {
                return Err("a specification function has no machine code".into());
            }
            Expr::Old(inner) => {
                if mode != Mode::Ghost {
                    return Err("old requires a proof expression in the current state".into());
                }
                return self.expr(s, inner, Mode::Entry);
            }
            Expr::Minus(a, b) => {
                let x = self.expr(s, a, mode)?;
                let y = self.expr(s, b, mode)?;
                self.number(x)?;
                self.number(y)?;
                self.need(s, Reason::Subtraction, Test(y, Cmp::Le, x))?;
                Value::Minus(x, y)
            }
            Expr::Plus(a, b) | Expr::Times(a, b) => {
                let x = self.expr(s, a, mode)?;
                let y = self.expr(s, b, mode)?;
                self.number(x)?;
                self.number(y)?;
                let (value, why) = if matches!(e, Expr::Times(..)) {
                    (self.term(Value::Times(x, y)), Reason::Multiplication)
                } else {
                    (self.sum(x, y), Reason::Addition)
                };
                let max = self.term(Value::Num(u64::MAX));
                self.need(s, why, Test(value, Cmp::Le, max))?;
                return Ok(value);
            }
        };
        Ok(self.term(v))
    }
    fn test(&mut self, s: &State, c: &Condition, m: Mode) -> Result<Test, String> {
        if m != Mode::Runtime && matches!(c.1, Cmp::Eq | Cmp::Ne) {
            if let (Some(a), Some(b)) = (self.view(s, &c.0, m)?, self.view(s, &c.2, m)?) {
                let same = self.term(Value::Same(a, b));
                let yes = self.term(Value::Variant(Width::Bool, 1));
                return Ok(Test(same, c.1, yes));
            }
        }
        let a = self.expr(s, &c.0, m)?;
        let b = self.expr(s, &c.2, m)?;
        if self.tag(a) != self.tag(b) {
            return Err("incompatible types in comparison".into());
        }
        if self.tag(a).is_some() && !matches!(c.1, Cmp::Eq | Cmp::Ne) {
            return Err("booleans and enum variants support only equality and inequality".into());
        }
        Ok(Test(a, c.1, b))
    }
    fn branch(
        &mut self,
        mut s: State,
        d: &Decision<'a>,
        yes: &[Task<'a>],
        no: &[Task<'a>],
    ) -> Result<Outcome, String> {
        match d {
            Decision::Take(choice) => {
                self.block(s, if *choice { yes.to_vec() } else { no.to_vec() })
            }
            Decision::Branch(line, c, a, b) => {
                self.line = *line;
                let test = self.test(&s, c, Mode::Runtime)?;
                let (test, a, b) = if let Some((id, positive)) = self.match_flag(test) {
                    let yes = self.term(Value::Variant(Width::Bool, 1));
                    let decision = Test(id, Cmp::Eq, yes);
                    if positive {
                        (decision, a, b)
                    } else {
                        (decision, b, a)
                    }
                } else if test.1 == Cmp::Ne {
                    (test.invert(), b, a)
                } else {
                    (test, a, b)
                };
                self.forks += 1;
                if self.forks > 256 || s.path.len() > 96 {
                    return Err("control flow exceeds the current path budget".into());
                }
                let mut left = s.clone();
                left.path.push(test);
                s.path.push(test.invert());
                let x = self.branch(left, a, yes, no)?;
                let y = self.branch(s, b, yes, no)?;
                Ok(Outcome::Case(test, Box::new(x), Box::new(y)))
            }
        }
    }
    fn claim(&mut self, state: &State, c: &Claim) -> Result<(), String> {
        let mut s = state.clone();
        if let Some((n, lo, hi)) = &c.range {
            let lo = self.expr(&s, lo, Mode::Ghost)?;
            let hi = self.expr(&s, hi, Mode::Ghost)?;
            self.number(lo)?;
            self.number(hi)?;
            let j = self.term(Value::Bound);
            self.titles.insert(j.0, n.clone());
            self.bind(&mut s, n, Binding::Scalar(j))?;
            s.range = Some(Quantifier { lo, hi, guards: 0 });
            s.path.extend([Test(lo, Cmp::Le, j), Test(j, Cmp::Lt, hi)]);
        }
        for guard in &c.guards {
            let fact = self.test(&s, guard, Mode::Ghost)?;
            self.assume(&mut s, fact);
        }
        let fact = self.test(&s, &c.goal, Mode::Ghost)?;
        self.need(&s, Reason::Postcondition, fact)?;
        Ok(())
    }
    fn block(&mut self, mut s: State, mut rest: Vec<Task<'a>>) -> Result<Outcome, String> {
        while let Some(item) = rest.pop() {
            let line = match item {
                Task::BackEdge(_) => return self.again(&s),
                Task::Reset(env) => {
                    s.names.retain(|name, _| env.contains_key(name));
                    s.mutables.retain(|name| env.contains_key(name));
                    continue;
                }
                Task::Statement(line) => line,
            };
            self.line = line.0;
            match &line.1 {
                Stmt::Let(n, e, mutable, width) => {
                    let x = self.expr(&s, e, Mode::Runtime)?;
                    if width.is_some_and(|w| w.narrow().is_some()) {
                        return Err("a narrow variable needs a control graph".into());
                    }
                    if width.is_some_and(|w| w.tag() != self.tag(x)) {
                        return Err(format!("incompatible type assigned to '{n}'"));
                    }
                    if *mutable {
                        s.mutables.push(n.clone());
                    }
                    self.bind(
                        &mut s,
                        n,
                        if *mutable {
                            Binding::Mutable(x)
                        } else {
                            Binding::Scalar(x)
                        },
                    )?;
                }
                Stmt::Set(n, e) => {
                    let Some(&Binding::Mutable(previous)) = s.names.get(n) else {
                        return Err(format!("'{n}' is not a mutable scalar"));
                    };
                    let value = self.expr(&s, e, Mode::Runtime)?;
                    if self.tag(previous) != self.tag(value) {
                        return Err(format!("incompatible assignment to '{n}'"));
                    }
                    s.names.insert(n.clone(), Binding::Mutable(value));
                }
                Stmt::Snapshot(n, from) => {
                    let v = self.region(&s, from, Mode::Ghost)?;
                    self.bind(&mut s, n, Binding::Snapshot(v))?;
                }
                Stmt::Write(name, index, e, size) => {
                    let Some(buffer) = self
                        .function
                        .signature
                        .buffer(name)
                        .filter(|b| b.access == Access::Write)
                    else {
                        return Err(format!("'{name}' is not a writable range"));
                    };
                    let region = buffer.region;
                    let index = self.expr(&s, index, Mode::Runtime)?;
                    let (index, size) = self.element(&s, region, index, *size)?;
                    let x = self.expr(&s, e, Mode::Runtime)?;
                    self.number(x)?;
                    if let Ok(n) = u64::try_from(size.limit()) {
                        let limit = self.term(Value::Num(n));
                        self.need(&s, size.reason(), Test(x, Cmp::Lt, limit))?;
                    }
                    self.stores.push(Store {
                        parent: s.version,
                        region,
                        index,
                        value: x,
                        size,
                    });
                    s.version = Version::Stored(self.stores.len() - 1);
                }
                Stmt::Assert(c) => {
                    let test = self.test(&s, c, Mode::Ghost)?;
                    self.need(&s, Reason::Assertion, test)?;
                }
                Stmt::Apply(..)
                | Stmt::State(_)
                | Stmt::Invariant(_)
                | Stmt::Per(_)
                | Stmt::Level(_)
                | Stmt::Give(_)
                | Stmt::Loop(_)
                | Stmt::Inline(_)
                | Stmt::Unpack(..) => return Err("this statement needs a control graph".into()),
                Stmt::For(..) | Stmt::While(..) => return self.enter(s, rest, line),
                Stmt::Continue => return self.again(&s),
                Stmt::Break => {
                    let Some(Task::BackEdge(exit)) = rest.first() else {
                        return Err("break outside a traversal".into());
                    };
                    let (scope, after) = exit.as_ref();
                    s.loop_vars = None;
                    let mut next = after.clone();
                    next.push(Task::Reset(scope.clone()));
                    rest = next;
                }
                Stmt::If(c, yes, no) => {
                    let d = Decision::build(
                        c,
                        Rc::new(Decision::Take(true)),
                        Rc::new(Decision::Take(false)),
                    );
                    rest.push(Task::Reset(s.names.clone()));
                    let mut yes_rest = rest.clone();
                    yes_rest.extend(yes.iter().rev().map(Task::Statement));
                    rest.extend(no.iter().rev().map(Task::Statement));
                    return self.branch(s, &d, &yes_rest, &rest);
                }
                Stmt::BindCall(dest, name, args, mutable) => {
                    let words = self.forward(&s, name, args, false)?;
                    if self.function.signature.has_writes() {
                        return Err("a returning call currently requires read-only inputs".into());
                    }
                    s.phase = Phase::Resume;
                    s.arguments = words.clone();
                    let v = self.term(Value::Reply);
                    self.bind(
                        &mut s,
                        dest,
                        if *mutable {
                            Binding::Mutable(v)
                        } else {
                            Binding::Scalar(v)
                        },
                    )?;
                    return Ok(Outcome::Resume(words, Box::new(self.block(s, rest)?)));
                }
                Stmt::Call(name, args) => {
                    return Ok(Outcome::Tail(self.forward(&s, name, args, true)?));
                }
                Stmt::Return(e) => {
                    let x = self.expr(&s, e, Mode::Runtime)?;
                    if self.tag(x) != self.function.result.tag() {
                        return Err("incorrect return type".into());
                    }
                    self.post(&mut s, x, line.0)?;
                    return Ok(Outcome::Return(x, s.version));
                }
            }
        }
        Err("missing return on this path".into())
    }
    fn post(&mut self, s: &mut State, x: Id, exit: usize) -> Result<(), String> {
        let first = self.checks.len();
        s.names = self.entry.clone();
        s.names.insert("result".into(), Binding::Scalar(x));
        if let Some(name) = self
            .function
            .reduction
            .as_ref()
            .and_then(|r| r.name.as_ref())
        {
            let value = if matches!(self.values[x.0], Value::Answer(_)) {
                Value::Decoded
            } else if s.phase == Phase::Resume {
                Value::Reply
            } else {
                return Err(format!("'{name}' must come from a call bound with let"));
            };
            let value = self.term(value);
            self.number(value)?;
            self.bind(s, name, Binding::Scalar(value))?;
        }
        for (line, c) in &self.function.ensures {
            self.line = *line;
            if c.specified() {
                continue;
            }
            self.claim(s, c)?;
        }
        let (cmp, limit) = match self.function.result {
            Width::Word | Width::Vector(_) | Width::Signed(_) => (Cmp::Le, u64::MAX),
            Width::Byte => (Cmp::Lt, 1 << 8),
            Width::Half => (Cmp::Lt, 1 << 16),
            Width::Long => (Cmp::Lt, 1 << 32),
            Width::Bool => (Cmp::Lt, 2),
            Width::Enum(k) => (Cmp::Lt, self.function.enums[k].variants.len() as u64),
        };
        self.line = exit;
        let b = self.term(Value::Num(limit));
        if matches!(self.values[x.0], Value::Answer(_)) {
            let covered = self.checks[first..].iter().any(|c| {
                if !c.assumptions.is_empty() || c.why != Reason::Postcondition {
                    return false;
                }
                let Test(left, op, right) = c.goal;
                let Value::Num(n) = self.values[right.0] else {
                    return false;
                };
                left == x
                    && match op {
                        Cmp::Le | Cmp::Eq => cmp.test(n, limit),
                        Cmp::Lt => n <= limit,
                        _ => false,
                    }
            });
            if covered {
                self.derived = Some(Test(x, cmp, b));
            }
        }
        if self.derived.is_none() {
            self.need(s, Reason::Postcondition, Test(x, cmp, b))?;
        }
        for c in &mut self.checks[first..] {
            c.published = true;
        }
        Ok(())
    }
    fn build<E>(
        &mut self,
        body: impl FnOnce(&mut Self, State) -> Result<E, String>,
    ) -> Result<Graph<E>, String> {
        let f = self.function;
        f.signature.layout()?;
        let mut s = State::default();
        for scalar in &f.signature.scalars {
            let value = self.term(Value::Argument(scalar.slot));
            self.bind(&mut s, &scalar.name, Binding::Scalar(value))?;
        }
        for (name, slot) in f.signature.places() {
            let value = self.term(Value::Argument(slot));
            self.bind(&mut s, &name, Binding::Scalar(value))?;
        }
        self.entry = s.names.clone();
        for (line, c) in &f.requires {
            self.line = *line;
            let Some(c) = c.plain() else { continue };
            let first = self.checks.len();
            let t = self.test(&s, c, Mode::Ghost)?;
            for check in &mut self.checks[first..] {
                if matches!(check.why, Reason::Addition | Reason::Multiplication) {
                    check.assumptions.push(t);
                }
            }
            self.assume(&mut s, t);
        }
        let requires = s.path.clone();
        let reduction = if let Some(crate::parse::Reduction { rule, bytes, name }) = &f.reduction {
            if f.signature.has_writes() || name.is_none() && f.result != Width::Word {
                return Err("a fold result requires read-only inputs and returns usize".into());
            }
            let view = self
                .view(&s, bytes, Mode::Ghost)?
                .ok_or("expected a byte slice for the fold")?;
            if rule.claim("(r 0)", "(r 1)", "answer").len() > 1 << 16 {
                return Err("fold result exceeds the proof budget".into());
            }
            Some(Reduction {
                rule: rule.clone(),
                view,
                named: name.is_some(),
            })
        } else {
            None
        };
        let entry_checks = self.checks.len();
        let answer = self.term(Value::Answer(f.result));
        let mut final_state = State {
            version: Version::Final,
            ..State::default()
        };
        self.post(&mut final_state, answer, 0)?;
        let laws = self.checks.split_off(entry_checks);
        let effect = body(self, s)?;
        Ok(Graph {
            name: f.name.clone(),
            result: f.result,
            enums: f.enums.clone(),
            signature: f.signature.clone(),
            values: std::mem::take(&mut self.values),
            stores: std::mem::take(&mut self.stores),
            checks: std::mem::take(&mut self.checks),
            requires,
            derived: self.derived,
            titles: std::mem::take(&mut self.titles),
            fields: std::mem::take(&mut self.fields),
            reduction,
            laws,
            library: Library::default(),
            effect,
        })
    }
}

fn builder(f: &Function) -> Builder<'_> {
    Builder {
        function: f,
        import: None,
        entry: Env::new(),
        ids: HashMap::new(),
        values: Vec::new(),
        stores: Vec::new(),
        checks: Vec::new(),
        line: 1,
        forks: 0,
        pending: None,
        edges: Vec::new(),
        derived: None,
        titles: HashMap::new(),
        fields: HashMap::new(),
    }
}

pub fn declare(f: &Function) -> Result<Declaration, String> {
    declare_with(f, || crate::flow::library(f))
}

pub(crate) fn declare_with(
    f: &Function,
    library: impl FnOnce() -> Result<Library, String>,
) -> Result<Declaration, String> {
    f.signature
        .validate()
        .map_err(|e| format!("line {}: {e}", f.line))?;
    let mut m = outline(f)?;
    m.library = library()?;
    Ok(m)
}

pub(crate) fn outline(f: &Function) -> Result<Declaration, String> {
    let mut b = builder(f);
    b.build(|_, _| Ok(()))
        .and_then(|m| {
            m.check_terms()?;
            Ok(m)
        })
        .map_err(|e| format!("line {}: {e}", b.line))
}

pub fn elaborate(f: &Function) -> Result<Model, String> {
    using(f, None)
}

pub fn page_body(src: &str, name: &str) -> Result<Model, String> {
    let chosen = crate::parse::module::project(src, name, &[])?;
    let mut f = crate::parse::parse(&chosen)?;
    if f.name != name || f.pages.is_empty() {
        return Err(format!("'{name}' needs a helper with a pages allocation"));
    }
    let sig = &f.signature;
    if !sig.buffers.is_empty()
        || sig.shaded()
        || sig.scalars.iter().any(|s| s.width != Width::Word)
        || !f.others.is_empty()
        || f.system.is_some()
        || f.team.is_some()
        || !f.releases.is_empty()
    {
        return Err("the page body needs word arguments and a single error result".into());
    }
    sig.exported(false)?;
    let lengths = std::mem::take(&mut f.pages);
    f.signature.stack = None;
    f.effects = false;
    let scalar = body(&f, None, &lengths);
    let [page] = lengths.as_slice() else {
        return scalar;
    };
    if scalar.is_ok()
        || page.unit != Unit::BYTE
        || matches!(page.count, crate::parse::Word::Num(n) if n >= LONGEST)
    {
        return scalar;
    }
    page.bind(&mut f.signature);
    body(&f, None, &[])
}

pub fn using<'a>(f: &'a Function, import: Option<&'a Declaration>) -> Result<Model, String> {
    body(f, import, &[])
}

fn body<'a>(
    f: &'a Function,
    import: Option<&'a Declaration>,
    lengths: &[crate::parse::Pages],
) -> Result<Model, String> {
    if !f.specs.is_empty() || f.ensures.iter().any(|(_, c)| c.specified()) {
        return Err("specification functions need a control graph".into());
    }
    if f.requires.iter().any(|(_, c)| c.plain().is_none()) {
        return Err("a general precondition needs a control graph".into());
    }
    if f.signature.wide() {
        return Err("slices of wide elements need a control graph".into());
    }
    if !f.others.is_empty() {
        return Err("several results need a control graph".into());
    }
    if f.signature.stack.is_some() || f.decreases.is_some() || !f.locals.is_empty() {
        return Err("a stack bound needs a control graph".into());
    }
    if crate::parse::conditional(&f.body) {
        return Err("a call in a condition needs a control graph".into());
    }
    if !f.tables.is_empty() {
        return Err("a constant table needs a control graph".into());
    }
    if !f.helpers.is_empty() {
        return Err("several functions need a control graph".into());
    }
    if import.is_some_and(|m| !m.library.clauses.is_empty() || !m.library.needs.is_empty()) {
        return Err("a caller cannot use specification functions yet".into());
    }
    let mut b = builder(f);
    b.import = import;
    f.signature.validate()?;
    b.build(|builder, mut s| {
        for page in lengths {
            let count = match page.count {
                crate::parse::Word::Slot(i) => Value::Argument(i),
                crate::parse::Word::Num(n) => Value::Num(n),
            };
            let n = builder.term(count);
            builder.bind(&mut s, &page.name, Binding::Length(n))?;
        }
        let entry = builder.block(s, f.body.iter().rev().map(Task::Statement).collect())?;
        builder.traverse(entry)
    })
    .and_then(|m| {
        m.check_expansion()?;
        Ok(m)
    })
    .map_err(|e| format!("line {}: {e}", b.line))
}
