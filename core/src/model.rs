mod expansion;
mod loops;
use crate::parse::{Claim, Condition, Expr, Function, Guard, Line, Stmt};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Width {
    Byte,
    Word,
    Enum(usize),
}

impl Width {
    fn tag(self) -> Option<usize> {
        match self {
            Self::Enum(i) => Some(i),
            _ => None,
        }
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
    pub fn test(self, a: u64, b: u64) -> bool {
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
pub struct Version(pub usize);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Num(u64),
    Variant(usize, u64),
    Argument(usize),
    Read(Version, u64),
    Element(Id),
    Index,
    Carried(usize, Option<usize>),
    Bound,
    Plus(Id, Id),
    Minus(Id, Id),
}

#[derive(Copy, Clone, Debug)]
pub struct Store {
    pub parent: Version,
    pub index: u64,
    pub value: Id,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct Test(pub Id, pub Cmp, pub Id);

impl Test {
    pub fn invert(self) -> Self {
        Self(self.0, self.1.invert(), self.2)
    }
}

#[derive(Clone, Debug)]
pub struct Header {
    pub initial: Vec<Id>,
    pub bounds: Vec<Test>,
    pub unit: bool,
}

#[derive(Debug)]
pub enum Outcome {
    Traverse {
        header: Header,
        step: Box<Self>,
        finish: Box<Self>,
    },
    Next(Vec<Id>),
    Return(Id, Version),
    Case(Test, Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Access,
    Byte,
    Addition,
    Subtraction,
    Assertion,
    Postcondition,
    Progress,
    Invariant,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Phase {
    #[default]
    Entry,
    Step,
    Finish,
}

#[derive(Debug)]
pub struct Obligation {
    pub phase: Phase,
    pub range: Option<(Id, Id)>,
    pub line: usize,
    pub why: Reason,
    pub assumptions: Vec<Test>,
    pub goal: Test,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

#[derive(Debug)]
pub struct Model {
    pub name: String,
    pub enums: Vec<crate::parse::Enumeration>,
    pub result: Width,
    pub memory: Option<Access>,
    pub args: Vec<Width>,
    pub values: Vec<Value>,
    pub stores: Vec<Store>,
    pub requires: Vec<Test>,
    pub(crate) parameters: Vec<String>,
    pub(crate) post: Vec<Claim>,
    pub checks: Vec<Obligation>,
    pub effect: Outcome,
}

impl Model {
    pub fn limit(&self, width: Width) -> Option<u64> {
        match width {
            Width::Word => None,
            Width::Byte => Some(256),
            Width::Enum(k) => Some(self.enums[k].variants.len() as u64),
        }
    }
    pub fn first_arg(&self) -> usize {
        if self.memory.is_some() {
            2
        } else {
            0
        }
    }
    pub fn value(&self, id: Id) -> Value {
        self.values[id.0]
    }
    pub fn store(&self, v: Version) -> Option<Store> {
        v.0.checked_sub(1).map(|i| self.stores[i])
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

#[derive(Clone, Copy)]
enum Binding {
    Scalar(Id),
    Mutable(Id),
    Snapshot(Version),
}
type Env = BTreeMap<String, Binding>;

#[derive(Default, Clone)]
struct State {
    phase: Phase,
    range: Option<(Id, Id)>,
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
        }
    }
}

struct Builder<'a> {
    function: &'a Function,
    entry: Env,
    ids: HashMap<Value, Id>,
    values: Vec<Value>,
    stores: Vec<Store>,
    checks: Vec<Obligation>,
    line: usize,
    forks: usize,
    edges: Vec<loops::Edge>,
}

impl<'a> Builder<'a> {
    fn term(&mut self, x: Value) -> Id {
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
            range: state.range,
            line: self.line,
            why,
            assumptions: state.path.clone(),
            goal,
        });
        Ok(())
    }
    fn bounds(&mut self, state: &State, index: u64) -> Result<(), String> {
        let i = self.term(Value::Num(index));
        let len = self.term(Value::Argument(1));
        self.need(state, Reason::Access, Test(i, Cmp::Lt, len))
    }
    fn bind(&self, state: &mut State, name: &str, x: Binding) -> Result<(), String> {
        if name == "result"
            || Some(name) == self.function.range.as_deref()
            || state.names.contains_key(name)
        {
            return Err(format!("reserved or repeated binding '{name}'"));
        }
        state.names.insert(name.to_owned(), x);
        Ok(())
    }
    fn region(&self, s: &State, name: &str, mode: Mode) -> Result<Version, String> {
        if Some(name) == self.function.range.as_deref() {
            return Ok(if mode == Mode::Entry {
                Version(0)
            } else {
                s.version
            });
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
    fn tag(&self, x: Id) -> Option<usize> {
        match self.values[x.0] {
            Value::Argument(k) => k
                .checked_sub(if self.function.range.is_some() { 2 } else { 0 })
                .and_then(|i| self.function.args[i].1.tag()),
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
    fn expr(&mut self, s: &State, e: &Expr, mode: Mode) -> Result<Id, String> {
        let v = match e {
            Expr::Num(n) => Value::Num(*n),
            Expr::Variant(k, tag) => Value::Variant(*k, *tag),
            Expr::Name(n) => {
                let env = if mode == Mode::Entry {
                    &self.entry
                } else {
                    &s.names
                };
                if let Some(Binding::Scalar(id) | Binding::Mutable(id)) = env.get(n) {
                    return Ok(*id);
                }
                return Err(format!("expected a scalar in scope, found '{n}'"));
            }
            Expr::At(n, i) => {
                let v = self.region(s, n, mode)?;
                let index = self.expr(s, i, mode)?;
                self.number(index)?;
                let limit = self.term(Value::Argument(1));
                self.need(s, Reason::Access, Test(index, Cmp::Lt, limit))?;
                if let Value::Num(k) = self.values[index.0] {
                    Value::Read(v, k)
                } else if v.0 == 0 {
                    Value::Element(index)
                } else {
                    return Err("dynamic access requires the initial byte range".into());
                }
            }
            Expr::Length(n) => {
                self.region(s, n, mode)?;
                Value::Argument(1)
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
            Expr::Plus(a, b) => {
                let x = self.expr(s, a, mode)?;
                let y = self.expr(s, b, mode)?;
                self.number(x)?;
                self.number(y)?;
                let sum = self.term(Value::Plus(x, y));
                let max = self.term(Value::Num(u64::MAX));
                self.need(s, Reason::Addition, Test(sum, Cmp::Le, max))?;
                return Ok(sum);
            }
        };
        Ok(self.term(v))
    }
    fn test(&mut self, s: &State, c: &Condition, m: Mode) -> Result<Test, String> {
        let a = self.expr(s, &c.0, m)?;
        let b = self.expr(s, &c.2, m)?;
        if self.tag(a) != self.tag(b) {
            return Err("incompatible types in comparison".into());
        }
        if self.tag(a).is_some() && !matches!(c.1, Cmp::Eq | Cmp::Ne) {
            return Err("enum variants support only equality and inequality".into());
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
        let pred = match c {
            Claim::Check(t) => t,
            Claim::When(p, t) => {
                let fact = self.test(&s, p, Mode::Ghost)?;
                s.path.push(fact);
                t
            }
            Claim::All(n, lo, hi, t) => {
                let a = self.expr(&s, lo, Mode::Ghost)?;
                let b = self.expr(&s, hi, Mode::Ghost)?;
                self.number(a)?;
                self.number(b)?;
                let j = self.term(Value::Bound);
                self.bind(&mut s, n, Binding::Scalar(j))?;
                s.range = Some((a, b));
                s.path.extend([Test(a, Cmp::Le, j), Test(j, Cmp::Lt, b)]);
                t
            }
        };
        let fact = self.test(&s, pred, Mode::Ghost)?;
        self.need(&s, Reason::Postcondition, fact)?;
        Ok(())
    }
    fn block(&mut self, mut s: State, mut rest: Vec<Task<'a>>) -> Result<Outcome, String> {
        while let Some(item) = rest.pop() {
            let line = match item {
                Task::Reset(env) => {
                    s.names.retain(|name, _| env.contains_key(name));
                    s.mutables.retain(|name| env.contains_key(name));
                    continue;
                }
                Task::Statement(line) => line,
            };
            self.line = line.0;
            match &line.1 {
                Stmt::Let(n, e, mutable) => {
                    let x = self.expr(&s, e, Mode::Runtime)?;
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
                Stmt::Write(name, index, e) => {
                    if Some(name.as_str()) != self.function.range.as_deref()
                        || !self.function.writable
                    {
                        return Err(format!("'{name}' is not a writable range"));
                    }
                    self.bounds(&s, *index)?;
                    let x = self.expr(&s, e, Mode::Runtime)?;
                    self.number(x)?;
                    let limit = self.term(Value::Num(256));
                    self.need(&s, Reason::Byte, Test(x, Cmp::Lt, limit))?;
                    self.stores.push(Store {
                        parent: s.version,
                        index: *index,
                        value: x,
                    });
                    s.version = Version(self.stores.len());
                }
                Stmt::Assert(c) => {
                    let test = self.test(&s, c, Mode::Ghost)?;
                    self.need(&s, Reason::Assertion, test)?;
                }
                Stmt::For(n, lo, hi, body) => {
                    let start = self.expr(&s, lo, Mode::Runtime)?;
                    let end = self.expr(&s, hi, Mode::Runtime)?;
                    self.number(start)?;
                    if self.values[end.0] != Value::Argument(1) {
                        return Err("the traversal must end at the range length".into());
                    }
                    return self.traverse(s, rest, n, Some(start), body);
                }
                Stmt::While(c, body) => {
                    let (Expr::Name(n), Cmp::Lt, Expr::Length(region)) = (&c.0, c.1, &c.2) else {
                        return Err("expected a loop cursor below the range length".into());
                    };
                    self.region(&s, region, Mode::Runtime)?;
                    return self.traverse(s, rest, n, None, body);
                }
                Stmt::Continue => return self.again(&s),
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
                Stmt::Return(e) => {
                    let x = self.expr(&s, e, Mode::Runtime)?;
                    if self.tag(x) != self.function.result.tag() {
                        return Err("incorrect return type".into());
                    }
                    s.names = self.entry.clone();
                    s.names.insert("result".into(), Binding::Scalar(x));
                    for (line, c) in &self.function.ensures {
                        self.line = *line;
                        self.claim(&s, c)?;
                    }
                    let bound = match self.function.result {
                        Width::Word => None,
                        Width::Byte => Some(256),
                        Width::Enum(k) => Some(self.function.enums[k].variants.len() as u64),
                    };
                    if let Some(n) = bound {
                        self.line = line.0;
                        let b = self.term(Value::Num(n));
                        self.need(&s, Reason::Postcondition, Test(x, Cmp::Lt, b))?;
                    }
                    return Ok(Outcome::Return(x, s.version));
                }
            }
        }
        if s.phase == Phase::Step {
            return self.again(&s);
        }
        Err("missing return on this path".into())
    }
    fn build(&mut self) -> Result<Model, String> {
        let f = self.function;
        let first = if f.range.is_some() { 2 } else { 0 };
        if f.range.as_deref() == Some("result") || f.args.len() + first > 8 {
            return Err("invalid range name or too many arguments".into());
        }
        let mut s = State::default();
        for (i, (n, _)) in f.args.iter().enumerate() {
            let value = self.term(Value::Argument(i + first));
            self.bind(&mut s, n, Binding::Scalar(value))?;
        }
        self.entry = s.names.clone();
        for (line, c) in &f.requires {
            self.line = *line;
            let t = self.test(&s, c, Mode::Ghost)?;
            s.path.push(t);
        }
        let requires = s.path.clone();
        let effect = self.block(s, f.body.iter().rev().map(Task::Statement).collect())?;
        Ok(Model {
            name: f.name.clone(),
            result: f.result,
            enums: f.enums.clone(),
            memory: f.range.as_ref().map(|_| {
                if f.writable {
                    Access::Write
                } else {
                    Access::Read
                }
            }),
            args: f.args.iter().map(|(_, w)| *w).collect(),
            values: std::mem::take(&mut self.values),
            stores: std::mem::take(&mut self.stores),
            checks: std::mem::take(&mut self.checks),
            requires,
            parameters: f.args.iter().map(|(s, _)| s.clone()).collect(),
            post: f.ensures.iter().map(|(_, c)| c.clone()).collect(),
            effect,
        })
    }
}

pub fn elaborate(f: &Function) -> Result<Model, String> {
    let mut b = Builder {
        function: f,
        entry: Env::new(),
        ids: HashMap::new(),
        values: Vec::new(),
        stores: Vec::new(),
        checks: Vec::new(),
        line: 1,
        forks: 0,
        edges: Vec::new(),
    };
    b.build()
        .and_then(|m| {
            m.check_expansion()?;
            Ok(m)
        })
        .map_err(|e| format!("line {}: {e}", b.line))
}
