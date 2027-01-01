use super::{
    input::{Input, Slice},
    result::{field, Reply, Results},
    Scalar, LARGE,
};
use crate::model::{Cmp, Size, INPUTS};
use std::collections::BTreeSet;
use std::fmt::{self, Write};
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Word {
    Number(u64),
    Truth(bool),
    Name(String, Scalar),
    Local(usize, Scalar),
    Slot(usize, Scalar),
    Length(Slice),
    Query,
}

impl fmt::Display for Word {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Number(n) => n.fmt(f),
            Self::Truth(b) => b.fmt(f),
            Self::Name(x, _) if x.contains('.') => {
                f.write_str("path_word_field")?;
                for part in x.split('.') {
                    write!(f, "_{}_{part}", part.len())?;
                }
                Ok(())
            }
            Self::Name(x, _) => x.fmt(f),
            Self::Local(n, _) => write!(f, "path_word_{n}"),
            Self::Query => f.write_str("path_word_index"),
            Self::Length(s) => write!(f, "{}.len()", s.name),
            Self::Slot(n, _) => write!(f, "path_word_slot_{n}"),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Arithmetic {
    Add,
    Sub,
    Mul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Swap,
    Leading,
    Trailing,
    Rotate,
}

#[derive(Clone)]
pub(super) struct Binary(pub Word, pub Arithmetic, pub Word);

pub(super) enum Test {
    Contract(Box<super::natural::Formula>),
    Compare(Word, Cmp, Word),
    Sum(Word, Word),
    Product(Word, Word),
}

pub(super) struct Call(pub usize, pub Vec<Input>);

impl fmt::Display for Call {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self(target, args) = self;
        let args = args
            .iter()
            .map(Input::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        write!(f, "path_step_{target}({args})")
    }
}

pub(super) enum Value {
    Contract(Box<super::natural::Formula>),
    Predicate(Word, Cmp, Word),
    Math(Binary),
    Read(Slice, Word, Option<Size>),
    Initial(Slice),
    Select(Option<Size>, Box<[Word; 4]>),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Contract(formula) => formula.fmt(f),
            Self::Math(binary) => binary.fmt(f),
            Self::Predicate(a, cmp, b) => write!(f, "{a} {} {b}", comparison(*cmp)),
            Self::Initial(s) => write!(
                f,
                "path_word_before_{}({}, {})",
                s.size.bytes() * 8,
                s.name,
                Word::Query
            ),
            Self::Select(size, args) => {
                let [at, index, value, prior] = args.as_ref();
                write!(f, "path_word_store")?;
                if let Some(size) = size {
                    write!(f, "_{}", 8 * size.bytes())?;
                }
                write!(f, "({at}, {index}, {value}, {prior})")
            }
            Self::Read(s, index, None) => write!(f, "{}[{index}]", s.name),
            Self::Read(s, index, Some(size)) => {
                write!(f, "{}.read_u{}_le({index})", s.name, 8 * size.bytes())
            }
        }
    }
}

pub(super) enum Operation {
    Line(usize),
    Invoke(usize, Call),
    Bind(usize, Value),
    Require(Test),
    Fail,
}

impl Arithmetic {
    pub(super) fn apply(self, x: u64, y: u64) -> Option<u64> {
        use Arithmetic::*;
        match self {
            Add => x.checked_add(y),
            Sub => x.checked_sub(y),
            Mul => x.checked_mul(y),
            WrappingAdd => Some(x.wrapping_add(y)),
            WrappingSub => Some(x.wrapping_sub(y)),
            WrappingMul => Some(x.wrapping_mul(y)),
            Div => x.checked_div(y),
            Rem => x.checked_rem(y),
            And => Some(x & y),
            Or => Some(x | y),
            Xor => Some(x ^ y),
            Not => Some(!x),
            Shl => x.checked_shl(u32::try_from(y).ok()?),
            Shr => x.checked_shr(u32::try_from(y).ok()?),
            Swap => Some(x.swap_bytes()),
            Leading => Some(u64::from(x.leading_zeros())),
            Trailing => Some(u64::from(x.trailing_zeros())),
            Rotate => Some(u64::from((x as u32).rotate_left(y as u32))),
        }
    }
}

impl Binary {
    pub(super) fn bind(self, id: usize, ops: &mut Vec<Operation>) -> Word {
        use Arithmetic::*;
        use Word::Number;
        let Self(a, op, b) = &self;
        let check = match (op, a, b) {
            (_, Number(x), Number(y)) => {
                let value = op.apply(*x, *y);
                if value.is_none() {
                    ops.push(Operation::Fail);
                }
                return Number(value.unwrap_or(0));
            }
            (Div | Rem, _, Number(0)) | (Shl | Shr, _, Number(64..)) => {
                ops.push(Operation::Fail);
                return Number(0);
            }
            (WrappingAdd | WrappingSub | WrappingMul, _, _)
            | (And | Or | Xor | Not | Swap | Leading | Trailing | Rotate, _, _)
            | (Div | Rem | Shl | Shr, _, Number(_))
            | (Add | Sub, _, Number(0))
            | (Add, Number(0), _)
            | (Mul, Number(0 | 1), _)
            | (Mul, _, Number(0 | 1)) => None,
            (Sub, _, _) if a == b => None,
            (Add, _, _) => Some(Test::Sum(a.clone(), b.clone())),
            (Sub, _, _) => Some(Test::Compare(a.clone(), Cmp::Ge, b.clone())),
            (Mul, _, _) => Some(Test::Product(a.clone(), b.clone())),
            (Div | Rem, _, _) => Some(Test::Compare(b.clone(), Cmp::Ne, Number(0))),
            (Shl | Shr, _, _) => Some(Test::Compare(b.clone(), Cmp::Lt, Number(64))),
        };
        if let Some(test) = check {
            ops.push(Operation::Require(test));
        }
        ops.push(Operation::Bind(id, Value::Math(self)));
        Word::temporary(id)
    }
}

pub(super) struct Infix<T>(pub T, pub Arithmetic, pub T);

impl<T: fmt::Display> fmt::Display for Infix<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Arithmetic::*;
        let Self(a, op, b) = self;
        let sign = match op {
            Add => "+",
            Sub => "-",
            Mul => "*",
            WrappingAdd => return write!(f, "{a}.wrapping_add({b})"),
            WrappingSub => return write!(f, "{a}.wrapping_sub({b})"),
            WrappingMul => return write!(f, "{a}.wrapping_mul({b})"),
            Div => "/",
            Rem => "%",
            And => "&",
            Or => "|",
            Xor => "^",
            Shl => "<<",
            Shr => ">>",
            Not => return write!(f, "!{a}"),
            Swap => return write!(f, "{a}.swap_bytes()"),
            Leading => return write!(f, "{a}.leading_zeros()"),
            Trailing => return write!(f, "{a}.trailing_zeros()"),
            Rotate => return write!(f, "{a}.rotate_left_u32({b})"),
        };
        write!(f, "{a} {sign} {b}")
    }
}

impl fmt::Display for Binary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Infix(&self.0, self.1, &self.2).fmt(f)
    }
}

pub(super) fn comparison(c: Cmp) -> &'static str {
    match c {
        Cmp::Eq => "==",
        Cmp::Ne => "!=",
        Cmp::Lt => "<",
        Cmp::Le => "<=",
        Cmp::Gt => ">",
        Cmp::Ge => ">=",
    }
}

impl fmt::Display for Test {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Word::Number;
        let limit = u64::MAX;
        match self {
            Self::Contract(formula) => formula.fmt(f),
            Self::Compare(a, c, b) => write!(f, "{a} {} {b}", comparison(*c)),
            Self::Sum(a, b) => write!(f, "{a} <= {limit} - {b}"),
            Self::Product(a, Number(y)) => write!(f, "{a} <= {}", limit / y),
            Self::Product(Number(x), b) => write!(f, "{b} <= {}", limit / x),
            Self::Product(a, b) => write!(f, "{b} == 0 || {a} <= {limit} / {b}"),
        }
    }
}

pub(super) type Term = Rc<Path>;

pub(super) struct Answer {
    pub values: Vec<Word>,
    pub cells: Vec<Word>,
}

pub(super) enum Failure {
    Check(usize),
    Constant(usize),
    Requires(usize),
}

pub(super) enum Path {
    Done(Option<Answer>),
    Fail(Failure),
    Bind(usize, Value, Term),
    If(Test, Term, Term, usize),
    Tail(Call),
    Invoke(usize, Call, Term, Results),
}

impl Path {
    fn cases(&self) -> usize {
        match self {
            Self::If(_, _, _, cases) => *cases,
            Self::Bind(_, _, rest) => rest.cases(),
            Self::Done(_) | Self::Fail(_) | Self::Tail(_) => 1,
            Self::Invoke(_, _, rest, _) => 1 + rest.cases(),
        }
    }

    fn free(&self, names: &mut BTreeSet<Input>) {
        match self {
            Self::Done(Some(answer)) => {
                names.extend(answer.values.iter().cloned().map(Input::Scalar));
                names.extend(answer.cells.iter().cloned().map(Input::Scalar));
            }
            Self::Done(None) | Self::Fail(_) => (),
            Self::Tail(Call(_, args)) => names.extend(args.iter().cloned()),
            Self::Invoke(id, Call(_, args), rest, kind) => {
                rest.free(names);
                for local in kind.locals(*id) {
                    names.remove(&Input::Scalar(local));
                }
                names.extend(args.iter().cloned());
            }
            Self::Bind(id, value, rest) => {
                rest.free(names);
                names.remove(&Input::Scalar(value.local(*id)));
                match value {
                    Value::Contract(formula) => formula.free(names),
                    Value::Initial(s) => {
                        names.extend([Input::Slice(s.clone()), Input::Scalar(Word::Query)])
                    }
                    Value::Select(_, args) => names.extend(args.iter().cloned().map(Input::Scalar)),
                    Value::Math(Binary(a, _, b)) | Value::Predicate(a, _, b) => {
                        names.extend([a.clone(), b.clone()].map(Input::Scalar))
                    }
                    Value::Read(s, index, _) => {
                        names.extend([Input::Slice(s.clone()), Input::Scalar(index.clone())])
                    }
                }
            }
            Self::If(test, yes, no, _) => {
                match test {
                    Test::Contract(f) => f.free(names),
                    Test::Compare(a, _, b) | Test::Sum(a, b) | Test::Product(a, b) => {
                        names.extend([a.clone(), b.clone()].map(Input::Scalar))
                    }
                }
                yes.free(names);
                no.free(names);
            }
        }
    }

    fn write(&self, text: &mut String, run: bool, depth: usize, fields: &[String], reply: &Reply) {
        let ty = &reply.name;
        let spaces = "    ".repeat(depth);
        let (start, end) = if run { ("return ", ";") } else { ("", "") };
        match self {
            Self::Fail(_) => Self::Done(None).write(text, run, depth, fields, reply),
            Self::Done(answer) => {
                let zero = Word::Number(0);
                let valid = answer.is_some();
                write!(text, "{spaces}{start}{ty} {{ ok: {valid}").unwrap();
                for (i, kind) in reply.fields.0.iter().enumerate() {
                    let empty = if *kind == Scalar::Bool {
                        Word::Truth(false)
                    } else {
                        Word::Number(0)
                    };
                    let value = answer.as_ref().map_or(&empty, |x| &x.values[i]);
                    write!(text, ", {}: {value}", field(i)).unwrap();
                }
                for (i, name) in fields.iter().enumerate() {
                    let cell = answer
                        .as_ref()
                        .and_then(|x| x.cells.get(i))
                        .unwrap_or(&zero);
                    write!(text, ", {name}: {cell}").unwrap();
                }
                writeln!(text, " }}{end}").unwrap();
            }
            Self::Invoke(id, call, rest, kind) => {
                let pair = if run {
                    let pair = format!("path_word_call_{id}");
                    writeln!(text, "{spaces}let {pair} = {call};").unwrap();
                    pair
                } else {
                    call.to_string()
                };
                writeln!(text, "{spaces}if {pair}.ok {{").unwrap();
                for (i, local) in kind.locals(*id).enumerate() {
                    writeln!(text, "{spaces}    let {local} = {pair}.{};", field(i)).unwrap();
                }
                rest.write(text, run, depth + 1, fields, reply);
                writeln!(text, "{spaces}}} else {{").unwrap();
                Self::Done(None).write(text, run, depth + 1, fields, reply);
                writeln!(text, "{spaces}}}").unwrap();
            }
            Self::Tail(call) => {
                if run {
                    writeln!(text, "{spaces}return {call};").unwrap();
                } else {
                    write!(text, "{spaces}{ty} {{ ok: {call}.ok").unwrap();
                    for i in 0..reply.fields.0.len() {
                        let name = field(i);
                        write!(text, ", {name}: {call}.{name}").unwrap();
                    }
                    for name in fields {
                        write!(text, ", {name}: {call}.{name}").unwrap();
                    }
                    writeln!(text, " }}").unwrap();
                }
            }
            Self::Bind(id, value, rest) => {
                if let Value::Contract(formula) = value {
                    formula.index(text, run, &spaces, *id);
                } else {
                    writeln!(text, "{spaces}let {} = {value};", value.local(*id)).unwrap();
                }
                rest.write(text, run, depth, fields, reply);
            }
            Self::If(test, yes, no, _) => {
                let condition = match test {
                    Test::Contract(formula) => formula.condition(text, run, &spaces),
                    _ => test.to_string(),
                };
                writeln!(text, "{spaces}if {condition} {{").unwrap();
                yes.write(text, run, depth + 1, fields, reply);
                writeln!(text, "{spaces}}} else {{").unwrap();
                no.write(text, run, depth + 1, fields, reply);
                writeln!(text, "{spaces}}}").unwrap();
            }
        }
    }
}

pub(super) enum Iteration {
    First(Word, Word),
    Fold { initial: Word, end: Word },
}

#[derive(Default)]
pub(super) struct Graph {
    pub(super) parts: Vec<(Vec<Input>, Term, Results)>,
    pub(super) result: Results,
    pub(super) iteration: Option<Iteration>,
    outputs: usize,
}

impl Graph {
    pub(super) fn for_outputs(outputs: usize) -> Self {
        Self {
            parts: Vec::new(),
            result: Results::default(),
            iteration: None,
            outputs,
        }
    }

    fn budget(&self) -> usize {
        (64 / (1 + self.result.0.len() + self.outputs)).max(3)
    }

    pub(super) fn step(&mut self, params: Vec<Input>, body: Term) -> Result<usize, String> {
        let index = self.parts.len();
        if index >= 256 || params.iter().map(Input::slots).sum::<usize>() > INPUTS {
            return Err(LARGE.into());
        }
        self.parts.push((params, body, self.result.fields()));
        Ok(index)
    }

    pub(super) fn block(&mut self, body: Term) -> Result<(usize, Vec<Input>), String> {
        let mut free = BTreeSet::new();
        body.free(&mut free);
        let args = free
            .into_iter()
            .filter_map(Input::capture)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let index = self.step(args.clone(), body)?;
        Ok((index, args))
    }

    pub(super) fn shared(&mut self, body: Term) -> Result<Term, String> {
        if matches!(&*body, Path::Done(_) | Path::Fail(_) | Path::Tail(_)) {
            return Ok(body);
        }
        let (index, args) = self.block(body)?;
        Ok(Path::Tail(Call(index, args)).into())
    }

    pub(super) fn choice(
        &mut self,
        test: Test,
        mut yes: Term,
        mut no: Term,
    ) -> Result<Term, String> {
        let twice = matches!(&test, Test::Product(a, b)
            if !matches!(a, Word::Number(_)) && !matches!(b, Word::Number(_)));
        let size = |yes: &Term, no: &Term| yes.cases() * (1 + usize::from(twice)) + no.cases();
        while size(&yes, &no) > self.budget() {
            if yes.cases() > no.cases() {
                yes = self.shared(yes)?;
            } else {
                no = self.shared(no)?;
            }
        }
        let count = size(&yes, &no);
        Ok(Path::If(test, yes, no, count).into())
    }

    pub(super) fn checked(&mut self, ops: Vec<Operation>, rest: Term) -> Result<Term, String> {
        self.checked_guard(ops, rest, false)
    }

    pub(super) fn checked_guard(
        &mut self,
        ops: Vec<Operation>,
        rest: Term,
        contract: bool,
    ) -> Result<Term, String> {
        let mut lines = ops
            .iter()
            .filter_map(|op| match op {
                Operation::Line(line) => Some(*line),
                _ => None,
            })
            .collect::<Vec<_>>();
        ops.into_iter().rev().try_fold(rest, |rest, op| match op {
            Operation::Line(_) => {
                lines.pop();
                Ok(rest)
            }
            Operation::Invoke(id, call) => {
                let tail = if rest.cases() >= self.budget() {
                    self.shared(rest)?
                } else {
                    rest
                };
                let kind = self.parts[call.0].2.clone();
                Ok(Path::Invoke(id, call, tail, kind).into())
            }
            Operation::Bind(id, expr) => Ok(Path::Bind(id, expr, rest).into()),
            Operation::Require(test) if contract => {
                self.choice(test, rest, Path::Done(None).into())
            }
            Operation::Fail if contract => Ok(Path::Done(None).into()),
            Operation::Require(test) => {
                let fail = Failure::Check(*lines.last().ok_or("missing operation location")?);
                self.choice(test, rest, Path::Fail(fail).into())
            }
            Operation::Fail => {
                let fail = Failure::Constant(*lines.last().ok_or("missing operation location")?);
                Ok(Path::Fail(fail).into())
            }
        })
    }

    pub(super) fn render(
        &self,
        params: &[Input],
        body: &Path,
        outputs: &[Slice],
        packed: &BTreeSet<Size>,
        rows: bool,
        run: bool,
    ) -> String {
        let kind = if run { "" } else { "spec " };
        let mut text = String::new();
        let mut fields = (0..outputs.len())
            .map(|i| format!("after_{i}"))
            .collect::<Vec<_>>();
        if rows {
            fields.push("result_row".into());
        }
        let mut declared = BTreeSet::new();
        for result in std::iter::once(&self.result).chain(self.parts.iter().map(|part| &part.2)) {
            let reply = Reply::new(&self.result, result);
            if declared.insert(reply.name.clone()) {
                reply.declare(&mut text, &fields);
            }
        }
        if !outputs.is_empty() {
            super::store::prelude(&mut text, outputs, packed, run);
        }
        let mut emit = |name: &str, params: &[Input], body: &Path, result: &Results| {
            let reply = Reply::new(&self.result, result);
            let params = params
                .iter()
                .map(Input::parameter)
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(text, "{kind}fn {name}({params}) -> {} {{", reply.name).unwrap();
            body.write(&mut text, run, 1, &fields, &reply);
            text.push_str("}\n");
        };
        for (i, (names, body, result)) in self.parts.iter().enumerate() {
            emit(&format!("path_step_{i}"), names, body, result);
        }
        let mut root = params.to_vec();
        if !outputs.is_empty() {
            root.push(Input::Scalar(Word::Query));
        }
        match &self.iteration {
            Some(Iteration::First(low, high)) => {
                root.push(Input::Scalar(Word::Query));
                emit("path_word_test", &root, body, &self.result);
                super::inductive::wrapper(&mut text, params, low, high);
            }
            Some(Iteration::Fold { initial, end }) => {
                root.push(Input::Scalar(Word::Query));
                root.push(Input::Scalar(super::recurrence::state()));
                emit("path_word_turn", &root, body, &self.result);
                super::recurrence::wrapper(&mut text, params, initial, end, run);
            }
            None => emit("path_result", &root, body, &self.result),
        }
        text
    }
}
