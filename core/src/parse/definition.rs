use super::{
    declaration, exits, head, parse, scan, Condition, Expr, Function, Guard, Line, Op, Stmt, Token,
};
use crate::model::{Access, Part, Size, Width};
use input::{Input, Slice};
use path::{Arithmetic, Binary, Call, Graph, Operation, Path, Term, Test, Value, Word};
use result::Results;
use shape::Scalar;
use std::collections::{BTreeMap, BTreeSet};

mod access;
mod compose;
mod contract;
mod example;
mod inductive;
mod input;
mod natural;
mod path;
mod recurrence;
mod result;
mod row;
mod shape;
mod store;
mod suggest;

pub use example::definition_example;
pub use suggest::{equations, suggest_requires, Suggested};

pub struct Definition {
    pub source: String,
    pub interface: String,
    pub executable: String,
}

struct Generated {
    definition: Definition,
    function: Function,
    header: head::Head,
    graph: Graph,
    helpers: BTreeMap<String, Helper>,
    params: Vec<Input>,
    body: Term,
}

const LARGE: &str = "the body has too many paths for one definition";
const PURE: &str =
    "expected bool or unsigned values, records of such values or borrowed unsigned slices";

#[derive(Clone)]
struct Scope<'a> {
    locals: Vec<(&'a str, bool, Word, Scalar)>,
    writes: Vec<store::Change>,
    frame: Option<&'a compose::Frame<'a>>,
}

enum Next<'a> {
    End,
    More(&'a [Line], usize, &'a Self),
    Jump(usize, Vec<Input>),
    Guard(&'a Guard, Term, Term),
}

impl Next<'_> {
    fn worth_sharing(&self) -> bool {
        match self {
            Self::More([Line(_, Stmt::Return(Expr::Num(_) | Expr::Name(_)))], ..) => false,
            Self::More(..) => true,
            Self::End | Self::Jump(..) | Self::Guard(..) => false,
        }
    }
}

struct Helper {
    result: Results,
    target: usize,
    params: Vec<Input>,
    used: bool,
}

#[derive(Default)]
struct Builder {
    count: usize,
    graph: Graph,
    slices: Vec<Slice>,
    helpers: BTreeMap<String, Helper>,
    templates: compose::Templates,
    entry: bool,
    packed: BTreeSet<Size>,
    rows: row::Rows,
}

impl Builder {
    fn step(&mut self) -> Result<(), String> {
        self.count += 1;
        if self.count > 2048 {
            return Err(LARGE.into());
        }
        Ok(())
    }

    fn slice(&self, name: &str) -> Result<Slice, String> {
        self.slices
            .iter()
            .find(|s| s.name == name)
            .cloned()
            .ok_or_else(|| format!("expected a slice named '{name}'"))
    }

    fn value(&mut self, e: &Expr, names: &Scope, ops: &mut Vec<Operation>) -> Result<Word, String> {
        use Arithmetic::*;
        use Word::Number;
        self.step()?;
        let id = self.count;
        let (a, sign, b) = match e {
            Expr::Num(n) => return Ok(Number(*n)),
            Expr::Variant(Width::Bool, n @ 0..=1) => return Ok(Word::Truth(*n == 1)),
            Expr::Predicate(test) => {
                let (a, cmp, b) = self.comparison(test, names, ops)?;
                let value = Value::Predicate(a, cmp, b);
                let local = value.local(id);
                ops.push(Operation::Bind(id, value));
                return Ok(local);
            }
            Expr::Name(x) => {
                return names
                    .locals
                    .iter()
                    .rev()
                    .find(|v| v.0 == x)
                    .map(|v| v.2.clone())
                    .ok_or_else(|| format!("unknown word '{x}'"))
            }
            Expr::Length(name) => return Ok(Word::Length(names.view(self, name)?)),
            Expr::At(name, at, part) => {
                let s = names.view(self, name)?;
                let index = self.value(at, names, ops)?;
                return self.read(id, names, s, index, *part, ops);
            }
            _ => Arithmetic::operands(e).ok_or("expected a word, a number, a slice read, checked arithmetic or a bitwise operation")?,
        };
        let a = self.value(a, names, ops)?;
        let b = self.value(b, names, ops)?;
        Scalar::Word.accepts(a.shape())?;
        Scalar::Word.accepts(b.shape())?;
        if matches!(sign, Rotate) && !matches!(b, Number(1..=31)) {
            return Err(crate::flow::SPIN.into());
        }
        Ok(Binary(a, sign, b).bind(id, ops))
    }

    fn call(
        &mut self,
        name: &str,
        args: &[Expr],
        names: &Scope,
        ops: &mut Vec<Operation>,
    ) -> Result<Call, String> {
        self.arguments(name, args, names, ops, false)
    }

    fn arguments(
        &mut self,
        name: &str,
        args: &[Expr],
        names: &Scope,
        ops: &mut Vec<Operation>,
        current: bool,
    ) -> Result<Call, String> {
        let Some(helper) = self.helpers.get_mut(name) else {
            return Err(format!(
                "expected a previously defined helper named '{name}'"
            ));
        };
        if helper.params.len() != args.len() {
            return Err(format!(
                "expected {} arguments to '{name}'",
                helper.params.len()
            ));
        }
        helper.used = true;
        let target = helper.target;
        let params = helper.params.clone();
        let args = args
            .iter()
            .zip(params)
            .map(|(e, param)| match (param, e) {
                (Input::Scalar(formal), _) => {
                    let actual = self.value(e, names, ops)?;
                    formal.shape().check(&actual, ops)?;
                    Ok(Input::Scalar(actual))
                }
                (Input::Slice(formal), Expr::Name(actual)) => {
                    let s = names.view(self, actual)?;
                    if !current && (formal.writable || names.changed(&s)) {
                        return Err(format!(
                            "a call to '{name}' requires the current slice state"
                        ));
                    }
                    if formal.writable && !s.writable {
                        return Err(format!("expected a writable slice named '{actual}'"));
                    }
                    if formal.size != s.size {
                        return Err(format!("wrong element width of '{actual}' for '{name}'"));
                    }
                    Ok(Input::Slice(s))
                }
                _ => Err(format!("expected a borrowed slice argument to '{name}'")),
            })
            .collect::<Result<_, _>>()?;
        Ok(Call(target, args))
    }

    fn invoke(
        &mut self,
        name: &str,
        args: &[Expr],
        names: &Scope,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        let mut values = self.invoke_values(name, args, names, ops)?;
        if values.len() != 1 {
            return Err(format!("unpack the results of '{name}'"));
        }
        Ok(values.remove(0))
    }

    fn invoke_values(
        &mut self,
        name: &str,
        args: &[Expr],
        names: &Scope,
        ops: &mut Vec<Operation>,
    ) -> Result<Vec<Word>, String> {
        let id = self.count;
        if let Some(helper) = self.helpers.get(name) {
            for _ in 1..helper.result.0.len() {
                self.step()?;
            }
        }
        let call = self.call(name, args, names, ops)?;
        let values = self.graph.parts[call.0].2.locals(id).collect();
        ops.push(Operation::Invoke(id, call));
        Ok(values)
    }

    fn branch(&mut self, g: &Guard, names: &Scope, yes: Term, no: Term) -> Result<Term, String> {
        self.guard(g, names, yes, no, false)
    }

    fn guard(
        &mut self,
        g: &Guard,
        names: &Scope,
        yes: Term,
        no: Term,
        contract: bool,
    ) -> Result<Term, String> {
        self.step()?;
        match g {
            Guard::Test(line, condition) => {
                let mut ops = vec![Operation::Line(*line)];
                let condition = if contract {
                    self.requirement(condition, names, &mut ops)?
                } else {
                    let (a, c, b) = self.comparison(condition, names, &mut ops)?;
                    Test::Compare(a, c, b)
                };
                let decided = match &condition {
                    Test::Compare(Word::Number(x), c, Word::Number(y)) => Some(c.test(x, y)),
                    Test::Compare(Word::Truth(x), c, Word::Truth(y)) => Some(c.test(x, y)),
                    _ => None,
                };
                if let Some(taken) = decided {
                    return self
                        .graph
                        .checked_guard(ops, if taken { yes } else { no }, contract);
                }
                let test = self.graph.choice(condition, yes, no)?;
                self.graph.checked_guard(ops, test, contract)
            }
            Guard::Not(inner) => self.guard(inner, names, no, yes, contract),
            Guard::And(a, b) => {
                let no = self.graph.shared(no)?;
                let right = self.guard(b, names, yes, no.clone(), contract)?;
                self.guard(a, names, right, no, contract)
            }
            Guard::Or(a, b) => {
                let yes = self.graph.shared(yes)?;
                let right = self.guard(b, names, yes.clone(), no, contract)?;
                self.guard(a, names, yes, right, contract)
            }
            Guard::Do(lines, inner) => {
                if contract || lines.iter().any(|Line(_, stmt)| {
                    !matches!(stmt, Stmt::BindCall(_, name, _, false) if !self.mutating(name))
                }) {
                    return Err("expected a pure helper in the condition".into());
                }
                self.body(lines, names.clone(), &Next::Guard(inner, yes, no), 0)
            }
        }
    }

    fn join<'a>(
        &mut self,
        mut names: Scope<'a>,
        next: &Next<'a>,
        depth: usize,
    ) -> Result<Next<'a>, String> {
        for (i, (_, writable, word, kind)) in names.locals.iter_mut().enumerate() {
            if *writable || !matches!(word, Word::Number(_) | Word::Truth(_)) {
                *word = Word::Slot(i, *kind);
            }
        }
        let tail = self.body(&[], names, next, depth)?;
        let (id, params) = self.graph.block(tail)?;
        Ok(Next::Jump(id, params))
    }

    fn body<'a>(
        &mut self,
        mut lines: &'a [Line],
        mut names: Scope<'a>,
        mut next: &Next<'a>,
        depth: usize,
    ) -> Result<Term, String> {
        if depth > 128 {
            return Err(LARGE.into());
        }
        let mut ops = vec![];
        let end = loop {
            let Some((source @ Line(line, stmt), rest)) = lines.split_first() else {
                match next {
                    Next::End => return Err("missing a return on a path".into()),
                    Next::Guard(guard, yes, no) => {
                        break self.branch(guard, &names, yes.clone(), no.clone())?;
                    }
                    Next::More(rest, outer, after) => {
                        names.locals.truncate(*outer);
                        lines = rest;
                        next = after;
                        continue;
                    }
                    Next::Jump(id, slots) => {
                        let args = slots
                            .iter()
                            .map(|param| match param {
                                Input::Scalar(Word::Slot(i, _)) => {
                                    Ok(Input::Scalar(names.locals[*i].2.clone()))
                                }
                                Input::Slice(_) | Input::Scalar(Word::Query) => Ok(param.clone()),
                                _ => Err("unexpected capture in continuation"),
                            })
                            .collect::<Result<_, _>>()?;
                        break Path::Tail(Call(*id, args)).into();
                    }
                }
            };
            self.step()?;
            lines = rest;
            ops.push(Operation::Line(*line));
            if let Some(body) = self.compose(source, &names, rest, next, depth, &mut ops)? {
                break body;
            }
            match stmt {
                Stmt::Assert(_) | Stmt::State(_) | Stmt::Apply(..) | Stmt::Level(_) => {}
                Stmt::Snapshot(_, from) => {
                    names.view(self, from)?;
                }
                Stmt::Let(x, expr, writable, width) => {
                    let value = self.value(expr, &names, &mut ops)?;
                    let kind = width
                        .map(Scalar::of)
                        .transpose()?
                        .unwrap_or(value.shape().field());
                    kind.check(&value, &mut ops)?;
                    names.locals.push((x, *writable, value, kind));
                }
                Stmt::BindCall(x, name, args, writable) => {
                    let word = self.invoke(name, args, &names, &mut ops)?;
                    let kind = word.shape();
                    names.locals.push((x, *writable, word, kind));
                }
                Stmt::Unpack(bindings, name, args) => {
                    let values = self.invoke_values(name, args, &names, &mut ops)?;
                    if values.len() != bindings.len() {
                        return Err(format!("'{name}' returns another number of results"));
                    }
                    for ((x, writable), value) in bindings.iter().zip(values) {
                        if x != "_" {
                            let kind = value.shape();
                            names.locals.push((x, *writable, value, kind));
                        }
                    }
                }
                Stmt::Write(name, at, value, part) => {
                    self.write(&mut names, name, at, value, *part, &mut ops)?;
                }
                Stmt::Call(name, args) => {
                    let result = names.result(self);
                    let callee = self.helpers.get(name).ok_or_else(|| {
                        format!("expected a previously defined helper named '{name}'")
                    })?;
                    let fits = result.fits(&callee.result)?;
                    if names.frame.is_some() || self.outputs().next().is_some() || !fits {
                        let values = self.invoke_values(name, args, &names, &mut ops)?;
                        break self.finish_values(&names, values, None, &mut ops)?;
                    }
                    break Path::Tail(self.call(name, args, &names, &mut ops)?).into();
                }
                Stmt::Set(x, expr) => {
                    let value = self.value(expr, &names, &mut ops)?;
                    let Some((_, true, old, kind)) =
                        names.locals.iter_mut().rev().find(|v| v.0 == x)
                    else {
                        return Err(format!("line {line}: expected a mutable scalar"));
                    };
                    kind.check(&value, &mut ops)?;
                    *old = value;
                }
                Stmt::If(guard, yes, no) => {
                    let more;
                    let next = if rest.is_empty() {
                        next
                    } else {
                        more = Next::More(rest, names.locals.len(), next);
                        &more
                    };
                    let jump;
                    let next = if next.worth_sharing()
                        && !exits(yes)
                        && !exits(no)
                        && names.writes.is_empty()
                        && names.frame.is_none()
                        && !self.changes(yes)
                        && !self.changes(no)
                    {
                        jump = self.join(names.clone(), next, depth + 1)?;
                        &jump
                    } else {
                        next
                    };
                    let yes = self.body(yes, names.clone(), next, depth + 1)?;
                    let no = self.body(no, names.clone(), next, depth + 1)?;
                    break self.branch(guard, &names, yes, no)?;
                }
                Stmt::Give(expressions) => {
                    let values = expressions
                        .iter()
                        .map(|e| self.value(e, &names, &mut ops))
                        .collect::<Result<_, _>>()?;
                    break self.finish_values(&names, values, None, &mut ops)?;
                }
                Stmt::Return(e) => {
                    let value = self.value(e, &names, &mut ops)?;
                    let row = if self.entry && names.frame.is_none() {
                        self.rows.select(e, &names, &self.slices)
                    } else {
                        None
                    };
                    break self.finish(&names, value, row, &mut ops)?;
                }
                _ => {
                    return Err(format!(
                        "line {line}: expected let, assignment, a call, if or return"
                    ))
                }
            }
        };
        self.graph.checked(ops, end)
    }

    fn parameters<'a>(
        &mut self,
        function: &'a Function,
        header: &head::Head,
        tokens: &[Token],
    ) -> Result<(Vec<Input>, Scope<'a>), String> {
        if header.name != function.name
            || tokens[header.own.end].1 != "{"
            || function.effects
            || function.system.is_some()
            || !function.locals.is_empty()
            || !function.releases.is_empty()
        {
            return Err(PURE.into());
        }
        self.graph.result = Results::declared(function, header, tokens)?;
        let params = input::parameters(&function.signature, header, tokens)?;
        self.slices = params
            .iter()
            .filter_map(|arg| match arg {
                Input::Slice(s) => Some(s.clone()),
                _ => None,
            })
            .collect();
        let names = function
            .signature
            .scalars
            .iter()
            .map(|a| {
                let kind = Scalar::of(a.width)?;
                Ok((
                    a.name.as_str(),
                    false,
                    Word::Name(a.name.clone(), kind),
                    kind,
                ))
            })
            .collect::<Result<_, String>>()?;
        let scope = Scope {
            locals: names,
            writes: vec![],
            frame: None,
        };
        Ok((params, scope))
    }

    fn function(
        &mut self,
        function: &Function,
        header: &head::Head,
        tokens: &[Token],
        guards: &[(usize, Guard)],
    ) -> Result<(Vec<Input>, Term), String> {
        let (params, scope) = self.parameters(function, header, tokens)?;
        let body = self.guarded(&function.body, scope, guards, 0)?;
        Ok((params, body))
    }
}

fn obligation(header: &head::Head, tokens: &[Token], claim: &str) -> (usize, String) {
    match header.clauses.iter().find(|c| c.0 == "ensures") {
        Some((_, range)) => (tokens[range.start].2, format!("{claim}, ")),
        None => (tokens[header.own.end].2, format!(" ensures {claim} ")),
    }
}

pub fn define(src: &str) -> Result<Definition, String> {
    Ok(generate(src)?.definition)
}

fn generate(src: &str) -> Result<Generated, String> {
    let mut parsed = head::definition(src)?;
    let header = parsed.heads.pop().ok_or(PURE)?;
    let preceding = &parsed.heads;
    let function = parsed.function;
    if preceding.len() != function.helpers.len() {
        return Err(PURE.into());
    }
    let tokens = scan(src)?;
    if tokens.iter().any(|t| {
        matches!(t.1, "PathResult" | "path_result")
            || t.1.starts_with("path_word_")
            || t.1.starts_with("path_step_")
    }) {
        return Err("a name is reserved by the generated definition".into());
    }
    let prefix = contract::prefix(src, &tokens, &header, &function)?;
    let destinations = function
        .signature
        .buffers
        .iter()
        .filter(|b| b.access == Access::Write)
        .count();
    if destinations == 0 && preceding.is_empty() && inductive::possible(&function.body) {
        return inductive::generate(src, &tokens, &prefix, header, function);
    }
    let selector = destinations > 0 && row::possible(&function.body);
    let mut builder = Builder {
        graph: Graph::for_outputs(destinations + usize::from(selector)),
        ..Builder::default()
    };
    let mut insertions = Vec::new();
    for (helper, head) in function.helpers.iter().zip(preceding) {
        let guards = contract::requirements(helper, head, &tokens)?;
        let (params, body) = builder.function(helper, head, &tokens, &guards)?;
        let (target, claim) = builder.record(helper, head, &params, body, guards)?;
        insertions.push(obligation(head, &tokens, &claim));
        builder.helpers.insert(
            helper.name.clone(),
            Helper {
                result: builder.graph.result.clone(),
                target,
                params,
                used: false,
            },
        );
    }
    builder.entry = true;
    let (params, body) = match recurrence::counted(&function, &header) {
        Some(turn) if destinations == 0 => turn.lower(&mut builder, &function, &header, &tokens)?,
        _ => builder.function(&function, &header, &tokens, &[])?,
    };
    if builder.helpers.values().any(|h| !h.used) {
        return Err("select one function and only its callees".into());
    }
    let outputs = builder.outputs().cloned().collect::<Vec<_>>();
    let make = |run| {
        builder.graph.render(
            &params,
            &body,
            &outputs,
            &builder.packed,
            builder.rows.used(),
            run,
        )
    };
    let relation = match &builder.graph.iteration {
        Some(path::Iteration::Fold { end, .. }) => recurrence::claim(&params, end),
        _ => store::claim("path_result", &params, &outputs, &builder.rows, &header),
    };
    let (offset, claim) = obligation(&header, &tokens, &relation);
    let mut source = make(false);
    source.push('\n');
    let start = tokens[header.own.start].2;
    let open = tokens[header.own.end].2;
    let interface = format!(
        "{source}{prefix}{}{claim}{};\n",
        &src[start..offset],
        &src[offset..open]
    );
    let interface = super::scope::renamed(&interface)?.unwrap_or(interface);
    declaration(&interface)?;
    insertions.push((offset, claim));
    let mut at = 0;
    for (offset, claim) in insertions {
        source.push_str(src.get(at..offset).ok_or(PURE)?);
        source.push_str(&claim);
        at = offset;
    }
    source.push_str(&src[at..]);
    parse(&source)?;
    let executable = make(true);
    parse(&executable)?;
    Ok(Generated {
        definition: Definition {
            source,
            interface,
            executable,
        },
        function,
        header,
        graph: builder.graph,
        helpers: builder.helpers,
        params,
        body,
    })
}
