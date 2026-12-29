use super::record::Shape;
use super::{exits, Cmp, Condition, Expr, Guard, Line, Pace, Parser, Stmt, Width};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Mode {
    Own,
    Borrow,
    Consume,
}

#[derive(Clone, PartialEq)]
struct Place {
    index: usize,
    start: usize,
    slot: usize,
    fields: Vec<String>,
    record: usize,
    mode: Mode,
    name: String,
}

impl Place {
    fn end(&self) -> usize {
        self.start + self.fields.len()
    }

    fn base<'a>(&self, parts: impl Iterator<Item = &'a str>) -> Option<&'a str> {
        let mut names = parts.zip(&self.fields);
        let get = |(name, path): (&'a str, &String)| name.strip_suffix(path.as_str());
        let base = get(names.next()?)?;
        names.all(|part| get(part) == Some(base)).then_some(base)
    }

    fn value<'a>(&self, values: &'a [Expr]) -> Option<&'a str> {
        self.base(values.get(self.start..self.end())?.iter().map(|x| match x {
            Expr::Name(name) => name.as_str(),
            _ => "",
        }))
    }
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Protocol {
    inputs: Vec<Place>,
    outputs: Vec<Place>,
    fails: bool,
}

impl Protocol {
    pub(super) fn conditional_owner(&self) -> bool {
        self.fails && !self.outputs.is_empty()
    }

    pub(super) fn borrowed_only(&self) -> bool {
        self.inputs.iter().all(|p| p.mode == Mode::Borrow) && self.outputs.is_empty()
    }

    pub(super) fn captures(&self, index: usize) -> bool {
        self.inputs
            .iter()
            .any(|p| (p.start..p.end()).contains(&index))
    }
}

pub(super) type Protocols = BTreeMap<String, Protocol>;

impl Parser<'_> {
    pub(super) fn track_return(&mut self, function: &str, index: usize, name: &str) {
        if let Some(protocol) = self.protocols.get(function) {
            if let Some(place) = protocol.outputs.iter().find(|p| p.index == index) {
                self.resources.push((name.into(), place.record, Mode::Own));
            }
        }
    }

    fn resource<'a>(&self, value: &'a Expr) -> Option<(&'a str, usize, Mode)> {
        if self.resources.is_empty() || self.ghost {
            return None;
        }
        let Expr::Record(k, values) = value else {
            return None;
        };
        let Expr::Name(first) = values.first()? else {
            return None;
        };
        let name = root(first);
        let (_, record, mode) = self.resources.iter().rev().find(|(n, _, _)| n == name)?;
        if record != k || *mode == Mode::Consume {
            return None;
        }
        let parts = self.parts(name, Shape::Record(*k));
        let whole = parts.len() == values.len()
            && parts
                .iter()
                .zip(values)
                .all(|((expected, _), expr)| matches!(expr,Expr::Name(n) if n==expected));
        whole.then_some((name, *k, *mode))
    }

    pub(super) fn plain_value(&self, value: &Expr) -> Check {
        if let Some((name, _, _)) = self.resource(value) {
            return Err(format!("cannot copy '{name}' into a plain struct"));
        }
        Ok(())
    }

    pub(super) fn argument_modes(&self, function: &str, args: &[Expr]) -> Check {
        if self.resources.is_empty() {
            return Ok(());
        }
        let protocol = self.protocols.get(function);
        for (i, arg) in args.iter().enumerate() {
            if !protocol.is_some_and(|p| p.inputs.iter().any(|place| place.index == i)) {
                self.plain_value(arg)?;
            }
        }
        Ok(())
    }

    pub(super) fn transfer(&mut self, name: &str, value: &Expr) -> Result<bool, String> {
        if let Some((old, k, mode)) = self.resource(value) {
            if mode == Mode::Borrow {
                return Err(format!("cannot move borrowed '{old}'"));
            }
            self.resources.push((name.into(), k, mode));
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn check_return(&self, index: usize, value: &Expr) -> Check {
        if self.resources.is_empty() {
            return Ok(());
        }
        let protocol = self
            .functions
            .last()
            .and_then(|f| self.protocols.get(&f.name));
        if !protocol.is_some_and(|p| p.outputs.iter().any(|place| place.index == index)) {
            self.plain_value(value)?;
        }
        Ok(())
    }

    pub(super) fn scalar_result(&self, at: usize) -> bool {
        let mut start = 0;
        self.answers
            .iter()
            .flat_map(|&s| self.result_fields(s))
            .any(|shape| {
                let found = at == start && matches!(shape, Shape::Scalar(_));
                start += self.shape_layout(shape).values;
                found
            })
    }

    pub(super) fn qualifier(&mut self) -> Option<Mode> {
        let mode = match self.token() {
            "own" => Mode::Own,
            "borrow" => Mode::Borrow,
            "consume" => Mode::Consume,
            _ => return None,
        };
        let next = self.tokens.get(self.pos + 1)?.1;
        if matches!(
            next,
            "," | ")" | "{" | ";" | "ensures" | "requires" | "with"
        ) || self.changes_at(self.pos + 1)
        {
            return None;
        }
        self.pos += 1;
        Some(mode)
    }

    pub(super) fn track_value(
        &self,
        protocol: &mut Protocol,
        mode: Mode,
        name: Option<&str>,
        before: &[Shape],
        shape: Shape,
    ) -> Result<(), String> {
        let Shape::Record(k) = shape else {
            return Err("ownership needs a named struct".into());
        };
        if self.records[k].title().starts_with('[') {
            return Err("ownership needs a named struct".into());
        }
        let fields = self.parts("", shape);
        if fields
            .iter()
            .any(|(_, w)| !matches!(w, Width::Word | Width::Bool | Width::Enum(_)))
        {
            return Err("an owned struct needs word, bool or enum fields".into());
        }
        let start = before.iter().map(|&s| self.shape_layout(s).values).sum();
        let slot = if name.is_none() {
            before.iter().map(|&s| self.shape_layout(s).words).sum()
        } else {
            start
        };
        let place = Place {
            index: before.len(),
            record: k,
            start,
            slot,
            fields: fields.into_iter().map(|p| p.0).collect(),
            mode,
            name: name.unwrap_or("").into(),
        };
        if name.is_some() {
            protocol.inputs.push(place);
        } else if mode == Mode::Own {
            protocol.outputs.push(place);
        } else {
            return Err("only 'own' can qualify a result".into());
        }
        Ok(())
    }

    pub(super) fn remember_protocol(&mut self, name: &str, mut protocol: Protocol, fails: bool) {
        if !protocol.inputs.is_empty() || !protocol.outputs.is_empty() {
            for place in &protocol.inputs {
                self.resources
                    .push((place.name.clone(), place.record, place.mode));
            }
            protocol.fails = fails;
            self.protocols.insert(name.to_owned(), protocol);
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Life {
    Held,
    Shared,
    Gone,
}

#[derive(Clone, Default)]
struct State<'a> {
    names: BTreeMap<String, (&'a Place, Life)>,
    views: BTreeMap<String, BTreeSet<String>>,
}

type Names = BTreeSet<String>;

fn root(name: &str) -> &str {
    name.split_once('.').map_or(name, |(base, _)| base)
}

impl<'a> State<'a> {
    fn bind(&mut self, name: &str, place: &'a Place, life: Life) -> Result<(), String> {
        if name.is_empty() || name == "_" {
            return Err("an owner must have a name".into());
        }
        if self.names.insert(name.into(), (place, life)).is_some() {
            return Err(format!("ownership of '{name}' is already tracked"));
        }
        Ok(())
    }

    fn held(&self) -> Names {
        self.names
            .iter()
            .filter(|(_, (_, state))| *state == Life::Held)
            .map(|(name, _)| name.clone())
            .collect()
    }

    fn finished(&self) -> Result<(), String> {
        if let Some(name) = self.held().first() {
            Err(format!("'{name}' is still owned at this exit"))
        } else {
            Ok(())
        }
    }

    fn take(&mut self, name: &str) -> Result<(), String> {
        let Some((_, life)) = self.names.get_mut(name) else {
            return Err(format!("'{name}' is not owned"));
        };
        match *life {
            Life::Gone => Err(format!("'{name}' was already moved")),
            Life::Shared => Err(format!("cannot move borrowed '{name}'")),
            Life::Held => {
                *life = Life::Gone;
                Ok(())
            }
        }
    }

    fn check(&self, name: &str) -> Result<(), String> {
        let key = root(name);
        if let Some((_, life)) = self.names.get(key) {
            match life {
                Life::Gone => return Err(format!("'{key}' was already moved")),
                Life::Held | Life::Shared => {}
            }
        }
        if let Some(owners) = self.views.get(name) {
            for owner in owners {
                if matches!(self.names.get(owner), Some((_, Life::Gone))) {
                    return Err(format!("a loan of '{owner}' outlives its owner"));
                }
            }
        }
        Ok(())
    }

    fn reads(&self, value: &Expr, loans: &mut Names) -> Result<(), String> {
        let mut names = Names::new();
        used(value, &mut names);
        for name in names {
            self.check(&name)?;
            if let Some(owners) = self.views.get(&name) {
                loans.extend(owners.iter().cloned());
            }
        }
        Ok(())
    }

    fn plain(&self, values: &[Expr]) -> Result<(), String> {
        for value in values {
            self.reads(value, &mut Names::new())?;
        }
        Ok(())
    }

    fn pass(&mut self, input: &[Place], args: &[Expr]) -> Result<Names, String> {
        let mut loans = Names::new();
        let mut moves = Names::new();
        let mut at = 0;
        for place in input {
            for arg in args
                .get(at..place.start)
                .ok_or("missing argument before an owner")?
            {
                self.reads(arg, &mut loans)?;
            }
            let name = place.value(args).ok_or("pass a whole owner by name")?;
            let Some((origin, life)) = self.names.get(name) else {
                return Err(format!("'{name}' is not owned"));
            };
            if origin.record != place.record {
                return Err(format!("cannot change the resource type of '{name}'"));
            }
            if *life == Life::Gone {
                return Err(format!("'{name}' was already moved"));
            }
            if place.mode == Mode::Borrow {
                loans.insert(name.into());
            } else if !moves.insert(name.to_owned()) {
                return Err(format!("cannot move '{name}' twice in a call"));
            }
            at = place.end();
        }
        for arg in args.get(at..).ok_or("missing argument of a call")? {
            self.reads(arg, &mut loans)?;
        }
        for name in moves {
            if loans.contains(&name) {
                return Err(format!("cannot move and borrow '{name}' in one call"));
            }
            self.take(&name)?;
        }
        Ok(loans)
    }

    fn bind_move(&mut self, new: &str, record: usize, values: &[Expr], mutable: bool) -> Check {
        if mutable {
            return Err("owners must have immutable bindings".into());
        }
        let Some(Expr::Name(name)) = values.first() else {
            return Err("move a whole owner by name".into());
        };
        let old = root(name);
        let Some(&(place, _)) = self.names.get(old) else {
            return Err(format!("'{old}' is not owned"));
        };
        if place.record != record {
            return Err(format!("cannot change the resource type of '{old}'"));
        }
        self.take(old)?;
        self.bind(new, place, Life::Held)
    }
}

fn used(x: &Expr, names: &mut Names) {
    match x {
        Expr::Name(name) | Expr::Length(name) => {
            names.insert(name.clone());
        }
        Expr::Num(_) | Expr::Variant(..) => {}
        Expr::Predicate(c) => {
            used(&c.0, names);
            used(&c.2, names);
        }
        Expr::At(name, a, _) | Expr::Matches(name, a, _) => {
            names.insert(name.clone());
            used(a, names);
        }
        Expr::Old(a) => used(a, names),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            for x in all {
                used(x, names);
            }
        }
        Expr::Slice(name, a, b) => {
            names.insert(name.clone());
            used(a, names);
            used(b, names);
        }
        Expr::Find(a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => {
            used(a, names);
            used(b, names);
        }
    }
}

struct Walk<'a> {
    protocols: &'a Protocols,
    forms: &'a super::Definitions<super::record::Form>,
    current: &'a Protocol,
}

type Check = Result<(), String>;

impl<'a> Walk<'a> {
    fn arguments(&self, state: &mut State<'a>, f: &str, args: &[Expr]) -> Result<Names, String> {
        let params = self.protocols.get(f).map_or(&[][..], |p| &p.inputs[..]);
        state.pass(params, args)
    }

    fn call(
        &self,
        state: &mut State<'a>,
        f: &str,
        args: &[Expr],
        bound: &[(String, bool)],
        tail: &[Line],
        turn: Option<&Names>,
    ) -> Result<usize, String> {
        let protocol = self.protocols.get(f);
        let loans = self.arguments(state, f, args)?;
        if !loans.is_empty() {
            for loan in self.forms.named(f).into_iter().flat_map(|form| &form.loans) {
                let lo = bound
                    .get(loan.slot)
                    .ok_or("missing start of a returned loan")?;
                state.views.insert(lo.0.clone(), loans.clone());
            }
        }
        let Some(p) = protocol.filter(|p| !p.outputs.is_empty()) else {
            return Ok(0);
        };
        let mut skip = 0;
        if p.fails {
            let last = bound.last().ok_or("missing error for an owned result")?;
            let Some(Line(
                _,
                Stmt::If(
                    Guard::Test(_, Condition(Expr::Name(flag), Cmp::Ne, Expr::Num(0))),
                    bad,
                    good,
                ),
            )) = tail.first()
            else {
                return Err(format!("check the error from '{f}' immediately or use '?'"));
            };
            if last.0 != *flag || flag == "_" || !good.is_empty() || !exits(bad) {
                return Err(format!("leave on error from '{f}' before using its owner"));
            }
            let mut failure = state.clone();
            for place in &p.outputs {
                let name = result_name(bound, place)?;
                failure.bind(name, place, Life::Gone)?;
            }
            self.block(&mut failure, bad, turn)?;
            skip = 1;
        }
        for place in &p.outputs {
            let name = result_name(bound, place)?;
            state.bind(name, place, Life::Held)?;
        }
        Ok(skip)
    }

    fn forward(&self, state: &mut State<'a>, name: &str, args: &[Expr]) -> Check {
        let p = self.protocols.get(name);
        let given = p.map_or(&[][..], |p| &p.outputs[..]);
        let positions = |places: &[Place]| places.iter().map(|p| p.start).collect::<Vec<_>>();
        if positions(given) != positions(&self.current.outputs)
            || !given.is_empty() && self.current.fails != p.is_some_and(|p| p.fails)
        {
            return Err("a tail call must preserve ownership of its results".into());
        }
        self.arguments(state, name, args)?;
        state.finished()
    }

    fn give(&self, state: &mut State<'a>, values: &[Expr]) -> Check {
        let mut at = 0;
        for place in &self.current.outputs {
            self.plain_results(
                state,
                values
                    .get(at..place.start)
                    .ok_or("missing result before an owner")?,
            )?;
            let value = place.value(values);
            if let Some(name) = value.filter(|name| state.names.contains_key(*name)) {
                if state.names[name].0.record != place.record {
                    return Err(format!("cannot change the resource type of '{name}'"));
                }
                if self.current.fails && !matches!(values.last(), Some(Expr::Num(0))) {
                    return Err(format!("return owner '{name}' only with error zero"));
                }
                state.take(name)?;
            } else {
                state.plain(
                    values
                        .get(place.start..place.end())
                        .ok_or("missing owned result")?,
                )?;
            }
            at = place.end();
        }
        self.plain_results(state, values.get(at..).ok_or("missing results")?)?;
        state.finished()
    }

    fn plain_results(&self, state: &State<'a>, values: &[Expr]) -> Check {
        for value in values {
            let mut owners = Names::new();
            state.reads(value, &mut owners)?;
            if matches!(value, Expr::Slice(..) | Expr::Name(_))
                && owners.iter().any(|name| {
                    state
                        .names
                        .get(name)
                        .is_none_or(|(place, _)| place.mode != Mode::Borrow)
                })
            {
                return Err("a returned loan needs a borrowed owner in the signature".into());
            }
        }
        Ok(())
    }

    fn guard(&self, state: &State<'a>, g: &Guard) -> Check {
        match g {
            Guard::Test(_, Condition(a, _, b)) => {
                state.plain(std::slice::from_ref(a))?;
                state.plain(std::slice::from_ref(b))
            }
            Guard::Not(t) => self.guard(state, t),
            Guard::And(a, b) | Guard::Or(a, b) => {
                self.guard(state, a)?;
                self.guard(state, b)
            }
            Guard::Do(pre, t) => {
                let mut inner = state.clone();
                self.block(&mut inner, pre, None)?;
                if inner.held() != state.held() {
                    return Err("a conditional call cannot transfer ownership".into());
                }
                self.guard(&inner, t)
            }
        }
    }

    fn branch(
        &self,
        state: &mut State<'a>,
        yes: &[Line],
        no: &[Line],
        turn: Option<&Names>,
    ) -> Check {
        let mut a = state.clone();
        let mut b = state.clone();
        self.block(&mut a, yes, turn)?;
        self.block(&mut b, no, turn)?;
        if !exits(yes) && !exits(no) {
            let first = a.held();
            let second = b.held();
            if let Some(name) = first.symmetric_difference(&second).next() {
                return Err(format!("branches disagree about ownership of '{name}'"));
            }
        }
        let next = if exits(yes) { b } else { a };
        for (name, (_, life)) in &mut state.names {
            *life = next.names[name].1;
        }
        Ok(())
    }

    fn repeat(&self, state: &State<'a>, lines: &[Line]) -> Check {
        let mut inner = state.clone();
        let owned = state.held();
        self.block(&mut inner, lines, Some(&owned))?;
        if !exits(lines) && owned != inner.held() {
            return Err("ownership changes across a loop iteration".into());
        }
        Ok(())
    }

    fn block(&self, state: &mut State<'a>, mut lines: &[Line], turn: Option<&Names>) -> Check {
        let entry = state.held();
        let falls = !exits(lines);
        while let Some((Line(line, stmt), rest)) = lines.split_first() {
            let mut skip = 0;
            let step = match stmt {
                Stmt::BindCall(dest, name, args, mutable) => {
                    skip = self.call(state, name, args, &[(dest.clone(), *mutable)], rest, turn)?;
                    Ok(())
                }
                Stmt::Unpack(names, name, args) => {
                    skip = self.call(state, name, args, names, rest, turn)?;
                    Ok(())
                }
                Stmt::Call(name, args) => self.forward(state, name, args),
                Stmt::Let(name, Expr::Record(k, values), mutable, _) => {
                    state.bind_move(name, *k, values, *mutable)
                }
                Stmt::Let(name, value, ..) => {
                    let mut owners = Names::new();
                    state.reads(value, &mut owners)?;
                    if matches!(value, Expr::Slice(..)) && !owners.is_empty() {
                        state.views.insert(name.clone(), owners);
                    }
                    Ok(())
                }
                Stmt::Set(name, value) => {
                    state.check(name)?;
                    state.plain(std::slice::from_ref(value))
                }
                Stmt::Write(name, i, value, _) => {
                    state.check(name)?;
                    state.plain(std::slice::from_ref(i))?;
                    state.plain(std::slice::from_ref(value))
                }
                Stmt::If(guard, yes, no) => {
                    self.guard(state, guard)?;
                    self.branch(state, yes, no, turn)
                }
                Stmt::Loop(body) => self.repeat(state, body),
                Stmt::For(_, a, b, body)
                | Stmt::While(
                    Pace::Test(Condition(a, _, b)) | Pace::Rank(Condition(a, _, b)),
                    body,
                ) => {
                    state.plain(std::slice::from_ref(a))?;
                    state.plain(std::slice::from_ref(b))?;
                    self.repeat(state, body)
                }
                Stmt::Break | Stmt::Continue => {
                    if turn != Some(&state.held()) {
                        return Err("ownership changes on a loop exit".into());
                    }
                    Ok(())
                }
                Stmt::Give(values) => self.give(state, values),
                Stmt::Return(value) => self.give(state, std::slice::from_ref(value)),
                Stmt::Inline(_) => Err("cannot check ownership after inlining".into()),
                Stmt::Snapshot(..)
                | Stmt::Assert(_)
                | Stmt::State(_)
                | Stmt::Invariant(_)
                | Stmt::Per(_)
                | Stmt::Level(_)
                | Stmt::Apply(..) => Ok(()),
            };
            step.map_err(|e| format!("at line {line}, {e}"))?;
            lines = &rest[skip..];
        }
        if falls {
            let live = state.held();
            if let Some(name) = live.difference(&entry).next() {
                return Err(format!("'{name}' remains owned at the end of its block"));
            }
        }
        Ok(())
    }
}

fn result_name<'a>(bound: &'a [(String, bool)], place: &Place) -> Result<&'a str, String> {
    let fields = bound
        .get(place.slot..place.slot + place.fields.len())
        .ok_or("missing owned result")?;
    if fields.iter().any(|(_, mutable)| *mutable) {
        return Err("owners must have immutable bindings".into());
    }
    place
        .base(fields.iter().map(|(n, _)| n.as_str()))
        .ok_or_else(|| "bind each owned result by name".into())
}

impl Parser<'_> {
    fn lower_transfers(&self, body: &mut Vec<Line>) {
        let mut at = 0;
        while at < body.len() {
            let Line(line, stmt) = &mut body[at];
            match stmt {
                Stmt::Let(name, Expr::Record(k, values), ..) => {
                    let line = *line;
                    let parts = self.parts(name, Shape::Record(*k));
                    let count = parts.len();
                    let bindings = parts
                        .into_iter()
                        .zip(std::mem::take(values))
                        .map(|((n, w), v)| Line(line, Stmt::Let(n, v, false, Some(w))));
                    body.splice(at..=at, bindings);
                    at += count;
                    continue;
                }
                Stmt::If(_, a, b) => {
                    self.lower_transfers(a);
                    self.lower_transfers(b);
                }
                Stmt::Loop(lines) | Stmt::For(_, _, _, lines) | Stmt::While(_, lines) => {
                    self.lower_transfers(lines);
                }
                _ => {}
            }
            at += 1;
        }
    }

    pub(super) fn check_ownership(&self, name: &str, body: &mut Vec<Line>) -> Check {
        if self.protocols.is_empty() {
            return Ok(());
        }
        let plain = Protocol::default();
        let current = self.protocols.get(name).unwrap_or(&plain);
        let walk = Walk {
            protocols: &self.protocols,
            forms: &self.functions,
            current,
        };
        let mut state = State::default();
        for place in &current.inputs {
            let life = if place.mode == Mode::Own {
                Life::Held
            } else {
                Life::Shared
            };
            state.bind(&place.name, place, life)?;
        }
        walk.block(&mut state, body, None)?;
        if !exits(body) {
            state.finished()?;
        }
        self.lower_transfers(body);
        Ok(())
    }
}
