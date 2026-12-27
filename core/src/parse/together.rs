use super::apart::{mentions, reads, Pieces, Use, Value};
use super::record::{form, Form, Shape};
use super::strip::{over, Bounds, Strip};
use super::{Claim, Condition, Expr, Function, Guard, Line, Parser, Stmt};
use crate::model::{Access, Cmp, Signature, Size, Unit, Width};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Team {
    pub piece: String,
    pub part: String,
    pub stack: u64,
    pub compared: bool,
    pub strips: Vec<Strip>,
}

pub const ROOM: &str = "#room";
pub const COUNT: &str = "#count";
pub const TARGET: &str = "#target";
const TURN: &str = "#turn";
const MOST: u64 = 65536;
use crate::SLOW;

#[derive(Default)]
struct Compared {
    uses: Vec<(Use, bool)>,
    pairs: Vec<(usize, usize)>,
    bounds: Vec<Bounds>,
}

const BEFORE: &str = "compute the arguments of a part before the block";

#[derive(Clone, Copy)]
enum Kind {
    Slice(Access, Unit),
    Number(Width),
}

fn swap(e: &mut Expr, target: &str, length: &str) {
    match e {
        Expr::Length(name) if name == target => *e = Expr::Name(length.into()),
        Expr::At(_, a, _) => swap(a, target, length),
        Expr::Predicate(c) => {
            swap(&mut c.0, target, length);
            swap(&mut c.2, target, length);
        }
        Expr::Slice(_, a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => {
            swap(a, target, length);
            swap(b, target, length);
        }
        _ => {}
    }
}

fn swap_lines(lines: &mut [Line], target: &str, length: &str) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Let(_, e, ..) | Stmt::Set(_, e) => swap(e, target, length),
            Stmt::If(Guard::Test(_, c), yes, no) => {
                swap(&mut c.0, target, length);
                swap(&mut c.2, target, length);
                swap_lines(yes, target, length);
                swap_lines(no, target, length);
            }
            _ => {}
        }
    }
}

fn typed(c: &Condition, name: &str) -> Option<Width> {
    match c {
        Condition(Expr::Name(own), _, Expr::Variant(width, _))
        | Condition(Expr::Variant(width, _), _, Expr::Name(own))
            if own == name =>
        {
            Some(*width)
        }
        _ => None,
    }
}

const OWN: &str = "#own";

fn about(
    claims: &mut [(usize, Claim)],
    target: Option<&str>,
    var: &str,
    length: &str,
    all: &mut Vec<(String, bool)>,
) -> Result<(), (usize, String)> {
    for (line, claim) in claims {
        let Some(target) = target else {
            let text = "'ensures' of together needs parts that give a number to x[i]";
            return Err((*line, text.into()));
        };
        let mut wrong = None;
        claim.each(&mut |e| match e {
            Expr::At(own, at, super::Part::Element)
                if own == target && matches!(&**at, Expr::Name(i) if i == var) =>
            {
                *e = Expr::Name(OWN.into());
            }
            Expr::Length(own) if own == target => {
                all.push((target.into(), true));
                *e = Expr::Name(length.into());
            }
            Expr::At(own, ..) | Expr::Matches(own, ..) | Expr::Slice(own, ..) if own == target => {
                wrong = Some("speaks only about the element that its part gives");
            }
            Expr::Name(own) if own == target => {
                wrong = Some("speaks only about the element that its part gives");
            }
            Expr::Old(_) => wrong = Some("cannot use 'old' yet"),
            Expr::At(own, ..)
            | Expr::Matches(own, ..)
            | Expr::Slice(own, ..)
            | Expr::Length(own) => {
                all.push((own.clone(), true));
            }
            Expr::Name(own) => all.push((own.clone(), false)),
            _ => {}
        });
        if let Some(reason) = wrong {
            return Err((*line, format!("'ensures' of together {reason}")));
        }
    }
    all.retain(|(name, _)| name != OWN && name != length);
    Ok(())
}

fn named(claims: &[(usize, Claim)], own: &Expr) -> Vec<(usize, Claim)> {
    let mut all = claims.to_vec();
    for (_, claim) in &mut all {
        claim.each(&mut |e| {
            if matches!(e, Expr::Name(name) if name == OWN) {
                *e = own.clone();
            }
        });
    }
    all
}

fn walk(e: &Expr, out: &mut Vec<(String, bool)>) {
    match e {
        Expr::Name(name) => out.push((name.clone(), false)),
        Expr::Length(name) => out.push((name.clone(), true)),
        Expr::At(name, a, _) => {
            out.push((name.clone(), true));
            walk(a, out);
        }
        Expr::Predicate(c) => {
            walk(&c.0, out);
            walk(&c.2, out);
        }
        Expr::Slice(name, a, b) => {
            out.push((name.clone(), true));
            walk(a, out);
            walk(b, out);
        }
        Expr::Plus(a, b) | Expr::Times(a, b) | Expr::Minus(a, b) | Expr::Binary(_, a, b) => {
            walk(a, out);
            walk(b, out);
        }
        _ => {}
    }
}

impl Parser<'_> {
    pub(super) fn crew(&mut self) -> Option<Unit> {
        let own = self.token() == "Threads" && self.record("Threads").is_none();
        own.then(|| self.pos += 1)?;
        Some(Unit::of(Size::Double))
    }

    pub(super) fn together(&mut self, line: usize, out: &mut Vec<Line>) -> Result<(), String> {
        let threads = self.crew.clone();
        let threads = threads.ok_or("together needs a parameter of the type '&mut Threads'")?;
        self.expect("together")?;
        let (var, low, high) = self.range()?;
        if !matches!(low, Expr::Num(0)) {
            return Err("the parts of together count from 0".into());
        }
        self.flush(out);
        let count = Expr::Name(self.hidden());
        let Expr::Name(own) = &count else {
            unreachable!()
        };
        let bound = match reads(&high, &mut Vec::new()) {
            true => high.clone(),
            false => count.clone(),
        };
        self.searches
            .expand(line, Stmt::Let(own.clone(), high, false, None), out)?;
        let tested = self.eat("apart");
        let mut claims = self.each_turn()?;
        self.expect("{")?;
        let scope = self.types.len();
        self.declare(&var, Shape::Scalar(Width::Word))?;
        let mut before = Vec::new();
        let mut values = BTreeMap::new();
        while self.eat("let") {
            let known = values.len();
            let own = self.ident()?;
            self.expect("=")?;
            let start = self.pos;
            let value = self.symbolic()?;
            self.pos = start;
            let chosen = match self.chosen(line, &mut before)? {
                Some(value) => value,
                None => self.expr(0)?,
            };
            if !self.pending.is_empty() {
                return Err(BEFORE.into());
            }
            self.expect(";")?;
            self.declare(&own, Shape::Scalar(Width::Word))?;
            before.push(Line(line, Stmt::Let(own.clone(), chosen, false, None)));
            values.insert(own.clone(), value);
            let used = |v: &Value| v.all().into_iter().any(|e| mentions(e, &own));
            if own == var || values.len() != known + 1 || values.values().any(used) {
                return Err(format!("the name '{own}' is used in the block already"));
            }
        }
        let pieces = Pieces::new(&var, bound.clone(), values);
        let target = match self.follows("(") {
            true => None,
            false => {
                let place = self.plain(0)?;
                self.expect("=")?;
                Some(place)
            }
        };
        let name = self.ident()?;
        let args = self.passed(&name)?;
        for token in [";", "}", "stack"] {
            self.expect(token)?;
        }
        let stack = self.fixed()?;
        self.expect(";")?;
        if stack == 0 || stack % 16 != 0 || stack > MOST {
            return Err("the stack of a part is a multiple of 16 bytes up to 65536".into());
        }
        let part = form(&self.functions, &name)
            .filter(|_| self.functions.last().is_some_and(|f| f.name != name));
        let part = part
            .ok_or("a part of together is a call of a private function")?
            .clone();
        let open = self.fits(&part, &args, target.as_ref(), &pieces, (&threads, tested))?;
        let compared = !open.uses.is_empty();
        let mut bounds = open.bounds.clone();
        let few = match compared {
            false => None,
            true => Some(self.neighbours(line, (&var, &count), &before, open, &threads, out)),
        };
        let room = Expr::Name(threads);
        let place = match &target {
            Some(Expr::At(name, index, _)) => Some((name.clone(), (**index).clone())),
            _ => None,
        };
        let mut args = args;
        let length = format!("{COUNT}.len");
        let mut all = Vec::new();
        let direct = place.as_ref().filter(|(own, index)| {
            let slices = args.iter().filter_map(|e| match e {
                Expr::Slice(name, ..) | Expr::Name(name) => Some(name),
                _ => None,
            });
            matches!(index, Expr::Name(name) if *name == var)
                && !slices.into_iter().any(|n| n == own)
        });
        let direct = direct.map(|(own, _)| own.clone());
        let mut measured = false;
        for e in pieces.values.values().flat_map(Value::all).chain(&args) {
            walk(e, &mut all);
        }
        about(&mut claims, direct.as_deref(), &var, &length, &mut all)
            .map_err(|(line, text)| self.about(line, &text))?;
        if let Some(own) = &direct {
            measured = all.iter().any(|(name, _)| name == own);
            all.retain(|(name, _)| name != own);
            swap_lines(&mut before, own, &length);
            args.iter_mut().for_each(|e| swap(e, own, &length));
            for own_bounds in &mut bounds {
                own_bounds.each(|e| swap(e, own, &length));
            }
        } else if let Some((own, index)) = &place {
            all.push((own.clone(), true));
            walk(index, &mut all);
        }
        let kinds = self.captured(&all, &pieces, &part, &args, place.as_ref())?;
        let mut kinds = kinds.into_iter().collect::<Vec<_>>();
        if measured {
            kinds.push((length.clone(), Kind::Number(Width::Word)));
        }
        let call = self.piece(
            line,
            &part,
            args,
            target.filter(|_| direct.is_none()),
            direct.is_some(),
        )?;
        before.extend(call);
        let results = match &direct {
            Some(_) => match part.results[..] {
                [Shape::Scalar(width)] => width,
                _ => unreachable!("one number"),
            },
            None => Width::Word,
        };
        let piece = format!("{name}#piece{}", self.pos);
        let team = format!("{name}#team{}", self.pos);
        let mut own = Signature::default();
        own.add_scalar(var.clone(), Width::Word);
        fill(&mut own, &kinds);
        let mut bound = bound;
        if let Some(target) = &direct {
            swap(&mut bound, target, &length);
        }
        let inside = |parts: &[&Expr]| {
            let mut named = Vec::new();
            parts.iter().for_each(|e| walk(e, &mut named));
            named.iter().all(|(n, _)| kinds.iter().any(|k| k.0 == *n))
        };
        let known = inside(&[&bound]);
        let mut facts = self.facts.clone();
        for (_, fact) in &mut facts {
            if let Some(target) = &direct {
                swap(&mut fact.goal.0, target, &length);
                swap(&mut fact.goal.2, target, &length);
            }
        }
        facts.retain(|(_, f)| {
            let Condition(a, _, b) = &f.goal;
            let mut seen = Vec::new();
            let still = reads(a, &mut seen) && reads(b, &mut seen) && seen.is_empty();
            f.range.is_none() && f.guards.is_empty() && still && inside(&[a, b])
        });
        let below = |name: &str, order: Cmp, top: Expr| {
            let goal = Condition(Expr::Name(name.into()), order, top);
            let (range, guards) = (None, Vec::new());
            (
                line,
                Claim {
                    range,
                    guards,
                    goal,
                },
            )
        };
        let mut made = function(piece.clone(), own, results, before);
        made.line = line;
        made.ensures = named(&claims, &Expr::Name("result".into()));
        for b in &bounds {
            made.requires
                .extend(b.inside().into_iter().map(|c| (line, c)));
        }
        if known {
            made.requires.push(below(&var, Cmp::Lt, bound.clone()));
        }
        made.requires.extend(facts.iter().cloned());
        self.teams.push(made);
        let mut own = Signature::default();
        own.add_buffer(ROOM.into(), Access::Write, Unit::of(Size::Double));
        own.enlist(ROOM);
        fill(&mut own, &kinds);
        let mut given = vec![room];
        let real = kinds
            .iter()
            .map(|(name, _)| match (&direct, *name == length) {
                (Some(target), true) => Expr::Length(target.clone()),
                _ => Expr::Name(name.clone()),
            });
        let real = real.collect::<Vec<_>>();
        given.extend(real.iter().cloned());
        let alone = few.map(|few| {
            let one = self.hidden();
            let args = [vec![Expr::Name(var.clone())], real].concat();
            let call = Stmt::BindCall(one.clone(), piece.clone(), args, false);
            let mut each = vec![Line(line, call)];
            if let Some(target) = &direct {
                let to = Expr::Name(var.clone());
                let part = super::Part::Element;
                let write = Stmt::Write(target.clone(), to, Expr::Name(one), part);
                each.push(Line(line, write));
            }
            let each = Stmt::For(var.clone(), Expr::Num(0), count.clone(), each);
            let some = Condition(Expr::Num(0), Cmp::Lt, Expr::Name(few));
            (Guard::Test(line, some), vec![Line(line, each)])
        });
        let mut passed = vec![Expr::Name(TURN.into())];
        passed.extend(kinds.iter().map(|(name, _)| Expr::Name(name.clone())));
        let mut body = vec![Line(
            line,
            Stmt::BindCall("#one".into(), piece.clone(), passed, false),
        )];
        if let Some(target) = &direct {
            let Some(Shape::Slice(unit)) = self.typed(target) else {
                return Err(format!("unknown slice '{target}'"));
            };
            own.add_buffer(TARGET.into(), Access::Write, unit);
            given.push(Expr::Name(target.clone()));
            let to = Expr::Name(TURN.into());
            let write = Stmt::Write(
                TARGET.into(),
                to,
                Expr::Name("#one".into()),
                super::Part::Element,
            );
            body.push(Line(line, write));
        }
        own.add_scalar(COUNT.into(), Width::Word);
        given.push(count);
        if own.slots() > crate::model::INPUTS {
            return Err("a block of threads uses too many slices and numbers of its function, at most 20 words with its own".into());
        }
        let to = Expr::Name(COUNT.into());
        let other = self.hidden();
        let one = Expr::At(
            TARGET.into(),
            Box::new(Expr::Name(other.clone())),
            super::Part::Element,
        );
        let shown = named(&claims, &one);
        let turns = |high: &Expr| {
            let all = shown.iter().map(|(line, claim)| {
                (*line, claim.turns(&var, &other, Expr::Num(0), high.clone()))
            });
            all.collect::<Vec<_>>()
        };
        let ensures = turns(&to);
        if !claims.is_empty() {
            let kept = turns(&Expr::Name(TURN.into()));
            body.insert(0, Line(line, Stmt::Invariant(kept)));
        }
        let body = vec![
            Line(line, Stmt::For(TURN.into(), Expr::Num(0), to, body)),
            Line(line, Stmt::Return(Expr::Num(0))),
        ];
        let mut made = function(team.clone(), own, Width::Word, body);
        made.line = line;
        made.ensures = ensures;
        let mut strips = Vec::new();
        for b in &bounds {
            let own = strips.iter().map(|s: &Strip| (s.lows + 1) * s.highs).sum();
            strips.push(b.strip(made.requires.len(), own));
            let (names, high) = ((&*var, &*other), Expr::Name(COUNT.into()));
            let all = over(line, b.inside(), names, (0, high.clone()), None);
            made.requires.extend(all);
            let all = over(line, b.follow(&var), names, (1, high), None);
            made.requires.extend(all);
        }
        if known {
            made.requires.push(below(COUNT, Cmp::Le, bound));
        }
        if direct.is_some() {
            let all = Expr::Length(TARGET.into());
            made.requires.push(below(COUNT, Cmp::Le, all));
        }
        made.requires.extend(facts);
        made.team = Some(Team {
            piece,
            part: name,
            stack,
            compared,
            strips,
        });
        self.teams.push(made);
        let call = Stmt::BindCall(self.hidden(), team, given, false);
        let call = vec![Line(line, call)];
        match alone {
            Some((test, each)) => out.push(Line(line, Stmt::If(test, call, each))),
            None => out.extend(call),
        }
        self.types.truncate(scope);
        Ok(())
    }

    fn piece(
        &mut self,
        line: usize,
        part: &Form,
        args: Vec<Expr>,
        target: Option<Expr>,
        stored: bool,
    ) -> Result<Vec<Line>, String> {
        let shapes = part.results.iter().map(|&s| self.parts("", s).len());
        let found = (0..shapes.sum::<usize>()).map(|_| self.hidden());
        let found = found.collect::<Vec<_>>();
        let name = part.name.clone();
        let mut out = vec![Line(
            line,
            match &found[..] {
                [one] => Stmt::BindCall(one.clone(), name, args, false),
                all => Stmt::Unpack(all.iter().map(|n| (n.clone(), false)).collect(), name, args),
            },
        )];
        let answer = match target {
            Some(place) => {
                self.assign(line, place, Expr::Name(found[0].clone()), &mut out)?;
                Expr::Num(0)
            }
            None if stored => Expr::Name(found[0].clone()),
            None => Expr::Num(0),
        };
        out.push(Line(line, Stmt::Return(answer)));
        Ok(out)
    }

    fn captured(
        &self,
        all: &[(String, bool)],
        pieces: &Pieces,
        part: &Form,
        args: &[Expr],
        place: Option<&(String, Expr)>,
    ) -> Result<Vec<(String, Kind)>, String> {
        let mut out = Vec::<(String, Kind)>::new();
        let mut slices = BTreeMap::new();
        let mut numbers = BTreeMap::new();
        let mut at = 0;
        for (k, &shape) in part.params.iter().enumerate() {
            let widths = self.parts("", shape);
            match (shape, &args[at]) {
                (Shape::Slice(_), Expr::Name(name) | Expr::Slice(name, ..)) => {
                    *slices.entry(name.clone()).or_insert(false) |= part.access[k];
                    at += 1;
                }
                (Shape::Slice(_), _) => at += 1,
                _ => {
                    for (own, (_, width)) in args[at..].iter().zip(&widths) {
                        if let Expr::Name(name) = own {
                            numbers.insert(name.clone(), *width);
                        }
                    }
                    at += widths.len();
                }
            }
        }
        if let Some((name, _)) = place {
            slices.insert(name.clone(), true);
        }
        for (name, slice) in all {
            let known = *name == pieces.var || pieces.values.contains_key(name);
            let known =
                known || self.known_table(name).is_some() || out.iter().any(|x| x.0 == *name);
            if known {
                continue;
            }
            let shape = self.typed(name);
            let kind = match shape {
                Some(Shape::Slice(unit)) => {
                    let writes = slices.get(name) == Some(&true);
                    let access = if writes { Access::Write } else { Access::Read };
                    Kind::Slice(access, unit)
                }
                _ if *slice => return Err(format!("unknown slice '{name}'")),
                Some(Shape::Scalar(width)) if width != Width::Word => Kind::Number(width),
                _ => {
                    let tests = pieces.values.values().filter_map(|v| match v {
                        Value::Choice(c, ..) => typed(c, name),
                        Value::Plain(_) => None,
                    });
                    let width = tests.chain(numbers.get(name).copied()).next();
                    let odd = |w: &Width| matches!(w, Width::Bool | Width::Enum(_));
                    Kind::Number(width.filter(odd).unwrap_or(Width::Word))
                }
            };
            out.push((name.clone(), kind));
        }
        Ok(out)
    }

    fn fits(
        &self,
        part: &Form,
        args: &[Expr],
        target: Option<&Expr>,
        pieces: &Pieces,
        (threads, tested): (&str, bool),
    ) -> Result<Compared, String> {
        if !self.pending.is_empty() {
            return Err(BEFORE.into());
        }
        if part.effects || part.outside {
            return Err(format!(
                "a part cannot act on the system, '{}' does",
                part.name
            ));
        }
        if part.crew.is_some() {
            return Err(format!("'{}' cannot be a part of together", part.name));
        }
        let (mut uses, mut read) = (Vec::new(), Vec::new());
        for value in pieces.values.values() {
            if !value.all().into_iter().all(|e| reads(e, &mut read)) {
                return Err(BEFORE.into());
            }
        }
        let mut at = 0;
        for (k, &shape) in part.params.iter().enumerate() {
            let Shape::Slice(_) = shape else {
                let own = &args[at..at + self.parts("", shape).len()];
                if !own.iter().all(|e| reads(e, &mut read)) {
                    return Err(BEFORE.into());
                }
                at += own.len();
                continue;
            };
            let (name, span) = match &args[at] {
                Expr::Name(name) => (name.clone(), None),
                Expr::Slice(name, low, high) if reads(low, &mut read) && reads(high, &mut read) => {
                    let span = ((**low).clone(), (**high).clone());
                    (name.clone(), Some(span))
                }
                _ => return Err(BEFORE.into()),
            };
            if name == threads {
                return Err("a part cannot use the room of the threads".into());
            }
            let writes = part.access[k];
            uses.push(Use { name, span, writes });
            at += 1;
        }
        if let Some(place) = target {
            let scalar = matches!(part.results[..], [Shape::Scalar(_)]);
            let (Expr::At(name, index, super::Part::Element), true) = (place, scalar) else {
                return Err(
                    "a part gives its result to one element of a slice, such as x[i]".into(),
                );
            };
            if !reads(index, &mut read) {
                return Err(BEFORE.into());
            }
            let after = Expr::Plus(index.clone(), Box::new(Expr::Num(1)));
            uses.push(Use {
                name: name.clone(),
                span: Some(((**index).clone(), after)),
                writes: true,
            });
        }
        let tests = pieces.separate(&uses, &read, tested)?;
        let place = |k: usize| tests.pieces.iter().position(|&j| j == k);
        let pairs = tests.pairs.iter();
        let pairs = pairs.filter_map(|&(a, b)| Some((place(a)?, place(b)?)));
        let used = |&k: &usize| (tests.uses[k].clone(), tests.uses[k].writes);
        let mut bounds = Vec::new();
        for own in uses.iter().take(uses.len() - usize::from(target.is_some())) {
            if let (true, Some(span)) = (own.writes, &own.span) {
                let alone = uses.iter().filter(|u| u.name == own.name).count() == 1;
                bounds.extend(Bounds::new(&own.name, alone, span, &pieces.values));
            }
        }
        Ok(Compared {
            uses: tests.pieces.iter().map(used).collect(),
            pairs: pairs.collect(),
            bounds,
        })
    }

    fn neighbours(
        &mut self,
        line: usize,
        (var, count): (&str, &Expr),
        before: &[Line],
        open: Compared,
        threads: &str,
        out: &mut Vec<Line>,
    ) -> String {
        let room = self.hidden();
        let name = |x: &String| Expr::Name(x.clone());
        let put = |x: &String, e: Expr| Line(line, Stmt::Set(x.clone(), e));
        let make =
            |x: &String, e: Expr, again: bool| Line(line, Stmt::Let(x.clone(), e, again, None));
        let when = |a: Expr, op: Cmp, b: Expr, then: Vec<Line>| {
            let test = Guard::Test(line, Condition(a, op, b));
            Line(line, Stmt::If(test, then, Vec::new()))
        };
        let length = Expr::Length(threads.into());
        out.push(make(&room, length.clone(), true));
        let stop = || vec![put(&room, Expr::Num(0))];
        let mut body = before.to_vec();
        let mut spans = Vec::new();
        let mut kept = Vec::new();
        for (own, rises) in open.uses {
            let Some((low, high)) = own.span else {
                continue;
            };
            let [least, most, from, to] = [(); 4].map(|()| self.hidden());
            out.push(make(&least, Expr::Num(u64::MAX), true));
            out.push(make(&most, Expr::Num(0), true));
            body.push(make(&from, low, false));
            body.push(make(&to, high, false));
            if rises {
                body.push(when(name(&from), Cmp::Lt, name(&most), stop()));
            }
            let bounds = open.bounds.iter().find(|b| b.alone && b.slice == own.name);
            if let Some(all) = bounds.filter(|_| rises) {
                let other = self.hidden();
                let names = (var, &*other);
                let now = Expr::Name(var.into());
                let some = Condition(Expr::Num(0), Cmp::Lt, name(&room));
                let mut more = |claims, low| {
                    kept.extend(over(line, claims, names, (low, now.clone()), Some(&some)));
                };
                more(all.inside(), 0);
                more(all.follow(var), 1);
                more(all.below(&most), 0);
            }
            body.push(when(name(&to), Cmp::Lt, name(&from), stop()));
            body.push(when(Expr::Length(own.name), Cmp::Lt, name(&to), stop()));
            let lower = vec![put(&least, name(&from))];
            body.push(when(name(&from), Cmp::Lt, name(&least), lower));
            let higher = vec![put(&most, name(&to))];
            body.push(when(name(&most), Cmp::Lt, name(&to), higher));
            spans.push((least, most));
        }
        body.insert(0, Line(line, Stmt::Invariant(kept)));
        let each = Stmt::For(var.to_string(), Expr::Num(0), count.clone(), body);
        out.push(Line(line, each));
        for (a, b) in open.pairs {
            let ((low, high), (from, to)) = (&spans[a], &spans[b]);
            let inner = when(name(from), Cmp::Lt, name(high), stop());
            out.push(when(name(low), Cmp::Lt, name(to), vec![inner]));
        }
        let at = Box::new(Expr::Num(SLOW));
        let known = Expr::At(threads.into(), at, super::Part::Element);
        let more = Expr::Binary(super::Op::Add, Box::new(known), Box::new(Expr::Num(1)));
        let note = Stmt::Write(threads.into(), Expr::Num(SLOW), more, super::Part::Element);
        let note = when(Expr::Num(SLOW), Cmp::Lt, length, vec![Line(line, note)]);
        out.push(when(name(&room), Cmp::Eq, Expr::Num(0), vec![note]));
        room
    }

    fn symbolic(&mut self) -> Result<Value, String> {
        let choice = self.token() == "choose" && self.follows("(");
        if !choice || form(&self.functions, "choose").is_some() {
            return self.expr(0).map(Value::Plain);
        }
        self.pos += 2;
        let Guard::Test(_, test) = self.test()? else {
            return Err("choose takes one comparison of numbers".into());
        };
        self.expect(",")?;
        let first = self.expr(0)?;
        self.expect(",")?;
        let second = self.expr(0)?;
        self.expect(")")?;
        Ok(Value::Choice(test, first, second))
    }

    pub(super) fn guarded(&self, body: std::ops::Range<usize>) -> Result<(), String> {
        let Some(own) = &self.crew else {
            return Ok(());
        };
        let word = |at: usize| self.tokens[at].1;
        for at in body.filter(|&at| word(at) == own && word(at - 1) != ".") {
            if !matches!(word(at - 1), "(" | ",") || !matches!(word(at + 1), ")" | ",") {
                let line = self.tokens[at].0;
                return Err(format!(
                    "line {line}: only together reads and writes '{own}'"
                ));
            }
        }
        Ok(())
    }

    pub(super) fn handed(&self, form: Option<&Form>, args: &[Expr]) -> Result<(), String> {
        let wanted = form.and_then(|f| f.crew);
        let own = |e: &Expr| matches!(e, Expr::Name(n) if self.crew.as_ref() == Some(n));
        let found = args.iter().position(own);
        if wanted != found || args.iter().filter(|e| own(e)).count() > 1 {
            return Err("the room of the threads goes only to a parameter '&mut Threads'".into());
        }
        Ok(())
    }

    pub(super) fn recruit(&mut self, helpers: &mut Vec<Function>) {
        for mut made in std::mem::take(&mut self.teams) {
            made.enums.clone_from(&self.enums);
            made.specs = self.specs.to_vec();
            made.lemmas = self.lemmas.to_vec();
            made.fields = self.fields.clone().into();
            made.cells = self.cells();
            made.furnish(&self.tables, &self.functions);
            let at = self.functions.len() - 1;
            self.functions.insert(
                at,
                Form {
                    name: made.name.clone(),
                    params: Vec::new(),
                    groups: Vec::new(),
                    results: Vec::new(),
                    tables: made.tables.iter().map(|t| t.name.clone()).collect(),
                    writes: true,
                    effects: false,
                    outside: false,
                    fails: false,
                    crew: Some(0),
                    loans: Vec::new(),
                    access: Vec::new(),
                },
            );
            helpers.push(made);
        }
    }
}

fn fill(signature: &mut Signature, kinds: &[(String, Kind)]) {
    for (name, kind) in kinds {
        match *kind {
            Kind::Slice(access, unit) => signature.add_buffer(name.clone(), access, unit),
            Kind::Number(width) => signature.add_scalar(name.clone(), width),
        }
    }
}

fn function(name: String, signature: Signature, result: Width, body: Vec<Line>) -> Function {
    Function {
        line: 1,
        enums: Vec::new(),
        specs: Vec::new(),
        lemmas: Vec::new(),
        result,
        others: Vec::new(),
        name,
        signature,
        effects: false,
        inline: false,
        system: None,
        team: None,
        pages: Vec::new(),
        decreases: None,
        locals: Vec::new(),
        fields: Arc::default(),
        cells: Arc::default(),
        requires: Vec::new(),
        example: Vec::new(),
        ensures: Vec::new(),
        releases: Vec::new(),
        body,
        helpers: Vec::new(),
        tables: Vec::new(),
        interface: String::new(),
        reduction: None,
    }
}
