use super::facts::Licence;
use crate::model::{Cmp, Width};
use crate::parse::{Claim, Condition, Expr, Function, Guard, Line, Op, Stmt};
use std::collections::{BTreeMap, BTreeSet};

const PARTS: usize = 12;

type Pick = (String, Option<Expr>, Option<Expr>);

pub(super) fn wanted() -> bool {
    super::adopt::given().is_none() && crate::switch::on("PEL_PLAIN") && Licence::Vectors.open()
}

fn parts(e: &Expr) -> usize {
    match e {
        Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) => 1,
        Expr::Binary(_, a, b) | Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => {
            1 + parts(a) + parts(b)
        }
        _ => PARTS,
    }
}

fn tested(guard: &Guard) -> usize {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => parts(a) + parts(b),
        Guard::And(a, b) | Guard::Or(a, b) => tested(a) + tested(b),
        Guard::Not(a) => tested(a),
        Guard::Do(..) => PARTS,
    }
}

fn weight(lines: &[Line]) -> usize {
    let each = lines.iter().map(|Line(_, stmt)| match stmt {
        Stmt::Let(_, e, ..) | Stmt::Set(_, e) | Stmt::Return(e) => parts(e),
        Stmt::If(guard, a, b) => tested(guard) + weight(a) + weight(b),
        Stmt::Assert(_) | Stmt::Level(_) => 0,
        _ => PARTS + 1,
    });
    each.sum()
}

pub(super) fn tiny(f: &Function) -> bool {
    let bare = f.system.is_none() && !f.effects && f.team.is_none() && f.decreases.is_none();
    let still = !f.signature.has_writes() && f.locals.is_empty() && f.others.is_empty();
    bare && still && weight(&f.body) <= PARTS
}

fn quiet(e: &Expr) -> bool {
    let leaf = |e: &Expr| matches!(e, Expr::Num(_) | Expr::Variant(..) | Expr::Name(_));
    match e {
        Expr::Plus(a, b) => leaf(a) && matches!(**b, Expr::Num(_)),
        Expr::Binary(Op::And | Op::Or | Op::Xor, a, b) => leaf(a) && leaf(b),
        e => leaf(e),
    }
}

fn named(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Name(name) => {
            out.insert(name.clone());
        }
        Expr::Binary(_, a, b) | Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => {
            named(a, out);
            named(b, out);
        }
        Expr::At(_, a, _) => named(a, out),
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => {}
        _ => {
            out.insert(String::new());
        }
    }
}

fn flags(Condition(a, _, b): &Condition, yes: &[Line], no: &[Line]) -> bool {
    let steady = |e: &Expr| matches!(e, Expr::Num(_) | Expr::Variant(..));
    let marks = |line: &Line| matches!(&line.1, Stmt::Set(_, e) if steady(e));
    let reads = matches!((a, b), (Expr::At(..), x) | (x, Expr::At(..)) if steady(x));
    reads && no.is_empty() && yes.iter().all(marks)
}

fn picks(Condition(a, _, b): &Condition, yes: &[Line], no: &[Line]) -> Option<Vec<Pick>> {
    let mut out = Vec::<Pick>::new();
    for (first, lines) in [(true, yes), (false, no)] {
        let mut set = BTreeSet::new();
        for Line(_, stmt) in lines {
            let Stmt::Set(name, value) = stmt else {
                return None;
            };
            if !quiet(value) || !set.insert(name) {
                return None;
            }
            let k = out.iter().position(|p| p.0 == *name).unwrap_or_else(|| {
                out.push((name.clone(), None, None));
                out.len() - 1
            });
            match first {
                true => out[k].1 = Some(value.clone()),
                false => out[k].2 = Some(value.clone()),
            }
        }
    }
    let mut before = BTreeSet::new();
    let last = out.len().checked_sub(1).filter(|&last| last < 2)?;
    for (k, (name, first, second)) in out.iter().enumerate() {
        let mut used = BTreeSet::new();
        first.iter().chain(second).for_each(|e| named(e, &mut used));
        [a, b].into_iter().for_each(|e| named(e, &mut used));
        if used.contains("") || !used.is_disjoint(&before) {
            return None;
        }
        if k < last {
            before.insert(name.clone());
        }
    }
    Some(out)
}

fn settled(guard: &Guard, out: &mut Vec<(usize, Condition)>, all: bool) -> bool {
    match guard {
        Guard::Test(line, c) => {
            out.push((*line, c.clone()));
            true
        }
        Guard::And(a, b) if all => settled(a, out, all) && settled(b, out, all),
        Guard::Or(a, b) if !all => settled(a, out, all) && settled(b, out, all),
        _ => false,
    }
}

#[derive(Default)]
pub(super) struct Narrow {
    typed: BTreeMap<String, bool>,
    bounded: BTreeSet<String>,
    changed: BTreeSet<String>,
    tested: BTreeMap<String, usize>,
}

impl Narrow {
    pub(super) fn of(f: &Function) -> Self {
        let mut own = Self::default();
        for s in &f.signature.scalars {
            own.note_width(&s.name, Some(s.width));
        }
        own.note_bounds(&f.requires);
        own.gathered_in(&f.body);
        own
    }

    fn note_width(&mut self, name: &str, width: Option<Width>) {
        let small = matches!(width, Some(Width::Byte | Width::Half | Width::Long));
        *self.typed.entry(name.to_string()).or_insert(small) &= small;
    }

    fn note_bounds(&mut self, claims: &[(usize, Claim)]) {
        for Condition(a, op, b) in claims.iter().filter_map(|c| c.1.plain()) {
            if let (Expr::Name(name), Cmp::Lt | Cmp::Le, Expr::Num(n)) = (a, op, b) {
                if *n <= 1 << 32 {
                    self.bounded.insert(name.clone());
                }
            }
        }
    }

    fn gathered_in(&mut self, lines: &[Line]) {
        for Line(_, stmt) in lines {
            match stmt {
                Stmt::Let(name, _, _, width) => self.note_width(name, *width),
                Stmt::Set(name, _) => {
                    self.changed.insert(name.clone());
                }
                Stmt::For(name, _, _, body) => {
                    self.note_width(name, None);
                    self.gathered_in(body);
                }
                Stmt::While(_, body) | Stmt::Loop(body) => self.gathered_in(body),
                Stmt::If(guard, a, b) => {
                    if let Guard::Test(_, Condition(Expr::Name(name), _, Expr::Num(_))) = guard {
                        *self.tested.entry(name.clone()).or_default() += 1;
                    }
                    [a, b].iter().for_each(|x| self.gathered_in(x))
                }
                Stmt::Inline(inline) => {
                    self.gathered_in(&inline.head);
                    self.note_bounds(&inline.requires);
                    self.gathered_in(&inline.body);
                }
                _ => {}
            }
        }
    }

    fn is_small(&self, name: &str) -> bool {
        let bounded = self.bounded.contains(name) && !self.changed.contains(name);
        bounded || self.typed.get(name) == Some(&true)
    }

    fn sorts(&self, c: &Condition) -> bool {
        let Condition(Expr::Name(name), _, Expr::Num(_)) = c else {
            return false;
        };
        self.tested
            .get(name)
            .is_some_and(|&n| n >= super::emit::LEAST)
    }

    fn safe_early(&self, e: &Expr) -> bool {
        match e {
            Expr::Plus(a, b) => {
                let small = matches!(&**a, Expr::Name(n) if self.is_small(n));
                small && matches!(**b, Expr::Num(n) if n < 1 << 32)
            }
            e => quiet(e),
        }
    }
}

fn stepped(
    small: &Narrow,
    guard: &Guard,
    (name, first, second): &Pick,
    line: usize,
) -> Option<Vec<Line>> {
    let all = matches!(guard, Guard::And(..));
    let mut tests = Vec::new();
    if !settled(guard, &mut tests, all) || tests.len() > 3 {
        return None;
    }
    let sure = |t: &(usize, Condition)| small.safe_early(&t.1 .0) && small.safe_early(&t.1 .2);
    if !tests.iter().skip(1).all(sure) {
        return None;
    }
    let own = || Expr::Name(name.clone());
    let [first, second] = [first, second].map(|e| e.clone().unwrap_or_else(own));
    let (from, to) = if all {
        (second, first)
    } else {
        (first, second)
    };
    if !small.safe_early(&from) || !small.safe_early(&to) {
        return None;
    }
    let part = format!("#{name}.{line}");
    let part_of = || Expr::Name(part.clone());
    let mut out = vec![Line(line, Stmt::Let(part.clone(), to, true, None))];
    for (line, test) in tests.into_iter().rev() {
        let set = vec![Line(line, Stmt::Set(part.clone(), from.clone()))];
        let (yes, no) = if all {
            (Vec::new(), set)
        } else {
            (set, Vec::new())
        };
        let pick = Stmt::If(Guard::Test(line, test), yes, no);
        out.extend([Stmt::Level(false), pick].map(|stmt| Line(line, stmt)));
    }
    out.push(Line(line, Stmt::Set(name.clone(), part_of())));
    Some(out)
}

fn returned(small: &Narrow, lines: &mut Vec<Line>) {
    let [.., Line(_, Stmt::If(_, yes, no)), Line(_, Stmt::Return(last))] = &mut lines[..] else {
        return;
    };
    let ([Line(line, Stmt::Return(first))], []) = (&yes[..], &no[..]) else {
        return;
    };
    let ready = small.safe_early(last);
    if !quiet(first) || !quiet(last) || !ready && !small.safe_early(first) {
        return;
    }
    let (line, name) = (*line, format!("#back.{line}"));
    let (from, to) = match ready {
        true => (last.clone(), first.clone()),
        false => (first.clone(), last.clone()),
    };
    let set = vec![Line(line, Stmt::Set(name.clone(), to))];
    (*yes, *no) = match ready {
        true => (set, Vec::new()),
        false => (Vec::new(), set),
    };
    let start = Stmt::Let(name.clone(), from, true, None);
    *last = Expr::Name(name);
    let at = lines.len() - 2;
    lines.insert(at, Line(line, start));
}

pub(super) fn told(lines: &[Line], out: &mut String) {
    let text = "both values are ready, so the comparison picks one";
    for Line(line, stmt) in lines {
        match stmt {
            Stmt::Level(false) => {
                let row = format!("{line}\tno branch\t{text}\n");
                if !out.contains(&row) {
                    out.push_str(&row);
                }
            }
            Stmt::If(_, yes, no) => [yes, no].iter().for_each(|x| told(x, out)),
            Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => told(body, out),
            Stmt::Inline(inline) => told(&inline.body, out),
            _ => {}
        }
    }
}

pub(super) fn repeats(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::For(..) | Stmt::While(..) | Stmt::Loop(_) => true,
        Stmt::Inline(inline) => repeats(&inline.body),
        Stmt::If(_, yes, no) => repeats(yes) || repeats(no),
        _ => false,
    })
}

pub(super) fn soften(small: &Narrow, lines: &mut Vec<Line>, often: bool) {
    if often {
        returned(small, lines);
    }
    let mut at = 0;
    while at < lines.len() {
        let Line(line, stmt) = &mut lines[at];
        let line = *line;
        match stmt {
            Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                let often = !repeats(body);
                soften(small, body, often)
            }
            Stmt::Inline(inline) => soften(small, &mut inline.body, often),
            Stmt::If(guard, yes, no) => {
                soften(small, yes, often);
                soften(small, no, often);
                let found = match guard {
                    _ if !often => None,
                    Guard::Test(_, c) if small.sorts(c) || flags(c, yes, no) => None,
                    Guard::Test(_, c) => picks(c, yes, no),
                    Guard::And(..) | Guard::Or(..) => {
                        let none = Condition(Expr::Num(0), crate::model::Cmp::Eq, Expr::Num(0));
                        let one = picks(&none, yes, no).filter(|all| all.len() == 1);
                        let more = one.and_then(|all| stepped(small, guard, &all[0], line));
                        if let Some(more) = more {
                            let count = more.len();
                            lines.splice(at..=at, more);
                            at += count;
                            continue;
                        }
                        None
                    }
                    _ => None,
                };
                let ready = at > 0 && matches!(lines[at - 1].1, Stmt::Level(_));
                if let Some(found) = found.filter(|_| !ready) {
                    let Stmt::If(guard, ..) = lines.remove(at).1 else {
                        unreachable!("a choice");
                    };
                    for (name, first, second) in found {
                        let arm = |e: Option<Expr>| {
                            let set = e.map(|e| Line(line, Stmt::Set(name.clone(), e)));
                            set.into_iter().collect::<Vec<_>>()
                        };
                        let pick = Stmt::If(guard.clone(), arm(first), arm(second));
                        lines.insert(at, Line(line, Stmt::Level(false)));
                        lines.insert(at + 1, Line(line, pick));
                        at += 2;
                    }
                    continue;
                }
            }
            _ => {}
        }
        at += 1;
    }
}
