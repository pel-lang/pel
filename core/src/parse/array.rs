use super::record::Shape;
use super::{constant, Condition, Expr, Lane, Line, Parser, Stmt};
use crate::model::{Part, Width};
use std::collections::BTreeMap;

const TURNS: u64 = 64;
const WRITTEN: usize = 256;

pub(super) type Counter = (String, Expr, Expr);

#[derive(Clone, Default, PartialEq)]
pub(super) struct Counters {
    open: Vec<String>,
    chosen: Vec<(String, u64)>,
    places: Vec<String>,
    pub names: BTreeMap<String, String>,
    turns: usize,
}

pub(super) fn path(first: &str, rest: &str) -> String {
    match rest.starts_with('[') {
        true => format!("{first}{rest}"),
        false => format!("{first}.{rest}"),
    }
}

pub(super) fn owner(name: &str) -> Option<(&str, &str)> {
    let at = name.find(['.', '['])?;
    let rest = &name[at..];
    Some((&name[..at], rest.strip_prefix('.').unwrap_or(rest)))
}

fn leaves(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Break | Stmt::Continue => true,
        Stmt::If(_, a, b) => leaves(a) || leaves(b),
        _ => false,
    })
}

fn kind(e: &Expr) -> Option<Width> {
    match e {
        Expr::Lane(Lane::Spread(size) | Lane::Join(size), _) => Some(Width::Vector(*size)),
        Expr::Lane(Lane::Sum | Lane::Largest | Lane::First, _) => None,
        Expr::Lane(_, all) => all.iter().find_map(kind),
        Expr::At(_, _, Part::Lanes(size)) => Some(Width::Vector(*size)),
        Expr::Binary(_, a, b) => kind(a).or_else(|| kind(b)),
        _ => None,
    }
}

impl Parser<'_> {
    fn shape_of(&self, value: &Expr) -> Shape {
        match value {
            Expr::Record(k, _) => Shape::Record(*k),
            Expr::Name(name) => match self.typed(name) {
                Some(shape @ Shape::Scalar(_)) => shape,
                _ => Shape::Scalar(self.shown(value)),
            },
            value => Shape::Scalar(kind(value).unwrap_or_else(|| self.shown(value))),
        }
    }

    pub(super) fn typed_array(&mut self) -> Result<Shape, String> {
        self.expect("[")?;
        let shape = self.shape()?;
        self.expect(";")?;
        let count = self.fixed()?;
        self.expect("]")?;
        self.array(shape, count).map(Shape::Record)
    }

    pub(super) fn elements(&mut self, depth: usize) -> Result<Expr, String> {
        let first = self.value(depth + 1)?;
        let shape = self.shape_of(&first);
        let mut all = vec![first];
        if self.eat(";") {
            let count = self.fixed()?;
            if count == 0 || count > TURNS {
                return Err(format!("an array in registers holds 1 to {TURNS} numbers"));
            }
            all = vec![all.remove(0); count as usize];
        } else {
            while self.eat(",") && self.token() != "]" {
                let mark = self.mark();
                let next = self.value(depth + 1)?;
                self.expects(&next, shape)?;
                all = self.all_held(mark, all)?;
                all.push(next);
            }
        }
        self.expect("]")?;
        for value in &all {
            self.plain_value(value)?;
        }
        let count = all.len() as u64;
        let own = self.array(shape, count)?;
        let widths = self.widths(&[Shape::Record(own)]);
        let all = self.spread(all);
        Ok(Expr::Record(own, self.fitted(all, &widths)?))
    }

    pub(super) fn place_of(&mut self, count: u64) -> Result<u64, String> {
        self.expect("[")?;
        let index = self.expr(1)?;
        self.expect("]")?;
        let mut found = Vec::new();
        for name in &self.counters.open {
            if super::record::mentions(&index, std::slice::from_ref(name)) {
                found.push(name.clone());
            }
        }
        if !found.is_empty() {
            self.counters.places.extend(found);
            return Ok(0);
        }
        match constant::value(&index) {
            Ok(k) if k < count => Ok(k),
            Ok(k) => Err(format!("this array has {count} elements, so it has no element {k}")),
            Err(_) => Err("the index of an array in registers must be known when compiling: use a constant or the counter of 'inline for'; for an index known only at run time keep the elements in memory, as in `let mut t: [u64; 4];`".into()),
        }
    }

    pub(super) fn written_out(&mut self, depth: usize) -> Result<Vec<Line>, String> {
        let (name, lo, hi) = self.range()?;
        self.apart(&name)?;
        let ends = [&lo, &hi].map(constant::value);
        let [Ok(lo), Ok(hi)] = ends else {
            return Err("'inline for' needs bounds that are known when compiling".into());
        };
        if hi.saturating_sub(lo) > TURNS {
            return Err(format!("'inline for' writes out at most {TURNS} turns"));
        }
        if self.token() != "{" {
            return Err("'inline for' writes out its turns, so it takes no clauses".into());
        }
        let (from, mut out) = (self.pos, Vec::new());
        for turn in lo..hi.max(lo + 1) {
            self.pos = from;
            self.constants.push((name.clone(), Expr::Num(turn)));
            let names = self.counters.names.clone();
            if turn > lo {
                self.counters.turns += 1;
                let mark = self.counters.turns;
                let own = self.declared(from).into_iter();
                let own = own.map(|n| (n.clone(), format!("{n}~{mark}")));
                self.counters.names.extend(own);
            }
            let body = self.block(depth);
            self.counters.names = names;
            self.constants.pop();
            let body = body?;
            if leaves(&body) || super::exits(&body) {
                return Err("a turn of 'inline for' always runs to its end".into());
            }
            if turn < hi {
                out.extend(body);
            }
        }
        Ok(out)
    }

    fn declared(&self, from: usize) -> Vec<String> {
        let (mut names, mut open) = (Vec::new(), 0usize);
        let word = |k: usize| self.tokens.get(k).map_or("", |t| t.1);
        for at in from..self.tokens.len() {
            match word(at) {
                "{" => open += 1,
                "}" if open == 1 => break,
                "}" => open -= 1,
                "let" if word(at + 1) == "(" => {
                    let rest = self.tokens.read_from(at + 2).map(|t| t.1);
                    let rest = rest.take_while(|&t| t != ")");
                    names.extend(rest.filter(|t| !matches!(*t, "," | "mut" | "_")));
                }
                "let" | "for" => {
                    names.push(word(at + 1 + usize::from(word(at + 1) == "mut")));
                }
                _ if super::snapshot_binding(at, word) => names.push(word(at + 1)),
                _ => {}
            }
        }
        names.into_iter().map(String::from).collect()
    }

    pub(super) fn counted(&mut self) -> Result<Vec<Counter>, String> {
        let mut found = Vec::new();
        loop {
            let name = self.token().to_string();
            let known = self.counters.chosen.iter().any(|c| c.0 == name);
            if !known {
                self.apart(&name)?;
            }
            let range = self.range()?;
            if !known {
                self.counters.open.push(name);
                found.push(range);
            }
            if !self.eat(",") {
                break;
            }
        }
        self.expect(":")?;
        Ok(found)
    }

    pub(super) fn stated(&mut self) -> Result<Vec<super::Claim>, String> {
        let mut out = Vec::new();
        let names = self.counters.names.clone();
        let own = Counters {
            names,
            turns: self.counters.turns,
            ..Counters::default()
        };
        let old = std::mem::replace(&mut self.counters, own);
        let made = self.stated_from(self.pos, &mut out);
        self.counters = old;
        made.map(|()| out)
    }

    fn stated_from(&mut self, from: usize, out: &mut Vec<super::Claim>) -> Result<(), String> {
        self.pos = from;
        self.counters.open.clear();
        self.counters.places.clear();
        let mut ranges = self.quantified(from)?.unwrap_or_default();
        let clauses = self.formula(0, from, &mut ranges)?;
        let named = |c: &Counter| self.counters.places.contains(&c.0);
        let fixed = |c: &Counter| [&c.1, &c.2].iter().all(|x| constant::value(x).is_ok());
        let mut next = ranges.iter().find(|c| named(c));
        if next.is_none() && ranges.len() > 1 {
            next = ranges.iter().find(|c| fixed(c));
            if next.is_none() {
                return Err("of several counters of a 'forall' only one may have bounds that are not constants".into());
            }
        }
        if let Some((name, lo, hi)) = next.cloned() {
            let [Ok(lo), Ok(hi)] = [&lo, &hi].map(constant::value) else {
                return Err(format!("'{name}' chooses an element of an array in registers, so its bounds must be constants"));
            };
            let end = self.pos;
            for turn in lo..hi {
                self.constants.push((name.clone(), Expr::Num(turn)));
                self.counters.chosen.push((name.clone(), turn));
                let made = self.stated_from(from, out);
                self.counters.chosen.pop();
                self.constants.pop();
                made?;
            }
            self.pos = end;
            return Ok(());
        }
        for mut literals in clauses {
            let goal = literals.pop().ok_or("expected a condition")?;
            out.push(super::Claim {
                range: ranges.first().cloned(),
                guards: literals.into_iter().map(Condition::invert).collect(),
                goal,
            });
        }
        match out.len() > WRITTEN {
            true => Err(format!(
                "this 'forall' stands for more than {WRITTEN} conditions"
            )),
            false => Ok(()),
        }
    }
}
