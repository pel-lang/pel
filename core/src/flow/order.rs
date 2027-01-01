mod interval;
use crate::model::{Access, Cmp, Part, Width};
use crate::parse::turn::visit;
use crate::parse::{Claim, Condition, Expr, Function, Guard, Kind, Lemma, Line, Stmt};
pub(super) use interval::intervals;
use std::collections::BTreeSet;

const SITES: usize = 4;

struct Order {
    lemma: Lemma,
    slice: String,
    part: Part,
    end: Expr,
}

pub(super) fn endpoint(c: &Claim) -> bool {
    let (index, table) = match c.guards.as_slice() {
        [Condition(Expr::Name(i), Cmp::Lt, Expr::Length(a))]
        | [Condition(Expr::Length(a), Cmp::Gt, Expr::Name(i))] => (i, a),
        _ => return false,
    };
    c.range.is_none()
        && index == "result"
        && [&c.goal.0, &c.goal.2].iter().any(|e| {
            matches!(e, Expr::At(a, at, _) if a == table && matches!(&**at, Expr::Name(i) if i == index))
        })
}

fn name(text: &str) -> Expr {
    Expr::Name(text.into())
}

fn same(a: &Expr, b: &Expr) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

fn moved(e: &Expr, from: &str, to: &Expr) -> Expr {
    let mut out = e.clone();
    visit(&mut out, &mut |x| {
        if matches!(x, Expr::Name(n) if n == from) {
            *x = to.clone();
        }
    });
    out
}

fn beside(k: &str, up: bool) -> Expr {
    let (own, one) = (Box::new(name(k)), Box::new(Expr::Num(1)));
    match up {
        true => Expr::Plus(own, one),
        false => Expr::Minus(own, one),
    }
}

fn swapped(op: Cmp) -> Cmp {
    match op {
        Cmp::Lt => Cmp::Gt,
        Cmp::Le => Cmp::Ge,
        Cmp::Gt => Cmp::Lt,
        Cmp::Ge => Cmp::Le,
        other => other,
    }
}

fn read(e: &Expr, k: &str) -> Option<(String, Part)> {
    let mut found = None;
    let mut plain = true;
    visit(&mut e.clone(), &mut |x| match x {
        Expr::At(slice, at, part) => {
            if matches!(&**at, Expr::Name(n) if n == k) {
                found.get_or_insert((slice.clone(), *part));
            }
        }
        Expr::Spec(..) | Expr::Old(_) => plain = false,
        _ => {}
    });
    found.filter(|_| plain)
}

fn chained(part: &Function, claim: &Claim) -> Option<Order> {
    let (k, low, high) = claim.range.as_ref()?;
    let Condition(a, op, b) = &claim.goal;
    if *op == Cmp::Ne {
        return None;
    }
    let before = |x: &Expr, y: &Expr| {
        let down = same(x, &moved(y, k, &beside(k, false)));
        let up = same(&moved(x, k, &beside(k, true)), y);
        match (down, up) {
            (true, _) => Some((y.clone(), false)),
            (_, true) => Some((x.clone(), true)),
            _ => None,
        }
    };
    let (value, op, up) = match (before(a, b), before(b, a)) {
        (Some((e, up)), _) => (e, *op, up),
        (_, Some((e, up))) => (e, swapped(*op), up),
        _ => return None,
    };
    let (slice, unit) = read(&value, k)?;
    let own = part.signature.buffers.iter().find(|b| b.name == slice)?;
    if own.access == Access::Write {
        return None;
    }
    let end = match up {
        false => high.clone(),
        true => {
            let next = beside(k, true);
            let test = claim.guards.iter().find_map(|g| match g {
                Condition(x, Cmp::Lt, y) if same(x, &next) => Some(y.clone()),
                Condition(y, Cmp::Gt, x) if same(x, &next) => Some(y.clone()),
                _ => None,
            });
            test.unwrap_or_else(|| match high {
                Expr::Minus(x, one) if matches!(**one, Expr::Num(1)) => (**x).clone(),
                high => Expr::Plus(Box::new(high.clone()), Box::new(Expr::Num(1))),
            })
        }
    };
    let first = match low {
        low if up => low.clone(),
        Expr::Num(n) => Expr::Num(n.saturating_sub(1)),
        low => low.clone(),
    };
    let mut whole = claim.clone();
    whole.goal.0 = Expr::Plus(Box::new(whole.goal.0), Box::new(end.clone()));
    let used = whole.names().into_iter().filter(|n| n != k);
    let used = used.chain([slice.clone()]).collect::<BTreeSet<_>>();
    let mut params = Vec::new();
    for name in &used {
        let slice = part.signature.buffers.iter().find(|b| b.name == *name);
        let word = part.signature.scalars.iter().find(|s| s.name == *name);
        let kind = match (slice, word) {
            (Some(b), _) => Kind::Slice(b.unit),
            (_, Some(s)) => Kind::Scalar(s.width),
            _ => return None,
        };
        params.push((name.clone(), kind));
    }
    let mut fresh = ('i'..='z').map(String::from);
    let mut fresh = || fresh.find(|n| !used.contains(n) && n != k);
    let (from, to) = (fresh()?, fresh()?);
    for n in [&from, &to] {
        params.push((n.clone(), Kind::Scalar(Width::Word)));
    }
    let op = match op {
        Cmp::Lt => Cmp::Le,
        Cmp::Gt => Cmp::Ge,
        op => op,
    };
    let mut guards = vec![
        Condition(name(&from), Cmp::Le, name(&to)),
        Condition(name(&to), Cmp::Lt, end.clone()),
    ];
    if !matches!(first, Expr::Num(0)) {
        guards.insert(0, Condition(first, Cmp::Le, name(&from)));
    }
    let [a, b] = [&from, &to].map(|n| moved(&value, k, &name(n)));
    let shown = Claim {
        range: None,
        guards,
        goal: Condition(a, op, b),
    };
    Some(Order {
        lemma: Lemma {
            name: String::new(),
            params,
            requires: vec![(0, claim.clone())],
            ensures: vec![(0, shown)],
            induction: Some(to),
            steps: Vec::new(),
            rule: None,
            keeps: None,
            joins: None,
            line: 0,
        },
        slice,
        part: unit,
        end,
    })
}

fn orders(part: &Function, index: usize) -> Vec<Order> {
    let mut out = Vec::new();
    for (line, claim) in &part.requires {
        let Some(mut own) = chained(part, claim) else {
            continue;
        };
        own.lemma.name = format!("order_{index}_{}", out.len());
        own.lemma.line = *line;
        own.lemma.requires[0].0 = *line;
        own.lemma.ensures[0].0 = *line;
        out.push(own);
    }
    out
}

pub(super) fn lemmas(function: &Function) -> Vec<Lemma> {
    let all = function.helpers.iter().chain([function]).enumerate();
    let all = all.flat_map(|(k, part)| orders(part, k));
    all.map(|own| own.lemma).collect()
}

pub(super) fn applied(part: &Function, index: usize) -> Option<(Function, String)> {
    let mut left = orders(part, index);
    left.retain(|own| {
        let known = part.lemmas.iter().any(|l| l.name == own.lemma.name);
        known && !cited(&part.body, &own.slice)
    });
    if left.is_empty() {
        return None;
    }
    let mut out = part.clone();
    let mut told = String::new();
    for own in &left {
        let k = part.lemmas.iter().position(|l| l.name == own.lemma.name)?;
        let mut sites = Vec::new();
        placed(&mut out.body, (own, k), false, &mut sites);
        if let Some(text) = part
            .told(&own.lemma.ensures[0].1)
            .filter(|_| !sites.is_empty())
        {
            told.push_str(&format!(
                "{}\t{}\tfor any two: {text}\n",
                own.lemma.line, part.name
            ));
        }
    }
    Some((out, told))
}

fn cited(lines: &[Line], slice: &str) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Apply(_, args, _) => args.iter().any(|e| match e {
            Expr::Name(n) | Expr::Slice(n, ..) => n == slice,
            _ => false,
        }),
        Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => cited(body, slice),
        Stmt::If(_, a, b) => cited(a, slice) || cited(b, slice),
        _ => false,
    })
}

fn placed(lines: &mut Vec<Line>, all: (&Order, usize), inside: bool, sites: &mut Vec<String>) {
    let mut out = Vec::new();
    for mut line in std::mem::take(lines) {
        let mut found = Vec::new();
        if inside {
            reads(&line.1, all.0, &mut found);
        }
        for at in found {
            let text = format!("{at:?}");
            if sites.len() < SITES && !sites.contains(&text) {
                sites.push(text);
                out.extend(both(all, &at).map(|stmt| Line(line.0, stmt)));
            }
        }
        match &mut line.1 {
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                placed(body, all, true, sites);
            }
            Stmt::If(_, a, b) => [a, b]
                .into_iter()
                .for_each(|x| placed(x, all, inside, sites)),
            _ => {}
        }
        out.push(line);
    }
    *lines = out;
}

fn both((own, k): (&Order, usize), at: &Expr) -> [Stmt; 2] {
    let near = "near".to_string();
    let count = own.lemma.params.len();
    let call = |from: Expr, to: Expr, range: (Expr, Expr)| {
        let params = own.lemma.params.iter().enumerate();
        let args = params.map(|(i, p)| match count - i {
            2 => from.clone(),
            1 => to.clone(),
            _ => name(&p.0),
        });
        Stmt::Apply(k, args.collect(), Some((near.clone(), range.0, range.1)))
    };
    [
        call(name(&near), at.clone(), (Expr::Num(0), at.clone())),
        call(at.clone(), name(&near), (at.clone(), own.end.clone())),
    ]
}

fn reads(stmt: &Stmt, own: &Order, out: &mut Vec<Expr>) {
    let mut look = |e: &Expr| {
        visit(&mut e.clone(), &mut |x| {
            if let Expr::At(slice, at, part) = x {
                if *slice == own.slice && *part == own.part && plain(at) {
                    out.push((**at).clone());
                }
            }
        });
    };
    match stmt {
        Stmt::Let(_, x, ..) | Stmt::Set(_, x) | Stmt::Return(x) => look(x),
        Stmt::Write(_, i, x, _) => [i, x].into_iter().for_each(look),
        Stmt::Give(all) | Stmt::Call(_, all) | Stmt::BindCall(_, _, all, _) => {
            all.iter().for_each(look);
        }
        Stmt::If(guard, ..) => tested(guard, &mut look),
        _ => {}
    }
}

fn tested(guard: &Guard, look: &mut dyn FnMut(&Expr)) {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => [a, b].into_iter().for_each(look),
        Guard::And(a, b) | Guard::Or(a, b) => {
            tested(a, look);
            tested(b, look);
        }
        Guard::Not(a) => tested(a, look),
        Guard::Do(..) => {}
    }
}

fn plain(e: &Expr) -> bool {
    match e {
        Expr::Num(_) | Expr::Name(_) | Expr::Length(_) => true,
        Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => plain(a) && plain(b),
        _ => false,
    }
}
