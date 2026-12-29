use super::{moved, span, Claim, Cmp, Condition, Expr, Kind, Line, Op, Ranges, Stmt, FEW};
use std::collections::BTreeMap;

mod potential;

#[derive(Clone, Copy)]
struct Change {
    low: i128,
    high: i128,
    divisor: u64,
}

fn common(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Change {
    fn interval(low: i128, high: i128) -> Option<Self> {
        if low > high {
            return None;
        }
        let divisor = if low == high {
            u64::try_from(low.unsigned_abs()).ok()?
        } else {
            1
        };
        Some(Self { low, high, divisor })
    }

    fn plus(self, other: Self) -> Option<Self> {
        let low = self.low.checked_add(other.low)?;
        let high = self.high.checked_add(other.high)?;
        let mut delta = Self::interval(low, high)?;
        if low != high {
            delta.divisor = common(self.divisor, other.divisor);
        }
        Some(delta)
    }

    fn either(self, other: Self) -> Self {
        Self {
            low: self.low.min(other.low),
            high: self.high.max(other.high),
            divisor: common(self.divisor, other.divisor),
        }
    }
}

fn shifted_by(x: &str, e: &Expr, inputs: &[(String, Kind)], locals: &Ranges) -> Option<Change> {
    let fixed = |e| {
        let (low, high) = span(e, inputs, locals)?;
        Change::interval(low, high)
    };
    let own = |e| shifted_by(x, e, inputs, locals);
    match e {
        Expr::Name(n) if n == x => Change::interval(0, 0),
        Expr::Plus(a, b) => {
            if let Some(by) = fixed(b) {
                own(a)?.plus(by)
            } else {
                own(b)?.plus(fixed(a)?)
            }
        }
        Expr::Minus(a, b) => {
            let (low, high) = span(b, inputs, locals)?;
            own(a)?.plus(Change::interval(high.checked_neg()?, low.checked_neg()?)?)
        }
        _ => None,
    }
}

fn remember(locals: &mut Ranges, name: &str, e: &Expr, inputs: &[(String, Kind)]) {
    let interval = span(e, inputs, locals);
    locals.remove(name);
    if let Some(range) = interval {
        locals.insert(name.to_string(), range);
    }
}

enum Path {
    Exits,
    Moves(Change),
}

fn change(x: &str, body: &[Line], inputs: &[(String, Kind)], locals: &mut Ranges) -> Option<Path> {
    use Path::{Exits, Moves};
    let mut delta = Change::interval(0, 0)?;
    for Line(_, stmt) in body {
        match stmt {
            Stmt::Set(n, e) if n == x => delta = delta.plus(shifted_by(x, e, inputs, locals)?)?,
            Stmt::Let(n, e, ..) | Stmt::Set(n, e) => remember(locals, n, e, inputs),
            Stmt::If(_, yes, no) => {
                let mut other = locals.clone();
                let a = change(x, yes, inputs, &mut other)?;
                let b = change(x, no, inputs, locals)?;
                delta = delta.plus(match (a, b) {
                    (Exits, Exits) => return Some(Exits),
                    (Exits, Moves(b)) => b,
                    (Moves(a), Exits) => {
                        *locals = other;
                        a
                    }
                    (Moves(a), Moves(b)) => {
                        locals.retain(|name, value| other.get(name) == Some(value));
                        a.either(b)
                    }
                })?;
            }
            Stmt::While(_, inner) | Stmt::Loop(inner) | Stmt::For(.., inner) => {
                locals.clear();
                let mut names = Vec::new();
                moved(inner, &mut names);
                if names.iter().any(|n| n == x) {
                    return None;
                }
            }
            Stmt::Break | Stmt::Return(_) | Stmt::Give(_) => return Some(Exits),
            Stmt::Continue => return None,
            _ => {}
        }
    }
    Some(Moves(delta))
}

fn add(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (Expr::Num(0), e) | (e, Expr::Num(0)) => e,
        (a, b) => Expr::Plus(Box::new(a), Box::new(b)),
    }
}

fn times(n: u64, e: &Expr) -> Expr {
    match (n, e) {
        (_, Expr::Num(0)) | (0, _) => Expr::Num(0),
        (1, _) => e.clone(),
        _ => Expr::Times(Box::new(Expr::Num(n)), Box::new(e.clone())),
    }
}

fn residue(x: &Expr, by: u64) -> Expr {
    match x {
        Expr::Num(n) => Expr::Num(n % by),
        _ => Expr::Binary(Op::Rem, Box::new(x.clone()), Box::new(Expr::Num(by))),
    }
}

struct Progress {
    from: Expr,
    to: Expr,
    least: u64,
    most: u64,
}

impl Progress {
    fn of(from: Expr, to: Expr, by: Change) -> Option<Self> {
        let (from, to, least, most) = if by.high <= 0 {
            (to, from, by.high.checked_neg()?, by.low.checked_neg()?)
        } else {
            (from, to, by.low, by.high)
        };
        Some(Self {
            from,
            to,
            least: u64::try_from(least).ok()?,
            most: u64::try_from(most).ok()?,
        })
    }

    fn relate(&self, other: &Self, initial: &Expr, end: &Expr) -> Condition {
        let d = common(self.least, other.most);
        let (a, b) = (self.least / d, other.most / d);
        Condition(
            add(times(a, &other.to), times(b, &self.from)),
            Cmp::Le,
            add(times(a, initial), times(b, end)),
        )
    }
}

#[derive(Clone)]
enum Start {
    Exact(Expr),
    AtLeast(Expr, u64),
}

#[derive(Default, Clone)]
pub(super) struct Entries {
    starts: BTreeMap<String, Start>,
    ranges: Ranges,
}

impl Entries {
    pub(super) fn assign(&mut self, name: &str, e: &Expr, fresh: bool, inputs: &[(String, Kind)]) {
        remember(&mut self.ranges, name, e, inputs);
        self.starts.remove(name);
        if fresh {
            self.starts
                .insert(name.to_string(), Start::Exact(e.clone()));
        }
    }

    pub(super) fn forget(&mut self, name: &str) {
        self.starts.remove(name);
        self.ranges.remove(name);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.starts.is_empty() && self.ranges.is_empty()
    }

    pub(super) fn exited(&mut self, test: &Condition) {
        self.starts.extend(exit(test));
    }
}

fn exit(Condition(a, op, b): &Condition) -> Option<(String, Start)> {
    let (a, b, strict) = match op {
        Cmp::Le | Cmp::Lt => (a, b, *op == Cmp::Lt),
        Cmp::Ge | Cmp::Gt => (b, a, *op == Cmp::Gt),
        _ => return None,
    };
    let (x, step, high) = match (a, b) {
        (Expr::Plus(v, k), limit) => (&**v, &**k, limit),
        (k, Expr::Minus(limit, v)) => (&**v, k, &**limit),
        _ => return None,
    };
    let (Expr::Name(name), Expr::Num(n)) = (x, step) else {
        return None;
    };
    let slack = n.checked_sub(u64::from(!strict))?;
    Some((name.clone(), Start::AtLeast(high.clone(), slack)))
}

pub(super) fn candidates(
    vars: &[String],
    entries: &Entries,
    test: Option<&Condition>,
    counter: Option<&String>,
    body: &[Line],
    inputs: &[(String, Kind)],
) -> Vec<Claim> {
    let mut extra = Vec::new();
    let mut motion = Vec::new();
    for x in vars.iter().take(FEW) {
        let start = entries.starts.get(x);
        let now = Expr::Name(x.clone());
        let by = if Some(x) == counter {
            Change::interval(1, 1).map(Path::Moves)
        } else {
            change(x, body, inputs, &mut Ranges::new())
        };
        let Some(Path::Moves(by)) = by else { continue };
        let step = match start {
            Some(Start::Exact(entry)) => {
                let d = by.divisor;
                if d > 1 {
                    extra.push(Condition(residue(&now, d), Cmp::Eq, residue(entry, d)));
                }
                Progress::of(entry.clone(), now, by)
            }
            Some(Start::AtLeast(high, slack)) if by.low > 0 => {
                Progress::of(high.clone(), add(now, Expr::Num(*slack)), by)
            }
            None if by.low >= 0 => Progress::of(Expr::Num(0), now, by),
            _ => None,
        };
        if let Some(step) = step {
            let upper = match start {
                Some(Start::Exact(_)) => Some(step.from.clone()),
                Some(Start::AtLeast(..)) => None,
                None => entries
                    .ranges
                    .get(x)
                    .and_then(|r| u64::try_from(r.1).ok())
                    .map(Expr::Num),
            };
            motion.push((x, step, upper));
        }
    }
    for (name, x, _) in motion.iter().filter(|(_, x, _)| x.least > 0) {
        let high = match test {
            Some(Condition(v, Cmp::Lt, n) | Condition(n, Cmp::Gt, v)) if *v == x.to => Some(n),
            _ => None,
        };
        if let Some(n) = high.filter(|_| x.most > 1) {
            let limit = add(n.clone(), Expr::Num(x.most - 1));
            extra.push(Condition(x.to.clone(), Cmp::Le, limit));
        }
        for (other, y, upper) in &motion {
            let Some(initial) = upper else { continue };
            if name == other || y.most == 0 {
                continue;
            }
            extra.push(x.relate(y, initial, &x.to));
            if let Some(n) = high.filter(|_| x.most != x.least) {
                let end = add(n.clone(), Expr::Num(x.least - 1));
                extra.push(x.relate(y, initial, &end));
            }
        }
    }
    extra
        .into_iter()
        .map(|goal| Claim {
            range: None,
            guards: Vec::new(),
            goal,
        })
        .chain(potential::derive(vars, entries, counter, body))
        .collect()
}
