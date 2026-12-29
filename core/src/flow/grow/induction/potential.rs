use super::super::{constant, tests, Guard};
use super::{
    moved, shifted_by, Claim, Cmp, Condition, Entries, Expr, Line, Ranges, Start, Stmt, FEW,
};

type Values = [Option<i128>; 2];

fn join(a: Values, b: Values) -> Values {
    [a[0].max(b[0]), a[1].max(b[1])]
}

fn gate(c: &Condition) -> Option<(&str, Cmp, u64)> {
    match c {
        Condition(Expr::Name(x), op, val) => Some((x, *op, constant(val)?)),
        Condition(val, op, Expr::Name(x)) => Some((x, op.reverse(), constant(val)?)),
        _ => None,
    }
}

struct Partition<'a> {
    x: Option<&'a str>,
    y: &'a str,
    key: &'a str,
    op: Cmp,
    pivot: u64,
}

impl Partition<'_> {
    fn allows(&self, guard: &Guard, side: bool, want: bool) -> bool {
        match guard {
            Guard::Not(test) => self.allows(test, side, !want),
            Guard::And(a, b) | Guard::Or(a, b) => {
                let left = self.allows(a, side, want);
                let right = self.allows(b, side, want);
                if want == matches!(guard, Guard::And(..)) {
                    left && right
                } else {
                    left || right
                }
            }
            Guard::Test(_, c) => match gate(c) {
                Some((name, op, k)) if name == self.key && k == self.pivot => {
                    if op == self.op {
                        side == want
                    } else if op == self.op.invert() {
                        side != want
                    } else {
                        true
                    }
                }
                _ => true,
            },
            Guard::Do(..) => true,
        }
    }

    fn step(&self, mut at: Values, body: &[Line], end: &mut Values) -> Option<Values> {
        for Line(_, stmt) in body {
            if at == [None; 2] {
                break;
            }
            match stmt {
                Stmt::Set(v, value) if v == self.key => {
                    let max = at[0].max(at[1]);
                    at = match constant(value) {
                        Some(t) if self.op.test(t, self.pivot) => [None, max],
                        Some(_) => [max, None],
                        None => [max; 2],
                    };
                }
                Stmt::Set(v, value) if Some(v.as_str()) == self.x || v == self.y => {
                    let dx = shifted_by(v, value, &[], &Ranges::new())?;
                    let change = if Some(v.as_str()) == self.x {
                        dx.high
                    } else {
                        dx.low.checked_neg()?
                    };
                    for score in at.iter_mut().flatten() {
                        *score = score.checked_add(change)?;
                    }
                }
                Stmt::If(test, left, right) => {
                    let filtered = |want| {
                        std::array::from_fn(|i| at[i].filter(|_| self.allows(test, i == 1, want)))
                    };
                    at = join(
                        self.step(filtered(true), left, end)?,
                        self.step(filtered(false), right, end)?,
                    );
                }
                Stmt::Continue => {
                    *end = join(*end, at);
                    return Some([None; 2]);
                }
                Stmt::Return(_) | Stmt::Give(_) | Stmt::Break => return Some([None; 2]),
                Stmt::For(.., inner) | Stmt::While(_, inner) | Stmt::Loop(inner) => {
                    let mut names = Vec::new();
                    moved(inner, &mut names);
                    if names
                        .iter()
                        .any(|v| Some(v.as_str()) == self.x || v == self.y || v == self.key)
                    {
                        return None;
                    }
                }
                _ => {}
            }
        }
        Some(at)
    }

    fn bounds(&self, body: &[Line], mut costs: Values, advance: i128) -> Option<[i128; 2]> {
        let mut edge = [[None; 2]; 2];
        for (i, row) in edge.iter_mut().enumerate() {
            let mut start = [None; 2];
            start[i] = Some(-advance);
            let mut end = [None; 2];
            let normal = self.step(start, body, &mut end)?;
            *row = join(normal, end);
        }
        for _ in 0..2 {
            let before = costs;
            for (i, row) in edge.iter().enumerate() {
                for (j, delta) in row.iter().enumerate() {
                    if let (Some(from), Some(change)) = (before[i], delta) {
                        costs[j] = costs[j].max(Some(from.checked_add(*change)?));
                    }
                }
            }
            if before == costs {
                return (costs[0] != costs[1]).then_some([costs[0]?, costs[1]?]);
            }
        }
        None
    }

    fn bound(&self, value: i128) -> Option<Condition> {
        let x = self.x.map_or(Expr::Num(0), |v| Expr::Name(v.to_owned()));
        let y = Expr::Name(self.y.to_owned());
        let amount = u64::try_from(value.unsigned_abs()).ok()?;
        let add = |e| Expr::Plus(Box::new(e), Box::new(Expr::Num(amount)));
        Some(match value {
            0 => Condition(x, Cmp::Le, y),
            -1 => Condition(x, Cmp::Lt, y),
            v if v > 0 => Condition(x, Cmp::Le, add(y)),
            _ if self.x.is_none() => Condition(Expr::Num(amount), Cmp::Le, y),
            _ => Condition(add(x), Cmp::Le, y),
        })
    }
}

fn guards(body: &[Line], into: &mut Vec<Condition>) {
    for Line(_, stmt) in body {
        if let Stmt::If(test, yes, no) = stmt {
            tests(test, into);
            guards(yes, into);
            guards(no, into);
        }
    }
}

pub(super) fn derive(
    vars: &[String],
    entries: &Entries,
    counter: Option<&String>,
    body: &[Line],
) -> Vec<Claim> {
    let mut states = Vec::new();
    guards(body, &mut states);
    let mut out = Vec::new();
    let start = |v: &String| match entries.starts.get(v) {
        Some(Start::Exact(Expr::Num(n))) => Some(i128::from(*n)),
        _ => None,
    };
    let numeric = vars
        .iter()
        .take(FEW)
        .filter_map(|v| Some((v, start(v)?)))
        .collect::<Vec<_>>();
    for test in states.iter().take(FEW) {
        let Some((key, op, pivot)) = gate(test) else {
            continue;
        };
        if key.starts_with('#') || !vars.iter().any(|v| v == key) {
            continue;
        }
        let candidates = numeric.iter().map(|(v, n)| (Some(v.as_str()), *n));
        for (x, first) in candidates.chain([(None, 0)]) {
            for &(y, second) in &numeric {
                if x == Some(y.as_str())
                    || x == Some(key)
                    || y == key
                    || x.is_some() && x == counter.map(String::as_str)
                {
                    continue;
                }
                let pair = Partition {
                    x,
                    y,
                    key,
                    op,
                    pivot,
                };
                let advance = i128::from(Some(y) == counter);
                let initial = Some(first - second);
                let costs = match entries.starts.get(key) {
                    Some(Start::Exact(e)) => match constant(e) {
                        Some(k) if op.test(k, pivot) => [None, initial],
                        Some(_) => [initial, None],
                        None => [initial; 2],
                    },
                    _ => [initial; 2],
                };
                let Some([a, b]) = pair.bounds(body, costs, advance) else {
                    continue;
                };
                let mut test = test.clone();
                if a < b {
                    test.1 = test.1.invert();
                }
                let Some(common) = pair.bound(a.max(b)) else {
                    continue;
                };
                let Some(sharper) = pair.bound(a.min(b)) else {
                    continue;
                };
                if x.is_some() || a.max(b) < 0 {
                    out.push(Claim {
                        range: None,
                        guards: Vec::new(),
                        goal: common,
                    });
                }
                out.push(Claim {
                    range: None,
                    guards: vec![test],
                    goal: sharper,
                });
            }
        }
    }
    out
}
