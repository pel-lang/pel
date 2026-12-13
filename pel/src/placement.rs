use super::{bin, scalar, var, Allocation, Expr, ExprKind, Owner, Stmt, StmtKind};

fn ranges<'a>(pool: &str, owners: &'a [Owner]) -> Vec<(&'a Expr, &'a str)> {
    let mut spans: Vec<(&Expr, &str)> = vec![];
    for o in owners.iter().filter(|o| o.pool == pool) {
        if let Some((_, last)) = spans.last_mut() {
            if matches!(&o.start.kind, ExprKind::Var(x) if x == *last) {
                *last = &o.end;
                continue;
            }
        }
        spans.push((&o.start, &o.end));
    }
    spans
}

fn first(a: &Allocation, spans: &[(&Expr, &str)], length: &Expr, out: &mut Vec<Stmt>) -> Expr {
    let line = a.line;
    let value = |x: &str| var(line, x);
    let zero = || Expr {
        line,
        kind: ExprKind::Num(0),
    };
    let test = |op, x, y| bin(line, op, x, y);
    let stmt = |kind| Stmt { line, kind };
    let select = |cond, body| stmt(StmtKind::If(cond, body, vec![]));
    let count = || value(&a.count);
    match spans {
        [] => return zero(),
        [(lo, hi)] if matches!(lo.kind, ExprKind::Num(0)) => return value(hi),
        _ => {}
    }
    let best = &a.scratch;
    let set = |x| stmt(StmtKind::Assign(best.clone(), x));
    let pair = match spans {
        [(a, b), (c, d)] if matches!(a.kind, ExprKind::Num(0)) => Some((*b, *c, *d)),
        [(a, b), (c, d)] if matches!(c.kind, ExprKind::Num(0)) => Some((*d, *a, *b)),
        _ => None,
    };
    let start = match (spans, pair) {
        ([(_, last)], _) => value(last),
        (_, Some((_, _, last))) => value(last),
        _ => length.clone(),
    };
    out.push(stmt(StmtKind::Let(
        true,
        best.clone(),
        Some("usize".into()),
        start,
    )));
    if let [(lo, hi)] = spans {
        let fits = test("<=", count(), (*lo).clone());
        let empty = test("==", (*lo).clone(), value(hi));
        out.push(select(test("||", fits, empty), vec![set(zero())]));
    } else if let Some((prefix, lo, hi)) = pair {
        let empty = test("==", lo.clone(), value(hi));
        let fits = test("<=", count(), test("-", lo.clone(), value(prefix)));
        let reuse = vec![set(value(prefix))];
        out.push(stmt(StmtKind::If(
            empty,
            reuse.clone(),
            vec![select(fits, reuse)],
        )));
    } else {
        let candidates = std::iter::once(zero()).chain(spans.iter().map(|(_, hi)| value(hi)));
        for (i, pos) in candidates.enumerate() {
            let top = format!("{best}_end{i}");
            let sum = scalar(line, top.clone(), test("+", pos.clone(), count()));
            let mut fits = test("<", pos.clone(), value(best));
            for &(lo, hi) in spans {
                let left = test("<=", value(&top), lo.clone());
                let right = test("<=", value(hi), pos.clone());
                let empty = test("==", lo.clone(), value(hi));
                fits = test("&&", fits, test("||", test("||", left, right), empty));
            }
            let room = test("<=", count(), test("-", length.clone(), pos.clone()));
            out.push(select(room, vec![sum, select(fits, vec![set(pos)])]));
        }
    }
    let at = format!("{best}_at");
    out.push(scalar(line, at.clone(), value(best)));
    value(&at)
}

pub(super) fn plan(
    a: &Allocation,
    owners: &[Owner],
    out: &mut Vec<Stmt>,
) -> (Owner, Expr, Vec<Stmt>) {
    let line = a.line;
    let length = Expr {
        line,
        kind: ExprKind::Len(Box::new(var(line, &a.pool))),
    };
    let count = var(line, &a.count);
    out.push(scalar(line, a.count.clone(), a.request.clone()));
    let spans = ranges(&a.pool, owners);
    let start = first(a, &spans, &length, out);
    let mut success = vec![];
    let (end, capacity) = if spans.is_empty() {
        (a.count.clone(), length)
    } else {
        success.push(scalar(
            line,
            a.end.clone(),
            bin(line, "+", start.clone(), count.clone()),
        ));
        (a.end.clone(), bin(line, "-", length, start.clone()))
    };
    let owner = Owner {
        name: a.name.clone(),
        pool: a.pool.clone(),
        start,
        end,
    };
    success.push(owner.binding(line));
    (owner, bin(line, "<=", count, capacity), success)
}
