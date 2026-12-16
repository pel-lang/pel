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

pub(super) fn clear(line: u32, pos: &Expr, top: &str, (lo, hi): (&Expr, &str)) -> Expr {
    let left = bin(line, "<=", var(line, top), lo.clone());
    let right = bin(line, "<=", var(line, hi), pos.clone());
    let empty = bin(line, "==", lo.clone(), var(line, hi));
    bin(line, "||", bin(line, "||", left, right), empty)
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
        let front = spans.iter().map(|&(lo, hi)| {
            let fits = test("<=", count(), lo.clone());
            let empty = test("==", lo.clone(), value(hi));
            test("||", fits, empty)
        }).reduce(|x, y| test("&&", x, y)).unwrap();
        let mut rest = vec![];
        let candidates = spans.iter().map(|(_, hi)| value(hi));
        for (i, pos) in candidates.enumerate() {
            let top = format!("{best}_end{i}");
            let sum = scalar(line, top.clone(), test("+", pos.clone(), count()));
            let mut fits = test("<", pos.clone(), value(best));
            for &span in spans {
                fits = test("&&", fits, clear(line, &pos, &top, span));
            }
            let room = test("<=", count(), test("-", length.clone(), pos.clone()));
            rest.push(select(room, vec![sum, select(fits, vec![set(pos)])]));
        }
        out.push(stmt(StmtKind::If(front, vec![set(zero())], rest)));
    }
    let at = format!("{best}_at");
    out.push(scalar(line, at.clone(), value(best)));
    value(&at)
}

fn alternative(
    a: &Allocation,
    full: &[(&Expr, &str)],
    siblings: &[(&Expr, &str)],
    old: &Owner,
    length: &Expr,
    out: &mut Vec<Stmt>,
) -> Expr {
    let line = a.line;
    let pos = &old.start;
    if matches!(pos.kind, ExprKind::Num(0)) {
        return first(a, siblings, length, out);
    }
    if matches!(full, [(lo, hi)] if matches!(lo.kind, ExprKind::Num(0)) && *hi == old.end) {
        return pos.clone();
    }
    let alt = first(a, full, length, out);
    let chosen = format!("{}_chosen", a.scratch);
    let top = format!("{}_limit", a.scratch);
    let count = var(line, &a.count);
    let fits = bin(
        line,
        "<=",
        count.clone(),
        bin(line, "-", length.clone(), pos.clone()),
    );
    out.push(Stmt {
        line,
        kind: StmtKind::Let(true, chosen.clone(), Some("usize".into()), alt),
    });
    let preferred = Stmt {
        line,
        kind: StmtKind::Assign(chosen.clone(), pos.clone()),
    };
    let keep = if siblings.is_empty() {
        vec![preferred]
    } else {
        let here = scalar(
            line,
            top.clone(),
            bin(line, "+", pos.clone(), count.clone()),
        );
        let vacant = siblings
            .iter()
            .map(|&span| clear(line, pos, &top, span))
            .reduce(|x, y| bin(line, "&&", x, y))
            .unwrap();
        let zero = Expr {
            line,
            kind: ExprKind::Num(0),
        };
        let disjoint = bin(line, "||", bin(line, "==", count, zero), vacant);
        vec![
            here,
            Stmt {
                line,
                kind: StmtKind::If(disjoint, vec![preferred], vec![]),
            },
        ]
    };
    out.push(Stmt {
        line,
        kind: StmtKind::If(fits, keep, vec![]),
    });
    let at = format!("{}_preferred", a.scratch);
    out.push(scalar(line, at.clone(), var(line, &chosen)));
    var(line, &at)
}

pub(super) fn transfer(a: &Allocation, old: &Owner, start: &Expr, elem: &str, borrowed: bool) -> Option<Stmt> {
    if start.kind == old.start.kind {
        return None;
    }
    let line = a.line;
    let zero = || Expr {
        line,
        kind: ExprKind::Num(0),
    };
    let part = |lo: Expr, hi: Expr, write| Expr {
        line,
        kind: ExprKind::Part(a.pool.clone(), Box::new(lo), Box::new(hi), write),
    };
    let count = if let Some(n) = &old.length {
        var(line, n)
    } else {
        old.capacity(line)
    };
    let end = match &old.length {
        Some(_) => bin(line, "+", old.start.clone(), count.clone()),
        None => var(line, &old.end),
    };
    let src = if borrowed {
        Expr {
            line,
            kind: ExprKind::Part(old.name.clone(), Box::new(zero()), Box::new(count.clone()), false),
        }
    } else {
        part(old.start.clone(), end, false)
    };
    let dst = part(
        start.clone(),
        bin(line, "+", start.clone(), count.clone()),
        true,
    );
    let changed = bin(line, "!=", start.clone(), old.start.clone());
    let nonempty = bin(line, "<", zero(), count.clone());
    let copy = Expr {
        line,
        kind: ExprKind::Call(
            super::super::instance::specialize("copy_from", elem),
            vec![src, zero(), dst, zero(), count],
        ),
    };
    let done = scalar(line, format!("{}_copied", a.scratch), copy);
    Some(Stmt {
        line,
        kind: StmtKind::If(bin(line, "&&", changed, nonempty), vec![done], vec![]),
    })
}

fn locate(
    a: &Allocation,
    owners: &[Owner],
    resize: Option<(&Owner, &[Owner])>,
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
    let start = match resize {
        Some((old, rest)) => alternative(a, &spans, &ranges(&a.pool, rest), old, &length, out),
        None => first(a, &spans, &length, out),
    };
    let mut success = vec![];
    let (end, capacity) = if matches!(start.kind, ExprKind::Num(0)) {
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
        length: None,
        mutable: false,
        relocatable: false,
        window: false,
    };
    (owner, bin(line, "<=", count, capacity), success)
}

pub(super) fn plan(
    a: &Allocation,
    owners: &[Owner],
    resize: Option<(&Owner, &[Owner], &str)>,
    out: &mut Vec<Stmt>,
) -> (Owner, Expr, Vec<Stmt>) {
    let (owner, fits, mut success) = locate(a, owners, resize.map(|(o, r, _)| (o, r)), out);
    if let Some((old, _, elem)) = resize {
        success.extend(transfer(a, old, &owner.start, elem, false));
    }
    success.push(owner.binding(a.line));
    (owner, fits, success)
}

pub(super) fn reserve(
    a: &Allocation,
    owners: &[Owner],
    old: &Owner,
    elem: &str,
    out: &mut Vec<Stmt>,
) -> super::Res<(Expr, Vec<Stmt>)> {
    let line = a.line;
    if !old.relocatable {
        return Err(format!("line {line}: fixed buffer storage"));
    }
    let rest: Vec<_> = owners.iter().filter(|o| o.name != old.name).cloned().collect();
    let site = owners.iter().find(|o| o.name == old.name).ok_or_else(|| format!("line {line}: missing buffer"))?;
    let (new, room, mut growth) = locate(a, owners, Some((site, &rest)), out);
    let condition = if matches!(site.start.kind, ExprKind::Num(0)) && rest.iter().all(|o| o.pool != old.pool) {
        room
    } else {
        bin(line, "||", bin(line, "<=", var(line, &a.count), site.capacity(line)), room)
    };
    let args = vec![var(line, &old.name), var(line, &a.pool), new.start.clone(), var(line, &new.end)];
    growth.push(Stmt { line, kind: StmtKind::Call("#reserve".into(), args) });
    growth.extend(transfer(a, site, &new.start, elem, true));
    match &old.start.kind {
        ExprKind::Var(position) => growth.push(Stmt { line, kind: StmtKind::Assign(position.clone(), new.start) }),
        ExprKind::Num(0) if matches!(new.start.kind, ExprKind::Num(0)) => {}
        _ => return Err(format!("line {line}: missing buffer position")),
    }
    growth.push(Stmt { line, kind: StmtKind::Assign(old.end.clone(), var(line, &new.end)) });
    let more = bin(line, "<", old.capacity(line), var(line, &a.count));
    let update = Stmt { line, kind: StmtKind::Call("#update".into(), vec![var(line, &old.name)]) };
    Ok((condition, vec![update, Stmt { line, kind: StmtKind::If(more, growth, vec![]) }]))
}
