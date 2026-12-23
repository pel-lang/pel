use super::*;

fn lower(expr: &mut Expr, line: usize, out: &mut Vec<Line>) -> Result<(), String> {
    match expr {
        Expr::Find(source, needle) => {
            if out
                .iter()
                .any(|l| matches!(&l.1, Stmt::Let(n, ..) if n == "$position"))
            {
                return Err("more than one runtime search in a block".into());
            }
            let (name, start) = match source.as_mut() {
                Expr::Name(name) => (name.clone(), None),
                Expr::Slice(name, lo, hi) => {
                    if !matches!(hi.as_ref(), Expr::Length(end) if end == name) {
                        return Err(format!(
                            "a runtime search ends at {name}.len(), use {name}[start..].find(x)"
                        ));
                    }
                    lower(lo, line, out)?;
                    (name.clone(), Some(lo.as_ref().clone()))
                }
                _ => return Err("expected a byte slice for find".into()),
            };
            let cursor = "$position".to_string();
            let target = "$needle".to_string();
            let index = Expr::Name(cursor.clone());
            let value = Expr::Name(target.clone());
            let input = std::mem::replace(needle.as_mut(), value.clone());
            let hit = Condition(
                Expr::At(name.clone(), Box::new(index.clone()), Part::Element),
                Cmp::Eq,
                value.clone(),
            );
            let test = Condition(index.clone(), Cmp::Lt, Expr::Length(name.clone()));
            let advance = Expr::Plus(Box::new(index.clone()), Box::new(Expr::Num(1)));
            let body = vec![
                Line(
                    line,
                    Stmt::If(
                        Guard::Test(line, hit),
                        vec![Line(line, Stmt::Break)],
                        Vec::new(),
                    ),
                ),
                Line(line, Stmt::Set(cursor.clone(), advance)),
            ];
            let mut origin = Expr::Num(0);
            let mut found = index.clone();
            let mut window = Expr::Name(name.clone());
            if let Some(start) = start {
                let first = "$start".to_string();
                out.push(Line(line, Stmt::Let(first.clone(), start, false, None)));
                origin = Expr::Name(first);
                found = Expr::Minus(Box::new(found), Box::new(origin.clone()));
                window = Expr::Slice(
                    name.clone(),
                    Box::new(origin.clone()),
                    Box::new(Expr::Length(name)),
                );
            }
            let expected = Expr::Find(Box::new(window), Box::new(value));
            out.extend([
                Line(line, Stmt::Let(target, input, false, None)),
                Line(line, Stmt::Let(cursor, origin, true, None)),
                Line(line, Stmt::While(test, body)),
                Line(
                    line,
                    Stmt::Assert(Condition(found.clone(), Cmp::Eq, expected)),
                ),
            ]);
            *expr = found;
        }
        Expr::Plus(x, y)
        | Expr::Minus(x, y)
        | Expr::Times(x, y)
        | Expr::Binary(_, x, y)
        | Expr::Slice(_, x, y) => {
            lower(x, line, out)?;
            lower(y, line, out)?;
        }
        Expr::Predicate(c) => {
            lower(&mut c.0, line, out)?;
            lower(&mut c.2, line, out)?;
        }
        Expr::At(_, i, _) | Expr::Matches(_, i, _) => lower(i, line, out)?,
        Expr::Record(_, all) | Expr::Lane(_, all) => {
            for x in all {
                lower(x, line, out)?;
            }
        }
        Expr::Num(_)
        | Expr::Variant(..)
        | Expr::Old(_)
        | Expr::Name(_)
        | Expr::Length(_)
        | Expr::Spec(..) => {}
    }
    Ok(())
}

pub(super) fn guard(line: usize, cond: &mut Guard, out: &mut Vec<Line>) -> Result<(), String> {
    match cond {
        Guard::Test(_, c) => {
            lower(&mut c.0, line, out)?;
            lower(&mut c.2, line, out)
        }
        Guard::And(a, _) | Guard::Or(a, _) | Guard::Not(a) => guard(line, a, out),
        Guard::Do(..) => Ok(()),
    }
}

pub(super) fn expand(line: usize, mut stmt: Stmt, out: &mut Vec<Line>) -> Result<(), String> {
    match &mut stmt {
        Stmt::Let(_, x, ..) | Stmt::Set(_, x) | Stmt::Return(x) => lower(x, line, out)?,
        Stmt::Call(_, args)
        | Stmt::BindCall(_, _, args, _)
        | Stmt::Unpack(_, _, args)
        | Stmt::Give(args) => {
            for arg in args {
                lower(arg, line, out)?;
            }
        }
        Stmt::Write(_, i, x, _) => {
            lower(i, line, out)?;
            lower(x, line, out)?;
        }
        _ => {}
    }
    out.push(Line(line, stmt));
    Ok(())
}
