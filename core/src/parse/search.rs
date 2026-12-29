use super::*;

#[derive(Clone, Default, PartialEq)]
pub(super) struct Searches {
    next: usize,
    pub(super) traversal: bool,
}

impl Searches {
    fn lower(&mut self, expr: &mut Expr, line: usize, out: &mut Vec<Line>) -> Result<(), String> {
        match expr {
            Expr::Find(source, needle) => {
                let (name, range) = match source.as_mut() {
                    Expr::Name(name) => (name.clone(), None),
                    Expr::Slice(name, lo, hi) => {
                        self.lower(lo, line, out)?;
                        self.lower(hi, line, out)?;
                        (
                            name.clone(),
                            Some((lo.as_ref().clone(), hi.as_ref().clone())),
                        )
                    }
                    _ => return Err("expected a byte slice for find".into()),
                };
                self.lower(needle, line, out)?;
                let id = self.next;
                self.next += 1;
                let cursor = format!("$position{id}");
                let target = format!("$needle{id}");
                let (name, start) = match range {
                    Some((lo, Expr::Length(last))) if self.traversal && last == name => {
                        let first = format!("$start{id}");
                        out.push(Line(line, Stmt::Let(first.clone(), lo, false, None)));
                        (name, Some(Expr::Name(first)))
                    }
                    Some((lo, hi)) => {
                        let part = format!("$window{id}");
                        let slice = Expr::Slice(name, Box::new(lo), Box::new(hi));
                        out.push(Line(line, Stmt::Let(part.clone(), slice, false, None)));
                        (part, None)
                    }
                    None => (name, None),
                };
                let end = Expr::Length(name.clone());
                let origin = start.clone().unwrap_or(Expr::Num(0));
                let index = Expr::Name(cursor.clone());
                let value = Expr::Name(target.clone());
                let input = std::mem::replace(needle.as_mut(), value.clone());
                let hit = Condition(
                    Expr::At(name.clone(), Box::new(index.clone()), Part::Element),
                    Cmp::Eq,
                    value.clone(),
                );
                let test = Condition(index.clone(), Cmp::Lt, end.clone());
                let advance = Expr::Plus(Box::new(index.clone()), Box::new(Expr::Num(1)));
                let mut body = vec![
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
                let (found, window) = if start.is_some() {
                    (
                        Expr::Minus(Box::new(index), Box::new(origin.clone())),
                        Expr::Slice(name, Box::new(origin.clone()), Box::new(end)),
                    )
                } else {
                    (index, Expr::Name(name))
                };
                let expected = Expr::Find(Box::new(window), Box::new(value));
                let search = Condition(found.clone(), Cmp::Eq, expected);
                if !self.traversal {
                    let [bound, _, prefix] = search.sought().ok_or("expected a search result")?;
                    body.insert(
                        0,
                        Line(line, Stmt::Invariant(vec![(line, bound), (line, prefix)])),
                    );
                }
                out.extend([
                    Line(line, Stmt::Let(target, input, false, None)),
                    Line(line, Stmt::Let(cursor, origin, true, None)),
                    Line(line, Stmt::While(Pace::Test(test), body)),
                    Line(line, Stmt::Assert(search)),
                ]);
                *expr = found;
            }
            Expr::Plus(x, y)
            | Expr::Minus(x, y)
            | Expr::Times(x, y)
            | Expr::Binary(_, x, y)
            | Expr::Slice(_, x, y) => {
                self.lower(x, line, out)?;
                self.lower(y, line, out)?;
            }
            Expr::Predicate(c) => {
                self.lower(&mut c.0, line, out)?;
                self.lower(&mut c.2, line, out)?;
            }
            Expr::At(_, i, _) | Expr::Matches(_, i, _) => self.lower(i, line, out)?,
            Expr::Record(_, all) | Expr::Lane(_, all) => {
                for x in all {
                    self.lower(x, line, out)?;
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

    pub(super) fn guard(
        &mut self,
        line: usize,
        cond: &mut Guard,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        match cond {
            Guard::Test(_, c) => {
                self.lower(&mut c.0, line, out)?;
                self.lower(&mut c.2, line, out)
            }
            Guard::And(a, _) | Guard::Or(a, _) | Guard::Not(a) => self.guard(line, a, out),
            Guard::Do(..) => Ok(()),
        }
    }

    pub(super) fn expand(
        &mut self,
        line: usize,
        mut stmt: Stmt,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        match &mut stmt {
            Stmt::Let(_, x, ..) | Stmt::Set(_, x) | Stmt::Return(x) => self.lower(x, line, out)?,
            Stmt::Call(_, args)
            | Stmt::BindCall(_, _, args, _)
            | Stmt::Unpack(_, _, args)
            | Stmt::Give(args) => {
                for arg in args {
                    self.lower(arg, line, out)?;
                }
            }
            Stmt::Write(_, i, x, _) => {
                self.lower(i, line, out)?;
                self.lower(x, line, out)?;
            }
            _ => {}
        }
        out.push(Line(line, stmt));
        Ok(())
    }
}
