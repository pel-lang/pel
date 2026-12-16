use super::*;

impl Records {
    pub fn result(
        &self,
        line: u32,
        arena: &str,
        b: &str,
        params: &[(String, Type)],
        result: &mut Option<(String, Type)>,
        requires: &[Expr],
        ensures: &mut Vec<Expr>,
    ) -> Res<()> {
        let f = self.arena(arena).unwrap();
        if self.record(b).is_some() || params.iter().any(|(x, _)| x == b) {
            return Err(format!("line {line}: the returned owner {b} needs a new name"));
        }
        if requires.iter().any(|e| own::mentions_owner(e, b)) {
            return Err(format!("line {line}: cannot mention the returned allocation {b} in requires"));
        }
        let tag = format!("pel__allocated_{}", f.header);
        let r = || value(line, &tag, false);
        let available = || bin(line, "<", num(line, 0), r());
        let start = || f.word(line, 1, true);
        let end = || f.word(line, 1, false);
        let extent = || bin(line, "-", end(), start());
        let n = || bin(line, "-", r(), num(line, 1));
        let store = f.storage.as_ref().unwrap();
        let index = |old, i| Expr {
            line,
            kind: ExprKind::Index(Box::new(value(line, store, old)), Box::new(i)),
        };
        let view = AllocationView { b, store, start: start(), available: available(), extent: extent(), size: n() };
        for fact in ensures.iter_mut() {
            own::guard(fact, b, &[])?;
            *fact = view.translate(fact)?;
        }
        ensures.push(bin(line, "<=", start(), end()));
        ensures.push(bin(line, "==>", bin(line, "==", r(), num(line, 0)), bin(line, "==", start(), end())));
        ensures.push(bin(line, "==>", available(), bin(line, "<=", n(), extent())));
        let i = || value(line, "pel__outside", false);
        let outside = bin(line, "||", bin(line, "<", i(), start()), bin(line, "<=", end(), i()));
        let same = bin(line, "==", index(false, i()), index(true, i()));
        ensures.push(Expr {
            line,
            kind: ExprKind::Quant(
                true,
                "pel__outside".into(),
                Box::new(num(line, 0)),
                Box::new(f.word(line, 2, false)),
                Box::new(bin(line, "==>", outside, same)),
            ),
        });
        *result = Some((tag, Type::Name("usize".into(), None)));
        Ok(())
    }
}

struct AllocationView<'a> {
    b: &'a str,
    store: &'a str,
    start: Expr,
    available: Expr,
    extent: Expr,
    size: Expr,
}

impl AllocationView<'_> {
    fn translate(&self, e: &Expr) -> Res<Expr> {
        let b = self.b;
        let is = |x: &Expr| matches!(&x.kind, ExprKind::Var(v) if v == b);
        let fact = own::map(e, &mut |part| {
            let line = part.line;
            Ok(match &part.kind {
                ExprKind::Call(g, args) if g == "#present" && matches!(args.as_slice(), [x] if is(x)) => Some(self.available.clone()),
                ExprKind::Call(g, args) if g == "#capacity" && matches!(args.as_slice(), [x] if is(x)) => Some(self.extent.clone()),
                ExprKind::Len(x) if is(x) => Some(self.size.clone()),
                ExprKind::Call(g, args) if g == "#prefix" && matches!(args.as_slice(), [x] if is(x)) => {
                    let range = vec![value(line, self.store, false), self.start.clone(), bin(line, "+", self.start.clone(), self.size.clone())];
                    Some(Expr { line, kind: ExprKind::Call("#sub".into(), range) })
                }
                ExprKind::Index(x, i) if is(x) => {
                    let offset = bin(line, "+", self.start.clone(), self.translate(i)?);
                    Some(Expr { line, kind: ExprKind::Index(Box::new(value(line, self.store, false)), Box::new(offset)) })
                }
                ExprKind::Old(x) if x == b => return Err(format!("line {line}: old({b}) is not defined for an allocation result")),
                ExprKind::Var(x) if x == b => return Err(format!("line {line}: inspect {b} with is_some, len, capacity or indexing")),
                _ => None,
            })
        })?;
        if own::mentions_owner(&fact, b) {
            return Err(format!("line {}: unsupported use of {b} in a result contract", e.line));
        }
        Ok(fact)
    }
}
