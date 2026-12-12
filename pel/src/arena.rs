use super::{Expr, ExprKind, Parser, Res, Stmt, StmtKind, Tok};

impl Parser {
    fn local(&self, prefix: &str) -> String {
        let mut name = format!("pel__{prefix}{}", self.pos);
        while self
            .toks
            .iter()
            .any(|(t, _)| matches!(t, Tok::Id(id) if id == &name))
        {
            name.push('_');
        }
        name
    }

    pub(super) fn allocation(&mut self, out: &mut Vec<Stmt>) -> Res<()> {
        let line = self.line();
        self.need("with")?;
        let name = self.fresh()?;
        self.need("=")?;
        let pool = self.name()?;
        self.need(".")?;
        self.need("alloc")?;
        self.need("(")?;
        let request = self.expr()?;
        self.need(")")?;

        let expr = |kind| Expr { line, kind };
        let var = |x: &str| expr(ExprKind::Var(x.to_owned()));
        let bin = |op, a, b| expr(ExprKind::Bin(op, Box::new(a), Box::new(b)));
        let stmt = |kind| Stmt { line, kind };
        let scalar = |name, value| stmt(StmtKind::Let(false, name, Some("usize".into()), value));
        let count = self.local("size");
        out.push(scalar(count.clone(), request));
        let length = expr(ExprKind::Len(Box::new(var(&pool))));
        let mut body = vec![];
        let cursor = self.cursors.iter().rev().find(|(base, _)| base == &pool);
        let (start, end, capacity) = match cursor {
            None => (expr(ExprKind::Num(0)), count.clone(), length),
            Some((_, pos)) => {
                let end = self.local("end");
                body.push(scalar(end.clone(), bin("+", var(pos), var(&count))));
                (var(pos), end, bin("-", length, var(pos)))
            }
        };
        let fits = bin("<=", var(&count), capacity);
        let part = expr(ExprKind::Part(
            pool.clone(),
            Box::new(start),
            Box::new(var(&end)),
            true,
        ));
        body.push(stmt(StmtKind::Let(false, name, None, part)));
        self.cursors.push((pool, end));
        body.extend(self.block()?);
        self.cursors.pop();
        if !self.eat("else") {
            return self.fail("else with the allocation failure block");
        }
        let failure = self.block()?;
        out.push(stmt(StmtKind::If(fits, body, failure)));
        Ok(())
    }
}
