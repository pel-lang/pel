use super::{arena::Source, Expr, ExprKind, Parser, Res, StmtKind};

impl Parser {
    pub(super) fn iterate(&mut self, out: &mut Vec<Source>) -> Res<()> {
        let line = self.line();
        let range = format!("pel__origin_range_{}", self.pos);
        let position = format!("pel__origin_index_{}", self.pos);
        self.need("for")?;
        self.need("(")?;
        let index = self.fresh()?;
        self.need(",")?;
        let element = self.fresh()?;
        self.need(")")?;
        self.need("in")?;
        self.need("&")?;
        let write = self.eat("mut");
        let source = self.name()?;
        if index == source || element == source || index == element {
            return Err(format!("line {line}: iterator bindings and source must have distinct names"));
        }
        let expr = |kind| Expr { line, kind };
        let var = |x: &str| expr(ExprKind::Var(x.into()));
        let boxed = |x: &str| Box::new(var(x));
        let len = |x: &str| expr(ExprKind::Len(boxed(x)));
        let zero = expr(ExprKind::Num(0));
        let storage = expr(ExprKind::Part(source.clone(), Box::new(zero.clone()), Box::new(len(&source)), write));
        out.push(Source::Code(line, StmtKind::Let(false, range.clone(), None, storage)));
        let mut body = vec![];
        let value = if write {
            body.push(Source::Code(line, StmtKind::Let(false, position.clone(), Some("usize".into()), var(&index))));
            let end = expr(ExprKind::Bin("+", boxed(&position), Box::new(expr(ExprKind::Num(1)))));
            expr(ExprKind::Part(range.clone(), boxed(&position), Box::new(end), true))
        } else {
            expr(ExprKind::Index(boxed(&range), boxed(&index)))
        };
        body.push(Source::Code(line, StmtKind::Let(false, element, None, value)));
        let loop_body = self.loop_body(line, Some((index, zero, len(&range))), body)?;
        out.push(Source::Code(line, loop_body));
        Ok(())
    }
}
