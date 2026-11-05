use crate::core::*;
use crate::logic::*;
use crate::Res;

struct Shift(u32);

impl Subst for Shift {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
    fn bound(&self, index: u32, _depth: u32) -> Res<Term> {
        index.checked_add(self.0).map(Term::Bound).ok_or_else(|| "bad bound variable".into())
    }
}

struct Actual<'a>(&'a [Arg]);

impl Subst for Actual<'_> {
    fn var(&self, _: u32) -> Res<Term> {
        Err("unexpected variable".into())
    }
    fn var_at(&self, v: u32, depth: u32) -> Res<Term> {
        match self.0.get(v as usize) {
            Some(Arg::Int(t)) => t.subst(&Shift(depth), 0),
            _ => Err("bad parameter in a predicate".into()),
        }
    }
    fn arr(&self, a: u32) -> Res<u32> {
        match self.0.get(a as usize) {
            Some(Arg::Arr(a)) => Ok(*a),
            _ => Err("bad slice parameter in a predicate".into()),
        }
    }
}

fn formula(f: &Formula, preds: &[Pred]) -> Res<Formula> {
    let go = |f: &Formula| formula(f, preds).map(Box::new);
    Ok(match f {
        Formula::Pred(p, args) => {
            let pred = preds.get(*p as usize).ok_or("a predicate must be declared before its use")?;
            let fits = |(k, a): (&Kind, &Arg)| matches!(k, Kind::Int) == matches!(a, Arg::Int(_));
            if pred.params.len() != args.len() || !pred.params.iter().zip(args).all(fits) {
                return Err(format!("wrong arguments for {}", pred.name));
            }
            pred.body.subst(&Actual(args), 0)?
        }
        Formula::Not(a) => Formula::Not(go(a)?),
        Formula::And(a, b) => Formula::And(go(a)?, go(b)?),
        Formula::Or(a, b) => Formula::Or(go(a)?, go(b)?),
        Formula::Imp(a, b) => Formula::Imp(go(a)?, go(b)?),
        Formula::All(a) => Formula::All(go(a)?),
        Formula::Ex(a) => Formula::Ex(go(a)?),
        Formula::True | Formula::False | Formula::Le(..) | Formula::Eq(..) => f.clone(),
    })
}

fn formulas(list: &[Formula], preds: &[Pred]) -> Res<Vec<Formula>> {
    list.iter().map(|f| formula(f, preds)).collect()
}

fn tree(t: &Tree, preds: &[Pred]) -> Res<Tree> {
    Ok(match t {
        Tree::Leaf(t) => Tree::Leaf(t.clone()),
        Tree::If(c, a, b) => Tree::If(
            formula(c, preds)?,
            Box::new(tree(a, preds)?),
            Box::new(tree(b, preds)?),
        ),
    })
}

fn block(body: &[Stmt], preds: &[Pred]) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    for s in body {
        let kind = match &s.kind {
            StmtKind::If(c, a, b) => StmtKind::If(c.clone(), block(a, preds)?, block(b, preds)?),
            StmtKind::While(c, invs, m, b) => {
                StmtKind::While(c.clone(), formulas(invs, preds)?, m.clone(), block(b, preds)?)
            }
            StmtKind::Assert(f) => StmtKind::Assert(formula(f, preds)?),
            StmtKind::GhostIf(c, a, b) => {
                StmtKind::GhostIf(formula(c, preds)?, block(a, preds)?, block(b, preds)?)
            }
            other => other.clone(),
        };
        out.push(Stmt { line: s.line, kind });
    }
    Ok(out)
}

pub fn expand(module: &Module) -> Res<Module> {
    let mut preds: Vec<Pred> = vec![];
    for p in &module.preds {
        let body = formula(&p.body, &preds)?;
        preds.push(Pred { body, ..p.clone() });
    }
    let mut out = Module { preds: vec![], ..module.clone() };
    for s in &mut out.specs {
        s.body = tree(&s.body, &preds)?;
    }
    for f in &mut out.funcs {
        f.requires = formulas(&f.requires, &preds)?;
        f.ensures = formulas(&f.ensures, &preds)?;
        if let Body::Code(body) = &f.body {
            f.body = Body::Code(block(body, &preds)?);
        }
    }
    Ok(out)
}
