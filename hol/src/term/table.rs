use super::{make, Kind, Name, Term, Type};
use crate::Res;

enum Entry {
    Leaf(Term),
    Bound(u32),
    App(usize, usize),
    Abs(usize),
}

#[derive(Default)]
pub struct Table<'a> {
    rows: Vec<Entry>,
    binders: Vec<(&'a str, Type, usize)>,
    memo: Vec<Option<Term>>,
}

impl<'a> Table<'a> {
    pub fn with_capacity(terms: usize, binders: usize) -> Self {
        Self {
            rows: Vec::with_capacity(terms),
            binders: Vec::with_capacity(binders),
            memo: Vec::with_capacity(terms),
        }
    }

    fn push(&mut self, entry: Entry) {
        self.rows.push(entry);
        self.memo.push(None);
    }

    pub fn leaf(&mut self, term: Term) -> Res<()> {
        term.closed()?;
        self.push(Entry::Leaf(term));
        Ok(())
    }

    pub fn bound(&mut self, index: usize) -> Res<()> {
        let i = u32::try_from(index).map_err(|_| "bad bound variable")?;
        i.checked_add(1).ok_or("bad bound variable")?;
        self.push(Entry::Bound(i));
        Ok(())
    }

    pub fn app(&mut self, f: usize, x: usize) -> Res<()> {
        if f.max(x) >= self.rows.len() {
            return Err("bad application reference".into());
        }
        if let (Entry::Leaf(left), Entry::Leaf(right)) = (&self.rows[f], &self.rows[x]) {
            self.push(Entry::Leaf(Term::app(left, right)?));
        } else {
            self.push(Entry::App(f, x));
        }
        Ok(())
    }

    pub fn abs(&mut self, name: &'a str, ty: Type, body: usize) -> Res<()> {
        if body >= self.rows.len() {
            return Err("bad abstraction reference".into());
        }
        ty.dest_fun().ok_or("bad abstraction")?.0.check()?;
        self.push(Entry::Abs(self.binders.len()));
        self.binders.push((name, ty, body));
        Ok(())
    }

    pub fn root(&mut self, index: usize, mut rename: impl FnMut(&str) -> Name) -> Res<Term> {
        let term = Self::build(
            &self.rows,
            &self.binders,
            &mut self.memo,
            index,
            &mut vec![],
            &mut rename,
        )?;
        term.closed()?;
        Ok(term)
    }

    fn build(
        rows: &[Entry],
        binders: &[(&'a str, Type, usize)],
        memo: &mut [Option<Term>],
        n: usize,
        env: &mut Vec<Type>,
        rename: &mut impl FnMut(&str) -> Name,
    ) -> Res<Term> {
        let row = rows.get(n).ok_or("bad term number")?;
        if env.is_empty() {
            if let Some(t) = memo[n].as_ref().filter(|t| t.is_closed()) {
                return Ok(t.clone());
            }
        }
        let t = match row {
            Entry::Leaf(t) => return Ok(t.clone()),
            Entry::Bound(i) => {
                let at = env
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or("bad bound variable")?;
                if let Some(t) = memo[n].as_ref().filter(|t| t.ty() == &env[at]) {
                    return Ok(t.clone());
                }
                make(Kind::Bound(*i), env[at].clone())
            }
            Entry::App(f, x) => Term::checked_app(
                Self::build(rows, binders, memo, *f, env, rename)?,
                Self::build(rows, binders, memo, *x, env, rename)?,
            )?,
            Entry::Abs(index) => {
                let (hint, ty, body) = &binders[*index];
                let (arg, result) = ty.dest_fun().ok_or("bad abstraction")?;
                let name = rename(hint);
                env.push(arg.clone());
                let body = Self::build(rows, binders, memo, *body, env, rename)?;
                env.pop();
                if body.ty() != result {
                    return Err("wrong abstraction result".into());
                }
                make(Kind::Abs(name, body), ty.clone())
            }
        };
        if env.is_empty() || matches!(row, Entry::Bound(_)) {
            memo[n] = Some(t.clone());
        }
        Ok(t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hint(s: &str) -> Name {
        s.into()
    }

    #[test]
    fn shared_indices_take_their_types_from_the_enclosing_binders() -> Res<()> {
        let mut table = Table::default();
        let b = Type::bool();
        let a = Type::Var("'a".into());
        table.bound(0)?;
        table.bound(1)?;
        table.abs("u", Type::fun(b.clone(), b.clone()), 0)?;
        table.abs("u", Type::fun(a.clone(), a.clone()), 0)?;
        table.abs("u", Type::fun(a.clone(), b.clone()), 1)?;
        table.abs(
            "u",
            Type::fun(b.clone(), Type::fun(a.clone(), b.clone())),
            4,
        )?;
        let x = Term::var("x", b)?;
        let y = Term::var("y", a)?;
        assert_eq!(table.root(2, hint)?, Term::abs(&x, &x)?);
        assert_eq!(table.root(3, hint)?, Term::abs(&y, &y)?);
        assert_eq!(table.root(5, hint)?, Term::abs(&x, &Term::abs(&y, &x)?)?);
        assert!(table.root(4, hint).is_err());
        assert!(table.root(0, hint).is_err());
        assert!(table.root(1, hint).is_err());
        Ok(())
    }

    #[test]
    fn hint_collisions_do_not_capture_free_variables() -> Res<()> {
        let mut table = Table::default();
        let b = Type::bool();
        let f = Term::var("x%1", Type::fun(b.clone(), b.clone()))?;
        let x = Term::var("x%1", b.clone())?;
        table.leaf(x.clone())?;
        table.leaf(f.clone())?;
        table.bound(0)?;
        table.app(1, 0)?;
        table.abs("x", f.ty().clone(), 3)?;
        table.app(1, 2)?;
        table.abs("x", f.ty().clone(), 5)?;
        table.app(6, 0)?;
        let mut calls = vec![];
        let mut rename = |s: &str| {
            calls.push(s.to_owned());
            "x%1".into()
        };
        let free = table.root(4, &mut rename)?;
        let bound = table.root(6, &mut rename)?;
        assert!(free.has_free(&x));
        assert!(!bound.has_free(&x));
        assert_eq!(free.open(&Term::var("z", b)?)?, Term::app(&f, &x)?);
        assert_eq!(bound.open(&x)?, Term::app(&f, &x)?);
        assert_eq!(table.root(7, &mut rename)?, Term::app(&bound, &x)?);
        assert_eq!(table.root(7, &mut rename)?, Term::app(&bound, &x)?);
        assert_eq!(calls, ["x", "x"]);
        Ok(())
    }

    #[test]
    fn rejects_loose_malformed_and_ill_typed_nodes() -> Res<()> {
        let mut table = Table::default();
        let b = Type::bool();
        let a = Type::Var("'a".into());
        let unknown = Type::App("bad".into(), [].into());
        let x = Term::var("x", b.clone())?;
        let closed = Term::abs(&x, &x)?;
        let Kind::Abs(_, loose) = closed.kind() else {
            unreachable!()
        };
        assert!(table.leaf(loose.clone()).is_err());
        assert!(table.app(0, 0).is_err());
        assert!(table.abs("x", closed.ty().clone(), 0).is_err());
        assert!(table.bound(usize::MAX).is_err());
        assert!(table.bound(u32::MAX as usize).is_err());
        table.leaf(x.clone())?;
        table.leaf(closed.clone())?;
        assert!(table.app(1, 2).is_err());
        assert!(table.abs("x", b.clone(), 0).is_err());
        assert!(table.abs("x", Type::fun(unknown, b.clone()), 0).is_err());
        assert!(table.app(0, 0).is_err());
        assert!(table.app(1, 1).is_err());
        table.bound(0)?;
        table.app(2, 0)?;
        table.abs("x", Type::fun(b.clone(), a), 0)?;
        table.bound(1)?;
        table.abs("x", closed.ty().clone(), 5)?;
        table.app(1, 0)?;
        for n in [2, 3, 4, 5, 6, 8, usize::MAX] {
            assert!(table.root(n, hint).is_err());
        }
        assert_eq!(table.root(7, hint)?, Term::app(&closed, &x)?);
        Ok(())
    }
}
