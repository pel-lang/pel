use super::head::Head;
use super::record::Shape;
use super::{tokenize, Condition, Expr, Function, Parse, Parser};
use crate::model::{Cmp, Unit, Width};
use std::cell::Cell;

pub(crate) const PLACE: &str = "first_difference";
pub(crate) const RULE: &str = "first_difference_place";
pub(crate) const EQUAL: &str = "equal_slices";
const MEANING: &str = "
spec fn first_difference(a: &[u8], b: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        if first_difference(a, b, n - 1) < n - 1 { first_difference(a, b, n - 1) } else {
            if a[n - 1] == b[n - 1] { n } else { n - 1 }
        }
    }
}
lemma first_difference_place(a: &[u8], b: &[u8], n: usize)
    ensures first_difference(a, b, n) <= n,
        first_difference(a, b, n) < n
            ==> a[first_difference(a, b, n)] != b[first_difference(a, b, n)],
        forall j in 0..n: j < first_difference(a, b, n) ==> a[j] == b[j]
{
    induction n;
}
spec fn equal_slices(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && first_difference(a, b, a.len()) == a.len()
}
";

#[derive(Clone, Default, PartialEq)]
pub(super) struct Equality {
    known: Option<usize>,
    loading: bool,
    wanted: Cell<bool>,
    foreign: Cell<bool>,
}

impl Equality {
    pub(super) fn outside(&self) {
        self.foreign.set(true);
    }

    fn missing(&self) -> bool {
        self.wanted.get() && !self.foreign.get()
    }
}

pub(super) fn user_definition(name: &str) -> Result<(), String> {
    if [PLACE, EQUAL, RULE].contains(&name) {
        return Err(format!(
            "'{name}' is reserved for '==' on byte slices, choose another one"
        ));
    }
    Ok(())
}

impl Parser<'_> {
    fn sliced(&self, e: &Expr) -> Option<Unit> {
        match e {
            Expr::Old(e) => self.sliced(e),
            Expr::Name(name) | Expr::Slice(name, ..) => match self.typed(name)? {
                Shape::Slice(unit) => Some(unit),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn alike(&self, a: &Expr, op: Cmp, b: &Expr) -> Result<Option<Condition>, String> {
        let (Some(x), Some(y)) = (self.sliced(a), self.sliced(b)) else {
            return Ok(None);
        };
        if !matches!(op, Cmp::Eq | Cmp::Ne) {
            return Ok(None);
        }
        if !self.ghost {
            return Err("'==' compares slices only in contracts; in code write 'use bytes;' and call 'same(a, b)'".into());
        }
        self.equality.wanted.set(true);
        let Some(k) = self.equality.known else {
            return Ok(None);
        };
        if x != Unit::BYTE || y != Unit::BYTE {
            return Err("only slices of bytes can be compared with '==' here; say it for each element: 'a.len() == b.len()' and 'forall j in 0..a.len(): a[j] == b[j]'".into());
        }
        let truth = Expr::Variant(Width::Bool, u64::from(op == Cmp::Eq));
        let both = vec![a.clone(), b.clone()];
        Ok(Some(Condition(Expr::Spec(k, both), Cmp::Eq, truth)))
    }

    pub(super) fn user_definition(&self, name: &str) -> Result<(), String> {
        if self.equality.loading {
            Ok(())
        } else {
            user_definition(name)
        }
    }

    fn acquainted(mut self) -> Result<Self, String> {
        let own = tokenize(MEANING)?.tokens;
        let mut lines = own.into_iter().map(|t| (0, t.1)).collect();
        std::mem::swap(&mut self.tokens, &mut lines);
        self.equality.loading = true;
        self.items(&mut Vec::new())?;
        self.equality.loading = false;
        self.tokens = lines;
        self.pos = 0;
        self.equality.known = self.known(EQUAL);
        Ok(self)
    }
}

pub(super) fn headed<'a>(src: &'a str, mode: Parse<'a>) -> Result<(Function, Vec<Head>), String> {
    matching(src, mode, None)
}

pub(super) fn matching<'a>(
    src: &'a str,
    mode: Parse<'a>,
    mut saved: Option<&mut super::resume::Saved>,
) -> Result<(Function, Vec<Head>), String> {
    let mut run = |mut p: Parser<'a>, known: bool| {
        let pass = saved.as_mut().map(|bank| bank.pass(src, known));
        let found = p.continued(mode, pass);
        let found = found.map_err(|e| format!("line {}: {e}", p.line()))?;
        Ok::<_, String>((found, p.equality.missing(), p.heads))
    };
    let (found, missing, heads) = run(tokenize(src)?, false)?;
    if !missing || matches!(mode, Parse::Interface) && found.plain_contract() {
        return Ok((found, heads));
    }
    let p = tokenize(src)?.acquainted()?;
    run(p, true).map(|x| (x.0, x.2))
}
