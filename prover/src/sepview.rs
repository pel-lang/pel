use super::*;

struct View<'a> {
    op: &'a Term,
    seq: &'a Term,
    start: &'a Term,
    end: &'a Term,
}

impl<'a> View<'a> {
    fn read(t: &'a Term) -> Option<Self> {
        let Kind::App(f, end) = t.kind() else {
            return None;
        };
        let Kind::App(f, start) = f.kind() else {
            return None;
        };
        let Kind::App(op, seq) = f.kind() else {
            return None;
        };
        is_const(op, "sq_sub").then_some(Self {
            op,
            seq,
            start,
            end,
        })
    }

    fn endpoint(&self, g: &Goal) -> Res<Term> {
        let mut end = self.end.clone();
        if let Some((a, diff)) = dest_binary("+", self.end) {
            if let Some((b, lower)) = dest_binary("DIFF", &diff) {
                if offset(&lower)? == offset(&a)? {
                    end = b;
                }
            }
        }
        let root = View::read(self.seq)
            .filter(|v| crate::arith::dest_numeral(v.start) == Some(0))
            .map_or(self.seq, |v| v.seq);
        let length = |t: &Term| dest_unary("sq_len", t).as_ref() == Some(root);
        if !length(&end) {
            let Some(len) = aliases(g, &end).find(|v| length(v)) else {
                return Ok(end);
            };
            end = len.clone();
        }
        let lower = offset(self.start)?;
        for sum in aliases(g, &end) {
            if let Some((start, _)) = dest_binary("+", sum) {
                if offset(&start)? == lower {
                    return Ok(sum.clone());
                }
            }
        }
        Ok(end)
    }

    fn offsets(&self) -> Res<Option<Thm>> {
        let (lo, hi) = (offset(self.start)?, offset(self.end)?);
        if &lo == self.start && &hi == self.end {
            return Ok(None);
        }
        let lo = crate::arith::prove(&Term::eq(self.start, &lo)?, &[])?;
        let hi = crate::arith::prove(&Term::eq(self.end, &hi)?, &[])?;
        let prefix = Term::app(self.op, self.seq)?;
        Thm::comb(&ap_term(&prefix, &lo)?, &hi).map(Some)
    }
}

fn aliases<'a>(g: &'a Goal, t: &'a Term) -> impl Iterator<Item = &'a Term> {
    g.asms.iter().filter_map(move |(_, fact)| {
        let (l, r) = fact.dest_eq()?;
        if l == t {
            Some(r)
        } else if r == t {
            Some(l)
        } else {
            None
        }
    })
}

fn offset(t: &Term) -> Res<Term> {
    let Some((a, b)) = dest_binary("+", t) else {
        return Ok(t.clone());
    };
    let (mut a, mut b) = (offset(&a)?, offset(&b)?);
    if crate::arith::dest_numeral(&a).is_some() && crate::arith::dest_numeral(&b).is_none() {
        std::mem::swap(&mut a, &mut b);
    }
    let op = crate::syntax::strip_app(t).0;
    Term::app(&Term::app(&op, &a)?, &b)
}

fn chain(before: Option<Thm>, step: Thm) -> Res<Thm> {
    match before {
        Some(th) => Thm::trans(&th, &step),
        None => Ok(step),
    }
}

impl Context {
    fn compose_view(&self, g: &Goal, v: &View) -> Res<Option<Thm>> {
        let Some(inner) = View::read(v.seq) else {
            return Ok(None);
        };
        let prefix = crate::arith::dest_numeral(inner.start) == Some(0);
        let name = if prefix {
            "sq_sub_prefix"
        } else {
            "sq_sub_compose"
        };
        let Some(mut rule) = self.thms.get(name).cloned() else {
            return Ok(None);
        };
        rule = spec(inner.seq, &rule)?;
        if !prefix {
            rule = spec(inner.start, &rule)?;
        }
        for t in [inner.end, v.start, v.end] {
            rule = spec(t, &rule)?;
        }
        while let Some((premise, _)) = dest_binary("==>", rule.concl()) {
            let Ok(bound) = self.script(g, &premise, "assumption | arith | { diffs; arith }")
            else {
                return Ok(None);
            };
            rule = mp(&rule, &bound)?;
        }
        let next = rhs(&rule)?;
        if View::read(&next).is_none_or(|outer| outer.seq != inner.seq) {
            return Err("unexpected slice composition result".into());
        }
        Ok(Some(rule))
    }

    pub(super) fn view_equality(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        let Some(view) = View::read(t) else {
            return Ok(None);
        };
        let mut result = None;
        let mut current = t.clone();
        let end = view.endpoint(g)?;
        if &end != view.end {
            let goal = Term::eq(view.end, &end)?;
            if let Ok(eq) = self.script(g, &goal, "assumption | arith | { diffs; arith }") {
                let f = Term::app(&Term::app(view.op, view.seq)?, view.start)?;
                let step = ap_term(&f, &eq)?;
                current = rhs(&step)?;
                result = Some(step);
            }
        }
        while let Some(v) = View::read(&current) {
            if let Some(step) = self.compose_view(g, &v)? {
                current = rhs(&step)?;
                result = Some(chain(result, step)?);
            } else {
                if let Some(step) = v.offsets()? {
                    result = Some(chain(result, step)?);
                }
                break;
            }
        }
        Ok(result)
    }

    fn view_conv(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        let Kind::App(f, x) = t.kind() else {
            return Ok(None);
        };
        if View::read(t).is_some() {
            return self.view_equality(g, t);
        }
        Ok(match (self.view_conv(g, f)?, self.view_conv(g, x)?) {
            (None, None) => None,
            (Some(th), None) => Some(ap_thm(&th, x)?),
            (None, Some(th)) => Some(ap_term(f, &th)?),
            (Some(l), Some(r)) => Some(Thm::comb(&l, &r)?),
        })
    }

    pub(super) fn canonical_views(&self, g: &Goal) -> Res<Option<Thm>> {
        if !has_const(&g.concl, "sq_sub") {
            return Ok(None);
        }
        let Some(step) = self.view_conv(g, &g.concl)? else {
            return Ok(None);
        };
        let selected = self.ifs_conv(g, &rhs(&step)?, &|_| true)?;
        Thm::trans(&step, &selected).map(Some)
    }
}

#[test]
fn composition_requires_both_bounds() -> Res<()> {
    let mut script = crate::script::Script::new()?;
    for theory in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
        include_str!("../theories/seq.thy"),
    ] {
        script.load(theory)?;
    }
    let goal = Goal {
        asms: Default::default(),
        concl: term("T")?,
    };
    let convert = |s: &str| script.ctx.view_equality(&goal, &term(s)?);
    for (src, dst) in [
        ("sq_sub (sq_sub s 0 8) 2 8", "sq_sub s 2 8"),
        ("sq_sub (sq_sub s 2 9) 1 7", "sq_sub s (2 + 1) (2 + 7)"),
        ("sq_sub (sq_sub s 2 9) 7 7", "sq_sub s (2 + 7) (2 + 7)"),
        ("sq_sub s (3 + x) (x + 6)", "sq_sub s (x + 3) (x + 6)"),
    ] {
        let th = convert(src)?.ok_or("expected slice equality")?;
        assert_eq!(th.concl(), &Term::eq(&term(src)?, &term(dst)?)?);
        assert!(th.hyps().is_empty());
    }
    for src in [
        "sq_sub (sq_sub s 0 5) 2 6",
        "sq_sub (sq_sub s 2 9) 1 8",
        "sq_sub (sq_sub s 2 9) 7 1",
        "sq_sub (sq_sub s a b) i j",
        "sq_sub s 0 (x + DIFF y x)",
    ] {
        assert!(convert(src)?.is_none(), "{src}");
    }
    Ok(())
}
