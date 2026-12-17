use super::*;
use crate::syntax::strip_app;

#[derive(Default)]
pub(super) struct Marks(pel_hol::term::FxMap<(Term, Assumptions), Thm>);

impl Marks {
    fn add(&mut self, key: (Term, Assumptions), th: &Thm) {
        if key.0 != *th.concl() {
            return;
        }
        if self.0.len() >= 512 {
            self.0.clear();
        }
        self.0.insert(key, th.clone());
    }
}

impl Context {
    pub(super) fn sx_mark(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Option<Thm>> {
        let Some((_, a)) = super::sep::tri_args(&g.concl) else { return Ok(None) };
        let (c, b) = strip_app(&a[1]);
        if !is_const(&c, "cst") || b.len() != 5 {
            return Ok(None);
        }
        let (sh, sa) = strip_app(&b[4]);
        if !is_const(&sh, "stars") || sa.is_empty() {
            return Ok(None);
        }
        for (n, t) in &g.asms {
            if !n.starts_with("smk") {
                continue;
            }
            let (_, m) = strip_app(t);
            if m.len() != 3 || m[0] != b[0] {
                continue;
            }
            let mut fact = rhs(&beta_norm(&Term::app(&Term::app(&m[2], &b[1])?, &sa[0])?)?)?;
            let mut names = defs.to_vec();
            names.push("pseq_def".to_string());
            let mut subs = vec![];
            reg_terms(&fact, &b[1], &mut subs);
            for t in subs {
                if let Ok(cv) = self.sx_simp(g, &names, &t) {
                    fact = replace_sub(&fact, &t, &rhs(&cv)?)?;
                }
            }
            let hold = match strip_app(t).0.kind() {
                Kind::Const(c) => self.thms.get(&c.to_string().replace("_mark", "_hold_def")).cloned(),
                _ => None,
            };
            let held = match (dest_unary("!", &fact), &hold) {
                (Some(_), Some(d)) => spec(&fact, d).ok().and_then(|eq| eq.concl().dest_eq().map(|(l, _)| l.clone())),
                _ => None,
            };
            let folded = match has_sq_of(&fact) {
                true => {
                    let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                    self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(&fact)).and_then(|cv| rhs(&cv)).ok()
                }
                false => None,
            };
            if is_const(&fact, "T") || g.asms.iter().any(|(_, x)| *x == fact || held.as_ref() == Some(x) || folded.as_ref() == Some(x)) {
                continue;
            }
            let goal = binary("/\\", &Term::eq(&m[1], &m[1])?, &fact)?;
            let key = (fact.clone(), g.asms.clone());
            let cached = self.marks.borrow().0.get(&key).cloned();
            let th = match cached {
                Some(th) => th,
                None => {
                    let th = conjunct2(&k(&g.to(&goal))?)?;
                    self.marks.borrow_mut().add(key, &th);
                    th
                }
            };
            let mut th = th;
            if let (Some(_), Some(Ok(held))) = (dest_unary("!", &fact), hold.map(|d| spec(&fact, &d).and_then(|eq| Thm::eq_mp(&sym(&eq)?, &th)))) {
                th = held;
            }
            let fold = |t: Thm| -> Thm {
                if !has_sq_of(t.concl()) {
                    return t;
                }
                let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                match self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(t.concl())).and_then(|cv| Thm::eq_mp(&cv, &t)) {
                    Ok(u) if !is_const(u.concl(), "T") => u,
                    _ => t,
                }
            };
            let mut sub = g.clone();
            let name = (0..).map(|i| format!("hf{n}x{i}")).find(|x| !g.asms.iter().any(|(y, _)| y == x)).unwrap_or_default();
            let mut more = vec![fold(th.clone())];
            sub.asms.push((name.clone(), more[0].concl().clone()));
            let parts = conjuncts(&th)?;
            if parts.len() > 1 && parts.last().is_some_and(|l| dest_binary("==>", l.concl()).is_none()) && parts[0].concl().dest_eq().is_some_and(|(a, b)| a == b) {
                for (i, c) in parts.into_iter().enumerate() {
                    if c.concl().dest_eq().is_some_and(|(a, b)| a == b) {
                        continue;
                    }
                    let c = fold(c);
                    sub.asms.push((format!("{name}e{i}"), c.concl().clone()));
                    more.push(c);
                }
            }
            if let Some(last) = conjuncts(&th)?.pop() {
                if let Some((pre, _)) = dest_binary("==>", last.concl()) {
                    let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                    let cv = match has_sq_of(&pre) {
                        true => self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(&pre)).ok(),
                        false => None,
                    };
                    let want = match &cv {
                        Some(c) => rhs(c)?,
                        None => pre.clone(),
                    };
                    let ask = binary("/\\", &Term::eq(&m[1], &m[1])?, &want)?;
                    let got = k(&sub.to(&ask)).and_then(|t| conjunct2(&t)).and_then(|t| match &cv {
                        Some(c) => Thm::eq_mp(&sym(c)?, &t),
                        None => Ok(t),
                    });
                    if let Ok(pt) = got {
                        for (i, c) in conjuncts(&mp(&last, &pt)?)?.into_iter().enumerate() {
                            let c = fold(c);
                            sub.asms.push((format!("{name}e{i}"), c.concl().clone()));
                            more.push(c);
                        }
                    }
                }
            }
            if std::env::var("PEL_SX_TRACE").is_ok() {
                for c in &more {
                    eprintln!("sxf {}", show(c.concl()).chars().take(700).collect::<String>());
                }
            }
            let mut rest = self.sx(&sub, defs, first, k)?;
            for c in more.iter().rev() {
                rest = prove_hyp(c, &rest)?;
            }
            return Ok(Some(rest));
        }
        Ok(None)
    }

    pub(super) fn sx_case(&self, g: &Goal, a: &Term) -> Option<Thm> {
        let cases = g.asms.iter().any(|(_, t)| dest_binary("==>", t).is_some_and(|(p, _)| !head_is_tri(&p)));
        if !cases || std::env::var("PEL_SX_CASE").is_ok_and(|v| v == "0") {
            return None;
        }
        self.script(g, a, "focus [h]; brief { auto }").ok()
    }

    pub(super) fn subst_at(&self, g: &Goal, n: &str, k: Next) -> Res<Thm> {
        let eq = self.lookup(g, n)?;
        let Some((x, _)) = eq.concl().dest_eq() else { return Err("subst_at: not an equation".into()) };
        let s = self.simplifier(g, &[n.to_string()], true, false)?;
        let mut sub = g.clone();
        let mut facts = vec![];
        for (m, t) in &g.asms {
            if m == n || !t.has_free(&x) {
                continue;
            }
            let c = s.conv(t)?;
            if rhs(&c)? != *t {
                facts.push(Thm::eq_mp(&c, &Thm::assume(t)?)?);
            }
        }
        sub.asms.retain(|(m, t)| m == n || !t.has_free(&x));
        let got = self.add_all(&sub, &facts, k)?;
        Ok(got)
    }

    pub(super) fn unhold(&self, g: &Goal, k: Next) -> Res<Thm> {
        let mut facts = vec![];
        for (n, t) in &g.asms {
            let (h, a) = strip_app(t);
            let Kind::Const(c) = h.kind() else { continue };
            let c = c.to_string();
            if a.len() != 1 || !c.ends_with("_hold") || g.asms.iter().any(|(m, _)| *m == format!("{n}u")) {
                continue;
            }
            let Some(d) = self.thms.get(&format!("{c}_def")) else { continue };
            if let Ok(th) = spec(&a[0], d).and_then(|eq| Thm::eq_mp(&eq, &Thm::assume(t)?)) {
                facts.push((format!("{n}u"), th));
            }
        }
        self.add_named(g, &facts, k)
    }

    fn add_named(&self, g: &Goal, facts: &[(String, Thm)], k: Next) -> Res<Thm> {
        match facts.split_first() {
            None => k(g),
            Some(((n, th), rest)) => self.add(g, Some(n), th, &mut |sub| self.add_named(sub, rest, k)),
        }
    }

    pub(super) fn fit(&self, g: &Goal) -> Res<Thm> {
        let (gh, ga) = strip_app(&g.concl);
        if !matches!(gh.kind(), Kind::Const(c) if c.to_string().starts_with("spec_")) || ga.is_empty() {
            return Err("fit: the goal is not an application".into());
        }
        let by = "once { wordsr [] }; close";
        let mut cands = vec![];
        for (_, t) in &g.asms {
            let th = Thm::assume(t)?;
            split(&th, &mut cands)?;
            let head = strip_app(t).0;
            let Kind::Const(c) = head.kind() else { continue };
            if !c.to_string().ends_with("_ensures") {
                continue;
            }
            let Some(d) = self.thms.get(&format!("{c}_def")) else { continue };
            if let Ok(eq) = Simp::new(std::slice::from_ref(d)).and_then(|s| s.conv(t)) {
                if rhs(&eq)? != *t {
                    split(&Thm::eq_mp(&eq, &th)?, &mut cands)?;
                }
            }
        }
        'next: for c in &cands {
            let t = c.concl();
            let mut prem = vec![];
            let mut body = t.clone();
            while let Some((a, b)) = dest_binary("==>", &body) {
                prem.push(a);
                body = b;
            }
            let (h, a) = strip_app(&body);
            if h != gh || a.len() != ga.len() || a == ga && prem.is_empty() {
                continue;
            }
            let mut th = c.clone();
            for p in &prem {
                match self.script(g, p, by) {
                    Ok(pt) => th = mp(&th, &pt)?,
                    Err(_) => continue 'next,
                }
            }
            let mut eq = Thm::refl(&h)?;
            for (x, y) in a.iter().zip(&ga) {
                let e = match x == y {
                    true => Thm::refl(x)?,
                    false => match self.script(g, &Term::eq(x, y)?, by) {
                        Ok(e) => e,
                        Err(_) => continue 'next,
                    },
                };
                eq = Thm::comb(&eq, &e)?;
            }
            return Thm::eq_mp(&eq, &th);
        }
        Err("fit: no assumption fits the goal".into())
    }

    pub(super) fn cross(&self, g: &Goal, defs: &[String], k: Next) -> Res<Thm> {
        let mut at = vec![];
        for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
            indices(t, &mut at);
        }
        let mut thms = vec![];
        for d in defs {
            thms.push(self.lookup(g, d)?);
        }
        let heads: std::collections::HashSet<_> = defs.iter().map(|d| d.trim_end_matches("_def")).collect();
        let unfold = Simp::new(&thms)?;
        let mut parts = vec![];
        let mut facts: Vec<Thm> = vec![];
        for (_, t) in &g.asms {
            let th = Thm::assume(t)?;
            split(&th, &mut parts)?;
            if heads.is_empty() || !mentions(t, &heads) {
                continue;
            }
            if let Ok(eq) = unfold.conv(t) {
                if rhs(&eq)? != *t {
                    let u = Thm::eq_mp(&eq, &th)?;
                    let mut more = vec![];
                    split(&u, &mut more)?;
                    for m in more {
                        if !g.asms.iter().any(|(_, a)| a == m.concl()) {
                            facts.push(m.clone());
                        }
                        parts.push(m);
                    }
                }
            }
        }
        for p in &parts {
            indices(p.concl(), &mut at);
        }
        let base = facts.len();
        for p in &parts {
            let Some(f) = dest_unary("!", p.concl()) else { continue };
            let mut seen = vec![];
            for (_, x) in &at {
                if seen.contains(x) || !f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) {
                    continue;
                }
                seen.push(x.clone());
                let th = beta_rule(&spec(x, p)?)?;
                let mut got = vec![];
                indices(th.concl(), &mut got);
                if !got.iter().any(|y| at.contains(y) && y.1 == *x) {
                    continue;
                }
                if !facts.iter().any(|f| f.concl() == th.concl()) && !g.asms.iter().any(|(_, a)| a == th.concl()) {
                    facts.push(th);
                }
            }
        }
        if facts.len() == base || facts.len() - base > 64 {
            return Err(format!("cross: {} instances", facts.len()));
        }
        let Some(num) = at.first().map(|x| x.1.ty().clone()) else { return k(g) };
        self.add_all(g, &facts, &mut |sub| self.congr(sub, &num, k))
    }

    fn congr(&self, g: &Goal, num: &Type, k: Next) -> Res<Thm> {
        let mut apps = vec![];
        for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
            applied(t, &mut apps);
        }
        let mut eqs: Vec<Thm> = vec![];
        let mut tried = vec![];
        for (i, x) in apps.iter().enumerate() {
            let (hx, ax) = strip_app(x);
            for y in &apps[i + 1..] {
                let (hy, ay) = strip_app(y);
                if hx != hy || ax.len() != ay.len() {
                    continue;
                }
                for (p, q) in ax.iter().zip(&ay) {
                    if p == q || p.ty() != num || tried.len() >= 40 || !local(p) && !local(q) {
                        continue;
                    }
                    let eq = Term::eq(p, q)?;
                    if tried.contains(&eq) || g.asms.iter().any(|(_, a)| *a == eq) {
                        continue;
                    }
                    tried.push(eq.clone());
                    if let Ok(th) = self.script(g, &eq, "close") {
                        eqs.push(th);
                    }
                }
            }
        }
        self.add_all(g, &eqs, k)
    }
}

fn applied(t: &Term, out: &mut Vec<Term>) {
    let (h, a) = strip_app(t);
    if let Kind::Const(n) = h.kind() {
        if n.to_string().starts_with("spec_") && !a.is_empty() && closed(t, 0) && !out.contains(t) {
            out.push(t.clone());
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            applied(f, out);
            applied(x, out);
        }
        Kind::Abs(_, b) => applied(b, out),
        _ => {}
    }
}

fn local(t: &Term) -> bool {
    match t.kind() {
        Kind::Var(v) => v.to_string().starts_with("v_"),
        Kind::App(f, x) => local(f) || local(x),
        Kind::Abs(_, b) => local(b),
        _ => false,
    }
}

fn has_sq_of(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(n) => n.as_ref() == "sq_of",
        Kind::App(f, x) => has_sq_of(f) || has_sq_of(x),
        Kind::Abs(_, b) => has_sq_of(b),
        _ => false,
    }
}

fn mentions(t: &Term, heads: &std::collections::HashSet<&str>) -> bool {
    match t.kind() {
        Kind::Const(c) => heads.contains(c.as_ref()),
        Kind::App(f, x) => mentions(f, heads) || mentions(x, heads),
        Kind::Abs(_, b) => mentions(b, heads),
        _ => false,
    }
}

fn split(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    if dest_binary("/\\", th.concl()).is_some() {
        split(&conjunct1(th)?, out)?;
        return split(&conjunct2(th)?, out);
    }
    out.push(th.clone());
    Ok(())
}

fn closed(t: &Term, depth: u32) -> bool {
    match t.kind() {
        Kind::Bound(i) => *i < depth,
        Kind::App(f, a) => closed(f, depth) && closed(a, depth),
        Kind::Abs(_, b) => closed(b, depth + 1),
        _ => true,
    }
}

fn indices(t: &Term, out: &mut Vec<(Term, Term)>) {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 && closed(&a[1], 0) && closed(&a[0], 0) {
        let p = (a[0].clone(), a[1].clone());
        if !out.contains(&p) {
            out.push(p);
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            indices(f, out);
            indices(x, out);
        }
        Kind::Abs(_, b) => indices(b, out),
        _ => {}
    }
}
fn head_is_tri(t: &Term) -> bool {
    super::sep::tri_args(t).is_some()
}

fn reg_terms(t: &Term, r: &Term, out: &mut Vec<Term>) {
    let (h, _) = strip_app(t);
    let reg = matches!(t.kind(), Kind::App(f, _) if *f == *r) || is_const(&h, "pseq");
    if reg {
        if !out.contains(t) {
            out.push(t.clone());
        }
        return;
    }
    match t.kind() {
        Kind::App(f, x) => {
            reg_terms(f, r, out);
            reg_terms(x, r, out);
        }
        Kind::Abs(_, b) => reg_terms(b, r, out),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mark_proofs_require_the_same_typed_fact_and_assumptions() -> Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("x", Type::fun(Type::bool(), Type::bool()))?;
        let p = Term::eq(&x, &x)?;
        let q = Term::eq(&y, &y)?;
        let before: Assumptions = vec![("h".into(), p.clone())].into();
        let after: Assumptions = vec![("h".into(), q.clone())].into();
        let wrong = (q.clone(), before.clone());
        let prior = (p.clone(), before.clone());
        let proof = Thm::assume(&p)?;
        let mut marks = Marks::default();
        marks.add(wrong.clone(), &proof);
        marks.add(prior.clone(), &proof);
        assert!(marks.0.get(&prior).is_some_and(|th| th.concl() == &p));
        assert!(!marks.0.contains_key(&wrong));
        assert!(!marks.0.contains_key(&(p, after)));
        Ok(())
    }
}
