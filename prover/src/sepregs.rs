use super::*;
use crate::syntax::strip_app;
use pel_hol::term::FxMap;

#[derive(Default)]
struct Regs {
    source: Option<Thm>,
    vars: Option<(Term, Term, Term)>,
    body: Option<(Thm, Term)>,
    at: Option<Thm>,
    skip: FxMap<(Term, Term), Option<Thm>>,
    reads: FxMap<Term, Thm>,
    base: Option<std::rc::Rc<crate::simp::RuleSet>>,
}

thread_local! {
    static REGS: std::cell::RefCell<Regs> = Default::default();
}

pub(super) fn on() -> bool {
    crate::request::search().regs
}

#[derive(Clone, Default)]
pub(super) struct Mark(String, String, String);

thread_local! {
    static CUR: std::cell::RefCell<(Mark, u64)> = std::cell::RefCell::new((Mark("out".into(), "-".into(), "-".into()), 0));
    static WASTE: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn swap(f: impl FnOnce(&mut Mark)) -> Mark {
    let now = pel_hol::thm::made();
    CUR.with_borrow_mut(|(m, since)| {
        if now > *since {
            crate::stats::add(&format!("rl {}|{}|{}", m.0, m.1, m.2), std::time::Duration::from_millis(now - *since));
        }
        *since = now;
        let old = m.clone();
        f(m);
        old
    })
}

fn dried(name: &str) -> String {
    match super::sepdrive::dry() {
        true => format!("~{name}"),
        false => name.to_string(),
    }
}

pub(super) fn enter() -> Mark {
    swap(|m| *m = Mark(dried("sx"), "-".into(), "-".into()))
}

pub(super) fn kind(name: &str) {
    if crate::stats::on() {
        swap(|m| *m = Mark(dried(name), "-".into(), "-".into()));
    }
}

pub(super) fn leave(old: Mark) {
    swap(|m| *m = old);
}

pub(super) fn at<T>(ctx: Option<&str>, sub: &str, f: impl FnOnce() -> T) -> T {
    if !crate::stats::on() {
        return f();
    }
    let old = swap(|m| *m = Mark(ctx.map(dried).unwrap_or_else(|| m.0.clone()), sub.to_string(), "-".into()));
    let r = f();
    swap(|m| *m = old);
    r
}

pub(super) fn tac<T>(name: &str, f: impl FnOnce() -> T) -> T {
    if !crate::stats::on() {
        return f();
    }
    let old = swap(|m| m.2 = name.to_string());
    let r = f();
    swap(|m| *m = old);
    r
}

pub(super) fn probe() -> Option<(u64, u64, String)> {
    crate::stats::on().then(|| (pel_hol::thm::made(), WASTE.get(), CUR.with_borrow(|(m, _)| format!("{}|{}", m.0, m.1))))
}

pub(super) fn wasted(p: &Option<(u64, u64, String)>) {
    let Some((from, w, label)) = p else { return };
    let spent = (pel_hol::thm::made() - from).saturating_sub(WASTE.get() - w);
    WASTE.set(WASTE.get() + spent);
    if spent > 0 {
        crate::stats::add(&format!("rw {label}"), std::time::Duration::from_millis(spent));
    }
}

pub(super) fn guard<T>(f: impl FnOnce() -> Res<T>) -> Res<T> {
    let p = probe();
    let r = f();
    if r.is_err() {
        wasted(&p);
    }
    r
}

pub(super) fn tally(key: &str, from: u64) {
    if crate::stats::on() {
        crate::stats::add(key, std::time::Duration::from_millis(pel_hol::thm::made() - from));
    }
}

pub(super) fn index(t: &Term) -> Option<(Term, Term, u128)> {
    let Kind::App(r, k) = t.kind() else { return None };
    let n = crate::arith::dest_numeral(k)?;
    let (h, a) = strip_app(r);
    if !is_const(&h, "UPDATE") || a.len() != 3 || crate::arith::dest_numeral(&a[1]).is_none() || !t.is_closed() {
        return None;
    }
    Some((r.clone(), k.clone(), n))
}

fn reads_in(t: &Term, out: &mut Vec<Term>, seen: &mut std::collections::HashSet<*const Kind>) {
    if !seen.insert(t.kind() as *const Kind) {
        return;
    }
    if index(t).is_some() {
        if !out.contains(t) {
            out.push(t.clone());
        }
        return;
    }
    if let Kind::App(f, x) = t.kind() {
        reads_in(f, out, seen);
        reads_in(x, out, seen);
    }
}

fn replaced(t: &Term, map: &FxMap<Term, Thm>) -> Res<Option<Thm>> {
    if let Some(th) = map.get(t) {
        return Ok(Some(th.clone()));
    }
    let Kind::App(f, x) = t.kind() else { return Ok(None) };
    Ok(match (replaced(f, map)?, replaced(x, map)?) {
        (None, None) => None,
        (Some(a), None) => Some(ap_thm(&a, x)?),
        (None, Some(b)) => Some(ap_term(f, &b)?),
        (Some(a), Some(b)) => Some(Thm::comb(&a, &b)?),
    })
}

#[derive(Default)]
struct Sort {
    same: Option<(Thm, Vec<Term>, Thm)>,
    swap: Option<(Thm, Vec<Term>, Thm)>,
    pairs: FxMap<(Term, Term), Option<Thm>>,
    insertions: FxMap<Vec<Term>, (Vec<Term>, Thm)>,
}

thread_local! {
    static SORT: std::cell::RefCell<Sort> = Default::default();
}

fn layer(upd: &Term, rest: &Term, d: &Term, v: &Term) -> Res<Term> {
    Term::app(&Term::app(&Term::app(upd, rest)?, d)?, v)
}

fn lift(upd: &Term, th: &Thm, d: &Term, v: &Term) -> Res<Thm> {
    ap_thm(&ap_thm(&ap_term(upd, th)?, d)?, v)
}

fn stuck(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(n) => ["UPDATE", "clob"].contains(&n.as_ref()),
        Kind::App(f, x) => {
            let (h, a) = strip_app(t);
            if is_const(&h, "kregs") && a.len() == 2 {
                return a.iter().any(|x| stuck(x) || crate::syntax::show(x).contains("kregs"));
            }
            stuck(f) || stuck(x)
        }
        Kind::Abs(_, b) => stuck(b),
        _ => false,
    }
}

fn plain(t: &Term) -> bool {
    !stuck(t) && !crate::syntax::show(t).contains("kregs")
}

impl Context {
    fn sort_rules(&self, s: &mut Sort) -> Res<bool> {
        let (Some(same), Some(swap)) = (self.thms.get("upd_same"), self.thms.get("upd_swap")) else { return Ok(false) };
        let fresh = |slot: &Option<(Thm, Vec<Term>, Thm)>, src: &Thm| slot.as_ref().is_some_and(|x| std::ptr::eq(x.0.step(), src.step()));
        if fresh(&s.same, same) && fresh(&s.swap, swap) {
            return Ok(true);
        }
        *s = Sort::default();
        let ((v1, b1), (v2, b2)) = (spec_all(same)?, spec_all(swap)?);
        if v1.len() != 4 || v2.len() != 5 {
            return Ok(false);
        }
        *s = Sort { same: Some((same.clone(), v1, b1)), swap: Some((swap.clone(), v2, b2)), ..Default::default() };
        Ok(true)
    }

    fn sort_pair(&self, s: &mut Sort, d: &Term, e: &Term) -> Res<Option<Thm>> {
        let key = (d.clone(), e.clone());
        if let Some(th) = s.pairs.get(&key) {
            return Ok(th.clone());
        }
        let (_, vars, body) = s.swap.clone().ok_or("regs: no rule")?;
        let th = Thm::inst(&[(vars[1].clone(), d.clone()), (vars[2].clone(), e.clone())], &body)?;
        let base = Simp::based(&[], &self.base_rules()?)?;
        let got = (|| -> Res<Option<Thm>> {
            let Some((lt, _)) = dest_binary("==>", th.concl()) else { return Ok(None) };
            let cv = base.conv(&lt)?;
            if !is_const(&rhs(&cv)?, "T") {
                return Ok(None);
            }
            let th = mp(&th, &eqt_elim(&cv)?)?;
            let r = rhs(&th)?;
            let Kind::App(f, a0) = r.kind() else { return Ok(None) };
            let fix = base.conv(a0)?;
            if rhs(&fix)? != vars[3] {
                return Ok(None);
            }
            Ok(Some(Thm::trans(&th, &ap_term(f, &fix)?)?))
        })()?;
        s.pairs.insert(key, got.clone());
        Ok(got)
    }

    fn sort_insert(&self, s: &mut Sort, upd: &Term, chain: &Term, d: &Term, dn: u128, v: &Term) -> Res<Option<(Option<Thm>, Term)>> {
        let whole = layer(upd, chain, d, v)?;
        let (h, a) = strip_app(chain);
        if !is_const(&h, "UPDATE") || a.len() != 3 {
            return Ok(Some((None, whole)));
        }
        let Some(en) = crate::arith::dest_numeral(&a[1]) else { return Ok(None) };
        if en < dn {
            return Ok(Some((None, whole)));
        }
        if en == dn {
            let (_, vars, body) = s.same.clone().ok_or("regs: no rule")?;
            let th = Thm::inst(&[(vars[0].clone(), a[0].clone()), (vars[1].clone(), d.clone()), (vars[2].clone(), a[2].clone()), (vars[3].clone(), v.clone())], &body)?;
            let out = rhs(&th)?;
            return Ok(Some((Some(th), out)));
        }
        let Some(pair) = self.sort_pair(s, d, &a[1])? else { return Ok(None) };
        let vars = s.swap.as_ref().map(|x| x.1.clone()).ok_or("regs: no rule")?;
        let sw = Thm::inst(&[(vars[0].clone(), a[0].clone()), (vars[3].clone(), a[2].clone()), (vars[4].clone(), v.clone())], &pair)?;
        let Some((inner, t2)) = self.sort_insert(s, upd, &a[0], d, dn, v)? else { return Ok(None) };
        let out = layer(upd, &t2, &a[1], &a[2])?;
        let th = match inner {
            None => sw,
            Some(i) => Thm::trans(&sw, &lift(upd, &i, &a[1], &a[2])?)?,
        };
        Ok(Some((Some(th), out)))
    }

    fn insert_register(&self, s: &mut Sort, upd: &Term, chain: &Term, d: &Term, dn: u128, v: &Term) -> Res<Option<(Option<Thm>, Term)>> {
        let mut key = vec![upd.clone(), d.clone()];
        let mut args = vec![v.clone()];
        let mut rest = chain.clone();
        while key.len() < 18 {
            let (h, a) = strip_app(&rest);
            if h != *upd || a.len() != 3 {
                break;
            }
            let Some(en) = crate::arith::dest_numeral(&a[1]) else { return Ok(None) };
            if en < dn {
                break;
            }
            key.push(a[1].clone());
            args.push(a[2].clone());
            rest = a[0].clone();
            if en == dn {
                break;
            }
        }
        if key.len() < 4 || key.len() == 18 {
            return self.sort_insert(s, upd, chain, d, dn, v);
        }
        args.push(rest);
        if !s.insertions.contains_key(&key) {
            let vars = args.iter().enumerate().map(|(i, a)| Term::var(&format!("sort%{i}"), a.ty().clone())).collect::<Res<Vec<_>>>()?;
            let mut input = vars.last().unwrap().clone();
            for (ix, value) in key[2..].iter().zip(&vars[1..]).rev() {
                input = layer(upd, &input, ix, value)?;
            }
            let Some((Some(th), _)) = self.sort_insert(s, upd, &input, d, dn, &vars[0])? else { return Ok(None) };
            if s.insertions.len() >= 512 {
                s.insertions.clear();
            }
            s.insertions.insert(key.clone(), (vars, th));
            crate::stats::count("register insertion rule");
        } else {
            crate::stats::count("reused register insertion");
        }
        let (vars, template) = &s.insertions[&key];
        let map: Vec<_> = vars.iter().cloned().zip(args).collect();
        let th = Thm::inst(&map, template)?;
        let out = rhs(&th)?;
        Ok(Some((Some(th), out)))
    }

    pub(super) fn reg_sort(&self, t: &Term) -> Res<Option<Thm>> {
        let mut layers = vec![];
        let mut cur = t.clone();
        let mut upd = None;
        loop {
            let (h, a) = strip_app(&cur);
            if !is_const(&h, "UPDATE") || a.len() != 3 {
                break;
            }
            let Some(dn) = crate::arith::dest_numeral(&a[1]) else { return Ok(None) };
            if !plain(&a[2]) {
                return Ok(None);
            }
            layers.push((a[1].clone(), dn, a[2].clone()));
            upd = Some(h);
            cur = a[0].clone();
        }
        let Some(upd) = upd else { return Ok(None) };
        if stuck(&cur) {
            return Ok(None);
        }
        let from = pel_hol::thm::made();
        let got = SORT.with_borrow_mut(|s| -> Res<Option<Thm>> {
            if !self.sort_rules(s)? {
                return Ok(None);
            }
            if s.pairs.len() > 4096 {
                s.pairs.clear();
            }
            let mut sorted = cur.clone();
            let mut th: Option<Thm> = None;
            for (d, dn, v) in layers.iter().rev() {
                let lifted = match &th {
                    Some(th) => Some(lift(&upd, th, d, v)?),
                    None => None,
                };
                let Some((ins, next)) = self.insert_register(s, &upd, &sorted, d, *dn, v)? else { return Ok(None) };
                th = match (lifted, ins) {
                    (Some(a), Some(b)) => Some(Thm::trans(&a, &b)?),
                    (a, b) => a.or(b),
                };
                sorted = next;
            }
            Ok(Some(match th {
                Some(th) => th,
                None => Thm::refl(t)?,
            }))
        });
        tally("rc sort", from);
        got.map(|th| th.filter(|th| th.concl().dest_eq().map(|p| p.0) == Some(t)))
    }

    fn reg_rules(&self, regs: &mut Regs) -> Res<bool> {
        let Some(source) = self.thms.get("upd_read") else { return Ok(false) };
        if regs.source.as_ref().is_some_and(|s| std::ptr::eq(s.step(), source.step())) {
            return Ok(regs.vars.is_some());
        }
        *regs = Regs { source: Some(source.clone()), ..Default::default() };
        let (vars, body) = spec_all(source)?;
        let [r, d, v, y] = vars.as_slice() else { return Ok(false) };
        let same = Thm::inst(&[(y.clone(), d.clone())], &body)?;
        let rules = self.base_rules()?;
        let base = Simp::based(&[], &rules)?;
        let at = Thm::trans(&same, &base.conv(&rhs(&same)?)?)?;
        if rhs(&at)? != *v {
            return Ok(false);
        }
        regs.base = Some(rules);
        regs.at = Some(at);
        regs.vars = Some((r.clone(), d.clone(), v.clone()));
        regs.body = Some((body.clone(), y.clone()));
        regs.skip.clear();
        Ok(true)
    }

}

fn reg_skip(regs: &mut Regs, d: &Term, k: &Term) -> Res<Option<Thm>> {
        let key = (d.clone(), k.clone());
        if let Some(th) = regs.skip.get(&key) {
            return Ok(th.clone());
        }
        let (body, y) = regs.body.clone().ok_or("regs: no rule")?;
        let (r, dv, _) = regs.vars.clone().ok_or("regs: no rule")?;
        let th = Thm::inst(&[(dv, d.clone()), (y, k.clone())], &body)?;
        let base = Simp::based(&[], regs.base.as_ref().ok_or("regs: no rule")?)?;
        let th = Thm::trans(&th, &base.conv(&rhs(&th)?)?)?;
        let got = match rhs(&th)? == Term::app(&r, k)? {
            true => Some(th),
            false => None,
        };
        regs.skip.insert(key, got.clone());
        Ok(got)
    }

fn reg_read(regs: &mut Regs, t: &Term) -> Res<Option<Thm>> {
        if let Some(th) = regs.reads.get(t) {
            return Ok(Some(th.clone()));
        }
        let Some((_, k, kn)) = index(t) else { return Ok(None) };
        let (rv, dv, vv) = regs.vars.clone().ok_or("regs: no rule")?;
        let mut layers: Vec<(Term, Thm)> = vec![];
        let mut cur = t.clone();
        let mut bottom: Option<Thm> = None;
        loop {
            if let Some(th) = regs.reads.get(&cur) {
                bottom = Some(th.clone());
                break;
            }
            let Kind::App(r, _) = cur.kind() else { break };
            let (h, a) = strip_app(r);
            if !is_const(&h, "UPDATE") || a.len() != 3 {
                break;
            }
            let Some(dn) = crate::arith::dest_numeral(&a[1]) else { break };
            if dn == kn {
                if a[1] != k {
                    break;
                }
                let at = regs.at.clone().ok_or("regs: no rule")?;
                bottom = Some(Thm::inst(&[(rv.clone(), a[0].clone()), (dv.clone(), k.clone()), (vv.clone(), a[2].clone())], &at)?);
                break;
            }
            let Some(skip) = reg_skip(regs, &a[1], &k)? else { break };
            let step = Thm::inst(&[(rv.clone(), a[0].clone()), (vv.clone(), a[2].clone())], &skip)?;
            let next = rhs(&step)?;
            layers.push((cur, step));
            cur = next;
        }
        let mut th = bottom;
        if th.as_ref().is_some_and(|b| b.concl().dest_eq().map(|p| p.0) != Some(&cur)) {
            return Ok(None);
        }
        for (term, step) in layers.into_iter().rev() {
            if step.concl().dest_eq().map(|p| p.0) != Some(&term) {
                return Ok(None);
            }
            let now = match th {
                Some(rest) => Thm::trans(&step, &rest)?,
                None => step,
            };
            regs.reads.insert(term, now.clone());
            th = Some(now);
        }
        Ok(th)
}

fn num_fun(t: &Term) -> bool {
    let num = crate::arith::mk_numeral(0).map(|n| n.ty().clone());
    t.ty().dest_fun().is_some_and(|(a, b)| num.as_ref().is_ok_and(|n| a == n && b == n))
}

pub(super) fn read_hook(t: &Term) -> Res<Option<crate::simp::Hooked>> {
    let (h, a) = strip_app(t);
    if !is_const(&h, "UPDATE") || a.get(1).and_then(crate::arith::dest_numeral).is_none() {
        return Ok(None);
    }
    if a.len() == 3 {
        return Ok(num_fun(t).then_some(crate::simp::Hooked::Keep));
    }
    if a.len() != 4 || !num_fun(&a[0]) || index(t).is_none() {
        return Ok(None);
    }
    let from = pel_hol::thm::made();
    let got = REGS.with_borrow_mut(|regs| -> Res<Option<Thm>> {
        if regs.base.is_none() || regs.vars.is_none() {
            return Ok(None);
        }
        if regs.reads.len() > 200_000 {
            regs.reads.clear();
        }
        Ok(reg_read(regs, t)?.filter(|th| th.concl().dest_eq().map(|p| p.0) == Some(t)))
    });
    tally("rc hook", from);
    Ok(got?.map(crate::simp::Hooked::Read))
}

impl Context {
    pub(super) fn reads_on(&self) -> Res<bool> {
        REGS.with_borrow_mut(|regs| self.reg_rules(regs))
    }

    pub(super) fn reg_reads(&self, t: &Term) -> Res<Option<Thm>> {
        let mut found = vec![];
        reads_in(t, &mut found, &mut Default::default());
        if found.is_empty() {
            return Ok(None);
        }
        let from = pel_hol::thm::made();
        let got = REGS.with_borrow_mut(|regs| -> Res<Option<Thm>> {
            if !self.reg_rules(regs)? {
                return Ok(None);
            }
            if regs.reads.len() > 200_000 {
                regs.reads.clear();
            }
            let mut map = FxMap::default();
            for x in &found {
                if let Some(th) = reg_read(regs, x)? {
                    map.insert(x.clone(), th);
                }
            }
            if map.is_empty() {
                return Ok(None);
            }
            Ok(replaced(t, &map)?.filter(|th| th.concl().dest_eq().map(|p| p.0) == Some(t)))
        });
        tally("rc reads", from);
        got
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup() -> Res<crate::script::Script> {
        let mut script = crate::script::Script::new()?;
        for text in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
            script.load(text)?;
        }
        script.load("define BIT0 n = n + n;\ndefine BIT1 n = SUC (n + n);")?;
        script.load("define UPDATE (s:num -> 'a) x v = \\y. if y = x then v else s y;")?;
        Ok(script)
    }

    fn num(n: u128) -> Term {
        crate::arith::mk_numeral(n).unwrap()
    }

    fn regs(ctx: &mut Context, pairs: &[(u128, u128)]) -> Res<Regs> {
        let source = Thm::assume(&crate::syntax::term("!(r:num -> num) d (v:num) y. UPDATE r d v y = (if y = d then v else r y)")?)?;
        ctx.thms.insert("upd_read".into(), source.clone());
        let (r, d, v) = (crate::syntax::term("(r:num -> num)")?, crate::syntax::term("(d:num)")?, crate::syntax::term("(v:num)")?);
        let at = Thm::assume(&crate::syntax::term("UPDATE (r:num -> num) d (v:num) d = v")?)?;
        let mut out = Regs { source: Some(source), vars: Some((r, d, v)), at: Some(at), ..Default::default() };
        for (dn, kn) in pairs {
            let th = Thm::assume(&crate::syntax::term(&format!("UPDATE (r:num -> num) {dn} (v:num) {kn} = r {kn}"))?)?;
            out.skip.insert((num(*dn), num(*kn)), Some(th));
        }
        Ok(out)
    }

    #[test]
    fn reads_find_only_closed_numeral_lookups_in_update_chains() -> Res<()> {
        let _script = setup()?;
        let upd = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 3 7) 5 9")?;
        let read = Term::app(&upd, &num(3))?;
        assert!(index(&read).is_some());
        assert!(index(&crate::syntax::term("(r:num -> num) 3")?).is_none());
        assert!(index(&crate::syntax::term("UPDATE (r:num -> num) d 7 3")?).is_none());
        let both = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 3 7) 5 9 3 + UPDATE (UPDATE (r:num -> num) 3 7) 5 9 x")?;
        let mut found = vec![];
        reads_in(&both, &mut found, &mut Default::default());
        assert_eq!(found, vec![read]);
        Ok(())
    }

    #[test]
    fn replaced_rewrites_every_occurrence_with_the_given_equation() -> Res<()> {
        let _script = setup()?;
        let read = crate::syntax::term("UPDATE (r:num -> num) 3 7 3")?;
        let eq = Thm::assume(&Term::eq(&read, &num(7))?)?;
        let t = crate::syntax::term("UPDATE (r:num -> num) 3 7 3 + UPDATE (r:num -> num) 3 7 3")?;
        let mut map = FxMap::default();
        map.insert(read.clone(), eq);
        let th = replaced(&t, &map)?.ok_or("no rewrite")?;
        assert_eq!(rhs(&th)?, crate::syntax::term("7 + 7")?);
        assert_eq!(th.concl().dest_eq().map(|p| p.0.clone()), Some(t));
        assert!(replaced(&num(4), &map)?.is_none());
        Ok(())
    }

    #[test]
    fn a_read_walks_past_other_registers_and_is_cached_at_every_layer() -> Res<()> {
        let mut script = setup()?;
        let mut regs = regs(&mut script.ctx, &[(5, 3), (6, 3), (6, 5)])?;
        let inner = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 3 7) 5 9")?;
        let outer = crate::syntax::term("UPDATE (UPDATE (UPDATE (r:num -> num) 3 7) 5 9) 6 11")?;
        let th = reg_read(&mut regs, &Term::app(&outer, &num(3))?)?.ok_or("no read")?;
        assert_eq!(rhs(&th)?, num(7));
        assert_eq!(th.concl().dest_eq().map(|p| p.0.clone()), Some(Term::app(&outer, &num(3))?));
        assert!(regs.reads.contains_key(&Term::app(&inner, &num(3))?));
        let before = pel_hol::thm::made();
        let again = reg_read(&mut regs, &Term::app(&inner, &num(3))?)?.ok_or("no read")?;
        assert_eq!(pel_hol::thm::made(), before);
        assert_eq!(rhs(&again)?, num(7));
        let five = reg_read(&mut regs, &Term::app(&outer, &num(5))?)?.ok_or("no read")?;
        assert_eq!(rhs(&five)?, num(9));
        assert_eq!(pel_hol::thm::made() - before, 3);
        Ok(())
    }

    #[test]
    fn a_read_stops_at_an_unknown_register_file_or_a_missing_rule() -> Res<()> {
        let mut script = setup()?;
        let mut regs = regs(&mut script.ctx, &[(5, 3)])?;
        regs.skip.insert((num(4), num(3)), None);
        let chain = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 4 7) 5 9")?;
        let th = reg_read(&mut regs, &Term::app(&chain, &num(3))?)?.ok_or("no read")?;
        assert_eq!(rhs(&th)?, Term::app(&crate::syntax::term("UPDATE (r:num -> num) 4 7")?, &num(3))?);
        let open = crate::syntax::term("UPDATE (UPDATE (r:num -> num) d 8) 5 9")?;
        let th = reg_read(&mut regs, &Term::app(&open, &num(3))?)?.ok_or("no read")?;
        assert_eq!(rhs(&th)?, Term::app(&crate::syntax::term("UPDATE (r:num -> num) d 8")?, &num(3))?);
        assert!(reg_read(&mut regs, &crate::syntax::term("(r:num -> num) 3")?)?.is_none());
        Ok(())
    }
    fn sorting(ctx: &mut Context) -> Res<()> {
        let same = Thm::assume(&crate::syntax::term("!(r:num -> num) d (a:num) b. UPDATE (UPDATE r d a) d b = UPDATE r d b")?)?;
        let swap = Thm::assume(&crate::syntax::term("!(r:num -> num) d e (a:num) b. d < e ==> UPDATE (UPDATE r e a) d b = UPDATE (UPDATE r d b) e (a + 0)")?)?;
        ctx.thms.insert("upd_same".into(), same);
        ctx.thms.insert("upd_swap".into(), swap);
        let upd = strip_app(&crate::syntax::term("UPDATE (r:num -> num) 1 2")?).0;
        SORT.with_borrow_mut(|s| -> Res<()> {
            assert!(ctx.sort_rules(s)?);
            let vars = s.swap.as_ref().map(|x| x.1.clone()).ok_or("no rule")?;
            for (d, e) in [(3, 5), (4, 5), (3, 4)] {
                let l = layer(&upd, &layer(&upd, &vars[0], &num(e), &vars[3])?, &num(d), &vars[4])?;
                let r = layer(&upd, &layer(&upd, &vars[0], &num(d), &vars[4])?, &num(e), &vars[3])?;
                s.pairs.insert((num(d), num(e)), Some(Thm::assume(&Term::eq(&l, &r)?)?));
            }
            Ok(())
        })
    }

    #[test]
    fn insertion_reuses_only_the_order_of_registers() -> Res<()> {
        let mut script = setup()?;
        sorting(&mut script.ctx)?;
        for (base, a, b, c) in [("r", "u", "v", "w"), ("q", "w", "u", "v"), ("k", "42", "9", "7")] {
            let chain = crate::syntax::term(&format!("UPDATE (UPDATE (UPDATE ({base}:num -> num) 4 {a}) 5 {b}) 3 {c}"))?;
            let expected = crate::syntax::term(&format!("UPDATE (UPDATE (UPDATE ({base}:num -> num) 3 {c}) 4 {a}) 5 {b}"))?;
            let got = script.ctx.reg_sort(&chain)?.ok_or("no sort")?;
            assert_eq!(got.concl(), &Term::eq(&chain, &expected)?);
            SORT.with_borrow(|s| assert_eq!(s.insertions.len(), 1));
        }
        sorting(&mut script.ctx)?;
        SORT.with_borrow(|s| assert!(s.insertions.is_empty()));
        Ok(())
    }

    #[test]
    fn a_chain_is_sorted_by_register_and_keeps_the_last_write() -> Res<()> {
        let mut script = setup()?;
        sorting(&mut script.ctx)?;
        let chain = crate::syntax::term("UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (r:num -> num) 5 1) 3 2) 5 3) 4 x) 3 9")?;
        let th = script.ctx.reg_sort(&chain)?.ok_or("no sort")?;
        assert_eq!(th.concl().dest_eq().map(|p| p.0.clone()), Some(chain));
        assert_eq!(rhs(&th)?, crate::syntax::term("UPDATE (UPDATE (UPDATE (r:num -> num) 3 9) 4 x) 5 3")?);
        let sorted = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 3 9) 4 x")?;
        assert_eq!(rhs(&script.ctx.reg_sort(&sorted)?.ok_or("no sort")?)?, sorted);
        Ok(())
    }

    #[test]
    fn a_chain_with_an_open_register_or_a_nested_chain_is_left_to_the_simplifier() -> Res<()> {
        let mut script = setup()?;
        sorting(&mut script.ctx)?;
        for text in ["UPDATE (UPDATE (r:num -> num) d 1) 3 2", "UPDATE (UPDATE (r:num -> num) 4 (UPDATE r 1 2 3)) 3 2", "(r:num -> num)"] {
            assert!(script.ctx.reg_sort(&crate::syntax::term(text)?)?.is_none());
        }
        Ok(())
    }

    #[test]
    fn the_simplifier_hook_reads_numeral_registers_and_keeps_register_files_folded() -> Res<()> {
        let mut script = setup()?;
        let source = Thm::assume(&crate::syntax::term("!(r:num -> num) d (v:num) y. UPDATE r d v y = (if y = d then v else r y)")?)?;
        script.ctx.thms.insert("upd_read".into(), source);
        assert!(script.ctx.reads_on()?);
        REGS.with_borrow_mut(|regs| -> Res<()> {
            let (r, _, v) = regs.vars.clone().ok_or("no rule")?;
            let upd = strip_app(&crate::syntax::term("UPDATE (r:num -> num) 1 2")?).0;
            let read = Term::app(&layer(&upd, &r, &num(5), &v)?, &num(3))?;
            let skip = Thm::assume(&Term::eq(&read, &Term::app(&r, &num(3))?)?)?;
            regs.skip.insert((num(5), num(3)), Some(skip));
            Ok(())
        })?;
        let file = crate::syntax::term("UPDATE (UPDATE (r:num -> num) 3 7) 5 9")?;
        assert!(matches!(read_hook(&file)?, Some(crate::simp::Hooked::Keep)));
        let Some(crate::simp::Hooked::Read(th)) = read_hook(&Term::app(&file, &num(3))?)? else { return Err("no read".into()) };
        assert_eq!(rhs(&th)?, num(7));
        assert!(read_hook(&Term::app(&file, &crate::syntax::term("(y:num)")?)?)?.is_none());
        assert!(read_hook(&crate::syntax::term("UPDATE (\\(y:num). F) 3 T")?)?.is_none());
        assert!(read_hook(&crate::syntax::term("UPDATE (\\(y:num). F) 3 T 3")?)?.is_none());
        Ok(())
    }
}
