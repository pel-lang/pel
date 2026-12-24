use super::*;
use crate::simplex::Rat;
use std::cell::Cell;
use std::collections::HashSet;

pub enum Verdict {
    Proved(Thm),
    False(String),
    Outside(String),
    Unsettled,
}

type Model = HashMap<Term, Rat>;

enum Out {
    Proof(Thm),
    Model(Model),
    Unsettled,
}

enum Clash {
    Fact(Thm),
    Split(Term),
}

#[derive(Clone, Default)]
struct State {
    rows: Vec<Thm>,
    ors: Vec<Thm>,
    yes: Vec<Thm>,
    no: Vec<Thm>,
    eqs: HashMap<Term, Thm>,
    equal: Vec<Thm>,
    seen: HashSet<Term>,
    divs: HashMap<Term, Vec<u128>>,
    linked: HashSet<(Term, u128, u128)>,
    cuts: Vec<Term>,
    done: Option<Thm>,
    strange: Option<String>,
}

fn tight(th: &Thm) -> Res<Thm> {
    let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
    let mut lin = Linear::default();
    let (row, k) = row_of(&mut lin, &a, &b)?;
    let g = row.values().fold(0, |g, c| gcd(g, *c));
    if g < 2 || k % g == 0 {
        return Ok(th.clone());
    }
    let mut parts: Vec<(usize, i128)> = row.iter().map(|(i, c)| (*i, c / g)).collect();
    parts.sort();
    let k = k.div_euclid(g);
    let goal = binary("<=", &total(&lin, &parts, false, (-k).max(0))?, &total(&lin, &parts, true, k.max(0))?)?;
    linear(&goal, std::slice::from_ref(th), 0)
}

impl State {
    fn row(&mut self, th: &Thm) -> Res<()> {
        let mut found = vec![];
        collect(th, &mut found)?;
        for th in found {
            self.rows.push(tight(&th)?);
        }
        self.terms(th.concl())
    }

    fn or(&mut self, th: Thm) -> Res<()> {
        self.terms(th.concl())?;
        self.ors.push(th);
        Ok(())
    }

    fn take(&mut self, th: &Thm) -> Res<()> {
        let c = th.concl().clone();
        if is_const(&c, "T") {
            return Ok(());
        }
        if is_const(&c, "F") {
            self.done = Some(th.clone());
            return Ok(());
        }
        if dest_binary("/\\", &c).is_some() {
            self.take(&conjunct1(th)?)?;
            return self.take(&conjunct2(th)?);
        }
        if dest_binary("\\/", &c).is_some() {
            return self.or(th.clone());
        }
        if let Some((a, b)) = dest_binary("==>", &c) {
            let na = unary("~", &a)?;
            let left = disj2(&na, &mp(th, &Thm::assume(&a)?)?)?;
            let right = disj1(&Thm::assume(&na)?, &b)?;
            return self.or(disj_cases(&em(&a)?, &left, &right)?);
        }
        if let Some((a, _)) = c.dest_eq() {
            if *a.ty() == Type::bool() {
                let (there, back) = eq_imp(th)?;
                self.take(&there)?;
                return self.take(&back);
            }
            if *a.ty() == num() {
                if self.eqs.insert(c.clone(), th.clone()).is_none() {
                    self.equal.push(th.clone());
                }
                return self.row(th);
            }
        }
        if dest_binary("<", &c).is_some() || dest_binary("<=", &c).is_some() {
            return self.row(th);
        }
        let Some(inner) = dest_unary("~", &c) else {
            self.yes.push(th.clone());
            return Ok(());
        };
        let f = not_elim(th)?;
        if is_const(&inner, "F") {
            return Ok(());
        }
        if is_const(&inner, "T") {
            self.done = Some(mp(&f, &truth()?)?);
            return Ok(());
        }
        if let Some((a, b)) = dest_binary("\\/", &inner) {
            self.take(&not_intro(&disch(&a, &mp(&f, &disj1(&Thm::assume(&a)?, &b)?)?)?)?)?;
            return self.take(&not_intro(&disch(&b, &mp(&f, &disj2(&a, &Thm::assume(&b)?)?)?)?)?);
        }
        if let Some((a, b)) = dest_binary("==>", &inner) {
            let no = Thm::assume(&unary("~", &a)?)?;
            let imp = disch(&a, &contr(&b, &mp(&not_elim(&no)?, &Thm::assume(&a)?)?)?)?;
            self.take(&ccontr(&a, &mp(&f, &imp)?)?)?;
            return self.take(&not_intro(&disch(&b, &mp(&f, &disch(&a, &Thm::assume(&b)?)?)?)?)?);
        }
        if let Some((a, b)) = dest_binary("/\\", &inner) {
            let nb = not_intro(&disch(&b, &mp(&f, &conj(&Thm::assume(&a)?, &Thm::assume(&b)?)?)?)?)?;
            let na = unary("~", &a)?;
            let left = disj2(&na, &nb)?;
            let right = disj1(&Thm::assume(&na)?, nb.concl())?;
            return self.or(disj_cases(&em(&a)?, &left, &right)?);
        }
        if let Some(a) = dest_unary("~", &inner) {
            return self.take(&ccontr(&a, &mp(&f, &Thm::assume(&inner)?)?)?);
        }
        if let Some((a, b)) = inner.dest_eq() {
            if *a.ty() == Type::bool() {
                let (na, nb) = (unary("~", a)?, unary("~", b)?);
                let (ya, yb, sa, sb) = (Thm::assume(a)?, Thm::assume(b)?, Thm::assume(&na)?, Thm::assume(&nb)?);
                let same = |x: &Thm, y: &Thm| -> Res<Thm> { mp(&f, &imp_antisym(&disch(a, x)?, &disch(b, y)?)?) };
                let both = same(&yb, &ya)?;
                let none = same(&contr(b, &mp(&not_elim(&sa)?, &ya)?)?, &contr(a, &mp(&not_elim(&sb)?, &yb)?)?)?;
                let some = binary("\\/", a, b)?;
                let low = disj_cases(&em(b)?, &disj2(a, &yb)?, &contr(&some, &none)?)?;
                self.or(disj_cases(&em(a)?, &disj1(&ya, b)?, &low)?)?;
                let few = binary("\\/", &na, &nb)?;
                let high = disj_cases(&em(b)?, &contr(&few, &both)?, &disj2(&na, &sb)?)?;
                return self.or(disj_cases(&em(a)?, &high, &disj1(&sa, &nb)?)?);
            }
            if *a.ty() == num() {
                return self.or(mp(&with("arith_ne", &[a, b])?, th)?);
            }
        }
        if dest_binary("<", &inner).is_some() || dest_binary("<=", &inner).is_some() {
            return self.row(th);
        }
        self.no.push(th.clone());
        Ok(())
    }

    fn terms(&mut self, t: &Term) -> Res<()> {
        let Kind::App(f, x) = t.kind() else { return Ok(()) };
        if dest_numeral(t).is_some() {
            return Ok(());
        }
        self.terms(f)?;
        self.terms(x)?;
        if *t.ty() != num() || self.seen.contains(t) {
            return Ok(());
        }
        let (head, args) = crate::syntax::strip_app(t);
        let Kind::Const(name) = head.kind() else { return Ok(()) };
        let facts = match (&**name, &args[..]) {
            ("COND", [c, a, b]) => vec![with("arith_cond_t", &[c, a, b])?, with("arith_cond_f", &[c, a, b])?],
            ("DIFF", [a, b]) => vec![with("arith_diff_ge", &[a, b])?],
            ("UPDATE", [f, a, v, x]) if dest_numeral(a).is_some() && dest_numeral(x).is_some() => {
                let c = Term::eq(x, a)?;
                let rest = Term::app(f, x)?;
                let short = match linear(&c, &[], 0) {
                    Ok(yes) => mp(&with("arith_cond_t", &[&c, v, &rest])?, &yes)?,
                    Err(_) => mp(&with("arith_cond_f", &[&c, v, &rest])?, &linear(&unary("~", &c)?, &[], 0)?)?,
                };
                vec![Thm::trans(&with("arith_update", &[f, a, v, x])?, &short)?]
            }
            ("UPDATE", [f, a, v, x]) => vec![with("arith_update", &[f, a, v, x])?],
            ("DIV" | "MOD", [a, n]) => {
                if !dest_numeral(n).is_some_and(|v| v > 0) {
                    self.strange.get_or_insert_with(|| crate::syntax::show(t));
                    return Ok(());
                }
                self.seen.insert(op("DIV", a, n)?);
                self.seen.insert(op("MOD", a, n)?);
                self.take(&division(a, n)?)?;
                let by = dest_numeral(n).unwrap_or(1);
                self.divisor(a, by)?;
                if let Some((x, k)) = dest_binary("DIV", a) {
                    if let Some(whole) = dest_numeral(&k).filter(|k| *k > 0).and_then(|k| k.checked_mul(by)).filter(|k| i128::try_from(*k).is_ok()) {
                        self.divisor(&x, whole)?;
                    }
                }
                return Ok(());
            }
            ("*", [a, b]) => {
                if dest_numeral(a).is_none() && dest_numeral(b).is_none() {
                    self.strange.get_or_insert_with(|| crate::syntax::show(t));
                }
                return Ok(());
            }
            _ => return Ok(()),
        };
        self.seen.insert(t.clone());
        for th in facts {
            self.take(&beta_rule(&th)?)?;
        }
        Ok(())
    }

    fn divisor(&mut self, x: &Term, n: u128) -> Res<()> {
        let known = self.divs.entry(x.clone()).or_default();
        if known.contains(&n) {
            return Ok(());
        }
        let others = known.clone();
        known.push(n);
        self.terms(&op("DIV", x, &mk_numeral(n)?)?)?;
        if let Some(low) = others.iter().copied().filter(|d| *d < n && n % d == 0).max() {
            self.link(x, low, n)?;
        }
        if let Some(high) = others.iter().copied().filter(|d| *d > n && d % n == 0).min() {
            self.link(x, n, high)?;
        }
        Ok(())
    }

    fn link(&mut self, x: &Term, low: u128, high: u128) -> Res<()> {
        if !self.linked.insert((x.clone(), low, high)) {
            return Ok(());
        }
        let (n1, n2, m) = (mk_numeral(low)?, mk_numeral(high)?, mk_numeral(high / low)?);
        let inner = op("DIV", x, &n1)?;
        let q = op("DIV", &inner, &m)?;
        self.terms(&q)?;
        let defs = [division(x, &n1)?, division(&inner, &m)?];
        let r = op("+", &op("MOD", x, &n1)?, &op("*", &n1, &op("MOD", &inner, &m)?)?)?;
        let sum = linear(&Term::eq(&op("+", &op("*", &q, &n2)?, &r)?, x)?, &defs, 0)?;
        let less = linear(&binary("<", &r, &n2)?, &defs, 0)?;
        self.take(&mp(&mp(&with("arith_div", &[x, &n2, &q, &r])?, &sum)?, &less)?)
    }

    fn sharpen(&mut self, fuel: &Cell<usize>) -> Res<()> {
        for _ in 0..40 {
            let mut lin = Linear::default();
            let Find::Cut(parts, first, last) = scan(&mut lin, &self.rows, &self.equal, &self.cuts)? else { return Ok(()) };
            self.cuts.push(mark(&lin, &parts)?);
            if first != last {
                continue;
            }
            let (p, n) = match first >= 0 {
                true => (total(&lin, &parts, true, 0)?, total(&lin, &parts, false, first)?),
                false => (total(&lin, &parts, true, -first)?, total(&lin, &parts, false, 0)?),
            };
            let mut sides = vec![];
            for goal in [binary("<=", &p, &n)?, binary("<=", &n, &p)?] {
                let mut more = self.rows.clone();
                collect(&Thm::assume(&unary("~", &goal)?)?, &mut more)?;
                match integer(&more, &self.equal, &self.cuts, fuel)? {
                    Out::Proof(th) => sides.push(ccontr(&goal, &th)?),
                    _ => break,
                }
            }
            if let [there, back] = &sides[..] {
                self.take(&mp(&mp(&with("arith_antisym", &[&p, &n])?, there)?, back)?)?;
            }
        }
        Ok(())
    }

    fn holds(&self, t: &Term, m: &Model) -> bool {
        if is_const(t, "T") || is_const(t, "F") {
            return is_const(t, "T");
        }
        if let Some(a) = dest_unary("~", t) {
            return !self.holds(&a, m);
        }
        for (name, f) in [("/\\", 0), ("\\/", 1), ("==>", 2), ("<", 3), ("<=", 4)] {
            if let Some((a, b)) = dest_binary(name, t) {
                return match f {
                    0 => self.holds(&a, m) && self.holds(&b, m),
                    1 => self.holds(&a, m) || self.holds(&b, m),
                    2 => !self.holds(&a, m) || self.holds(&b, m),
                    3 => below(value(&a, m), value(&b, m)),
                    _ => !below(value(&b, m), value(&a, m)),
                };
            }
        }
        match t.dest_eq() {
            Some((a, b)) if *a.ty() == Type::bool() => self.holds(a, m) == self.holds(b, m),
            Some((a, b)) if *a.ty() == num() => value(a, m) == value(b, m),
            _ => self.yes.iter().any(|th| th.concl() == t),
        }
    }

    fn clash(&self, m: &Model) -> Res<Option<Clash>> {
        let mut atoms = vec![];
        for th in self.rows.iter().chain(&self.ors) {
            calls(th.concl(), &mut atoms);
        }
        for th in self.ors.iter().chain(&self.yes).chain(&self.no) {
            truths(th.concl(), &mut atoms);
        }
        let mut place: HashMap<(Term, usize), usize> = HashMap::new();
        let mut groups: Vec<((Term, usize), Vec<(Term, Vec<Term>)>)> = vec![];
        for t in atoms {
            let (head, args) = crate::syntax::strip_app(&t);
            let key = (head, args.len());
            let at = *place.entry(key.clone()).or_insert(groups.len());
            if at == groups.len() {
                groups.push((key, vec![]));
            }
            groups[at].1.push((t, args));
        }
        let mut split = None;
        for ((head, _), group) in &groups {
            for i in 0..group.len() {
                for j in 0..i {
                    let ((a, xs), (b, ys)) = (&group[i], &group[j]);
                    let near = |x: &Term, y: &Term| x == y || (*x.ty() == num() && value(x, m) == value(y, m));
                    let alike = match *a.ty() == Type::bool() {
                        true => self.holds(a, m) == self.holds(b, m),
                        false => value(a, m) == value(b, m),
                    };
                    if alike || !xs.iter().zip(ys).all(|(x, y)| near(x, y)) {
                        continue;
                    }
                    let mut eq = Some(Thm::refl(head)?);
                    for (x, y) in xs.iter().zip(ys) {
                        let known = match x == y {
                            true => Some(Thm::refl(x)?),
                            false => match (self.eqs.get(&Term::eq(x, y)?), self.eqs.get(&Term::eq(y, x)?)) {
                                (Some(th), _) => Some(th.clone()),
                                (_, Some(th)) => Some(sym(th)?),
                                _ => None,
                            },
                        };
                        eq = match (eq, known) {
                            (Some(e), Some(k)) => Some(Thm::comb(&e, &k)?),
                            (None, Some(_)) => None,
                            _ => {
                                let want = Term::eq(x, y)?;
                                let size = crate::syntax::show(&want).len();
                                if split.as_ref().is_none_or(|s: &(usize, Term)| size < s.0) {
                                    split = Some((size, want));
                                }
                                None
                            }
                        };
                    }
                    if let Some(eq) = eq {
                        return Ok(Some(Clash::Fact(eq)));
                    }
                }
            }
        }
        Ok(split.map(|s| Clash::Split(s.1)))
    }
}

fn truths(t: &Term, out: &mut Vec<Term>) {
    if bound(t) {
        return;
    }
    let Kind::App(f, x) = t.kind() else { return };
    if *t.ty() == Type::bool() {
        let (head, args) = crate::syntax::strip_app(t);
        let own = match head.kind() {
            Kind::Const(n) => ["/\\", "\\/", "==>", "~", "=", "<", "<=", "!", "?", "COND"].contains(&&**n),
            Kind::Var(..) => false,
            _ => true,
        };
        if !own && args.iter().any(|a| *a.ty() == num()) {
            if !out.contains(t) {
                out.push(t.clone());
            }
            return;
        }
    }
    truths(f, out);
    truths(x, out);
}

fn division(a: &Term, n: &Term) -> Res<Thm> {
    let pos = eval(&binary("<", &mk_numeral(0)?, n)?)?.ok_or("bad divisor")?;
    mp(&with("arith_div_mod", &[a, n])?, &eqt_elim(&pos)?)
}

fn value(t: &Term, m: &Model) -> Rat {
    if let Some(n) = dest_numeral(t) {
        return Rat::int(i128::try_from(n).unwrap_or(i128::MAX));
    }
    if let Some(v) = m.get(t) {
        return *v;
    }
    if let Some(x) = dest_unary("SUC", t) {
        return value(&x, m).add(Rat::ONE).unwrap_or(Rat::ZERO);
    }
    if let Some((a, b)) = dest_binary("+", t) {
        return value(&a, m).add(value(&b, m)).unwrap_or(Rat::ZERO);
    }
    if let Some((a, b)) = dest_binary("*", t) {
        return value(&a, m).mul(value(&b, m)).unwrap_or(Rat::ZERO);
    }
    Rat::ZERO
}

fn below(a: Rat, b: Rat) -> bool {
    a.less(b).unwrap_or(false)
}

fn integer(rows: &[Thm], eqs: &[Thm], tried: &[Term], fuel: &Cell<usize>) -> Res<Out> {
    if fuel.get() == 0 {
        return Ok(Out::Unsettled);
    }
    fuel.set(fuel.get() - 1);
    let point = match rational(rows)? {
        Ok(th) => return Ok(Out::Proof(th)),
        Err(point) => point,
    };
    if point.iter().all(|p| p.1.d == 1) {
        return Ok(Out::Model(point.into_iter().collect()));
    }
    let mut lin = Linear::default();
    match scan(&mut lin, rows, eqs, tried)? {
        Find::Odd((row, k)) => return Ok(Out::Proof(odd(&lin, &row, k, rows)?)),
        Find::Cut(parts, first, last) => {
            let mut tried = tried.to_vec();
            tried.push(mark(&lin, &parts)?);
            if std::env::var("PEL_CLOSE_DEBUG").is_ok_and(|v| v == "2") {
                let text = crate::syntax::show(&mark(&lin, &parts)?);
                eprintln!("SLICE {} rows {} {first}..{last}: {}", fuel.get(), rows.len(), &text[..text.len().min(150)]);
            }
            return slices(&lin, &parts, first - 1, last, rows, eqs, &tried, fuel);
        }
        Find::Nothing => {}
    }
    let mut lin = Linear::default();
    let mut table = vec![];
    for th in rows {
        let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
        table.push(row_of(&mut lin, &a, &b)?);
    }
    let (mut lo, mut hi): (Vec<i128>, Vec<Option<i128>>) = (vec![0; lin.atoms.len()], vec![None; lin.atoms.len()]);
    for _ in 0..8 {
        let mut moved = false;
        for (row, k) in &table {
            for (&j, &c) in row.iter() {
                let mut rest = Some(-*k);
                for (&i, &d) in row.iter().filter(|p| *p.0 != j) {
                    let most = if d > 0 { hi[i].and_then(|h| d.checked_mul(h)) } else { d.checked_mul(lo[i]) };
                    rest = rest.zip(most).and_then(|(r, m)| r.checked_sub(m));
                }
                let Some(rest) = rest else { continue };
                if c > 0 {
                    let least = rest.div_euclid(c) + i128::from(rest.rem_euclid(c) != 0);
                    if least > lo[j] {
                        lo[j] = least;
                        moved = true;
                    }
                } else {
                    let most = (-rest).div_euclid(-c);
                    if most >= 0 && hi[j].is_none_or(|h| most < h) {
                        hi[j] = Some(most);
                        moved = true;
                    }
                }
            }
        }
        if !moved {
            break;
        }
    }
    let far = |t: &Term| RANK.with(|r| r.borrow().get(t).copied().unwrap_or(usize::MAX));
    let width = |t: &Term| -> i128 {
        let Some(i) = lin.atoms.iter().position(|a| a == t) else { return i128::MAX };
        hi[i].map_or(i128::MAX, |h| (h - lo[i]).max(0))
    };
    let (t, v) = point.iter().filter(|p| p.1.d != 1).min_by_key(|p| (width(&p.0), far(&p.0))).ok_or("bad point")?;
    let (t, at) = (t.clone(), v.n.div_euclid(v.d));
    let cut = binary("<=", &t, &mk_numeral(at.max(0) as u128)?)?;
    if std::env::var("PEL_CLOSE_DEBUG").is_ok_and(|v| v == "2") {
        let text = crate::syntax::show(&cut);
        eprintln!("CUT {} rows {}: {}", fuel.get(), rows.len(), &text[..text.len().min(150)]);
    }
    let mut sides = vec![];
    for side in [cut.clone(), unary("~", &cut)?] {
        let mut more = rows.to_vec();
        collect(&Thm::assume(&side)?, &mut more)?;
        match integer(&more, eqs, tried, fuel)? {
            Out::Proof(th) => sides.push(th),
            other => return Ok(other),
        }
    }
    Ok(Out::Proof(disj_cases(&em(&cut)?, &sides[0], &sides[1])?))
}

#[allow(clippy::too_many_arguments)]
fn slices(lin: &Linear, parts: &[(usize, i128)], m: i128, last: i128, rows: &[Thm], eqs: &[Thm], tried: &[Term], fuel: &Cell<usize>) -> Res<Out> {
    let (p, n) = match m >= 0 {
        true => (total(lin, parts, true, 0)?, total(lin, parts, false, m)?),
        false => (total(lin, parts, true, -m)?, total(lin, parts, false, 0)?),
    };
    let cut = binary("<=", &p, &n)?;
    let mut here = rows.to_vec();
    collect(&Thm::assume(&cut)?, &mut here)?;
    let mut known = eqs.to_vec();
    if let Ok(eq) = linear(&Term::eq(&p, &n)?, &here, 0) {
        known.push(eq);
    }
    let left = match integer(&here, &known, tried, fuel)? {
        Out::Proof(th) => th,
        other => return Ok(other),
    };
    let mut above = rows.to_vec();
    collect(&Thm::assume(&unary("~", &cut)?)?, &mut above)?;
    let rest = match m >= last {
        true => integer(&above, eqs, tried, fuel)?,
        false => slices(lin, parts, m + 1, last, &above, eqs, tried, fuel)?,
    };
    match rest {
        Out::Proof(right) => Ok(Out::Proof(disj_cases(&em(&cut)?, &left, &right)?)),
        other => Ok(other),
    }
}

fn solve(mut st: State, fuel: &Cell<usize>) -> Res<Out> {
    loop {
        if let Some(th) = &st.done {
            return Ok(Out::Proof(th.clone()));
        }
        for n in &st.no {
            let inner = dest_unary("~", n.concl()).ok_or("bad fact")?;
            if let Some(p) = st.yes.iter().find(|p| *p.concl() == inner) {
                return Ok(Out::Proof(mp(&not_elim(n)?, p)?));
            }
        }
        if fuel.get() == 0 {
            return Ok(Out::Unsettled);
        }
        fuel.set(fuel.get() - 1);
        crate::auto::tick(1);
        if crate::auto::late() {
            return Err("out of time".into());
        }
        st.sharpen(fuel)?;
        if st.done.is_some() {
            continue;
        }
        let mut m: Model = match rational(&st.rows)? {
            Ok(th) => return Ok(Out::Proof(th)),
            Err(point) => point.into_iter().collect(),
        };
        let loose = st.ors.iter().any(|o| !st.holds(o.concl(), &m)) || st.clash(&m)?.is_some();
        if !loose && m.values().any(|v| v.d != 1) {
            m = match integer(&st.rows, &st.equal, &st.cuts, fuel)? {
                Out::Model(m) => m,
                other => return Ok(other),
            };
        }
        if let Some(at) = st.ors.iter().position(|o| !st.holds(o.concl(), &m)) {
            if std::env::var("PEL_CLOSE_DEBUG").is_ok_and(|v| v == "2") {
                let text = crate::syntax::show(st.ors[at].concl());
                eprintln!("OR {}: {}", fuel.get(), &text[..text.len().min(150)]);
            }
            let or = st.ors.remove(at);
            let (l, r) = dest_binary("\\/", or.concl()).ok_or("bad fact")?;
            let mut sides = vec![];
            for side in [&l, &r] {
                let mut next = st.clone();
                next.take(&Thm::assume(side)?)?;
                match solve(next, fuel)? {
                    Out::Proof(th) if !th.hyps().contains(side) => return Ok(Out::Proof(th)),
                    Out::Proof(th) => sides.push(th),
                    other => return Ok(other),
                }
            }
            return Ok(Out::Proof(disj_cases(&or, &sides[0], &sides[1])?));
        }
        match st.clash(&m)? {
            None => {
                if std::env::var("PEL_CLOSE_DEBUG").is_ok() {
                    for th in &st.rows {
                        eprintln!("ROW {}", crate::syntax::show(th.concl()));
                    }
                    for th in &st.ors {
                        eprintln!("OR {} {}", st.holds(th.concl(), &m), crate::syntax::show(th.concl()));
                    }
                    for (t, v) in &m {
                        eprintln!("VAL {} = {}/{}", crate::syntax::show(t), v.n, v.d);
                    }
                }
                return Ok(Out::Model(m));
            }
            Some(Clash::Fact(th)) => st.take(&th)?,
            Some(Clash::Split(eq)) => {
                if std::env::var("PEL_CLOSE_DEBUG").is_ok_and(|v| v == "2") {
                    eprintln!("SAME {}: {}", fuel.get(), crate::syntax::show(&eq));
                }
                let mut sides = vec![];
                for side in [eq.clone(), unary("~", &eq)?] {
                    let mut next = st.clone();
                    next.take(&Thm::assume(&side)?)?;
                    match solve(next, fuel)? {
                        Out::Proof(th) if !th.hyps().contains(&side) => return Ok(Out::Proof(th)),
                        Out::Proof(th) => sides.push(th),
                        other => return Ok(other),
                    }
                }
                return Ok(Out::Proof(disj_cases(&em(&eq)?, &sides[0], &sides[1])?));
            }
        }
    }
}

thread_local! {
    static RANK: RefCell<HashMap<Term, usize>> = RefCell::new(HashMap::new());
}

pub fn ranked() -> usize {
    RANK.with(|m| m.borrow().len())
}

fn ranks(rows: &[Thm], goal: &Term) -> HashMap<Term, usize> {
    let mut of: Vec<Vec<Term>> = vec![];
    let mut at: HashMap<Term, Vec<usize>> = HashMap::new();
    for (i, th) in rows.iter().enumerate() {
        let mut own = vec![];
        parts(th.concl(), &mut own);
        for t in &own {
            at.entry(t.clone()).or_default().push(i);
        }
        of.push(own);
    }
    let mut rank: HashMap<Term, usize> = HashMap::new();
    let mut edge = vec![];
    parts(goal, &mut edge);
    let mut seen = vec![false; rows.len()];
    let mut depth = 0;
    while !edge.is_empty() {
        let mut next = vec![];
        for t in edge {
            if rank.contains_key(&t) {
                continue;
            }
            rank.insert(t.clone(), depth);
            for &i in at.get(&t).map(|v| v.as_slice()).unwrap_or(&[]) {
                if !seen[i] {
                    seen[i] = true;
                    next.extend(of[i].iter().cloned());
                }
            }
        }
        edge = next;
        depth += 1;
    }
    rank
}

fn bound(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(n) => ["!", "?", "@"].contains(&&**n),
        Kind::App(f, x) => bound(f) || bound(x),
        Kind::Abs(_, body) => bound(body),
        _ => false,
    }
}

fn shown(t: &Term, m: &Model, out: &mut Vec<String>) {
    if let Some(v) = m.get(t) {
        let line = format!("{} = {}", crate::syntax::show(t), v.n);
        if !out.contains(&line) {
            out.push(line);
        }
    }
    if let Kind::App(f, x) = t.kind() {
        shown(f, m, out);
        shown(x, m, out);
    }
}

fn settle(st: &mut State) -> Res<()> {
    for _ in 0..2 {
        let mut changed = false;
        let mut at = 0;
        while at < st.ors.len() && st.done.is_none() {
            let or = st.ors[at].clone();
            let (l, r) = dest_binary("\\/", or.concl()).ok_or("bad fact")?;
            let mut got = None;
            for (side, other) in [(&l, &r), (&r, &l)] {
                let mut next = st.clone();
                next.ors.clear();
                next.take(&Thm::assume(side)?)?;
                let refuted = match &next.done {
                    Some(th) => Some(th.clone()),
                    None => rational(&next.rows)?.ok(),
                };
                if let Some(th) = refuted {
                    let (a, b) = (contr(other, &th)?, Thm::assume(other)?);
                    got = Some(match side == &l {
                        true => disj_cases(&or, &a, &b)?,
                        false => disj_cases(&or, &b, &a)?,
                    });
                    break;
                }
            }
            match got {
                Some(th) => {
                    st.ors.remove(at);
                    st.take(&th)?;
                    changed = true;
                }
                None => at += 1,
            }
        }
        if !changed {
            break;
        }
    }
    Ok(())
}

thread_local! {
    pub static DEEP: Cell<bool> = const { Cell::new(false) };
}

pub fn close(goal: &Term, facts: &[Thm]) -> Res<Verdict> {
    crate::memo::room();
    let no = beta_rule(&Thm::assume(&unary("~", goal)?)?)?;
    if bound(no.concl()) {
        return Ok(Verdict::Outside("a quantifier in the goal".into()));
    }
    let mut st = State::default();
    for th in facts {
        let th = beta_rule(th)?;
        if open_quant("!", th.concl()).is_none() && open_quant("?", th.concl()).is_none() {
            st.take(&th)?;
        } else {
            st.yes.push(th);
        }
    }
    st.take(&no)?;
    if st.strange.is_some() {
        let mut all: Vec<Thm> = facts.iter().filter(|t| open_quant("!", t.concl()).is_none()).cloned().collect();
        all.push(no.clone());
        for th in crate::nonlinear::instances(None, &all)? {
            st.take(&beta_rule(&th)?)?;
        }
    }
    RANK.with(|r| *r.borrow_mut() = ranks(&st.rows, no.concl()));
    let debug = std::env::var("PEL_CLOSE_STATS").is_ok();
    let t0 = std::time::Instant::now();
    if debug {
        eprintln!("CLOSE intake: rows {} ors {} thms {}", st.rows.len(), st.ors.len(), pel_hol::thm::made());
    }
    let strange = st.strange.clone();
    let deep = DEEP.with(|d| d.get());
    if st.ors.len() > 40 && deep {
        settle(&mut st)?;
        if debug {
            eprintln!("CLOSE settled: rows {} ors {} {:?}", st.rows.len(), st.ors.len(), t0.elapsed());
        }
    }
    let fuel = Cell::new(std::env::var("PEL_CLOSE_FUEL").ok().and_then(|v| v.parse().ok()).unwrap_or(if deep { 3000 } else { 1500 }));
    let out = solve(st, &fuel)?;
    if debug {
        eprintln!("CLOSE end: fuel {} thms {} {:?}", fuel.get(), pel_hol::thm::made(), t0.elapsed());
        eprintln!("CLOSE cached: {:?}", crate::arith::cached());
    }
    Ok(match out {
        Out::Proof(th) => Verdict::Proved(ccontr(goal, &th)?),
        Out::Unsettled => Verdict::Unsettled,
        Out::Model(_) if strange.is_some() => Verdict::Outside(strange.unwrap_or_default()),
        Out::Model(m) => {
            let mut parts = vec![];
            shown(no.concl(), &m, &mut parts);
            Verdict::False(parts.join(", "))
        }
    })
}
