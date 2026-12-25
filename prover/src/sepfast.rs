use super::*;
use crate::syntax::strip_app;

fn has_const(t: &Term, name: &str) -> bool {
    match t.kind() {
        Kind::Const(n) => n.as_ref() == name,
        Kind::App(f, a) => has_const(f, name) || has_const(a, name),
        Kind::Abs(_, b) => has_const(b, name),
        _ => false,
    }
}

impl Context {
    pub(super) fn sx_regs(&self, g: &Goal, k: Next) -> Res<Thm> {
        let Some((_, a)) = super::sep::tri_args(&g.concl) else { return k(g) };
        let (c, b) = strip_app(&a[1]);
        if !is_const(&c, "cst") || b.len() != 5 || !has_const(&b[1], "kregs") || !self.thms.contains_key("kregs_keep") {
            return k(g);
        }
        let names: Vec<String> = ["kregs_kregs", "kregs_clob", "kregs_keep", "clob_def"].iter().map(|s| s.to_string()).collect();
        let eq = self.simplifier(g, &names, true, false)?.conv(&b[1])?;
        if rhs(&eq)? == b[1] {
            return k(g);
        }
        let whole = Simp::new(&[eq])?.conv(&g.concl)?;
        let goal = rhs(&whole)?;
        Thm::eq_mp(&sym(&whole)?, &k(&g.to(&goal))?)
    }
}

pub(super) fn conds(t: &Term, out: &mut Vec<Term>) {
    let mut seen = std::collections::HashSet::new();
    conds_in(t, out, &mut seen);
}

fn conds_in(t: &Term, out: &mut Vec<Term>, seen: &mut std::collections::HashSet<*const Kind>) {
    if !seen.insert(t.kind() as *const Kind) {
        return;
    }
    if let Kind::App(f, c) = t.kind() {
        if let Kind::App(g, _) = f.kind() {
            if let Kind::App(h, c0) = g.kind() {
                let _ = c;
                if is_const(h, "COND") && c0.is_closed() && !is_const(c0, "T") && !is_const(c0, "F") && !out.contains(c0) {
                    out.push(c0.clone());
                }
            }
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            conds_in(f, out, seen);
            conds_in(x, out, seen);
        }
        Kind::Abs(_, b) => conds_in(b, out, seen),
        _ => {}
    }
}

impl Context {
    pub(super) fn bound(&self, g: &Goal) -> Res<Thm> {
        let (t, k) = dest_binary("<", &g.concl).ok_or("bound: expected t < k")?;
        let (h, a) = strip_app(&t);
        if is_const(&h, "COND") && a.len() == 3 {
            let rule = self.thms.get("al_if_lt").ok_or("bound: no rule al_if_lt")?;
            let mut th = rule.clone();
            for x in [&a[0], &a[1], &a[2], &k] {
                th = spec(x, &th)?;
            }
            let not_c = unary("~", &a[0])?;
            for (c, v) in [(&a[0], &a[1]), (&not_c, &a[2])] {
                let (lt, _) = strip_app(&g.concl);
                let mut sub = g.to(&Term::app(&Term::app(&lt, v)?, &k)?);
                sub.asms.push((sub.new_name(), c.clone()));
                let got = self.bound(&sub)?;
                th = mp(&th, &disch(c, &got)?)?;
            }
            return Ok(th);
        }
        if is_const(&h, "sq_at") && a.len() == 2 {
            let (p, b) = strip_app(&a[0]);
            if is_const(&p, "sq_put") && b.len() == 3 {
                let rule = self.thms.get("al_put_bd").ok_or("bound: no rule al_put_bd")?;
                let mut th = rule.clone();
                for x in [&b[0], &b[1], &b[2], &a[1], &k] {
                    th = spec(x, &th)?;
                }
                let lt = |x: &Term| -> Res<Term> {
                    let (c, _) = strip_app(&g.concl);
                    Term::app(&Term::app(&c, x)?, &k)
                };
                let v = self.bound(&g.to(&lt(&b[2])?))?;
                let inner = self.bound(&g.to(&lt(&Term::app(&Term::app(&h, &b[0])?, &a[1])?)?))?;
                return mp(&mp(&th, &v)?, &inner);
            }
        }
        if is_const(&h, "sq_at") && a.len() == 2 {
            let facts = self.read_facts(g, &a[0], &a[1]);
            if let Some(th) = facts.iter().find(|th| *th.concl() == g.concl) {
                return Ok(th.clone());
            }
            let mut sub = g.clone();
            sub.asms.retain(|(_, t)| !t.has_free(&a[0]) || dest_binary("<", t).is_some());
            for th in &facts {
                sub.asms.push((sub.new_name(), th.concl().clone()));
            }
            let mut got = self.script(&sub, &g.concl, "{ assumption | arith }")?;
            for th in facts.iter().rev() {
                got = prove_hyp(th, &got)?;
            }
            return Ok(got);
        }
        if is_const(&h, "MOD") && a.len() == 2 && a[1] == k {
            return self.script(g, &g.concl, "apply al_mod_bd; arith");
        }
        self.script(g, &g.concl, "{ assumption | arith | { focus [h]; brief { auto [] } } }")
    }

    pub(super) fn ifs(&self, g: &Goal, k: Next) -> Res<Thm> {
        let total = self.ifs_conv(g, &g.concl, &|_| true)?;
        let now = rhs(&total)?;
        if now == g.concl {
            return Err("ifs: no condition decided".into());
        }
        Thm::eq_mp(&sym(&total)?, &k(&g.to(&now))?)
    }

    pub(super) fn values(&self, g: &Goal, k: Next) -> Res<Thm> {
        let small = |t: &Term| crate::arith::dest_numeral(t).filter(|n| (1..=256).contains(n));
        let mut tried = 0;
        let mut last = "values: no term of the goal has a bound of at most 256".to_string();
        for (_, t) in g.asms.iter().rev() {
            let Some((v, top)) = dest_binary("<", t) else { continue };
            if crate::arith::dest_numeral(&v).is_some() || !within(&v, &g.concl) {
                continue;
            }
            let mut bound = small(&top).map(|n| (n, None));
            if bound.is_none() {
                for (_, u) in &g.asms {
                    let n = match (dest_binary("<=", u), dest_binary("<", u)) {
                        (Some((x, n)), _) if x == top => small(&n),
                        (_, Some((x, n))) if x == top => small(&n).map(|n| n - 1).filter(|n| *n >= 1),
                        _ => None,
                    };
                    if let Some(n) = n {
                        bound = Some((n, Some(u.clone())));
                        break;
                    }
                }
            }
            let Some((n, by)) = bound else { continue };
            if tried == 3 {
                break;
            }
            tried += 1;
            let got = match by {
                None => self.values_in(g, &v, 0, n, k),
                Some(u) => {
                    let limit = binary("<", &v, &crate::arith::mk_numeral(n)?)?;
                    let mut few = g.clone();
                    few.asms.retain(|(_, x)| x == t || x == &u);
                    let th = self.script(&few, &limit, "arith")?;
                    let mut with = g.clone();
                    with.asms.push((with.new_name(), limit));
                    self.values_in(&with, &v, 0, n, k).and_then(|done| prove_hyp(&th, &done))
                }
            };
            match got {
                Ok(th) => return Ok(th),
                Err(e) if e.contains("out of time") => return Err(e),
                Err(e) => last = format!("values: {}", e.lines().next().unwrap_or("")),
            }
        }
        Err(last)
    }

    pub(super) fn tabled(&self, g: &Goal, depth: usize, k: Next) -> Res<Thm> {
        if is_const(&g.concl, "T") {
            return truth();
        }
        if let Ok(th) = self.values(g, &mut |_| Err("tabled: a value is left".into())) {
            return Ok(th);
        }
        let mut cs = vec![];
        conds(&g.concl, &mut cs);
        if cs.is_empty() || depth == 0 {
            return k(g);
        }
        let first = cs[0].clone();
        let bounded = dest_binary("<", &first).is_some_and(|(_, n)| crate::arith::dest_numeral(&n).is_some_and(|n| (1..=256).contains(&n)));
        if bounded && !g.asms.iter().any(|(_, x)| x == &first) {
            if let Ok(th) = self.script(g, &first, "{ arith | { diffs; arith } }") {
                let conv = Simp::based(&[th.clone()], &self.base_rules()?)?.conv(&g.concl)?;
                let now = rhs(&conv)?;
                let mut with = g.to(&now);
                with.asms.push((with.new_name(), first));
                let got = match is_const(&now, "T") {
                    true => truth()?,
                    false => prove_hyp(&th, &self.tabled(&with, depth, k)?)?,
                };
                return Thm::eq_mp(&sym(&conv)?, &got);
            }
        }
        let decided = self.ifs_conv(g, &g.concl, &|c| c == &first)?;
        let now = rhs(&decided)?;
        if now != g.concl {
            if is_const(&now, "T") {
                return Thm::eq_mp(&sym(&decided)?, &truth()?);
            }
            return Thm::eq_mp(&sym(&decided)?, &self.tabled(&g.to(&now), depth, k)?);
        }
        self.ifcase(g, &mut |sub| self.tabled(sub, depth - 1, k))
    }

    fn values_in(&self, g: &Goal, v: &Term, lo: u128, hi: u128, k: Next) -> Res<Thm> {
        if hi - lo == 1 {
            let eq = Term::eq(v, &crate::arith::mk_numeral(lo)?)?;
            let th = self.script(g, &eq, "arith")?;
            let conv = Simp::based(&[th.clone()], &self.base_rules()?)?.conv(&g.concl)?;
            let now = rhs(&conv)?;
            if is_const(&now, "T") {
                return Thm::eq_mp(&sym(&conv)?, &truth()?);
            }
            let mut sub = g.to(&now);
            sub.asms.push((sub.new_name(), eq));
            let got = prove_hyp(&th, &k(&sub)?)?;
            return Thm::eq_mp(&sym(&conv)?, &got);
        }
        let mid = lo + (hi - lo) / 2;
        let c = binary("<", v, &crate::arith::mk_numeral(mid)?)?;
        let neg = unary("~", &c)?;
        let mut below = g.clone();
        below.asms.push((below.new_name(), c.clone()));
        let left = self.values_in(&below, v, lo, mid, k)?;
        let mut above = g.clone();
        above.asms.push((above.new_name(), neg));
        let right = self.values_in(&above, v, mid, hi, k)?;
        disj_cases(&em(&c)?, &left, &right)
    }

    pub(super) fn ifcases(&self, g: &Goal, depth: usize, k: Next) -> Res<Thm> {
        let mut cs = vec![];
        conds(&g.concl, &mut cs);
        if cs.is_empty() || depth == 0 {
            return k(g);
        }
        self.ifcase(g, &mut |sub| self.ifcases(sub, depth - 1, k))
    }

    pub(super) fn ifcase(&self, g: &Goal, k: Next) -> Res<Thm> {
        let mut cs = vec![];
        conds(&g.concl, &mut cs);
        let c = cs.into_iter().next().ok_or("ifcase: no condition")?;
        let neg = unary("~", &c)?;
        let mut side = |cond: &Term| -> Res<Thm> {
            let whole = Thm::assume(cond)?;
            let mut have = std::collections::HashMap::new();
            all_parts(whole.clone(), &mut have);
            let mut facts: Vec<Thm> = have.into_values().collect();
            if let Ok(plain) = Simp::based(&[], &self.base_rules()?).and_then(|s| s.conv(cond)).and_then(|eq| Thm::eq_mp(&eq, &whole)) {
                if plain.concl() != cond && !is_const(plain.concl(), "T") {
                    facts.push(plain);
                }
            }
            if let Some((x, y)) = dest_unary("~", cond).and_then(|inner| dest_binary("/\\", &inner)) {
                let mut with = g.clone();
                with.asms.push((with.new_name(), cond.clone()));
                for (no, yes) in [(&x, &y), (&y, &x)] {
                    let text = format!("intro; have ic1 \"{}\" {{ assumption | arith | {{ diffs; arith }} }}; have ic2 \"{}\" {{ split >> assumption }}; absurd", show(yes), show(cond).trim_start_matches('~'));
                    if let Ok(th) = self.script(&with, &unary("~", no)?, &text) {
                        facts.push(th);
                        break;
                    }
                }
            }
            let mut rules = facts.clone();
            rules.push(whole);
            let eq = Simp::based(&rules, &self.base_rules()?)?.conv(&g.concl)?;
            let now = rhs(&eq)?;
            let mut sub = g.to(&now);
            for th in &facts {
                sub.asms.push((sub.new_name(), th.concl().clone()));
            }
            let mut got = Thm::eq_mp(&sym(&eq)?, &k(&sub)?)?;
            for th in facts.iter().rev() {
                got = prove_hyp(th, &got)?;
            }
            Ok(got)
        };
        let left = side(&c)?;
        let right = side(&neg)?;
        disj_cases(&em(&c)?, &left, &right)
    }

    fn disj_guard(&self, g: &Goal, c: &Term) -> Option<Thm> {
        let (a, b) = dest_binary("\\/", c)?;
        let rule = spec(&b, &spec(&a, self.thms.get("nnf_not_or")?).ok()?).ok()?;
        let both = rhs(&rule).ok()?;
        if known(g, &both) {
            let th = self.script(g, &both, "{ assumption | { split >> assumption } }").ok()?;
            return Thm::eq_mp(&sym(&rule).ok()?, &th).ok();
        }
        let guard = unary("~", &both).ok()?;
        if !known(g, &guard) {
            return None;
        }
        let no = Thm::assume(&unary("~", c).ok()?).ok()?;
        let contrary = not_elim(&Thm::assume(&guard).ok()?).ok()?;
        ccontr(c, &mp(&contrary, &Thm::eq_mp(&rule, &no).ok()?).ok()?).ok()
    }

    pub(super) fn ifs_conv(&self, g: &Goal, t: &Term, only: &dyn Fn(&Term) -> bool) -> Res<Thm> {
        let mut total = Thm::refl(t)?;
        let mut now = t.clone();
        let mut tried: Vec<Term> = vec![];
        for _ in 0..8 {
            let mut cs = vec![];
            conds(&now, &mut cs);
            let mut known = vec![];
            cs.retain(|c| !tried.contains(c) && only(c));
            cs.truncate(64);
            for c in cs {
                tried.push(c.clone());
                let neg = unary("~", &c)?;
                let mut few = g.clone();
                let vars = |t: &Term| {
                    let mut out = vec![];
                    t.free_vars(&mut out);
                    out
                };
                let own = vars(&c);
                few.asms.retain(|(_, t)| vars(t).iter().all(|v| own.contains(v)));
                let got = self.disj_guard(g, &c)
                    .or_else(|| [&c, &neg].iter().find_map(|t| self.script(&few, t, "arith").ok()))
                    .or_else(|| ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &c, s).ok()))
                    .or_else(|| ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &neg, s).ok()));
                if let Some(th) = got {
                    known.push(th);
                }
            }
            if known.is_empty() {
                break;
            }
            let eq = Simp::based(&known, &self.base_rules()?)?.conv(&now)?;
            let next = rhs(&eq)?;
            if next == now {
                break;
            }
            total = Thm::trans(&total, &eq)?;
            now = next;
        }
        Ok(total)
    }
}

fn within(part: &Term, whole: &Term) -> bool {
    if part == whole {
        return true;
    }
    match whole.kind() {
        Kind::App(f, a) => within(part, f) || within(part, a),
        Kind::Abs(_, b) => within(part, b),
        _ => false,
    }
}

fn all_parts(th: Thm, out: &mut std::collections::HashMap<Term, Thm>) {
    match dest_binary("/\\", th.concl()) {
        Some(_) => {
            if let (Ok(a), Ok(b)) = (conjunct1(&th), conjunct2(&th)) {
                all_parts(a, out);
                all_parts(b, out);
            }
        }
        None => {
            out.entry(th.concl().clone()).or_insert(th);
        }
    }
}

fn build(t: &Term, have: &std::collections::HashMap<Term, Thm>) -> Option<Thm> {
    if let Some(th) = have.get(t) {
        return Some(th.clone());
    }
    let (a, b) = dest_binary("/\\", t)?;
    conj(&build(&a, have)?, &build(&b, have)?).ok()
}

impl Context {
    pub(super) fn parts(&self, g: &Goal) -> Res<Thm> {
        let mut have = std::collections::HashMap::new();
        for (_, t) in &g.asms {
            all_parts(Thm::assume(t)?, &mut have);
        }
        build(&g.concl, &have).ok_or_else(|| "parts: a conjunct is not among the facts".to_string())
    }
}

impl Context {
    pub(super) fn simp_on(&self, g: &Goal, var: &str, rules: &[String], k: Next) -> Res<Thm> {
        let x = self.parse(g, var, None)?;
        let s = self.simplifier(g, rules, true, false)?;
        let mut sub = g.clone();
        let mut done = vec![];
        for (n, t) in sub.asms.iter_mut() {
            if rules.iter().any(|key| key == n) || !t.has_free(&x) {
                continue;
            }
            let eq = s.conv(t)?;
            let new = rhs(&eq)?;
            if new == *t {
                continue;
            }
            done.push(Thm::eq_mp(&eq, &Thm::assume(t)?)?);
            *t = new;
        }
        if done.is_empty() {
            return Err("simp_on: nothing to simplify".into());
        }
        let mut th = k(&sub)?;
        for d in &done {
            th = prove_hyp(d, &th)?;
        }
        Ok(th)
    }
}

fn shadowed(r: &Term) -> usize {
    let mut seen: Vec<Term> = vec![];
    let mut depth = 0;
    let mut t = r.clone();
    loop {
        let (h, a) = strip_app(&t);
        if !is_const(&h, "UPDATE") || a.len() != 3 {
            break;
        }
        depth += 1;
        if !seen.contains(&a[1]) {
            seen.push(a[1].clone());
        }
        t = a[0].clone();
    }
    depth - seen.len()
}

impl Context {
    pub(super) fn sx_short(&self, g: &Goal) -> Res<Option<(Thm, Goal)>> {
        let Some((_, a)) = super::sep::tri_args(&g.concl) else { return Ok(None) };
        let (c, b) = strip_app(&a[1]);
        if !is_const(&c, "cst") || b.len() != 5 || shadowed(&b[1]) < 8 || !self.thms.contains_key("upd_swap") {
            return Ok(None);
        }
        let names: Vec<String> = ["kregs_kregs", "kregs_clob", "kregs_keep", "clob_def", "upd_same", "upd_swap"].iter().map(|s| s.to_string()).collect();
        let from = pel_hol::thm::made();
        let quick = match super::sepregs::on() {
            true => self.reg_sort(&b[1])?,
            false => None,
        };
        let eq = match quick {
            Some(eq) => eq,
            None => self.simplifier(g, &names, true, false)?.conv(&b[1])?,
        };
        super::sepregs::tally("rc shortconv", from);
        if rhs(&eq)? == b[1] {
            return Ok(None);
        }
        let whole = Simp::new(&[eq])?.conv(&g.concl)?;
        let goal = rhs(&whole)?;
        Ok(Some((whole, g.to(&goal))))
    }
}

pub(super) fn reads(thms: &std::collections::BTreeMap<String, Thm>, text: &str) -> String {
    match thms.contains_key("upd_read") {
        true => text.replace("UPDATE_def", "upd_read"),
        false => text.to_string(),
    }
}

fn ats(t: &Term, out: &mut Vec<Term>) {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 && t.is_closed() && !out.contains(t) {
        out.push(t.clone());
    }
    match t.kind() {
        Kind::App(f, x) => {
            ats(f, out);
            ats(x, out);
        }
        Kind::Abs(_, b) => ats(b, out),
        _ => {}
    }
}

impl Context {
    pub(super) fn read_permission(&self, g: &Goal, a: &Term) -> Res<Thm> {
        let prove = |ctx: &Goal| self.lscript(ctx, a, "intro; unfold [rlive_def]; simp []; diffs; arith");
        let err = match prove(g) {
            Ok(result) => return Ok(result),
            Err(err) => err,
        };
        let mut reads = vec![];
        ats(a, &mut reads);
        let mut derived = vec![];
        for target in reads {
            let (head, args) = strip_app(&target);
            for (_, fact) in &g.asms {
                let Some((source, _)) = fact.dest_eq() else { continue };
                if *source == target {
                    continue;
                }
                let (h, old) = strip_app(source);
                if h != head || old.len() != 2 || old[0] != args[0] {
                    continue;
                }
                let Ok(indices) = self.script(g, &Term::eq(&args[1], &old[1])?, "arith") else { continue };
                let same = ap_term(&Term::app(&head, &args[0])?, &indices)?;
                derived.push(Thm::trans(&same, &Thm::assume(fact)?)?);
                break;
            }
        }
        if derived.is_empty() {
            return Err(err);
        }
        self.dr_add(g, derived, &mut |ctx| prove(ctx))
    }

    fn diff_index(&self, g: &Goal, i: &Term) -> Option<Thm> {
        let (h, a) = strip_app(i);
        if !is_const(&h, "DIFF") || a.len() != 2 {
            return None;
        }
        let (x, y) = dest_binary("+", &a[0])?;
        let cand = if x == a[1] { y } else if y == a[1] { x } else { return None };
        ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &Term::eq(i, &cand).ok()?, s).ok())
    }

    fn at_fact(&self, g: &Goal, t: &Term, at: &Term) -> Option<Thm> {
        let (_, a) = strip_app(at);
        open_quant("!", t)?;
        let th = spec(&a[1], &Thm::assume(t).ok()?).ok()?;
        let (c, e) = match dest_binary("==>", th.concl()) {
            Some((c, e)) => (Some(c), e),
            None => (None, th.concl().clone()),
        };
        if e.dest_eq()?.0 != at {
            return None;
        }
        match c {
            None => Some(th),
            Some(c) => {
                let p = ["arith", "conjs >> arith", "diffs; arith", "diffs; conjs >> arith", "conjs >> { arith | { diffs; arith } }"].iter().find_map(|s| self.script(g, &c, s).ok())?;
                mp(&th, &p).ok()
            }
        }
    }

    pub(super) fn seqs(&self, g: &Goal, k: Next) -> Res<Thm> {
        let mut total = Thm::refl(&g.concl)?;
        let mut now = g.concl.clone();
        let mut tried: Vec<Term> = vec![];
        let base = Simp::based(&[], &self.base_rules()?)?;
        for _ in 0..12 {
            let mut eqs = vec![];
            let eq = base.conv(&now)?;
            if rhs(&eq)? != now {
                eqs.push(eq);
            }
            let next = match eqs.last() { Some(e) => rhs(e)?, None => now.clone() };
            let mut cs = vec![];
            conds(&next, &mut cs);
            cs.retain(|c| !tried.contains(c));
            let mut known = vec![];
            for c in cs.into_iter().take(64) {
                tried.push(c.clone());
                let neg = unary("~", &c)?;
                if let Some(th) = ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &c, s).ok()).or_else(|| ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &neg, s).ok())) {
                    known.push(th);
                }
            }
            let mut at = vec![];
            ats(&next, &mut at);
            for a in &at {
                if let Some(th) = g.asms.iter().find_map(|(_, t)| self.at_fact(g, t, a)) {
                    known.push(th);
                }
            }
            for a in &at {
                let (_, xs) = strip_app(a);
                if let Some(th) = self.diff_index(g, &xs[1]) {
                    known.push(th);
                }
            }
            if !known.is_empty() {
                let e = Simp::based(&known, &self.base_rules()?)?.conv(&next)?;
                if rhs(&e)? != next {
                    eqs.push(e);
                }
            }
            if eqs.is_empty() {
                break;
            }
            for e in eqs {
                total = Thm::trans(&total, &e)?;
            }
            now = rhs(&total)?;
        }
        if now == g.concl {
            return Err("seqs: nothing to rewrite".into());
        }
        if let Some((l, r)) = now.dest_eq() {
            let ((hl, al), (hr, ar)) = (strip_app(l), strip_app(r));
            if is_const(&hl, "sq_at") && is_const(&hr, "sq_at") && al.len() == 2 && ar.len() == 2 && al[0] == ar[0] {
                if let Some(ij) = ["arith", "diffs; arith"].iter().find_map(|s| self.script(g, &Term::eq(&al[1], &ar[1]).ok()?, s).ok()) {
                    let th = ap_term(&Term::app(&hl, &al[0])?, &ij)?;
                    return Thm::eq_mp(&sym(&total)?, &th);
                }
            }
        }
        Thm::eq_mp(&sym(&total)?, &k(&g.to(&now))?)
    }
}

impl Context {
    pub(super) fn exreads(&self, g: &Goal) -> Res<Thm> {
        let f = dest_unary("?", &g.concl).ok_or("exreads: the goal is not ?x. ...")?;
        let ty = f.ty().dest_fun().ok_or("exreads")?.0.clone();
        let mut at = vec![];
        for (_, t) in &g.asms {
            ats(t, &mut at);
        }
        let mut cands: Vec<Term> = vec![];
        for a in &at {
            let (_, xs) = strip_app(a);
            if *xs[1].ty() == ty && !cands.contains(&xs[1]) {
                cands.push(xs[1].clone());
            }
        }
        for t in cands.iter().take(24) {
            let body = match f.kind() {
                Kind::Abs(..) => f.open(t)?,
                _ => Term::app(&f, t)?,
            };
            let beta = beta_norm(&body)?;
            let flat = rhs(&beta)?;
            if let Ok(th) = self.script(g, &flat, "conjs >> { assumption | arith | { diffs; arith } }") {
                return exists(&g.concl, t, &Thm::eq_mp(&sym(&beta)?, &th)?);
            }
        }
        Err("exreads: no read index is a witness".into())
    }
}

impl Context {
    pub(super) fn prune(&self, g: &Goal, k: Next) -> Res<Thm> {
        let pick = |t: &Term| dest_binary("\\/", t).is_some() || dest_unary("~", t).is_some_and(|a| dest_binary("/\\", &a).is_some());
        let mut got = vec![];
        for (n, t) in &g.asms {
            if !pick(t) || mentions_code(t) {
                continue;
            }
            let mut sub = g.clone();
            sub.asms.retain(|(m, _)| m != n);
            let eq = self.simplifier(&sub, &[], true, true)?.conv(t)?;
            let new = rhs(&eq)?;
            if new == *t || is_const(&new, "T") {
                continue;
            }
            let th = Thm::eq_mp(&eq, &Thm::assume(t)?)?;
            if is_const(&new, "F") {
                return contr(&g.concl, &th);
            }
            got.extend(conjuncts(&th)?);
        }
        got.retain(|th| !g.asms.iter().any(|(_, t)| t == th.concl()));
        if got.is_empty() {
            return Err("prune: nothing new".into());
        }
        let mut sub = g.clone();
        for th in &got {
            sub.asms.push((sub.new_name(), th.concl().clone()));
        }
        let mut th = k(&sub)?;
        for d in &got {
            th = prove_hyp(d, &th)?;
        }
        Ok(th)
    }
}

fn subterms(t: &Term, out: &mut Vec<Term>) {
    if t.is_closed() && !out.contains(t) {
        out.push(t.clone());
    }
    match t.kind() {
        Kind::App(f, x) => {
            subterms(f, out);
            subterms(x, out);
        }
        Kind::Abs(_, b) => subterms(b, out),
        _ => {}
    }
}

impl Context {
    fn decide(&self, g: &Goal, c: &Term) -> Option<Thm> {
        ["arith", "diffs; arith", "conjs >> arith", "conjs >> { arith | { diffs; arith } }"].iter().find_map(|s| self.script(g, c, s).ok())
    }

    pub(super) fn opens(&self, g: &Goal, names: &[String], k: Next) -> Res<Thm> {
        let mut laws = vec![];
        let mut names: Vec<String> = names.to_vec();
        if names.iter().any(|n| n == "spec_pos") {
            names.extend(self.thms.keys().filter(|k| k.starts_with("spec_") && k.ends_with("_pos")).cloned());
        }
        for n in &names {
            if let Ok(th) = self.lookup(g, n) {
                let (vars, th) = spec_all(&th)?;
                laws.push((vars, th, n.ends_with("_def")));
            }
        }
        let mut total = Thm::refl(&g.concl)?;
        let mut now = g.concl.clone();
        let mut tried: Vec<Term> = vec![];
        for _ in 0..12 {
            let mut facts = vec![];
            for (_, t) in &g.asms {
                if let Some((l, _)) = t.dest_eq() {
                    let (h, _) = strip_app(l);
                    if matches!(h.kind(), Kind::Const(n) if n.starts_with("spec_") || n.as_ref() == "sq_len") && l.is_closed() {
                        facts.push(Thm::assume(t)?);
                    }
                }
            }
            if !facts.is_empty() {
                let eq = Simp::based(&facts, &self.base_rules()?)?.conv(&now)?;
                let next = rhs(&eq)?;
                if next != now {
                    total = Thm::trans(&total, &eq)?;
                    now = next;
                    continue;
                }
            }
            let mut known = vec![];
            let mut cs = vec![];
            conds(&now, &mut cs);
            cs.retain(|c| !tried.contains(c));
            for c in cs.into_iter().take(64) {
                tried.push(c.clone());
                if let Some(th) = self.decide(g, &c).or_else(|| self.decide(g, &unary("~", &c).ok()?)) {
                    known.push(th);
                }
            }
            let mut subs = vec![];
            subterms(&now, &mut subs);
            for (vars, th, def) in &laws {
                let def = *def;
                let (c, e) = match dest_binary("==>", th.concl()) {
                    Some((c, e)) => (Some(c), e),
                    None => (None, th.concl().clone()),
                };
                let Some((l, _)) = e.dest_eq() else { continue };
                for s in &subs {
                    let Some((m, pre)) = self.match_mod(g, l, vars, s) else { continue };
                    let Ok(one) = m.instantiate(th) else { continue };
                    let res = match &c {
                        None if l.ty() == &Type::bool() || !def => one,
                        None => continue,
                        Some(_) => {
                            let Some((ci, _)) = dest_binary("==>", one.concl()) else { continue };
                            let Some(p) = self.decide(g, &ci) else { continue };
                            let Ok(r) = mp(&one, &p) else { continue };
                            r
                        }
                    };
                    let fin = match pre {
                        Some(p) => Thm::trans(&p, &res),
                        None => Ok(res),
                    };
                    if let Ok(f) = fin {
                        known.push(f);
                    }
                }
            }
            if known.is_empty() {
                break;
            }
            let eq = Simp::based(&known, &self.base_rules()?)?.conv(&now)?;
            let next = rhs(&eq)?;
            if next == now {
                break;
            }
            total = Thm::trans(&total, &eq)?;
            now = next;
        }
        if now == g.concl {
            return Err("opens: nothing to open".into());
        }
        if let Some(th) = self.same_args(g, &now) {
            return Thm::eq_mp(&sym(&total)?, &th);
        }
        Thm::eq_mp(&sym(&total)?, &k(&g.to(&now))?)
    }

    fn match_mod(&self, g: &Goal, l: &Term, vars: &[Term], s: &Term) -> Option<(crate::simp::Match, Option<Thm>)> {
        let mut m = crate::simp::Match::default();
        if crate::simp::match_term(l, s, vars, &mut vec![], &mut m) {
            return Some((m, None));
        }
        let ((hl, al), (hs, xs)) = (strip_app(l), strip_app(s));
        if hl != hs || al.len() != xs.len() || al.is_empty() || !matches!(hl.kind(), Kind::Const(_)) {
            return None;
        }
        let mut m = crate::simp::Match::default();
        let mut pending = vec![];
        for (i, (a, x)) in al.iter().zip(xs.iter()).enumerate() {
            let mut m2 = m.clone();
            if crate::simp::match_term(a, x, vars, &mut vec![], &mut m2) {
                m = m2;
            } else {
                pending.push(i);
            }
        }
        if pending.is_empty() || pending.len() > 2 {
            return None;
        }
        let mut th = Thm::refl(&hs).ok()?;
        for (i, x) in xs.iter().enumerate() {
            let e = match pending.contains(&i) {
                false => Thm::refl(x).ok()?,
                true => {
                    let p = m.instantiate(&Thm::refl(&al[i]).ok()?).ok()?;
                    let pt = p.concl().dest_eq()?.0.clone();
                    if vars.iter().any(|v| pt.has_free(v)) || !x.ty().eq(pt.ty()) {
                        return None;
                    }
                    self.decide(g, &Term::eq(x, &pt).ok()?)?
                }
            };
            th = Thm::comb(&th, &e).ok()?;
        }
        Some((m, Some(th)))
    }

    fn same_args(&self, g: &Goal, t: &Term) -> Option<Thm> {
        let (l, r) = t.dest_eq()?;
        let ((hl, al), (hr, ar)) = (strip_app(l), strip_app(r));
        if hl != hr || al.len() != ar.len() || al.is_empty() {
            return None;
        }
        let mut th = Thm::refl(&hl).ok()?;
        for (a, b) in al.iter().zip(ar.iter()) {
            let e = match a == b {
                true => Thm::refl(a).ok()?,
                false => self.decide(g, &Term::eq(a, b).ok()?)?,
            };
            th = Thm::comb(&th, &e).ok()?;
        }
        Some(th)
    }
}
