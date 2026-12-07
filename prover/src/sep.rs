use super::*;
use crate::syntax::strip_app;

const WORD: u128 = 1 << 64;

fn head_is(t: &Term, name: &str) -> bool {
    is_const(&strip_app(t).0, name)
}

fn tri_parts(t: &Term) -> Option<(Term, Term, Term)> {
    let (h, a) = strip_app(t);
    if !is_const(&h, "tri") || a.len() != 3 {
        return None;
    }
    let (c, b) = strip_app(&a[1]);
    if !is_const(&c, "cst") || b.len() != 5 {
        return None;
    }
    Some((a[0].clone(), b[0].clone(), b[4].clone()))
}

fn split_pc(p: &Term) -> (Term, u128) {
    if let Some((q, k)) = dest_binary("+", p) {
        if let Some(n) = crate::arith::dest_numeral(&k) {
            return (q, n);
        }
    }
    (p.clone(), 0)
}

fn add_num(q: &Term, n: u128) -> Res<Term> {
    num_op("+", q, &crate::arith::mk_numeral(n)?)
}

fn pieces(xs: &Term) -> Vec<Term> {
    let mut out = vec![];
    let mut t = xs.clone();
    loop {
        let (h, a) = strip_app(&t);
        if !is_const(&h, "Pcons") || a.len() != 2 {
            return out;
        }
        out.push(a[0].clone());
        t = a[1].clone();
    }
}

fn lin(t: &Term, atoms: &mut Vec<String>, c: &mut i128) {
    if let Some(n) = crate::arith::dest_numeral(t) {
        *c += n as i128;
        return;
    }
    if let Some((a, b)) = dest_binary("+", t) {
        lin(&a, atoms, c);
        lin(&b, atoms, c);
        return;
    }
    atoms.push(show(t));
}

fn offset(x: &Term, base: &Term, extra: i128) -> Option<i128> {
    let (mut a, mut b) = (vec![], vec![]);
    let (mut ca, mut cb) = (0, 0);
    lin(x, &mut a, &mut ca);
    lin(base, &mut b, &mut cb);
    a.sort();
    b.sort();
    let d = ca + extra - cb;
    (a == b && d >= 0).then_some(d)
}

fn premises(t: &Term) -> (Vec<Term>, Term) {
    let mut out = vec![];
    let mut t = t.clone();
    while let Some((a, b)) = dest_binary("==>", &t) {
        out.push(a);
        t = b;
    }
    (out, t)
}

fn base_name(v: &Term) -> String {
    match v.kind() {
        Kind::Var(n) => n.split(['%', '\'']).next().unwrap_or_default().to_string(),
        _ => String::new(),
    }
}

fn conj_parts(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("/\\", t) {
        Some((a, b)) => {
            conj_parts(&a, out);
            conj_parts(&b, out);
        }
        None => out.push(t.clone()),
    }
}

impl Context {
    pub(super) fn apply_some(&self, g: &Goal, name: &str, k: Next) -> Res<Thm> {
        let th = self.lookup(g, name)?;
        let (vars, body) = spec_all(&th)?;
        let (prems, c) = premises(body.concl());
        let mut need = vec![];
        prems.iter().for_each(|p| conj_parts(p, &mut need));
        let mut have = vec![];
        g.asms.iter().for_each(|(_, t)| conj_parts(t, &mut have));
        let mut m = Match::default();
        let mut first = m.clone();
        if match_term(&c, &g.concl, &vars, &mut vec![], &mut first) {
            m = first;
        }
        for n in need.iter().filter(|n| vars.iter().any(|v| n.has_free(v))) {
            for h in have.iter().rev() {
                let mut more = m.clone();
                if match_term(n, h, &vars, &mut vec![], &mut more) && more.types == m.types {
                    m = more;
                    break;
                }
            }
        }
        let mut th = m.instantiate(&body)?;
        for v in vars.iter().rev() {
            if m.get(v).is_none() {
                th = gen(v, &th)?;
            }
        }
        self.apply(g, &th, false, k)
    }

    pub(super) fn symex(&self, g: &Goal, defs: &[String], k: Next) -> Res<Thm> {
        self.sx(g, defs, true, k)
    }

    pub(super) fn sx_simp(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        let mut names: Vec<String> = ["UPDATE_def", "pnth_def", "pset_def", "sq_at_put_if", "sq_len_put"].iter().map(|s| s.to_string()).collect();
        names.extend(defs.iter().cloned());
        self.simplifier(g, &names, true, false)?.conv(t)
    }

    pub(super) fn sx(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Thm> {
        let Some((f, pc, mem)) = tri_parts(&g.concl) else { return k(g) };
        if !first {
            for (n, t) in &g.asms {
                if !n.starts_with("cut") {
                    continue;
                }
                let mut body = t.clone();
                while let Some((_, b)) = open_quant("!", &body) {
                    body = b;
                }
                let (_, c) = premises(&body);
                if tri_parts(&c).is_some_and(|(_, p, _)| p == pc) {
                    return self.apply(g, &Thm::assume(t)?, false, k).map_err(|e| {
                        if e.starts_with("sep:") { e } else { format!("sep: the loop invariant at {} is not shown again when the code comes back to it\n  {e}", show(&pc)) }
                    });
                }
            }
        }
        let at = Term::app(&f, &pc)?;
        let Some(ins) = g.asms.iter().find_map(|(_, t)| t.dest_eq().filter(|(l, _)| **l == at).map(|(_, r)| r.clone())) else {
            return Err(format!("symex: no instruction at {}", show(&pc)));
        };
        let (h, args) = strip_app(&ins);
        let Kind::Const(name) = h.kind() else { return Err("symex: bad instruction".into()) };
        if name.as_ref() == "Blr" {
            return k(g);
        }
        let lemma = format!("cs_{}", name.to_lowercase());
        let th = self.thms.get(&lemma).cloned().ok_or_else(|| format!("symex: no rule {lemma} for {}", show(&ins)))?;
        let (vars, body) = spec_all(&th)?;
        let (prems, concl) = premises(body.concl());
        let mut m = Match::default();
        if !match_term(&concl, &g.concl, &vars, &mut vec![], &mut m) {
            return Err(format!("symex: {lemma} does not match the goal"));
        }
        if !match_term(&prems[0], &Term::eq(&at, &ins)?, &vars, &mut vec![], &mut m) {
            return Err(format!("symex: {lemma} does not match {}", show(&ins)));
        }
        let inst = |m: &Match, t: &Term| -> Res<Term> { Ok(m.instantiate(&Thm::assume(t)?)?.concl().clone()) };
        let kind = name.as_ref();
        if ["Ldrb", "Strb", "Ldrq", "Strq", "Ldrx", "Strx"].contains(&kind) {
            let r = vars.iter().find(|v| base_name(v) == "r").and_then(|v| m.get(v)).cloned().ok_or("symex: no registers")?;
            let reg = |i: &Term| -> Res<Term> {
                let v = rhs(&self.sx_simp(g, defs, &Term::app(&r, i)?)?)?;
                let alias = g.asms.iter().find_map(|(_, t)| t.dest_eq().filter(|(l, _)| **l == v).map(|(_, r)| r.clone()));
                Ok(alias.unwrap_or(v))
            };
            let wide = kind.ends_with('q') || kind.ends_with('x');
            let (base, idx) = match kind {
                "Ldrx" | "Strx" => {
                    let o = crate::arith::dest_numeral(&args[1]).ok_or("symex: stack offset")?;
                    (reg(&crate::arith::mk_numeral(31)?)?, crate::arith::mk_numeral(o)?)
                }
                _ => (reg(&args[1])?, reg(&args[2])?),
            };
            let (_, mv) = strip_app(&mem);
            let xs = mv.first().ok_or("symex: memory is not stars")?;
            let all = pieces(xs);
            let load = kind.starts_with("Ldr");
            let mut found = None;
            for (at_k, piece) in all.iter().enumerate() {
                let (c, a) = strip_app(piece);
                let ok = match wide {
                    false => is_const(&c, "Mu") || load && is_const(&c, "Ro"),
                    true => is_const(&c, "Wmu") || load && is_const(&c, "Wro"),
                };
                if !ok || a.len() != 3 {
                    continue;
                }
                let i = match kind {
                    "Ldrx" | "Strx" => {
                        let o = crate::arith::dest_numeral(&idx).unwrap_or(0) as i128;
                        offset(&base, &a[0], o).filter(|d| d % 8 == 0).map(|d| crate::arith::mk_numeral((d / 8) as u128))
                    }
                    _ if a[0] == base => Some(Ok(idx.clone())),
                    _ => crate::arith::dest_numeral(&idx).and_then(|x| {
                        let unit = if wide { 8 } else { 1 };
                        offset(&base, &a[0], unit * x as i128).filter(|d| d % unit == 0).map(|d| crate::arith::mk_numeral((d / unit) as u128))
                    }),
                };
                let Some(i) = i else { continue };
                let i = i?;
                if let (Some(iv), Some(nv)) = (crate::arith::dest_numeral(&i), crate::arith::dest_numeral(&a[1])) {
                    if iv >= nv {
                        continue;
                    }
                }
                found = Some((at_k, a, i));
                break;
            }
            let Some((at_k, pa, i)) = found else {
                return Err(format!("symex: no piece at {} for {} at {}", show(&base), show(&ins), show(&pc)));
            };
            let names = ["k", "a", "n", "s", "i"];
            let vals = [crate::arith::mk_numeral(at_k as u128)?, pa[0].clone(), pa[1].clone(), pa[2].clone(), i];
            for (n, v) in names.iter().zip(vals) {
                let x = vars.iter().find(|x| base_name(x) == *n).ok_or("symex: rule variables")?;
                m.terms.push((x.clone(), v));
            }
        }
        for p in prems.iter().skip(1) {
            let Some((l, x)) = p.dest_eq() else { continue };
            if !vars.contains(x) || m.get(x).is_some() || l.has_free(x) {
                continue;
            }
            let pi = inst(&m, p)?;
            let lt = pi.dest_eq().ok_or("symex: premise")?.0.clone();
            let v = self.sx_value(g, defs, &pc, &lt)?;
            m.terms.push((x.clone(), v));
        }
        let mut th = beta_rule(&m.instantiate(&body)?)?;
        while let Some((a, _)) = dest_binary("==>", th.concl()) {
            let got = self.sx_prem(g, defs, &pc, &a, k)?;
            th = mp(&th, &got)?;
        }
        Ok(th)
    }

    fn sx_value(&self, g: &Goal, defs: &[String], pc: &Term, l: &Term) -> Res<Term> {
        if let Some((p, off)) = dest_binary("WADD", l) {
            if p == *pc {
                if let Some(o) = crate::arith::dest_numeral(&off) {
                    let (q, n) = split_pc(pc);
                    return add_num(&q, (n + o) % WORD);
                }
            }
        }
        let v = rhs(&self.sx_simp(g, defs, l)?)?;
        let (h, a) = strip_app(&v);
        if a.len() == 2 && (is_const(&h, "WADD") || is_const(&h, "WSUB")) {
            let add = is_const(&h, "WADD");
            let (x, y) = (show(&a[0]), show(&a[1]));
            let want = match add {
                true => format!("{x} + {y} < WORD"),
                false => format!("{y} <= {x}"),
            };
            if let Ok(t) = self.parse(g, &want, None) {
                if self.script(g, &t, "arith [WORD_def]").is_ok() || self.script(g, &t, "diffs; arith [WORD_def]").is_ok() {
                    let text = match add {
                        true => format!("{x} + {y}"),
                        false => format!("DIFF ({x}) ({y})"),
                    };
                    return self.parse(g, &text, None);
                }
            }
        }
        Ok(v)
    }

    fn sx_prem(&self, g: &Goal, defs: &[String], pc: &Term, a: &Term, k: Next) -> Res<Thm> {
        if tri_parts(a).is_some() {
            return self.sx(&g.to(a), defs, false, k);
        }
        if let Some((c, b)) = dest_binary("==>", a) {
            if tri_parts(&b).is_some() {
                let cv = match self.simplifier(g, &["UPDATE_def".to_string()], true, true).and_then(|sp| sp.conv(&c)) {
                    Ok(cv) => cv,
                    Err(_) => self.sx_simp(g, defs, &c)?,
                };
                if is_const(&rhs(&cv)?, "F") {
                    let not_c = Thm::eq_mp(&sym(&self.sx_simp(g, defs, &unary("~", &c)?)?)?, &truth()?).or_else(|_| {
                        let f = Thm::eq_mp(&cv, &Thm::assume(&c)?)?;
                        not_intro(&disch(&c, &f)?)
                    })?;
                    let dead = self.thms.get("dead").ok_or("symex: no rule dead")?;
                    return mp(&spec(&b, &spec(&c, dead)?)?, &not_c);
                }
                if is_const(&rhs(&cv)?, "T") {
                    let yes = Thm::eq_mp(&sym(&cv)?, &truth()?)?;
                    let th = self.sx(&g.to(&b), defs, false, k)?;
                    return Ok(disch(&c, &prove_hyp(&yes, &th)?)?);
                }
                let mut sub = g.to(&b);
                sub.asms.push((g.new_name(), c.clone()));
                return disch(&c, &self.sx(&sub, defs, false, k)?);
            }
        }
        if let Some((l, r)) = a.dest_eq() {
            if let Some((p, off)) = dest_binary("WADD", l) {
                if p == *pc {
                    if let Some(th) = self.sx_pc(g, a, &p, &off, r)? {
                        return Ok(th);
                    }
                }
            }
            if let Ok(eq) = self.sx_simp(g, defs, l) {
                if rhs(&eq)? == *r {
                    return Ok(eq);
                }
            }
            let more: String = defs.iter().map(|d| format!(", {d}")).collect();
            for text in ["simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wadd_small >> arith [WORD_def]", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wadd_small >> { diffs; arith [WORD_def] }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wsub_diff >> { arith [WORD_def] | { diffs; arith [WORD_def] } }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; arith", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; diffs; arith"] {
                if let Ok(th) = self.script(g, a, &text.replace('@', &more)) {
                    return Ok(th);
                }
            }
        }
        if let Some(th) = g.asms.iter().find(|(_, t)| t == a).map(|(_, t)| Thm::assume(t)) {
            return th;
        }
        if let Ok(cv) = self.sx_simp(g, defs, a) {
            if is_const(&rhs(&cv)?, "T") {
                return Thm::eq_mp(&sym(&cv)?, &truth()?);
            }
        }
        let plain = !head_is(a, "!") && !head_is(a, "?");
        if plain {
            for text in ["arith", "diffs; arith"] {
                if let Ok(th) = self.script(g, a, text) {
                    return Ok(th);
                }
            }
        }
        crate::stats::add(&format!("sep vc facts={:03}", g.asms.len()), std::time::Duration::ZERO);
        k(&g.to(a)).map_err(|e| {
            let what = if show(a).contains("fpost") { "the postcondition does not follow at the return" } else { "a condition is not provable" };
            if e.starts_with("sep:") { e } else { format!("sep: {what} at {} (the loop invariants and requires clauses are all that is known there)\n  condition: {}\n  {e}", show(pc), show(a)) }
        })
    }

    fn sx_pc(&self, g: &Goal, goal: &Term, p: &Term, off: &Term, r: &Term) -> Res<Option<Thm>> {
        let (q, n) = split_pc(p);
        let Some(o) = crate::arith::dest_numeral(off) else { return Ok(None) };
        let (_, c) = split_pc(r);
        let text = match n + o < WORD {
            true => "apply wadd_small >> arith".to_string(),
            false => format!("apply wadd_bwd \"{}\" \"{}\" \"{}\" \"{}\" \"{}\" >> {{ arith | arith [WORD_def] }}", show(&q), n, c, o, WORD - o),
        };
        Ok(self.script(g, goal, &text).ok())
    }
}
