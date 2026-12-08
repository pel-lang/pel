use super::*;
use crate::syntax::strip_app;
use super::sepfast::reads as sepfast_reads;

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

fn alias_sum(g: &Goal, t: &Term) -> Res<Term> {
    if let Some((a, b)) = dest_binary("+", t) {
        return num_op("+", &alias_sum(g, &a)?, &alias_sum(g, &b)?);
    }
    let reg = matches!(strip_app(t).1.as_slice(), [x] if crate::arith::dest_numeral(x).is_some());
    Ok(g.asms.iter().find_map(|(_, h)| h.dest_eq().filter(|(l, _)| reg && **l == *t).map(|(_, r)| r.clone())).unwrap_or_else(|| t.clone()))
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
        if std::env::var("PEL_SX_TRACE").is_ok() {
            let mut k2 = |g: &Goal| {
                eprintln!("sxt {}", show(&g.concl).chars().take(200).collect::<String>());
                if std::env::var("PEL_SX_TRACE").is_ok_and(|v| show(&g.concl).starts_with(&v)) {
                    eprintln!("sxg {}", show(&g.concl));
                    for (n, t) in &g.asms {
                        let text = show(t);
                        if !text.starts_with("f (q") && !text.starts_with("f q") {
                            eprintln!("sxh   {n}: {}", text.chars().take(900).collect::<String>());
                        }
                    }
                }
                let r = k(g);
                eprintln!("sxk {} {}", if r.is_ok() { "ok" } else { "FAIL" }, show(&g.concl).chars().take(1500).collect::<String>());
                if r.is_err() && std::env::var("PEL_SX_TRACE").is_ok_and(|v| v == "2") {
                    for (n, t) in &g.asms {
                        let text = show(t);
                        if !text.starts_with("f (q") && !text.starts_with("f q") {
                            eprintln!("sxh   {n}: {}", text.chars().take(600).collect::<String>());
                        }
                    }
                }
                r
            };
            return self.sx_regs(g, &mut |g| self.sx(g, defs, true, &mut k2));
        }
        self.sx_regs(g, &mut |g| self.sx(g, defs, true, k))
    }

    pub(super) fn sx_simp(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        let upd = if self.thms.contains_key("upd_read") { "upd_read" } else { "UPDATE_def" };
        let mut names: Vec<String> = [upd, "pnth_def", "pset_def", "sq_at_put_if", "sq_len_put"].iter().map(|s| s.to_string()).collect();
        names.extend(defs.iter().cloned());
        let lens: Vec<(String, Term)> = g.asms.iter().filter(|(_, x)| x.dest_eq().is_some_and(|(l, r)| crate::arith::dest_numeral(r).is_some() && is_const(&strip_app(l).0, "sq_len"))).cloned().collect();
        self.simplifier(&Goal { asms: lens, concl: g.concl.clone() }, &names, true, true)?.conv(t)
    }

    pub(super) fn sx(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Thm> {
        if std::env::var("PEL_SX_TRACE").is_ok() {
            eprintln!("sx {}", tri_parts(&g.concl).map(|(_, p, _)| show(&p)).unwrap_or_else(|| show(&g.concl).chars().take(300).collect()));
        }
        let Some((f, pc, mem)) = tri_parts(&g.concl) else { return k(g) };
        if let Some((whole, sub)) = self.sx_short(g)? {
            return Thm::eq_mp(&sym(&whole)?, &self.sx(&sub, defs, first, k)?);
        }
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
        if let Some(th) = self.sx_mark(g, defs, first, k)? {
            return Ok(th);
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
                match alias.or_else(|| self.reg_alias(g, &v)) {
                    Some(a) => Ok(a),
                    None => alias_sum(g, &v),
                }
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
                    }).or_else(|| {
                        let unit = if wide { 8 } else { 1 };
                        offset(&base, &a[0], 0).filter(|d| d % unit == 0).map(|d| match d {
                            0 => Ok(idx.clone()),
                            d => crate::arith::mk_numeral((d / unit) as u128).and_then(|k| num_op("+", &idx, &k)),
                        })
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
        if a.len() == 2 && ["WADD", "WSUB", "WMUL", "WDIV"].iter().any(|n| is_const(&h, n)) {
            if let (Some(x), Some(y)) = (crate::arith::dest_numeral(&a[0]), crate::arith::dest_numeral(&a[1])) {
                let r = match () {
                    _ if is_const(&h, "WADD") => x.checked_add(y),
                    _ if is_const(&h, "WMUL") => x.checked_mul(y),
                    _ => None,
                };
                if let Some(r) = r.filter(|r| *r < WORD && x < WORD && y < WORD) {
                    return crate::arith::mk_numeral(r);
                }
            }
        }
        if a.len() == 2 && (is_const(&h, "WMUL") || is_const(&h, "WDIV")) {
            let (x, y) = (show(&a[0]), show(&a[1]));
            let (want, text, scripts) = match is_const(&h, "WMUL") {
                true => (format!("({x}) * ({y}) < WORD"), format!("({x}) * ({y})"), vec!["arith [WORD_def]", "close", "unfold [WORD_def]; close"]),
                false => (format!("0 < {y}"), format!("DIV ({x}) ({y})"), vec!["arith"]),
            };
            if let Ok(t) = self.parse(g, &want, None) {
                if scripts.iter().any(|sc| self.script(g, &t, sc).is_ok()) {
                    return self.parse(g, &text, None);
                }
            }
            return Ok(v);
        }
        if a.len() == 2 && (is_const(&h, "WADD") || is_const(&h, "WSUB")) {
            let add = is_const(&h, "WADD");
            let (x, y) = (show(&a[0]), show(&a[1]));
            let want = match add {
                true => format!("{x} + {y} < WORD"),
                false => format!("{y} <= {x}"),
            };
            if let Ok(t) = self.parse(g, &want, None) {
                let nl = !crate::nonlinear::products(&[&t]).is_empty();
                let fl = add && ["flag_sum", "flag_sum_lo", "flag_lo_sum", "flag_lo_lo"].iter().any(|n| self.script(g, &t, &format!("apply {n}")).is_ok());
                if fl || self.script(g, &t, "arith [WORD_def]").is_ok() || self.script(g, &t, "diffs; arith [WORD_def]").is_ok() || nl && (self.script(g, &t, "close").is_ok() || self.script(g, &t, "unfold [WORD_def]; close").is_ok()) {
                    let text = match (add, div_times(&a[1], &a[0])) {
                        (true, _) => format!("{x} + {y}"),
                        (false, Some(n)) => format!("MOD ({x}) ({})", show(&n)),
                        (false, None) => format!("DIFF ({x}) ({y})"),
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
                let names: Vec<String> = ["UPDATE_def", "flag_not", "flag_zero", "flag_inv", "flag_two", "flag_none", "flag_one"].iter().filter(|n| **n == "UPDATE_def" || self.thms.contains_key(**n)).map(|n| n.to_string()).collect();
                let cv = match self.simplifier(g, &names, true, true).and_then(|sp| sp.conv(&c)) {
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
                let c2 = rhs(&cv)?;
                let mut sub = g.to(&b);
                sub.asms.push((g.new_name(), c.clone()));
                let rules = ["UPDATE_def".to_string(), "if01_eq0".to_string(), "if10_eq0".to_string(), "sq_at_put_if".to_string(), "sq_len_put".to_string()];
                let mut third: Option<Thm> = None;
                if let Ok(cv2) = self.simplifier(g, &rules, true, true).and_then(|sp| sp.conv(&c)) {
                    let c3 = rhs(&cv2)?;
                    if is_const(&c3, "F") {
                        let not_c = not_intro(&disch(&c, &Thm::eq_mp(&cv2, &Thm::assume(&c)?)?)?)?;
                        let dead = self.thms.get("dead").ok_or("symex: no rule dead")?;
                        return mp(&spec(&b, &spec(&c, dead)?)?, &not_c);
                    }
                    if c3 != c && c3 != c2 && !is_const(&c3, "T") {
                        sub.asms.push((sub.new_name(), c3));
                        third = Some(cv2);
                    }
                }
                if c2 != c {
                    sub.asms.push((sub.new_name(), c2.clone()));
                }
                let mut got: Vec<Thm> = vec![];
                for (_, t) in &g.asms {
                    if let Some((p, _)) = dest_binary("==>", t) {
                        if p == c2 || p == c {
                            got.extend(conjuncts(&mp(&Thm::assume(t)?, &Thm::assume(&p)?)?)?);
                        } else if let Some(pt) = self.implied(&sub, &p, &c2) {
                            got.extend(conjuncts(&mp(&Thm::assume(t)?, &pt)?)?);
                        }
                    }
                }
                if dest_binary("/\\", &c2).is_some() {
                    got.extend(conjuncts(&Thm::assume(&c2)?)?);
                }
                if let Some((x, z)) = dest_binary("<=", &c2) {
                    if crate::arith::dest_numeral(&z) == Some(0) {
                        if let Ok(th) = self.script(&sub, &Term::eq(&x, &z)?, "arith") {
                            got.push(th);
                        }
                    }
                }
                for cc in [&c2, &c] {
                    if let Some((sa, _)) = dest_binary("<", cc) {
                        let (h, a) = strip_app(&sa);
                        if is_const(&h, "sq_at") && a.len() == 2 {
                            got.extend(self.read_facts(&sub, &a[0], &a[1]));
                        }
                    }
                    if c2 == c {
                        break;
                    }
                }
                got.extend(self.cond_facts(&sub));
                got.extend(self.or_facts(&sub, &got));
                got.retain(|th| !sub.asms.iter().any(|(_, t)| t == th.concl()));
                for th in &got {
                    sub.asms.push((sub.new_name(), th.concl().clone()));
                }
                let seen: Vec<Term> = got.iter().map(|th| th.concl().clone()).collect();
                let mut bytes = self.byte_facts(&sub, &seen);
                bytes.retain(|th| !sub.asms.iter().any(|(_, t)| t == th.concl()));
                for th in &bytes {
                    sub.asms.push((sub.new_name(), th.concl().clone()));
                }
                let mut th = self.sx(&sub, defs, false, k)?;
                for fact in bytes.iter().rev() {
                    th = prove_hyp(fact, &th)?;
                }
                for fact in got.iter().rev() {
                    th = prove_hyp(fact, &th)?;
                }
                let th = match c2 != c {
                    true => prove_hyp(&Thm::eq_mp(&cv, &Thm::assume(&c)?)?, &th)?,
                    false => th,
                };
                let th = match &third {
                    Some(cv2) => prove_hyp(&Thm::eq_mp(cv2, &Thm::assume(&c)?)?, &th)?,
                    None => th,
                };
                return disch(&c, &th);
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
            let mut seen = None;
            if let Ok(eq) = self.sx_simp(g, defs, l) {
                if rhs(&eq)? == *r {
                    return Ok(eq);
                }
                seen = Some(rhs(&eq)?);
            }
            let more: String = defs.iter().map(|d| format!(", {d}")).collect();
            let s = "simp [UPDATE_def, sq_at_put_if, sq_len_put@]";
            let (wadd, wsub, diff) = match &seen {
                Some(v) => (head_is(v, "WADD"), head_is(v, "WSUB"), show(v).contains("DIFF")),
                None => (true, true, false),
            };
            let mut texts = vec![];
            if wadd {
                texts.push(format!("{s}; apply wadd_small >> arith [WORD_def]"));
                texts.push(format!("{s}; apply wadd_small >> {{ diffs; arith [WORD_def] }}"));
            }
            if wsub {
                texts.push(format!("{s}; apply wsub_diff >> {{ arith [WORD_def] | {{ diffs; arith [WORD_def] }} }}"));
                texts.push(format!("{s}; apply wsub_small >> {{ arith [WORD_def] | {{ diffs; arith [WORD_def] }} }}"));
            }
            if diff {
                texts.push(format!("{s}; diffs; arith"));
            }
            texts.push(s.to_string());
            texts.push(format!("{s}; arith"));
            if !diff {
                texts.push(format!("{s}; diffs; arith"));
            }
            for t in ["apply wadd_small >> arith [WORD_def]", "apply wadd_plus >> { apply flag_sum | apply flag_sum_lo | apply flag_lo_sum | apply flag_lo_lo }", "apply wsub_diff >> arith [WORD_def]", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wmul_small >> { arith [WORD_def] | close | { unfold [WORD_def]; close } }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wdiv_pos >> arith", "apply wmul_small >> { arith [WORD_def] | close | { unfold [WORD_def]; close } }", "apply wdiv_pos >> arith", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wadd_small >> { arith | close | { unfold [WORD_def]; close } }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wadd_small >> arith [WORD_def]", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wadd_small >> { diffs; arith [WORD_def] }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; apply wsub_diff >> { arith [WORD_def] | { diffs; arith [WORD_def] } }", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; arith", "simp [UPDATE_def, sq_at_put_if, sq_len_put@]; diffs; arith", "simp [UPDATE_def, sq_at_put_if, sq_len_put@, WDIV_def]"] {
                if !texts.iter().any(|x| x == t) {
                    texts.push(t.to_string());
                }
            }
            for text in &texts {
                if let Ok(th) = self.script(g, a, &sepfast_reads(&self.thms, &text.replace('@', &more))) {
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
            for text in ["arith", "diffs; arith", "arith [WORD_def]"] {
                if let Ok(th) = self.script(g, a, text) {
                    return Ok(th);
                }
            }
        }
        crate::stats::add(&format!("sep vc facts={:03}", g.asms.len()), std::time::Duration::ZERO);
        let t0 = std::time::Instant::now();
        let r = k(&g.to(a));
        let r = match r {
            Err(e) if plain => self.sx_case(g, a).ok_or(e),
            r => r,
        };
        crate::stats::add("closing", t0.elapsed());
        let r = match r {
            Err(e) => self.at_reads(g, a, k).unwrap_or(Err(e)),
            ok => ok,
        };
        r.map_err(|e| {
            let what = if show(a).contains("fpost") { "the postcondition does not follow at the return" } else { "a condition is not provable" };
            if e.starts_with("sep:") { e } else { format!("sep: {what} at {} (the loop invariants and requires clauses are all that is known there)\n  condition: {}\n  {e}", show(pc), show(a)) }
        })
    }

    fn read_facts(&self, g: &Goal, sq: &Term, i: &Term) -> Vec<Thm> {
        let mut out = vec![];
        for (_, t) in &g.asms {
            let Some((v, body)) = open_quant("!", t) else { continue };
            let Some((_, b)) = dest_binary("==>", &body) else { continue };
            if open_quant("!", &b).is_some() || !b.has_free(&v) {
                continue;
            }
            let at = match mentions_at(&b, sq, &v) {
                true => i.clone(),
                false => match at_index(&b, sq, &v, i) {
                    Some(x) => x,
                    None => continue,
                },
            };
            let Ok(inst) = Thm::assume(t).and_then(|h| spec(&at, &h)) else { continue };
            let Some((ai, bi)) = dest_binary("==>", inst.concl()) else { continue };
            let Ok(ath) = self.script(g, &ai, "arith").or_else(|_| self.script(g, &ai, "conjs >> arith")) else { continue };
            let Ok(fact) = mp(&inst, &ath) else { continue };
            let (hd, _) = strip_app(&bi);
            if let Kind::Const(name) = hd.kind() {
                let def = format!("{name}_def");
                if name.starts_with("spec_") && self.thms.contains_key(&def) {
                    if let Ok(eq) = self.simplifier(g, &[def], true, false).and_then(|sp| sp.conv(&bi)) {
                        if let Ok(u) = Thm::eq_mp(&eq, &fact) {
                            out.extend(conjuncts(&u).unwrap_or_default());
                            out.push(u);
                        }
                    }
                }
            }
            out.push(fact);
        }
        out
    }

    fn at_reads(&self, g: &Goal, a: &Term, k: Next) -> Option<Res<Thm>> {
        let mut ats = vec![];
        sq_ats(a, &mut ats);
        let mut facts: Vec<Thm> = vec![];
        for (sq, i) in &ats {
            for th in self.read_facts(g, sq, i) {
                let th = match self.sx_simp(g, &[], th.concl()).and_then(|eq| Thm::eq_mp(&eq, &th)) {
                    Ok(t) if !is_const(t.concl(), "T") => t,
                    _ => th,
                };
                if !g.asms.iter().any(|(_, t)| t == th.concl()) && !facts.iter().any(|f| f.concl() == th.concl()) {
                    facts.push(th);
                }
            }
        }
        if facts.is_empty() {
            return None;
        }
        let mut sub = g.to(a);
        for th in &facts {
            sub.asms.push((sub.new_name(), th.concl().clone()));
        }
        Some(k(&sub).and_then(|mut th| {
            for fact in facts.iter().rev() {
                th = prove_hyp(fact, &th)?;
            }
            Ok(th)
        }))
    }

    fn implied(&self, g: &Goal, p: &Term, c: &Term) -> Option<Thm> {
        let (l, _) = p.dest_eq().map(|(l, r)| (l.clone(), r.clone())).or_else(|| dest_binary("<", p)).or_else(|| dest_binary("<=", p))?;
        if head_is(p, "!") || head_is(p, "?") || crate::arith::dest_numeral(&l).is_some() || !show(c).contains(&show(&l)) {
            return None;
        }
        self.script(g, p, "arith").ok()
    }

    fn byte_facts(&self, g: &Goal, ts: &[Term]) -> Vec<Thm> {
        let mut out = vec![];
        for t in ts {
            let Some((l, r)) = t.dest_eq() else { continue };
            for side in [l, r] {
                let (h, a) = strip_app(side);
                if is_const(&h, "sq_at") && a.len() == 2 {
                    out.extend(self.read_facts(g, &a[0], &a[1]));
                }
            }
        }
        out
    }

    fn reg_alias(&self, g: &Goal, v: &Term) -> Option<Term> {
        let eqs: Vec<Thm> = g.asms.iter().filter(|(_, t)| t.dest_eq().is_some_and(|(l, _)| {
            let (h, a) = strip_app(l);
            matches!(h.kind(), Kind::Var(..)) && base_name(&h) != "r" && a.len() == 1 && crate::arith::dest_numeral(&a[0]).is_some()
        })).filter_map(|(_, t)| Thm::assume(t).ok()).collect();
        if eqs.is_empty() {
            return None;
        }
        let eq = Simp::over(&eqs, &[]).and_then(|sp| sp.conv(v)).ok()?;
        rhs(&eq).ok().filter(|x| x != v)
    }

    fn or_facts(&self, g0: &Goal, known: &[Thm]) -> Vec<Thm> {
        let mut g = g0.clone();
        g.asms.extend(known.iter().map(|th| (g0.new_name(), th.concl().clone())));
        let g = &g;
        let mut out = vec![];
        for (_, t) in &g.asms {
            let Some((a, b)) = dest_binary("\\/", t) else { continue };
            for (no, yes) in [(&a, &b), (&b, &a)] {
                let Ok(cs) = Thm::assume(no).and_then(|h| conjuncts(&h)) else { continue };
                let flag = cs.iter().find_map(|c| {
                    let (_, r) = c.concl().dest_eq()?;
                    crate::arith::dest_numeral(r)?;
                    let nc = unary("~", c.concl()).ok()?;
                    let th = self.script(g, &nc, "arith").ok()?;
                    Some((c.clone(), th))
                });
                let Some((c, nc)) = flag else { continue };
                let left = *no == a;
                let got = mp(&not_elim(&nc).unwrap_or(nc.clone()), &c).and_then(|f| contr(yes, &f)).and_then(|l| {
                    let y = Thm::assume(yes)?;
                    match left {
                        true => disj_cases(&Thm::assume(t)?, &l, &y),
                        false => disj_cases(&Thm::assume(t)?, &y, &l),
                    }
                });
                if let Ok(th) = got {
                    out.extend(conjuncts(&th).unwrap_or_default());
                    out.push(th);
                    break;
                }
            }
        }
        if out.is_empty() {
            return out;
        }
        let mut g2 = g.clone();
        g2.asms.extend(out.iter().map(|th| (g.new_name(), th.concl().clone())));
        let mut adds = vec![];
        for (_, t) in &g.asms {
            if !show(t).starts_with("f (") {
                wadds(t, &mut adds);
            }
        }
        for w in adds {
            let (_, xy) = strip_app(&w);
            let Ok(eq) = self.parse(g, &format!("({}) = ({}) + ({})", show(&w), show(&xy[0]), show(&xy[1])), None) else { continue };
            let r = self.script(&g2, &eq, "apply wadd_small >> { arith | arith [WORD_def] }");
            if let Ok(th) = r {
                out.push(th);
            }
        }
        out
    }

    fn cond_facts(&self, g: &Goal) -> Vec<Thm> {
        let mut out = vec![];
        for (_, t) in &g.asms {
            let Some((l, _)) = t.dest_eq() else { continue };
            let (h, a) = strip_app(l);
            if !is_const(&h, "COND") || a.len() != 3 {
                continue;
            }
            for (want, pick) in [(unary("~", &a[0]), &a[2]), (Ok(a[0].clone()), &a[1])] {
                let Ok(want) = want else { continue };
                let Ok(d) = self.script(g, &want, "arith") else { continue };
                let Ok(eq) = self.base_rules().and_then(|b| Simp::over(&[d], &b)).and_then(|sp| sp.conv(l)) else { continue };
                if rhs(&eq).is_ok_and(|x| x == *pick) {
                    out.push(eq);
                    break;
                }
            }
        }
        out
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

fn div_times(y: &Term, x: &Term) -> Option<Term> {
    let (a, b) = dest_binary("*", y)?;
    let pick = [(a.clone(), b.clone()), (b, a)].into_iter().find_map(|(d, n)| {
        let (l, r) = dest_binary("DIV", &d)?;
        (l == *x && r == n && crate::arith::dest_numeral(&n).is_some_and(|v| v > 0)).then_some(n)
    });
    pick
}

fn wadds(t: &Term, out: &mut Vec<Term>) {
    if head_is(t, "WADD") && strip_app(t).1.len() == 2 {
        if !out.contains(t) {
            out.push(t.clone());
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            wadds(f, out);
            wadds(x, out);
        }
        Kind::Abs(_, b) => wadds(b, out),
        _ => {}
    }
}

fn sq_ats(t: &Term, out: &mut Vec<(Term, Term)>) {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 {
        let p = (a[0].clone(), a[1].clone());
        if !out.contains(&p) {
            out.push(p);
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            sq_ats(f, out);
            sq_ats(x, out);
        }
        Kind::Abs(_, b) => sq_ats(b, out),
        _ => {}
    }
}

fn lin_solve(e: &Term, v: &Term, n: u128) -> Option<u128> {
    if e == v {
        return Some(n);
    }
    if let Some((x, c)) = dest_binary("+", e) {
        let c = crate::arith::dest_numeral(&c)?;
        return lin_solve(&x, v, n.checked_sub(c)?);
    }
    let (k, x) = dest_binary("*", e)?;
    let k = crate::arith::dest_numeral(&k)?;
    if k == 0 || n % k != 0 {
        return None;
    }
    lin_solve(&x, v, n / k)
}

fn at_index(t: &Term, sq: &Term, v: &Term, i: &Term) -> Option<Term> {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 && a[0] == *sq && a[1].has_free(v) {
        let mut m = Match::default();
        if match_term(&a[1], i, std::slice::from_ref(v), &mut vec![], &mut m) {
            if let Some(x) = m.get(v) {
                return Some(x.clone());
            }
        }
        if let Some(x) = crate::arith::dest_numeral(i).and_then(|n| lin_solve(&a[1], v, n)) {
            return crate::arith::mk_numeral(x).ok();
        }
    }
    match t.kind() {
        Kind::App(f, x) => at_index(f, sq, v, i).or_else(|| at_index(x, sq, v, i)),
        Kind::Abs(_, b) => at_index(b, sq, v, i),
        _ => None,
    }
}

fn mentions_at(t: &Term, sq: &Term, v: &Term) -> bool {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 && a[0] == *sq && a[1] == *v {
        return true;
    }
    match t.kind() {
        Kind::App(f, x) => mentions_at(f, sq, v) || mentions_at(x, sq, v),
        Kind::Abs(_, b) => mentions_at(b, sq, v),
        _ => false,
    }
}
