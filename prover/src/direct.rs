use super::*;
use crate::arith::exact::{close, Verdict};
use std::collections::{HashMap, HashSet};

const PLAIN: [&str; 18] = ["=", "<", "<=", "+", "-", "*", "DIV", "MOD", "DIFF", "/\\", "\\/", "==>", "~", "T", "F", "COND", "SUC", "NUMERAL"];

fn atoms(t: &Term, out: &mut Vec<Term>) {
    if crate::arith::dest_numeral(t).is_some() || !t.is_closed() {
        if let Kind::App(f, x) = t.kind() {
            atoms(f, out);
            atoms(x, out);
        }
        return;
    }
    let (head, args) = crate::syntax::strip_app(t);
    if let Kind::Const(n) = head.kind() {
        if PLAIN.contains(&&**n) {
            args.iter().for_each(|a| atoms(a, out));
            return;
        }
    }
    let typed = *t.ty() == Type::App("num".into(), [].into()) || *t.ty() == Type::bool();
    if typed && !matches!(t.kind(), Kind::Const(_)) && !out.contains(t) {
        out.push(t.clone());
    }
    if matches!(head.kind(), Kind::Var(..)) && args.len() == 1 && crate::arith::dest_numeral(&args[0]).is_none() && !out.contains(&head) {
        out.push(head.clone());
    }
    let place = matches!(head.kind(), Kind::Var(..)) || is_const(&head, "load");
    if !place {
        args.iter().for_each(|a| atoms(a, out));
    }
}

fn patterns(t: &Term, vars: &[Term], out: &mut Vec<Term>) {
    let (head, args) = crate::syntax::strip_app(t);
    let plain = matches!(head.kind(), Kind::Const(n) if PLAIN.contains(&&**n));
    if !plain && !args.is_empty() && vars.iter().any(|v| t.has_free(v)) && !out.contains(t) {
        out.push(t.clone());
    }
    if let Kind::App(f, x) = t.kind() {
        patterns(f, vars, out);
        patterns(x, vars, out);
    }
}

struct Rule {
    th: Thm,
    vars: Vec<Term>,
    pats: Vec<Term>,
}

fn rule(th: &Thm) -> Option<Rule> {
    let mut vars = vec![];
    let mut body = th.concl().clone();
    while let Some((x, b)) = open_quant("!", &body) {
        let x = Term::var(&format!("{}%direct{}", show(&x), vars.len()), x.ty().clone()).ok()?;
        let f = dest_unary("!", &body)?;
        body = f.open(&x).ok()?;
        vars.push(x);
        let _ = b;
    }
    if vars.is_empty() || vars.len() > 2 {
        return None;
    }
    let mut last = body.clone();
    while let Some((_, b)) = dest_binary("==>", &last) {
        last = b;
    }
    let mut pats = vec![];
    match last.dest_eq().filter(|(l, _)| vars.iter().all(|v| l.has_free(v)) && !crate::syntax::strip_app(l).1.is_empty()) {
        Some((l, _)) => pats.push(l.clone()),
        None => patterns(&body, &vars, &mut pats),
    }
    pats.retain(|p| vars.iter().all(|v| p.has_free(v)));
    pats.sort_by_key(|p| std::cmp::Reverse(show(p).len()));
    (!pats.is_empty()).then(|| Rule { th: th.clone(), vars, pats })
}

fn parts(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    match dest_binary("/\\", th.concl()) {
        Some(_) => {
            parts(&conjunct1(th)?, out)?;
            parts(&conjunct2(th)?, out)
        }
        None => {
            out.push(th.clone());
            Ok(())
        }
    }
}

fn noisy(t: &Term) -> bool {
    let noise = [
        "UPDATE", "pushed", "WADD", "WSUB", "WMUL", "moves_on", "reaches", "installed", "fine", "stack", "outer", "pickm", "pick", "safe",
        "meets", "tame", "owned", "Mach", "at", "outs", "lens", "mlen", "size", "gfunc", "store", "storeq", "Spill",
    ];
    let mut vars = vec![];
    t.free_vars(&mut vars);
    let perm = vars.iter().any(|v| matches!(v.kind(), Kind::Var(n) if &**n == "R" || &**n == "W"));
    perm || has_const(t, "WORD") || noise.iter().any(|n| has_const(t, n)) || mentions_code(t) || scratch(t)
}

impl Context {
    pub(super) fn direct(&self, g: &Goal, defs: &[String]) -> Res<Thm> {
        let before = g.asms.len();
        let quantified = dest_unary("!", &g.concl).is_some();
        match self.intro(g, usize::MAX, &mut |h| self.direct_at(h, defs, before)) {
            Err(e) if quantified => self.shifted(g, defs).map_err(|_| e),
            done => done,
        }
    }

    fn direct_at(&self, g: &Goal, defs: &[String], new: usize) -> Res<Thm> {
        if let Some((a, b)) = dest_binary("/\\", &g.concl) {
            return conj(&self.direct_at(&g.to(&a), defs, new)?, &self.direct_at(&g.to(&b), defs, new)?);
        }
        if has_const(&g.concl, "sq_of") {
            let eq = Simp::based(&[], &self.base_rules()?)?.conv(&g.concl)?;
            let plain = rhs(&eq)?;
            if plain != g.concl {
                return Thm::eq_mp(&sym(&eq)?, &self.intro(&g.to(&plain), usize::MAX, &mut |h| self.direct_at(h, defs, new))?);
            }
        }
        let debug = std::env::var("PEL_DIRECT_DEBUG").is_ok();
        let mut heads = vec![];
        let mut thms = vec![];
        for d in defs {
            let th = self.lookup(g, d)?;
            let mut t = th.concl().clone();
            while let Some(f) = dest_unary("!", &t) {
                let Kind::Abs(..) = f.kind() else { break };
                t = open_quant("!", &t).map(|p| p.1).unwrap_or(t);
            }
            if let Some((l, _)) = t.dest_eq() {
                if let Kind::Const(n) = crate::syntax::strip_app(l).0.kind() {
                    heads.push(n.to_string());
                }
            }
            thms.push(th);
        }
        let unf = match thms.is_empty() {
            true => None,
            false => Some(Simp::new(&thms)?),
        };
        let mut ground: Vec<(Thm, Vec<Term>, bool)> = vec![];
        let mut rules: Vec<Rule> = vec![];
        let mut chosen: Vec<Thm> = vec![];
        for (i, (_, t)) in g.asms.iter().enumerate() {
            if noisy(t) {
                continue;
            }
            let mut th = Thm::assume(t)?;
            if let Some(s) = unf.as_ref().filter(|_| heads.iter().any(|h| has_const(t, h))) {
                th = beta_rule(&Thm::eq_mp(&s.conv(t)?, &th)?)?;
            }
            let mut ps = vec![];
            parts(&th, &mut ps)?;
            for p in ps {
                if dest_unary("!", p.concl()).is_some() {
                    rules.extend(rule(&p));
                    continue;
                }
                if !p.concl().is_closed() || dest_unary("?", p.concl()).is_some() {
                    continue;
                }
                let mut ks = vec![];
                atoms(p.concl(), &mut ks);
                let c = p.concl();
                let bridge = ks.len() <= 2 && dest_binary("==>", c).is_none() && dest_binary("\\/", c).is_none();
                match i >= new {
                    true => chosen.push(p),
                    false => ground.push((p, ks, bridge)),
                }
            }
        }
        let mut freq: HashMap<Term, usize> = HashMap::new();
        for (_, ks, _) in &ground {
            for k in ks {
                *freq.entry(k.clone()).or_default() += 1;
            }
        }
        let hub = |k: &Term| freq.get(k).copied().unwrap_or(0) > 12;
        let mut keys: Vec<Term> = vec![];
        atoms(&g.concl, &mut keys);
        for th in &chosen {
            atoms(th.concl(), &mut keys);
        }
        let mut taken = vec![false; ground.len()];
        let mut made: HashSet<Term> = chosen.iter().map(|t| t.concl().clone()).collect();
        let mut last = String::new();
        let t0 = std::time::Instant::now();
        let mut tried = usize::MAX;
        for level in 0..6 {
            let mut fresh = vec![];
            for r in &rules {
                for p in &r.pats {
                    for a in &keys {
                        let mut m = Match { types: vec![], terms: vec![] };
                        if !crate::simp::match_term(p, a, &r.vars, &mut vec![], &mut m) {
                            continue;
                        }
                        let Some(vals) = r.vars.iter().map(|v| m.get(v).cloned()).collect::<Option<Vec<_>>>() else { continue };
                        let mut th = r.th.clone();
                        for v in &vals {
                            th = spec(v, &th)?;
                        }
                        let th = beta_rule(&th)?;
                        if made.insert(th.concl().clone()) {
                            fresh.push(th);
                        }
                    }
                }
            }
            let heads: Vec<Term> = keys.iter().map(|k| crate::syntax::strip_app(k).0).filter(|h| matches!(h.kind(), Kind::Const(..))).collect();
            for (i, (th, ks, bridge)) in ground.iter().enumerate() {
                let bound = || {
                    let c = th.concl();
                    let side = dest_binary("<", c).or_else(|| dest_binary("<=", c)).filter(|(_, n)| crate::arith::dest_numeral(n).is_some());
                    side.is_some_and(|(x, _)| {
                        let (h, a) = crate::syntax::strip_app(&x);
                        !a.is_empty() && heads.contains(&h)
                    })
                };
                if !taken[i] && (ks.iter().any(|k| (*bridge || !hub(k)) && keys.contains(k)) || bound()) {
                    taken[i] = true;
                    if made.insert(th.concl().clone()) {
                        fresh.push(th.clone());
                    }
                }
            }
            for th in &fresh {
                let mut ks = vec![];
                atoms(th.concl(), &mut ks);
                for k in ks {
                    if !keys.contains(&k) {
                        keys.push(k);
                    }
                }
            }
            let grew = !fresh.is_empty();
            chosen.extend(fresh);
            if debug {
                eprintln!("direct: level {level}: {} facts, {} keys", chosen.len(), keys.len());
                if std::env::var("PEL_DIRECT_DEBUG").is_ok_and(|v| v == "2") {
                    for th in &chosen {
                        eprintln!("direct:   {}", show(th.concl()).chars().take(200).collect::<String>());
                    }
                }
            }
            let end = !grew || chosen.len() > 300 || level == 5;
            if chosen.len() == tried {
                break;
            }
            if !end && (level == 2 || level == 4) {
                continue;
            }
            tried = chosen.len();
            let flat = beta_norm(&g.concl)?;
            let tc = std::time::Instant::now();
            let verdict = close(&rhs(&flat)?, &chosen)?;
            if debug {
                eprintln!("direct: close took {:?}", tc.elapsed());
            }
            match verdict {
                Verdict::Proved(th) => return Thm::eq_mp(&sym(&flat)?, &th),
                Verdict::False(m) => last = format!("false when {m}"),
                Verdict::Outside(t) => last = format!("outside: {t}"),
                Verdict::Unsettled => last = "not settled".into(),
            }
            if debug {
                eprintln!("direct: level {level}: {last} ({:?})", t0.elapsed());
            }
            if end {
                break;
            }
        }
        Err(format!("direct: {last}"))
    }
}
