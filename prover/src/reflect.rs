use super::*;
use crate::arith::{dest_numeral, mk_numeral};
use crate::syntax::strip_app;

const EXEC: [&str; 60] = [
    "stp_def", "rc_def", "itg_def", "if1_def", "if2_def", "if3_def", "cfit_def", "fch_def", "lside_def", "lbase_def", "lindx_def", "lsel_def", "lidx_def", "sok_def",
    "dst_def", "rx_def", "rt_def", "nzk_def", "nzt_def", "nck_def", "nct_def", "nngk_def", "nngt_def", "novk_def", "novt_def", "nq_def", "nkn_def", "stg_def", "snk_def", "sfk_def", "sfc_def", "sob_def",
    "sobt_def", "gx_def", "gt_def", "gc_def", "gb_def", "gl_def", "gq_def", "sk_def", "sa_def", "so_def", "sm_def", "vaddx_def", "vaddt_def", "vaddop_def",
    "vsubx_def", "vsubt_def", "vsubop_def", "sxof_def", "ixt_def", "czk_def", "czt_def", "cck_def", "cct_def", "cpair_def", "sbit_def", "WADD_def", "WSUB_def",
    "WORD_def",
];

const LEAF: [&str; 29] = [
    "dsem_def", "rapp_def", "fden_def", "cden_def", "cp_def", "mkp_def", "xval_rules", "xbool_rules", "xseq_rules", "erb_def", "eva_def", "eqv_def", "ezf_def",
    "ecf_def", "enf_def", "evf_def", "fnk_def", "fnt_def", "fvk_def", "fvt_def", "fzk_def", "fzt_def", "fck_def", "fct_def", "chp_def", "chc_def", "chb_def", "chl_def", "chq_def",
];

const NR: u128 = 16;

thread_local! {
    static RF_N: std::cell::RefCell<u64> = const { std::cell::RefCell::new(0) };
}
const NC: usize = 4;

struct Setup {
    th: Thm,
    eq: Thm,
    tree: Term,
    nv: Vec<Term>,
    back: Thm,
}

fn split_pc(p: &Term) -> (Term, u128) {
    if let Some((q, k)) = dest_binary("+", p) {
        if let Some(n) = dest_numeral(&k) {
            return (q, n);
        }
    }
    (p.clone(), 0)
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

fn ctor(t: &Term) -> String {
    match strip_app(t).0.kind() {
        Kind::Const(n) => n.to_string(),
        _ => String::new(),
    }
}

impl Context {
    pub(super) fn reflect(&self, g: &Goal, args: &[String], k: Next) -> Res<Thm> {
        let Some(name) = args.first() else { return Err("reflect: name the function".into()) };
        let defs = args[1..].to_vec();
        let start = std::time::Instant::now();
        let setup = self.rf_setup(g, name);
        crate::stats::add("reflect setup", start.elapsed());
        match setup {
            Ok(s) => self.rf_finish(g, args, &defs, s, k),
            Err(e) => {
                let at = strip_app(&g.concl).1.get(1).and_then(|c| strip_app(c).1.first().cloned()).map(|p| show(&p)).unwrap_or_default();
                println!("reflect: falls back to symex at {at}: {e}");
                crate::stats::add("reflect fallback", std::time::Duration::ZERO);
                self.symex(g, &defs, k)
            }
        }
    }

    fn rf_setup(&self, g: &Goal, name: &str) -> Res<Setup> {
        let (h, a) = strip_app(&g.concl);
        if !is_const(&h, "tri") || a.len() != 3 {
            return Err("the goal is not a triple".into());
        }
        let (c0, b) = strip_app(&a[1]);
        if !is_const(&c0, "cst") || b.len() != 5 {
            return Err("the state is not cst".into());
        }
        let (f, qq) = (a[0].clone(), a[2].clone());
        let (p, r, z, c, mem) = (b[0].clone(), b[1].clone(), b[2].clone(), b[3].clone(), b[4].clone());
        let (sh, sa) = strip_app(&mem);
        if !is_const(&sh, "stars") || sa.len() != 3 {
            return Err("the memory is not stars".into());
        }
        let (xs, u, v) = (sa[0].clone(), sa[1].clone(), sa[2].clone());
        let (q, k0) = split_pc(&p);
        let cd = g
            .asms
            .iter()
            .find_map(|(_, t)| {
                let (h, x) = strip_app(t);
                (is_const(&h, "cok") && x.len() == 3 && x[0] == f && x[1] == q).then(|| x[2].clone())
            })
            .ok_or("no code table fact cok")?;
        let ps = pieces(&xs);
        if ps.len() > NC {
            return Err(format!("{} memory pieces, at most {NC}", ps.len()));
        }
        let mut va = String::from("0");
        let mut sq = String::from("SNil");
        let mut chunks = vec![];
        for (j, piece) in ps.iter().enumerate().rev() {
            let (_, pa) = strip_app(piece);
            if pa.len() != 3 {
                return Err("a piece is not Ro, Mu, Wro or Wmu".into());
            }
            let kind = match ctor(piece).as_str() {
                "Ro" => 0,
                "Mu" => 1,
                "Wro" => 2,
                "Wmu" => 3,
                o => return Err(format!("unknown piece {o}")),
            };
            let mut key = 0;
            if kind < 2 {
                for y in 0..NR {
                    let ry = Term::app(&r, &mk_numeral(y)?)?;
                    let val = match self.sx_simp(g, &[], &ry) {
                        Ok(eq) => rhs(&eq)?,
                        Err(_) => ry.clone(),
                    };
                    let same = val == pa[0] || g.asms.iter().any(|(_, t)| t.dest_eq().is_some_and(|(l, rr)| (*l == val && *rr == pa[0]) || (*l == pa[0] && *rr == val)));
                    if same {
                        key = y + 1;
                        break;
                    }
                }
            }
            va = format!("if i = {} then ({}) else if i = {} then ({}) else {va}", 2 * j, show(&pa[0]), 2 * j + 1, show(&pa[1]));
            sq = format!("if i = {j} then ({}) else {sq}", show(&pa[2]));
            chunks.push((kind + 8 * key, j));
        }
        chunks.reverse();
        let mut ch = vec![];
        for j in 0..NC {
            match chunks.get(j) {
                Some((cv, jj)) => ch.extend([cv.to_string(), format!("Sv {}", 2 * jj), format!("Sv {}", 2 * jj + 1), format!("Sq {jj}")]),
                None => ch.extend(["4".to_string(), "Sl 0".into(), "Sl 0".into(), "Sl 0".into()]),
            }
        }
        let regs: Vec<String> = (0..NR).map(|y| format!("{} (Sl 0)", 1 + 4 * y)).collect();
        let chs: Vec<String> = ch.iter().map(|x| format!("({x})")).collect();
        let init = format!("{} 3 Ctrue 3 Ctrue 3 Ctrue 3 Ctrue {} Ctrue", regs.join(" "), chs.join(" "));
        let cdn = show(&cd);
        let mut eqs = vec![self.rf_run_eq(g, name, &cd)?, self.lookup(g, &format!("{cdn}_def"))?];
        let mut names = vec![format!("{name}_run_eq"), format!("{cdn}_def")];
        for d in EXEC {
            eqs.push(self.lookup(g, d)?);
            names.push(d.to_string());
        }
        let fuel: u128 = std::env::var("PEL_REFLECT_FUEL").ok().and_then(|v| v.parse().ok()).unwrap_or(400);
        let mut n = fuel;
        let t0 = std::time::Instant::now();
        let (run, comp) = loop {
            let run = self.parse(g, &format!("{name}_run {n} ({cdn} {k0}) {k0} {init}"), None)?;
            let got = crate::compute::code(&run, &names, &eqs).and_then(|code| crate::compute::eval(&code, &run));
            match got {
                Ok(th) => break (run, th),
                Err(e) if n > 8 && ["fuel", "deep", "memory", "cells"].iter().any(|w| e.contains(w)) => {
                    println!("reflect: compute with fuel {n} fails ({e}); halving");
                    n /= 2;
                }
                Err(e) => return Err(format!("compute: {e}")),
            }
        };
        crate::stats::add("reflect compute", t0.elapsed());
        let tree = rhs(&comp)?;
        let (th0, ta) = strip_app(&tree);
        if is_const(&th0, "Stop") && ta.get(1).and_then(dest_numeral) == Some(k0) {
            return Err(format!("no step is taken at q + {k0}"));
        }
        let unf = Simp::new(&[self.lookup(g, &format!("{name}_run_def"))?])?.conv(&run)?;
        let eq = Thm::trans(&sym(&unf)?, &comp)?;
        let fresh = RF_N.with(|n| {
            let mut n = n.borrow_mut();
            *n += 1;
            *n
        });
        let nv = vec![self.parse(g, &format!("(rf_nf{fresh}:bool)"), None)?, self.parse(g, &format!("(rf_vf{fresh}:bool)"), None)?];
        let env = self.parse(g, &format!("Env ({}) (\\i. {va}) (\\i. {sq}) ({}) ({}) ({}) ({})", show(&r), show(&z), show(&c), show(&nv[0]), show(&nv[1])), None)?;
        let (_, ea) = strip_app(&env);
        let mut th = self.lookup(g, "srun_tri")?;
        let mut inst = vec![mk_numeral(n)?, cd.clone(), r.clone(), ea[1].clone(), ea[2].clone(), z.clone(), c.clone(), nv[0].clone(), nv[1].clone(), f.clone(), q.clone(), u.clone(), v.clone(), qq.clone(), mk_numeral(k0)?, p.clone(), xs.clone()];
        for x in &ch {
            inst.push(self.parse(g, x, None)?);
        }
        for x in &inst {
            th = spec(x, &th)?;
        }
        let cok = g.asms.iter().find(|(_, t)| is_const(&strip_app(t).0, "cok") && strip_app(t).1 == vec![f.clone(), q.clone(), cd.clone()]).ok_or("cok")?.1.clone();
        th = mp(&th, &Thm::assume(&cok)?)?;
        let scripts = ["arith", "simp [wfc_def, cwf_def, ckok_def, erb_def, eva_def, xval_rules, UPDATE_def]", "simp [cden_def, cp_def, mkp_def, xval_rules, xseq_rules, eva_def, eqv_def]"];
        for s in scripts {
            let (a, _) = dest_binary("==>", th.concl()).ok_or("srun_tri premises")?;
            let got = self.script(g, &a, s).map_err(|e| format!("the premise {} is not shown: {e}", show(&a)))?;
            th = mp(&th, &got)?;
        }
        let mut back = self.lookup(g, "cstn_all")?;
        for x in [&f, &p, &r, &z, &c, &mem, &qq] {
            back = spec(x, &back)?;
        }
        Ok(Setup { th, eq, tree, nv, back })
    }

    fn rf_run_eq(&self, g: &Goal, name: &str, cd: &Term) -> Res<Thm> {
        thread_local! {
            static DONE: std::cell::RefCell<std::collections::HashMap<String, Thm>> = std::cell::RefCell::new(std::collections::HashMap::new());
        }
        if let Some(th) = DONE.with(|d| d.borrow().get(name).cloned()) {
            return Ok(th);
        }
        let (vars, body) = spec_all(&self.lookup(g, "srun_eq")?)?;
        let cdv = vars.get(1).cloned().ok_or("srun_eq")?;
        let th = Thm::inst(&[(cdv.clone(), cd.clone())], &body)?;
        let (rv, rb) = spec_all(&self.lookup(g, &format!("{name}_run_def"))?)?;
        let fold = gen_all(&rv, &sym(&rb)?)?;
        let conv = Simp::new(&[fold])?.conv(th.concl())?;
        let th = Thm::eq_mp(&conv, &th)?;
        let others: Vec<Term> = vars.iter().filter(|v| **v != cdv).cloned().collect();
        let th = gen_all(&others, &th)?;
        DONE.with(|d| d.borrow_mut().insert(name.to_string(), th.clone()));
        Ok(th)
    }

    fn rf_finish(&self, g: &Goal, args: &[String], defs: &[String], s: Setup, k: Next) -> Res<Thm> {
        let (a, _) = dest_binary("==>", s.th.concl()).ok_or("srun_tri")?;
        let (oks, oa) = strip_app(&a);
        let tail: Vec<Term> = oa[1..].to_vec();
        let clauses = conjuncts(&self.lookup(g, "oks_def")?)?;
        let leaf = self.simplifier(g, &LEAF.iter().map(|x| x.to_string()).collect::<Vec<_>>(), true, false)?;
        let mut kk = k;
        let got = self.rf_tree(g, args, defs, &oks, &tail, &clauses, &leaf, &s.tree, &mut kk)?;
        let mut cong = ap_term(&oks, &s.eq)?;
        for x in &tail {
            cong = ap_thm(&cong, x)?;
        }
        let th = mp(&s.th, &Thm::eq_mp(&sym(&cong)?, &got)?)?;
        mp(&s.back, &gen_all(&s.nv, &th)?)
    }

    #[allow(clippy::too_many_arguments)]
    fn rf_tree(&self, g: &Goal, args: &[String], defs: &[String], oks: &Term, tail: &[Term], clauses: &[Thm], leaf: &Simp, t: &Term, k: Next) -> Res<Thm> {
        let (h, xa) = strip_app(t);
        let which = ctor(&h);
        let idx = match which.as_str() {
            "Stop" => 0,
            "Need" => 1,
            "Fork" => 2,
            _ => return Err(format!("reflect: unknown tree {}", show(t))),
        };
        let mut cl = clauses[idx].clone();
        for x in xa.iter().chain(tail.iter()) {
            cl = spec(x, &cl)?;
        }
        let rhs_t = rhs(&cl)?;
        let proved = match idx {
            2 => {
                let l = self.rf_tree(g, args, defs, oks, tail, clauses, leaf, &xa[0], k)?;
                let r = self.rf_tree(g, args, defs, oks, tail, clauses, leaf, &xa[1], k)?;
                conj(&l, &r)?
            }
            1 => {
                let (imp, _) = dest_binary("/\\", &rhs_t).ok_or("need")?;
                let t0 = std::time::Instant::now();
                let l = self.rf_pure(g, leaf, &imp, k)?;
                crate::stats::add("reflect need", t0.elapsed());
                let r = self.rf_tree(g, args, defs, oks, tail, clauses, leaf, &xa[2], k)?;
                conj(&l, &r)?
            }
            _ => {
                let eq = leaf.conv(&rhs_t)?;
                let new = rhs(&eq)?;
                let fuel = dest_numeral(&xa[0]) == Some(0);
                let t0 = std::time::Instant::now();
                let th = self.rf_leaf(g, &new, &mut |sub: &Goal| self.rf_go(sub, args, defs, fuel, k))?;
                crate::stats::add("reflect stop", t0.elapsed());
                Thm::eq_mp(&sym(&eq)?, &th)?
            }
        };
        Thm::eq_mp(&sym(&cl)?, &proved)
    }

    fn rf_facts(&self, g: &Goal, c: &Term) -> Res<(Goal, Vec<Thm>)> {
        let mut sub = g.clone();
        let mut parts = vec![];
        let up = self.simplifier(g, &["arith_update".to_string()], true, false)?;
        for p in conjuncts(&Thm::assume(c)?)? {
            let p = match up.conv(p.concl()) {
                Ok(eq) if rhs(&eq)? != *p.concl() => Thm::eq_mp(&eq, &p)?,
                _ => p,
            };
            if is_const(p.concl(), "T") || sub.asms.iter().any(|(_, t)| t == p.concl()) {
                continue;
            }
            sub.asms.push((sub.new_name(), p.concl().clone()));
            parts.push(p);
        }
        Ok((sub, parts))
    }

    fn rf_words(&self, g: &Goal, t: &Term) -> Res<Thm> {
        let mut ops = vec![];
        fn walk(t: &Term, out: &mut Vec<Term>) {
            if let Kind::App(f, x) = t.kind() {
                walk(f, out);
                walk(x, out);
            }
            if (dest_binary("WADD", t).is_some() || dest_binary("WSUB", t).is_some()) && !out.contains(t) {
                out.push(t.clone());
            }
        }
        walk(t, &mut ops);
        let mut eqs = vec![];
        for op in ops {
            let (add, (a, b)) = match dest_binary("WADD", &op) {
                Some(ab) => (true, ab),
                None => (false, dest_binary("WSUB", &op).ok_or("word")?),
            };
            let simple = Simp::new(&eqs)?;
            let (a, b) = (rhs(&simple.conv(&a)?)?, rhs(&simple.conv(&b)?)?);
            let neg = dest_numeral(&b).filter(|n| add && *n >= 1 << 63 && *n < 1 << 64).map(|n| (1u128 << 64) - n);
            let (text, script) = match (add, neg) {
                (true, Some(d)) => (
                    format!("WADD ({}) ({}) = DIFF ({}) {d}", show(&a), show(&b), show(&a)),
                    format!("unfold [WADD_def]; apply arith_mod \"{a} + {b}\" \"WORD\" \"1\" \"DIFF ({a}) {d}\" >> {{ diffs; arith [WORD_def] }}", a = show(&a), b = show(&b)),
                ),
                (true, None) => (format!("WADD ({}) ({}) = {} + {}", show(&a), show(&b), show(&a), show(&b)), "apply wadd_small >> { arith [WORD_def] | { diffs; arith [WORD_def] } }".to_string()),
                (false, _) => (format!("WSUB ({}) ({}) = DIFF ({}) ({})", show(&a), show(&b), show(&a), show(&b)), "apply wsub_diff >> { arith [WORD_def] | { diffs; arith [WORD_def] } }".to_string()),
            };
            let Ok(goal) = self.parse(g, &text, None) else { continue };
            if let Ok(th) = self.script(g, &goal, &script) {
                eqs.push(th);
            }
        }
        Simp::new(&eqs)?.conv(t)
    }

    fn rf_go(&self, g: &Goal, args: &[String], defs: &[String], fuel: bool, k: Next) -> Res<Thm> {
        let (h, a) = strip_app(&g.concl);
        if is_const(&h, "tri") && a.len() == 3 {
            let (c0, b) = strip_app(&a[1]);
            if is_const(&c0, "cstn") && b.len() == 7 {
                let pre = self.parse(g, &format!("cst ({}) ({}) ({}) ({}) ({})", show(&b[0]), show(&b[1]), show(&b[2]), show(&b[3]), show(&b[6])), None)?;
                let goal = Term::app(&Term::app(&Term::app(&h, &a[0])?, &pre)?, &a[2])?;
                let got = self.rf_go(&g.to(&goal), args, defs, fuel, k)?;
                let mut w = self.lookup(g, "cstn_weak")?;
                for x in [&a[0], &b[0], &b[1], &b[2], &b[3], &b[4], &b[5], &b[6], &a[2]] {
                    w = spec(x, &w)?;
                }
                return mp(&w, &got);
            }
        }
        match fuel {
            true => match self.rf_setup(g, &args[0]) {
                Ok(s) => self.rf_finish(g, args, defs, s, k),
                Err(_) => self.sx(g, defs, false, k),
            },
            false => self.sx(g, defs, false, k),
        }
    }

    fn rf_pure(&self, g: &Goal, leaf: &Simp, imp: &Term, k: Next) -> Res<Thm> {
        if let Some((a, b)) = dest_binary("==>", imp) {
            let alone = leaf.conv(&b).and_then(|eq| {
                let new = rhs(&eq)?;
                let th = match is_const(&new, "T") {
                    true => truth()?,
                    false => self.rf_leaf(g, &new, &mut |sub: &Goal| {
                        ["arith", "diffs; arith"].iter().find_map(|text| self.script(sub, &sub.concl, text).ok()).ok_or_else(|| "alone".to_string())
                    })?,
                };
                Thm::eq_mp(&sym(&eq)?, &th)
            });
            if let Ok(th) = alone {
                return crate::derive::disch(&a, &th);
            }
        }
        let eq = leaf.conv(imp)?;
        let new = rhs(&eq)?;
        if is_const(&new, "T") {
            return Thm::eq_mp(&sym(&eq)?, &truth()?);
        }
        let th = self.rf_leaf(g, &new, &mut |sub: &Goal| {
            for text in ["arith", "diffs; arith", "simp []; arith"] {
                if let Ok(th) = self.script(sub, &sub.concl, text) {
                    return Ok(th);
                }
            }
            if crate::stats::on() {
                crate::stats::add(&format!("sep vc facts={:03}", sub.asms.len()), std::time::Duration::ZERO);
            }
            k(sub)
        })?;
        Thm::eq_mp(&sym(&eq)?, &th)
    }

    fn rf_upd(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        fn walk(t: &Term, out: &mut Vec<Term>) {
            let (h, xa) = strip_app(t);
            if is_const(&h, "UPDATE") && xa.len() == 4 && dest_numeral(&xa[3]).is_some() {
                if !out.contains(t) {
                    out.push(t.clone());
                }
                return;
            }
            match t.kind() {
                Kind::App(f, x) => {
                    walk(f, out);
                    walk(x, out);
                }
                Kind::Abs(_, b) => walk(b, out),
                _ => {}
            }
        }
        let mut ops = vec![];
        walk(t, &mut ops);
        if ops.is_empty() {
            return Ok(None);
        }
        let up = self.simplifier(g, &["arith_update".to_string()], true, false)?;
        let mut eqs = vec![];
        for op in &ops {
            eqs.push(up.conv(op)?);
        }
        Ok(Some(Simp::new(&eqs)?.conv(t)?))
    }

    fn rf_leaf(&self, g: &Goal, new: &Term, cont: &mut dyn FnMut(&Goal) -> Res<Thm>) -> Res<Thm> {
        if let Some(eq) = self.rf_upd(g, new)? {
            let n2 = rhs(&eq)?;
            if n2 != *new {
                let th = match is_const(&n2, "T") {
                    true => truth()?,
                    false => self.rf_leaf(g, &n2, cont)?,
                };
                return Thm::eq_mp(&sym(&eq)?, &th);
            }
        }
        let Some((c, _)) = dest_binary("==>", new) else {
            let w = self.rf_words(g, new)?;
            let got = cont(&g.to(&rhs(&w)?))?;
            return Thm::eq_mp(&sym(&w)?, &got);
        };
        let (sub, parts) = self.rf_facts(g, &c)?;
        let w = self.rf_words(&sub, new)?;
        let new2 = rhs(&w)?;
        let (c2, b2) = dest_binary("==>", &new2).ok_or("reflect: leaf")?;
        let (sub2, parts2) = self.rf_facts(g, &c2)?;
        let mut got = match parts2.iter().chain(parts.iter()).find(|p| is_const(p.concl(), "F")) {
            Some(p) => contr(&b2, p)?,
            None => cont(&sub2.to(&b2))?,
        };
        for p in &parts2 {
            got = prove_hyp(p, &got)?;
        }
        let th = Thm::eq_mp(&sym(&w)?, &disch(&c2, &got)?)?;
        let mut th = undisch(&th)?;
        for p in &parts {
            th = prove_hyp(p, &th)?;
        }
        disch(&c, &th)
    }
}
