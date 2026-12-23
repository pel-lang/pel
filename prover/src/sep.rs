use super::*;
use crate::syntax::strip_app;
use super::sepfast::reads as sepfast_reads;

const WORD: u128 = 1 << 64;

#[derive(Default)]
pub(super) struct Equations {
    projection: Option<(Assumptions, Assumptions)>,
    prepared: Vec<(Vec<String>, Assumptions, Simp)>,
}

fn head_is(t: &Term, name: &str) -> bool {
    is_const(&strip_app(t).0, name)
}

pub(super) fn tri_parts(t: &Term) -> Option<(Term, Term, Term)> {
    let (_, a) = tri_args(t)?;
    let (c, b) = strip_app(&a[1]);
    if !is_const(&c, "cst") || b.len() != 5 {
        return None;
    }
    Some((a[0].clone(), b[0].clone(), b[4].clone()))
}

pub(super) fn read_bound(t: &Term) -> Option<Term> {
    let (h, a) = strip_app(t);
    (is_const(&h, "rtri") && a.len() == 4).then(|| a[1].clone())
}

pub(super) fn tri_args(t: &Term) -> Option<(Option<(Term, Term)>, Vec<Term>)> {
    let (h, a) = strip_app(t);
    if is_const(&h, "tri") && a.len() == 3 {
        return Some((None, a));
    }
    if is_const(&h, "rtri") && a.len() == 4 {
        return Some((None, vec![a[0].clone(), a[2].clone(), a[3].clone()]));
    }
    if is_const(&h, "tro") && a.len() == 5 {
        return Some((Some((a[1].clone(), a[2].clone())), vec![a[0].clone(), a[3].clone(), a[4].clone()]));
    }
    None
}

pub(super) fn split_pc(p: &Term) -> (Term, u128) {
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

pub(super) fn pieces(xs: &Term) -> Vec<Term> {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WindowOp {
    Read(usize),
    Signed(usize),
    Write(usize),
    Reverse(usize),
    Flip(usize),
}

fn window_op(head: &Term, fields: &[Term], writes: bool) -> Option<WindowOp> {
    let n = crate::arith::dest_numeral;
    if is_const(head, "Ldsr") && fields.len() == 7
        && n(&fields[5]) == Some(3) && n(&fields[6]) == Some(0) {
        match (n(&fields[0])?, n(&fields[1])?) {
            (size @ 1..=3, 1) => Some(WindowOp::Read(1 << size)),
            (size @ 0..=1, 3) if !writes => Some(WindowOp::Signed(1 << size)),
            (size @ 1..=3, 0) if writes => Some(WindowOp::Write(1 << size)),
            _ => None,
        }
    } else if is_const(head, "Dp1") && fields.len() == 4 {
        match (n(&fields[0])?, n(&fields[1])?) {
            (0, 1) => Some(WindowOp::Flip(2)),
            (0, 2) => Some(WindowOp::Flip(4)),
            (1, 3) => Some(WindowOp::Flip(8)),
            _ => None,
        }
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Addressing {
    Register,
    Scaled,
    Immediate,
}

impl Addressing {
    fn suffix(self) -> &'static str {
        match self {
            Self::Register => "",
            Self::Scaled => "_scaled",
            Self::Immediate => "_imm",
        }
    }
}

fn transfer_op(head: &Term, fields: &[Term]) -> Option<(WindowOp, Addressing)> {
    let num = crate::arith::dest_numeral;
    let size @ 1..=3 = num(fields.first()?)? else { return None };
    let width = 1 << size;
    let op = match num(fields.get(1)?)? {
        0 => WindowOp::Write(width),
        1 => WindowOp::Read(width),
        _ => return None,
    };
    let mode = match fields {
        [_, _, t, b, x, ext, sh] if is_const(head, "Ldsr") && num(t)? < 31 && num(b)? < 31
            && num(x)? < 31 && num(ext)? == 3 => match num(sh)? {
            0 => Addressing::Register,
            1 => Addressing::Scaled,
            _ => return None,
        },
        [_, _, t, b, am, off] if is_const(head, "Ldst") && num(t)? < 31 && num(b)? < 31 && num(am)? == 0 => {
            let offset = num(off)?;
            if offset % width as u128 != 0 || offset / width as u128 >= 4096 {
                return None;
            }
            Addressing::Immediate
        }
        _ => return None,
    };
    Some((op, mode))
}

fn packed_bytes(head: &Term, fields: &[Term]) -> Option<bool> {
    let f: Vec<Option<u128>> = fields.iter().map(crate::arith::dest_numeral).collect();
    if !is_const(head, "Ldsr") || f.len() != 7 || f[0] != Some(3) || f[5] != Some(3) || f[6] != Some(0) {
        return None;
    }
    match f[1] {
        Some(1) => Some(true),
        Some(0) => Some(false),
        _ => None,
    }
}

fn paired(head: &Term, fields: &[Term]) -> Option<&'static str> {
    let f: Vec<Option<u128>> = fields.iter().map(crate::arith::dest_numeral).collect();
    if is_const(head, "AddR") && f.len() == 8 && f[..4] == [Some(1), Some(0), Some(0), Some(0)] && f[7] == Some(3) {
        return Some("Elem");
    }
    if !is_const(head, "Ldp") || f.len() != 7 || f[0] != Some(2) || f[5] != Some(0) || f[6] != Some(0) {
        return None;
    }
    match f[1] {
        Some(1) => Some("Ldp"),
        Some(0) => Some("Stp"),
        _ => None,
    }
}

fn scaled(base: &Term, start: &Term) -> Option<Term> {
    let (a, m) = dest_binary("+", base)?;
    if a != *start {
        return None;
    }
    let (k, i) = dest_binary("*", &m)?;
    (crate::arith::dest_numeral(&k) == Some(8)).then_some(i)
}

fn little_endian(t: &Term, count: usize) -> Option<Vec<Term>> {
    let mut out = vec![];
    let mut rest = t.clone();
    while out.len() + 1 < count {
        let (low, high) = dest_binary("+", &rest)?;
        let (k, next) = dest_binary("*", &high)?;
        if crate::arith::dest_numeral(&k) != Some(256) {
            return None;
        }
        out.push(low);
        rest = next;
    }
    out.push(rest);
    Some(out)
}

fn alias_sum(g: &Goal, t: &Term) -> Res<Term> {
    if let Some((a, b)) = dest_binary("+", t) {
        return num_op("+", &alias_sum(g, &a)?, &alias_sum(g, &b)?);
    }
    let reg = matches!(strip_app(t).1.as_slice(), [x] if crate::arith::dest_numeral(x).is_some());
    Ok(g.asms.iter().find_map(|(_, h)| h.dest_eq().filter(|(l, _)| reg && **l == *t).map(|(_, r)| r.clone())).unwrap_or_else(|| t.clone()))
}

pub(super) fn premises(t: &Term) -> (Vec<Term>, Term) {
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

pub(super) fn conj_parts(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("/\\", t) {
        Some((a, b)) => {
            conj_parts(&a, out);
            conj_parts(&b, out);
        }
        None => out.push(t.clone()),
    }
}

pub(super) struct Instruction {
    source: Thm,
    open: Option<OpenRule>,
    jump: Option<usize>,
    vars: Vec<Term>,
    body: Thm,
    prems: Vec<Term>,
    concl: Term,
}

fn jump_premise(prems: &[Term]) -> Option<usize> {
    let target = prems.iter().find_map(|prem| {
        let (lhs, rhs) = prem.dest_eq()?;
        let (_, offset) = dest_binary("WADD", lhs)?;
        matches!(offset.kind(), Kind::Var(_)).then_some(rhs)
    })?;
    prems.iter().position(|p| {
        let body = dest_binary("==>", p).map(|(_, t)| t);
        tri_parts(body.as_ref().unwrap_or(p)).is_some_and(|(_, pc, _)| pc == *target)
    })
}

pub(super) struct Opened {
    source: Thm,
    vars: Vec<Term>,
    prems: Vec<Term>,
    concl: Term,
    theorem: Thm,
}

struct OpenRule {
    theorem: Thm,
    order: Vec<usize>,
}

impl OpenRule {
    fn derive(body: &Thm, prems: &[Term]) -> Res<Option<Self>> {
        if !body.hyps().is_empty() || prems.is_empty() {
            return Ok(None);
        }
        let mut theorem = body.clone();
        for _ in prems {
            theorem = undisch(&theorem)?;
        }
        let order = prems.iter()
            .map(|p| theorem.hyps().iter().position(|h| h == p))
            .collect::<Option<Vec<_>>>();
        let Some(order) = order.filter(|xs| xs.len() == theorem.hyps().len()) else { return Ok(None) };
        Ok(Some(Self { theorem: pel_hol::trace::seal(&theorem)?, order }))
    }

    fn specialize(&self, m: &Match, goal: &Term) -> Res<Option<(Thm, Vec<Term>)>> {
        let th = m.instantiate(&self.theorem)?;
        if th.concl() != goal || th.hyps().len() != self.order.len() || th.hyps().iter().any(Term::has_redex) {
            return Ok(None);
        }
        let goals = self.order.iter().map(|&i| th.hyps()[i].clone()).collect();
        Ok(Some((th, goals)))
    }
}

fn spec_heads(t: &Term, out: &mut Vec<String>) {
    match t.kind() {
        Kind::Const(n) if n.starts_with("spec_") => {
            let def = format!("{n}_def");
            if !out.contains(&def) {
                out.push(def);
            }
        }
        Kind::App(f, x) => {
            spec_heads(f, out);
            spec_heads(x, out);
        }
        Kind::Abs(_, b) => spec_heads(b, out),
        _ => {}
    }
}

impl Context {
    fn instruction(&self, name: &str, source: &Thm) -> Res<std::rc::Rc<Instruction>> {
        if let Some(rule) = self.instructions.borrow().get(name) {
            if std::ptr::eq(rule.source.step(), source.step()) {
                crate::stats::count("instruction hit");
                return Ok(rule.clone());
            }
        }
        crate::stats::count("instruction miss");
        let (vars, body) = spec_all(source)?;
        let body = pel_hol::trace::seal(&body)?;
        let (prems, concl) = premises(body.concl());
        let open = if crate::request::search().open {
            OpenRule::derive(&body, &prems)?
        } else {
            None
        };
        let jump = jump_premise(&prems);
        let rule = std::rc::Rc::new(Instruction { source: source.clone(), vars, body, prems, concl, open, jump });
        self.instructions.borrow_mut().insert(name.into(), rule.clone());
        Ok(rule)
    }

    pub(super) fn bind(&self, g: &Goal, vars: &[Term], args: &[Arg]) -> Option<Match> {
        let mut m = Match::default();
        if args.len() > vars.len() {
            return None;
        }
        if !args.is_empty() {
            let context = g.free();
            for (v, a) in vars.iter().zip(args) {
                let Arg::Str(text) = a else { return None };
                let t = self.parse_bound(text, &context, Some(v.ty())).ok()?;
                if t.ty() != v.ty() {
                    return None;
                }
                m.terms.push((v.clone(), t));
            }
        }
        Some(m)
    }

    pub(crate) fn remember(&self, name: &str, source: &Thm, steps: &[Step], theorem: Thm, concl: Term) {
        let vars = steps.iter().filter_map(|s| if let Step::Var(x) = s { Some(x.clone()) } else { None });
        let prems = steps.iter().filter_map(|s| if let Step::Premise(a) = s { Some(a.clone()) } else { None });
        let rule = Opened { source: source.clone(), vars: vars.collect(), prems: prems.collect(), concl, theorem };
        self.opened.borrow_mut().insert(name.into(), std::rc::Rc::new(rule));
    }

    fn opened_rule(&self, g: &Goal, name: &str, source: &Thm, args: &[Arg]) -> Option<(Thm, Vec<Term>)> {
        let rule = self.opened.borrow().get(name).cloned()?;
        if !std::ptr::eq(rule.source.step(), source.step()) {
            return None;
        }
        let mut m = self.bind(g, &rule.vars, args)?;
        if !match_term(&rule.concl, &g.concl, &rule.vars, &mut vec![], &mut m)
            || !m.types.iter().all(|(n, t)| *t == Type::Var(n.clone()))
            || rule.vars.iter().any(|v| m.get(v).is_none()) {
            return None;
        }
        let th = Thm::inst(&m.terms, &rule.theorem).ok()?;
        if th.concl() != &g.concl {
            return None;
        }
        let goals = rule.prems.iter().map(|p| Some(Thm::inst(&m.terms, &Thm::assume(p).ok()?).ok()?.concl().clone()));
        Some((th, goals.collect::<Option<_>>()?))
    }

    fn bound_rule(&self, g: &Goal, name: &str, source: &Thm, args: &[Arg]) -> Option<(Thm, Vec<Term>)> {
        if !source.hyps().is_empty() || g.concl.has_redex() {
            return None;
        }
        if let Some(found) = self.opened_rule(g, name, source, args) {
            return Some(found);
        }
        let rule = self.instruction(name, source).ok()?;
        let open = rule.open.as_ref()?;
        let mut m = self.bind(g, &rule.vars, args)?;
        if !match_term(&rule.concl, &g.concl, &rule.vars, &mut vec![], &mut m)
            || rule.vars.iter().any(|v| m.get(v).is_none()) {
            return None;
        }
        let th = m.instantiate(&open.theorem).ok()?;
        if th.concl() != &g.concl || th.hyps().len() != open.order.len() {
            return None;
        }
        let goals = open.order.iter().map(|&i| th.hyps()[i].clone()).collect();
        Some((th, goals))
    }

    pub(super) fn apply_named(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        self.apply_source(g, name, self.lookup(g, name)?, args, k)
    }

    pub(super) fn abi_temp(&self, g: &Goal, reg: &str, k: Next) -> Res<Thm> {
        let d: u8 = reg.parse().map_err(|_| "expected a register number")?;
        if !matches!(d, 0..=15 | 64..=191) || reg != d.to_string() {
            return Err("expected a temporary register".into());
        }
        let name = format!("#abi_temp_{d}");
        let saved = self.proof.borrow().as_ref().and_then(|p| p.temporary.get(&d)).cloned();
        let rule = match saved {
            Some(th) => th,
            None => {
                let concl = term(&format!("!S k r v. abi_on S k r ==> abi_on S (UPDATE k {d} v) r"))?;
                let target = Goal { concl, asms: Assumptions::default() };
                let proof = r#"intro; apply abi_on_put
                    { right; right; simp [clob_def] }
                    { apply abi_on_mono "S" { assumption } { intro; left; assumption } }"#;
                let th = self.run(&target, &parsed(proof)?.commands)?;
                if !th.hyps().is_empty() || th.concl() != &target.concl {
                    return Err("invalid register preservation rule".into());
                }
                let th = pel_hol::trace::seal(&th)?;
                if let Some(cache) = self.proof.borrow_mut().as_mut() {
                    cache.temporary.insert(d, th.clone());
                }
                th
            }
        };
        self.apply_source(g, &name, rule, &[], k)
    }

    fn apply_source(&self, g: &Goal, name: &str, source: Thm, args: &[Arg], k: Next) -> Res<Thm> {
        if crate::request::search().open {
            if let Some((mut th, goals)) = self.bound_rule(g, name, &source, args) {
                crate::stats::count("bound rule");
                for premise in goals {
                    let got = if premise.has_redex() {
                        let beta = beta_norm(&premise)?;
                        let got = self.conj_goals(g, &rhs(&beta)?, k)?;
                        Thm::eq_mp(&sym(&beta)?, &got)?
                    } else {
                        self.conj_goals(g, &premise, k)?
                    };
                    th = prove_hyp(&got, &th)?;
                }
                return Thm::eq_mp(&Thm::refl(&g.concl)?, &th);
            }
        }
        let th = self.special(g, source, args)?;
        self.apply(g, &th, false, k)
    }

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

    fn sx_rules(&self, g: &Goal, defs: &[String]) -> Res<Simp> {
        let upd = if self.thms.contains_key("upd_read") { "upd_read" } else { "UPDATE_def" };
        let mut names: Vec<String> = [upd, "pnth_def", "pset_def", "sq_at_put_if", "sq_len_put"].iter().map(|s| s.to_string()).collect();
        if self.thms.contains_key("fclob_low") {
            names.push("fclob_low".into());
        }
        names.extend(defs.iter().cloned());
        if self.thms.contains_key("cs_low") {
            names.extend((1..64).map(|k| format!("pw_{k}")));
        }
        self.simplifier(g, &names, true, true)
    }

    fn sx_lens(&self, g: &Goal) -> Assumptions {
        let loopy = |l: &Term| {
            let (h, a) = strip_app(l);
            let var = |t: &Term, p: &str| matches!(t.kind(), Kind::Var(n) if n.starts_with(p));
            a.last().is_some_and(|x| crate::arith::dest_numeral(x).is_some()) && (a.len() == 1 && var(&h, "rg") || a.len() == 2 && is_const(&h, "sq_at") && var(&a[0], "tl"))
        };
        g.asms.iter().filter(|(_, x)| x.dest_eq().is_some_and(|(l, r)| crate::arith::dest_numeral(r).is_some() && is_const(&strip_app(l).0, "sq_len") || super::sepdrive::driving() && loopy(l))).cloned().collect()
    }

    fn sx_ready(&self, g: &Goal, defs: &[String]) -> Res<Simp> {
        let Some(cell) = super::sepdrive::equations(self) else {
            return self.sx_rules(&Goal { asms: self.sx_lens(g), concl: g.concl.clone() }, defs);
        };
        let mut equations = cell.borrow_mut();
        let lens = match &equations.projection {
            Some((old, lens)) if old.shared(&g.asms) => lens.clone(),
            _ => {
                let lens = self.sx_lens(g);
                equations.projection = Some((g.asms.clone(), lens.clone()));
                lens
            }
        };
        let ready = &mut equations.prepared;
        if let Some((_, _, simp)) = ready.iter_mut().rev().find(|(names, prior, _)| names == defs && prior == &lens) {
            crate::stats::count("reused instruction simplifier");
            return Ok(simp.restart());
        }
        drop(equations);
        let mut simp = self.sx_rules(&Goal { asms: lens.clone(), concl: g.concl.clone() }, defs)?;
        let active = simp.restart();
        let mut equations = cell.borrow_mut();
        if equations.prepared.len() == 4 {
            equations.prepared.remove(0);
        }
        equations.prepared.push((defs.to_vec(), lens, simp));
        Ok(active)
    }

    fn stored_subtraction(&self, g: &Goal, value: &Term) -> Option<Thm> {
        let (x, y) = dest_binary("WSUB", value)?;
        let (wider, facts) = self.reads_goal(g, &x);
        let mut change = spec(&y, &spec(&x, self.thms.get("wsub_diff")?).ok()?).ok()?;
        for _ in 0..2 {
            let (bound, _) = dest_binary("==>", change.concl())?;
            let proof = self.script(&wider, &bound, "{ assumption | arith | arith [WORD_def] }").ok()?;
            change = mp(&change, &proof).ok()?;
        }
        for fact in &facts {
            change = prove_hyp(fact, &change).ok()?;
        }
        Some(change)
    }

    pub(super) fn sx_simp(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        super::sepregs::at(None, "sx_simp", || self.sx_simp_at(g, defs, t))
    }

    fn sx_simp_at(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        let from = pel_hol::thm::made();
        let read = super::sepregs::index(t).is_some();
        if super::sepregs::on() {
            if let Some(pre) = self.reg_reads(t)? {
                let rest = self.sx_simp_plain(g, defs, &rhs(&pre)?)?;
                let th = match rest.concl().dest_eq().is_some_and(|(l, r)| l == r) {
                    true => pre,
                    false => Thm::trans(&pre, &rest)?,
                };
                super::sepregs::tally(if read { "rc read" } else { "rc other" }, from);
                return Ok(th);
            }
        }
        let th = self.sx_simp_plain(g, defs, t)?;
        super::sepregs::tally(if read { "rc read" } else { "rc other" }, from);
        Ok(th)
    }

    fn remainder(&self, g: &Goal, value: &Term) -> Option<Thm> {
        let (x, product) = dest_binary("WSUB", value)?;
        let (q, n) = dest_binary("WMUL", &product).or_else(|| dest_binary("*", &product))?;
        let (dividend, divisor) = dest_binary("DIV", &q)?;
        if x != dividend || n != divisor || crate::arith::dest_numeral(&n).is_some() {
            return None;
        }
        let natural = num_op("*", &q, &n).ok()?;
        let rem = num_op("MOD", &x, &n).ok()?;
        let goal = Term::eq(value, &rem).ok()?;
        let mut script = format!("have portion \"{} <= ({})\" {{ apply div_mul_le; arith }}\n", show(&natural), show(&x));
        if product != natural {
            script += &format!("have mul \"{} = {}\" {{ apply wmul_small >> {{ refl | arith [WORD_def] }} }}\nrewrite [mul]\n", show(&product), show(&natural));
        }
        script += &format!("have sub \"WSUB ({}) ({}) = DIFF ({}) ({})\" {{ apply wsub_diff >> {{ assumption | arith [WORD_def] }} }}\nrewrite [sub]\napply diff_div_mod; arith", show(&x), show(&natural), show(&x), show(&natural));
        self.script(g, &goal, &script).ok()
    }

    fn sx_simp_plain(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        let eq = self.sx_ready(g, defs)?.conv(t)?;
        if !super::sepdrive::driving() || !self.thms.contains_key("cs_low") {
            return Ok(eq);
        }
        let puts = |c: &Term| dest_binary("/\\", c).is_some_and(|(l, r)| l.dest_eq().is_some() && dest_binary("<", &r).is_some()) || dest_binary("<", c).is_some_and(|(l, r)| crate::arith::dest_numeral(&r).is_some() && show(&l).starts_with("r ")) || c.dest_eq().is_some_and(|(l, r)| show(l).starts_with("r ") && show(r).starts_with("r "));
        let now = rhs(&eq)?;
        if let Some(more) = self.remainder(g, &now) {
            return Thm::trans(&eq, &more);
        }
        let mut cs = vec![];
        super::sepfast::conds(&now, &mut cs);
        if !cs.iter().any(|c| puts(c)) {
            return Ok(eq);
        }
        match self.ifs_conv(g, &now, &puts) {
            Ok(more) => Thm::trans(&eq, &more),
            Err(_) => Ok(eq),
        }
    }

    pub(super) fn sx(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Thm> {
        if !crate::stats::on() {
            return self.sx_step(g, defs, first, k);
        }
        let old = super::sepregs::enter();
        let th = self.sx_step(g, defs, first, k);
        super::sepregs::leave(old);
        th
    }

    fn sx_step(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Thm> {
        if std::env::var("PEL_SX_TRACE").is_ok() {
            eprintln!("sx {}", tri_parts(&g.concl).map(|(_, p, _)| show(&p)).unwrap_or_else(|| show(&g.concl).chars().take(300).collect()));
        }
        let Some((f, pc, mem)) = tri_parts(&g.concl) else { return k(g) };
        if let Some((Some((o, _)), _)) = tri_args(&g.concl) {
            if let Some(e) = self.obs_conv(g, defs, &o)? {
                super::sepregs::kind("obs");
                let whole = Simp::new(&[e])?.conv(&g.concl)?;
                let goal = rhs(&whole)?;
                return Thm::eq_mp(&sym(&whole)?, &self.sx(&g.to(&goal), defs, first, k)?);
            }
        }
        if let Some((whole, sub)) = super::sepregs::at(None, "short", || self.sx_short(g))? {
            super::sepregs::kind("short");
            return Thm::eq_mp(&sym(&whole)?, &self.sx(&sub, defs, first, k)?);
        }
        if super::sepdrive::driving() {
            super::sepregs::kind("head");
            if let Some(th) = self.dr_head(g, defs, k)? {
                return Ok(th);
            }
            super::sepregs::kind("other");
        }
        if !first && !super::sepdrive::driving() {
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
        let Some(ins) = self.instruction_at(g, &at) else {
            return Err(format!("symex: no instruction at {}", show(&pc)));
        };
        let (h, args) = strip_app(&ins);
        let Kind::Const(name) = h.kind() else { return Err("symex: bad instruction".into()) };
        super::sepregs::kind(name.as_ref());
        if name.as_ref() == "Blr" {
            return match super::sepdrive::driving() {
                true => self.dr_call(g, defs, k),
                false => k(g),
            };
        }
        let inst = |m: &Match, t: &Term| -> Res<Term> { Ok(m.instantiate(&Thm::assume(t)?)?.concl().clone()) };
        let mut lemma = super::sepdrive::on(&format!("cs_{}", name.to_lowercase()));
        let mut window = None;
        let mut addressing = Addressing::Register;
        if name.as_ref() == "Vector" && args.len() == 1 {
            let (head, fields) = strip_app(&args[0]);
            let rule = match head.kind() {
                Kind::Const(n) if n.as_ref() == "Vldr" && fields.len() == 4 => {
                    if self.thms.contains_key("cs_vload_part") { "cs_vload_part" } else { "cs_vload" }
                }
                Kind::Const(n) if n.as_ref() == "Vceq" => "cs_vceq",
                Kind::Const(n) if n.as_ref() == "Vmin" => "cs_vmin",
                Kind::Const(n) if n.as_ref() == "Vminv" => "cs_vminv",
                Kind::Const(n) if n.as_ref() == "Vmov" => "cs_vmov",
                _ => return Err("symex: unsupported vector instruction".into()),
            };
            lemma = super::sepdrive::on(rule);
        } else if name.as_ref() == "Ext" && args.len() == 1 {
            let (head, fields) = strip_app(&args[0]);
            if super::sepdrive::guarded() {
                let writes = self.thms.contains_key("cs_write2_r");
                window = match window_op(&head, &fields, writes) {
                    Some(WindowOp::Flip(n)) if writes => Some(WindowOp::Reverse(n)),
                    op => op,
                };
            } else if self.thms.contains_key("transfer_tri") {
                if let Some((op, mode)) = transfer_op(&head, &fields) {
                    window = Some(op);
                    addressing = mode;
                } else if self.thms.contains_key("cs_flip2") {
                    window = window_op(&head, &fields, false).filter(|op| matches!(op, WindowOp::Flip(_)));
                }
            }
            if let Some(op) = window {
                lemma = super::sepdrive::on(&match op {
                    WindowOp::Read(n) => format!("cs_read{n}{}", addressing.suffix()),
                    WindowOp::Signed(n) => format!("cs_signed{n}"),
                    WindowOp::Write(n) => format!("cs_write{n}{}", addressing.suffix()),
                    WindowOp::Reverse(n) => format!("cs_reverse{n}"),
                    WindowOp::Flip(n) => format!("cs_flip{n}"),
                });
            } else if is_const(&head, "Bcond") && fields.first().and_then(crate::arith::dest_numeral) == Some(0) {
                lemma = super::sepdrive::on("cs_beq");
            } else if is_const(&head, "Bfm") && fields.len() == 6 && [0, 1, 4].iter().all(|&i| crate::arith::dest_numeral(&fields[i]) == Some(0)) {
                if let Some(bit @ (7 | 15)) = crate::arith::dest_numeral(&fields[5]) {
                    lemma = super::sepdrive::on(&format!("cs_sxt_{bit}"));
                }
            } else if is_const(&head, "AddI") && fields.len() == 6 && [0, 2].iter().all(|&i| crate::arith::dest_numeral(&fields[i]) == Some(0)) {
                if let Some(op @ (0 | 1)) = crate::arith::dest_numeral(&fields[1]) {
                    lemma = super::sepdrive::on(if op == 0 { "cs_addiw" } else { "cs_subiw" });
                }
            } else if is_const(&head, "Dp3") {
                lemma = super::sepdrive::on("cs_madd");
            } else if is_const(&head, "Movw") {
                if let [size, op, _, half, _] = fields.as_slice() {
                    let number = crate::arith::dest_numeral;
                    match (number(size), number(op), number(half)) {
                        (Some(1), Some(2), Some(hw @ 1..=3)) => lemma = super::sepdrive::on(&format!("cs_wide_{hw}")),
                        (Some(sf @ 0..=1), Some(0), Some(hw)) if hw < 2 + 2 * sf => {
                            lemma = super::sepdrive::on(&format!("cs_inverse_{sf}_{hw}"));
                        }
                        _ => {}
                    }
                }
            } else if let Some(load) = packed_bytes(&head, &fields).filter(|_| self.thms.contains_key("cs_store8")) {
                lemma = super::sepdrive::on(if load { "cs_packed8" } else { "cs_store8" });
            } else if let Some(pair) = paired(&head, &fields).filter(|_| self.thms.contains_key("cs_stp")) {
                lemma = super::sepdrive::on(match pair {
                    "Elem" => "cs_elem",
                    "Ldp" => "cs_ldp",
                    _ => "cs_stp",
                });
            }
        } else if name.as_ref() == "Cmp" && self.thms.contains_key("cs_cmp_sel") {
            let (q, offset) = split_pc(&pc);
            let next = Term::app(&f, &add_num(&q, (offset + 4) % WORD)?)?;
            let select = |rhs: &Term| {
                let (op, args) = strip_app(rhs);
                is_const(&op, "Ext") && args.len() == 1 && head_is(&args[0], "Csel")
            };
            let pair = self.instruction_at(g, &next).as_ref().is_some_and(select)
                || g.asms.iter().filter_map(|(_, t)| t.dest_eq()).any(|(lhs, rhs)| *lhs == next && select(rhs));
            if pair {
                lemma = super::sepdrive::on("cs_cmp_sel");
            }
        }
        if name.as_ref() == "Fmd" {
            let th = self.thms.get("cs_fad").cloned().ok_or("symex: no rule cs_fad")?;
            let (vars, body) = spec_all(&th)?;
            let (prems, concl) = premises(body.concl());
            let mut m = Match::default();
            if prems.len() < 3 || !match_term(&concl, &g.concl, &vars, &mut vec![], &mut m) || !match_term(&prems[0], &Term::eq(&at, &ins)?, &vars, &mut vec![], &mut m) {
                return Err(format!("symex: a floating point move that does not start an operation at {}", show(&pc)));
            }
            let third = inst(&m, &prems[2])?;
            let (_, la) = strip_app(third.dest_eq().ok_or("symex: premise")?.0);
            let v = self.sx_value(g, defs, &pc, la.last().ok_or("symex: premise")?)?;
            let want = Term::app(&f, &v)?;
            let op = self.instruction_at(g, &want).ok_or_else(|| format!("symex: no instruction at {}", show(&v)))?;
            lemma = match strip_app(&op).0.kind() {
                Kind::Const(n) if n.as_ref() == "Fml" => "cs_fml".into(),
                _ => "cs_fad".into(),
            };
        }
        super::sepregs::kind(&lemma);
        let th = self.thms.get(&lemma).ok_or_else(|| format!("symex: no rule {lemma} for {}", show(&ins)))?;
        let rule = self.instruction(&lemma, th)?;
        let Instruction { vars, body, prems, concl, .. } = &*rule;
        let mut m = Match::default();
        if !match_term(concl, &g.concl, vars, &mut vec![], &mut m) {
            return Err(format!("symex: {lemma} does not match the goal"));
        }
        if !match_term(&prems[0], &Term::eq(&at, &ins)?, vars, &mut vec![], &mut m) {
            return Err(format!("symex: {lemma} does not match {}", show(&ins)));
        }
        let mut kind = name.as_ref();
        let mut ext_fields = vec![];
        if kind == "Vector" && (lemma == "cs_vload" || lemma == "cs_vload_part") {
            kind = "LdrVector";
            ext_fields = strip_app(&args[0]).1;
        } else if kind == "Ext" && args.len() == 1 {
            let (head, fields) = strip_app(&args[0]);
            if let Some(WindowOp::Read(_) | WindowOp::Signed(_)) = window {
                kind = "Ldr8";
                ext_fields = fields;
            } else if let Some(WindowOp::Write(_)) = window {
                kind = "Str8";
                ext_fields = fields;
            } else if let Some(WindowOp::Flip(width)) = window {
                let r = vars.iter().find(|v| base_name(v) == "r").and_then(|v| m.get(v)).cloned().ok_or("symex: no registers")?;
                let value = rhs(&self.sx_simp(g, defs, &Term::app(&r, &fields[3])?)?)?;
                let bytes = little_endian(&value, width).ok_or_else(|| format!("symex: no {width}-byte value for {} at {}", show(&ins), show(&pc)))?;
                for (j, byte) in bytes.into_iter().enumerate() {
                    let x = vars.iter().find(|x| base_name(x) == format!("b{j}")).ok_or("symex: rule variables")?;
                    m.terms.push((x.clone(), byte));
                }
            } else if let Some(load) = packed_bytes(&head, &fields).filter(|_| lemma.starts_with("cs_packed8") || lemma.starts_with("cs_store8")) {
                kind = if load { "Ldr8" } else { "Str8" };
                ext_fields = fields;
            } else if let Some(pair) = paired(&head, &fields).filter(|_| ["cs_elem", "cs_ldp", "cs_stp"].iter().any(|l| lemma.starts_with(l))) {
                kind = pair;
                ext_fields = fields;
            }
        }
        if ["Elem", "Ldp", "Stp"].contains(&kind) {
            let r = vars.iter().find(|v| base_name(v) == "r").and_then(|v| m.get(v)).cloned().ok_or("symex: no registers")?;
            let value = rhs(&self.sx_simp(g, defs, &Term::app(&r, &ext_fields[if kind == "Elem" { 5 } else { 4 }])?)?)?;
            let alias = g.asms.iter().find_map(|(_, t)| t.dest_eq().filter(|(l, _)| **l == value).map(|(_, r)| r.clone()));
            let base = match alias.or_else(|| self.reg_alias(g, &value)) {
                Some(a) => a,
                None => alias_sum(g, &value)?,
            };
            let (_, mv) = strip_app(&mem);
            let xs = mv.first().ok_or("symex: memory is not stars")?;
            let mut found = None;
            for (at_k, piece) in pieces(xs).iter().enumerate() {
                let (c, a) = strip_app(piece);
                if !(is_const(&c, "Wmu") || kind != "Stp" && is_const(&c, "Wro")) || a.len() != 3 {
                    continue;
                }
                let i = match kind {
                    "Elem" => (a[0] == base || a[0] == value).then(|| a[0].clone()),
                    _ => scaled(&base, &a[0]).or_else(|| scaled(&value, &a[0])).or_else(|| {
                        offset(&base, &a[0], 0).filter(|d| d % 8 == 0).and_then(|d| crate::arith::mk_numeral((d / 8) as u128).ok())
                    }),
                };
                if let Some(i) = i {
                    found = Some((at_k, a, i));
                    break;
                }
            }
            let Some((at_k, pa, i)) = found else {
                return Err(format!("symex: no word piece at {} for {} at {}", show(&base), show(&ins), show(&pc)));
            };
            let mut names = vec![("k", crate::arith::mk_numeral(at_k as u128)?), ("a", pa[0].clone()), ("n", pa[1].clone()), ("s", pa[2].clone())];
            if kind != "Elem" {
                names.push(("i", i));
            }
            for (n, v) in names {
                let x = vars.iter().find(|x| base_name(x) == n).ok_or("symex: rule variables")?;
                m.terms.push((x.clone(), v));
            }
        }
        let mut stored = None;
        if ["Ldrb", "Strb", "Ldrq", "Strq", "Ldrx", "Strx", "Ldr8", "Str8", "LdrVector", "Vstore"].contains(&kind) {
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
            let span = match window {
                Some(WindowOp::Read(width) | WindowOp::Signed(width) | WindowOp::Write(width)) => width as u128,
                _ if matches!(kind, "LdrVector" | "Vstore") => {
                    let fields = if kind == "Vstore" { &args } else { &ext_fields };
                    match fields.first().and_then(crate::arith::dest_numeral) {
                        Some(size @ (8 | 16)) if fields.len() == 4 => size,
                        _ => return Err("symex: invalid vector access".into()),
                    }
                }
                _ if ext_fields.is_empty() => 1,
                _ => 8,
            };
            let (base, idx) = match kind {
                "Ldrx" | "Strx" => {
                    let o = crate::arith::dest_numeral(&args[1]).ok_or("symex: stack offset")?;
                    (reg(&crate::arith::mk_numeral(31)?)?, crate::arith::mk_numeral(o)?)
                }
                "Vstore" => (reg(&args[2])?, reg(&args[3])?),
                "LdrVector" => (reg(&ext_fields[2])?, reg(&ext_fields[3])?),
                "Ldr8" | "Str8" => {
                    let idx = match addressing {
                        Addressing::Register => reg(&ext_fields[4])?,
                        Addressing::Scaled => num_op("*", &reg(&ext_fields[4])?, &crate::arith::mk_numeral(span)?)?,
                        Addressing::Immediate => ext_fields[5].clone(),
                    };
                    (reg(&ext_fields[3])?, idx)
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
                    if iv + span > nv {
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
            if kind == "Strb" && self.thms.contains_key("cs_cmp_sel") {
                let value = rhs(&self.sx_simp(g, defs, &Term::app(&r, &args[0])?)?)?;
                stored = self.stored_subtraction(g, &value);
            }
            if kind == "Str8" && vars.iter().any(|v| base_name(v) == "v0") {
                let value = rhs(&self.sx_simp(g, defs, &Term::app(&r, &ext_fields[2])?)?)?;
                let width = span as usize;
                let article = if width == 8 { "an" } else { "a" };
                let bytes = little_endian(&value, width).ok_or_else(|| format!("symex: the value of {article} {width}-byte store at {} is not {width} known bytes: {}", show(&pc), show(&value)))?;
                for (j, b) in bytes.into_iter().enumerate() {
                    let x = vars.iter().find(|x| base_name(x) == format!("v{j}")).ok_or("symex: rule variables")?;
                    m.terms.push((x.clone(), b));
                }
            }
        }
        let mut ready: Vec<Thm> = vec![];
        for p in prems.iter().skip(1) {
            let Some((l, x)) = p.dest_eq() else { continue };
            if !vars.contains(x) {
                let (lh, la) = strip_app(l);
                if la.len() == 1 && m.get(&lh) == Some(&f) {
                    let whole = inst(&m, p)?;
                    let (_, wa) = strip_app(whole.dest_eq().ok_or("symex: premise")?.0);
                    let from = wa.last().ok_or("symex: premise")?.clone();
                    let v = self.sx_value(g, defs, &pc, &from)?;
                    let want = Term::app(&f, &v)?;
                    let found = self.instruction_at(g, &want);
                    let Some(i) = found.filter(|i| match_term(x, i, vars, &mut vec![], &mut m)) else {
                        return Err(format!("symex: {lemma} does not match the code after {}", show(&pc)));
                    };
                    let step = self.sx_prem(g, defs, &pc, &Term::eq(&from, &v)?, k)?;
                    let here = Thm::assume(&Term::eq(&want, &i)?)?;
                    ready.push(Thm::trans(&ap_term(&f, &step)?, &here)?);
                }
                continue;
            }
            if m.get(x).is_some() || l.has_free(x) {
                continue;
            }
            let pi = inst(&m, p)?;
            let lt = pi.dest_eq().ok_or("symex: premise")?.0.clone();
            if let Some(change) = stored.as_ref().filter(|_| base_name(x) == "ys") {
                let initial = self.sx_simp(g, defs, &lt)?;
                let step = Simp::new(std::slice::from_ref(change))?.conv(&rhs(&initial)?)?;
                m.terms.push((x.clone(), rhs(&step)?));
                ready.push(Thm::trans(&initial, &step)?);
            } else {
                let v = self.sx_value(g, defs, &pc, &lt)?;
                m.terms.push((x.clone(), v));
            }
        }
        let mut solve = |i: usize, a: &Term| {
            if let Some(th) = ready.iter().find(|r| r.concl() == a) {
                return Ok(th.clone());
            }
            if rule.jump == Some(i) && super::sepdrive::driving() {
                return self.dr_jump(g, &pc, a, &mut |edge| self.sx_prem(edge, defs, &pc, a, k));
            }
            self.sx_prem(g, defs, &pc, a, k)
        };
        if let Some(open) = &rule.open {
            if let Some((mut th, goals)) = open.specialize(&m, &g.concl)? {
                crate::stats::count("specialized instruction");
                for (i, a) in goals.into_iter().enumerate() {
                    let got = solve(i, &a)?;
                    if got.concl() != &a {
                        return Err("symex: premise mismatch".into());
                    }
                    th = prove_hyp(&got, &th)?;
                }
                return Ok(th);
            }
        }
        let mut th = beta_rule(&m.instantiate(body)?)?;
        let mut index = 0;
        while let Some((a, _)) = dest_binary("==>", th.concl()) {
            let got = solve(index, &a)?;
            index += 1;
            th = mp(&th, &got)?;
        }
        Ok(th)
    }

    fn spec_openers(&self, g: &Goal, of: &[Term]) -> Vec<String> {
        let mut specs: Vec<String> = vec![];
        for (_, h) in &g.asms {
            let (c, n) = strip_app(h);
            let Kind::Const(name) = c.kind() else { continue };
            let def = format!("{name}_def");
            let open = name.starts_with("spec_") || name.starts_with("pel_") && name.ends_with("_ensures");
            if !open || specs.contains(&def) || !n.iter().any(|o| of.contains(o)) {
                continue;
            }
            let Some(th) = self.thms.get(&def) else { continue };
            let mut inner = vec![];
            spec_heads(th.concl(), &mut inner);
            specs.push(def);
            for d in inner {
                if !specs.contains(&d) && self.thms.contains_key(&d) {
                    specs.push(d);
                }
            }
        }
        specs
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
        let (wider, _) = self.reads_goal(g, &v);
        let g = &wider;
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
                let specs = self.spec_openers(g, &a);
                if add && !specs.is_empty() && self.script(g, &t, &format!("cross [{}]; {{ arith [WORD_def] | {{ diffs; arith [WORD_def] }} }}", specs.join(", "))).is_ok() {
                    crate::stats::count("word sum by a spec fact");
                    return self.parse(g, &format!("{x} + {y}"), None);
                }
            }
        }
        Ok(v)
    }

    pub(super) fn obs_conv(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Option<Thm>> {
        let (h, a) = strip_app(t);
        if !is_const(&h, "lk") && !is_const(&h, "SCons") && a.len() >= 2 && a.iter().any(|o| head_is(o, "lk")) {
            return self.obs_called(g, defs, t).map(Some);
        }
        if !is_const(&h, "lk") || a.len() != 4 {
            return Ok(None);
        }
        let names: Vec<String> = ["lk_def", "la_def", "ala_def", "vla_def", "Low_def", "Lsri_def", "Lsli_def", "Addw_def", "Fmd_def", "Fmx_def", "Fad_def", "Fml_def"].iter().filter(|n| self.thms.contains_key(**n)).map(|s| s.to_string()).collect();
        let rv = Term::var("obs%r", a[1].ty().clone())?;
        let pv = Term::var("obs%p", a[2].ty().clone())?;
        let ov = Term::var("obs%o", a[3].ty().clone())?;
        let gen = Term::app(&Term::app(&Term::app(&Term::app(&h, &a[0])?, &rv)?, &pv)?, &ov)?;
        let e = self.simplifier(&Goal { asms: Default::default(), concl: g.concl.clone() }, &names, true, false)?.conv(&gen)?;
        let e = Thm::inst(&[(rv, a[1].clone()), (pv, a[2].clone()), (ov, a[3].clone())], &e)?;
        let more = self.obs_addrs(g, defs, &rhs(&e)?, &a[3], true)?;
        Ok(Some(Thm::trans(&e, &more)?))
    }

    fn obs_called(&self, g: &Goal, defs: &[String], t: &Term) -> Res<Thm> {
        let (h0, a0) = strip_app(t);
        let at = a0.iter().position(|o| head_is(o, "lk")).ok_or("sep: the observation after a call")?;
        let inner = self.obs_conv(g, defs, &a0[at])?.ok_or("sep: the observation at a call")?;
        let mut th = Thm::refl(&h0)?;
        for (i, x) in a0.iter().enumerate() {
            th = Thm::comb(&th, &if i == at { inner.clone() } else { Thm::refl(x)? })?;
        }
        for _ in 0..64 {
            let cur = rhs(&th)?;
            let (h, a) = strip_app(&cur);
            if is_const(&h, "pickl") && a.len() == 4 {
                let seven = self.sx_simp(g, defs, &Term::app(&a[2], &crate::arith::mk_numeral(7)?)?)?;
                let more = match crate::arith::dest_numeral(&rhs(&seven)?) {
                    Some(0) => {
                        let mut rule = self.lookup(g, "pickl_zero")?;
                        for x in &a {
                            rule = spec(x, &rule)?;
                        }
                        mp(&rule, &seven)?
                    }
                    Some(n) => {
                        let k = crate::arith::mk_numeral(n - 1)?;
                        let sum = num_op("+", &k, &crate::arith::mk_numeral(1)?)?;
                        let split = self.lscript(g, &Term::eq(&rhs(&seven)?, &sum)?, "arith")?;
                        let mut rule = self.lookup(g, "pickl_next")?;
                        for x in a.iter().chain([&k]) {
                            rule = spec(x, &rule)?;
                        }
                        mp(&rule, &Thm::trans(&seven, &split)?)?
                    }
                    None => return Err(format!("sep: cannot tell which function is called: {}", show(&rhs(&seven)?).chars().take(200).collect::<String>())),
                };
                th = Thm::trans(&th, &more)?;
                continue;
            }
            if matches!(h.kind(), Kind::Abs(..)) {
                let mut redex = h.clone();
                let mut step = Thm::refl(&h)?;
                for x in &a {
                    redex = Term::app(&redex, x)?;
                    step = ap_thm(&step, x)?;
                    if let Ok(b) = Thm::beta(&redex) {
                        step = Thm::trans(&step, &b)?;
                        redex = rhs(&step)?;
                    }
                }
                if rhs(&step)? == cur {
                    break;
                }
                th = Thm::trans(&th, &step)?;
                continue;
            }
            break;
        }
        let cur = rhs(&th)?;
        let (h, a) = strip_app(&cur);
        let mut args = Thm::refl(&h)?;
        for x in a.iter() {
            let e = match x.ty() == cur.ty() {
                false => self.sx_simp(g, defs, x)?,
                true => Thm::refl(x)?,
            };
            args = Thm::comb(&args, &e)?;
        }
        Thm::trans(&th, &args)
    }

    fn obs_addrs(&self, g: &Goal, defs: &[String], t: &Term, stop: &Term, first: bool) -> Res<Thm> {
        let (h, a) = strip_app(t);
        if t == stop || !is_const(&h, "SCons") || a.len() != 2 {
            return Thm::refl(t);
        }
        let head = match first {
            true => Thm::refl(&a[0])?,
            false => self.sx_simp(g, defs, &a[0])?,
        };
        let tail = self.obs_addrs(g, defs, &a[1], stop, false)?;
        Thm::comb(&ap_term(&h, &head)?, &tail)
    }

    fn obs_leaf(&self, g: &Goal, defs: &[String], l: &Term, r: &Term) -> Res<Thm> {
        if super::sepdrive::dry() {
            return super::sepdrive::fake(&Term::eq(l, r)?);
        }
        let e = self.obs_conv(g, defs, l)?.ok_or("sep: the observation at the return")?;
        let now = rhs(&e)?;
        if super::sepdrive::leak_out().is_some() {
            self.leak_put(g, "exit", &now)?;
            let any = self.lookup(g, "anyobs")?;
            return Thm::trans(&e, &spec(r, &spec(&now, &any)?)?);
        }
        let mut names: Vec<String> = vec![];
        if let Kind::Const(c) = strip_app(r).0.kind() {
            names.extend(Some(format!("{c}_def")).filter(|d| self.thms.contains_key(d)));
        }
        let none = Goal { asms: Default::default(), concl: g.concl.clone() };
        let el = self.obs_close(g, &now)?;
        let er = self.simplifier(&none, &names, false, false)?.conv(r)?;
        let er = Thm::trans(&er, &beta_norm(&rhs(&er)?)?)?;
        let er = Thm::trans(&er, &self.obs_pick(g, &rhs(&er)?)?)?;
        if rhs(&el)? != rhs(&er)? {
            let cut = |t: &Term| show(t).chars().take(600).collect::<String>();
            return Err(format!("sep: what the code lets be observed up to the return is not what the contract states\n  code: {}\n  stated: {}", cut(&rhs(&el)?), cut(&rhs(&er)?)));
        }
        Thm::trans(&Thm::trans(&e, &el)?, &sym(&er)?)
    }

    fn guarded_subtractions(&self, g: &Goal, condition: &Term) -> Option<Thm> {
        let rule = self.thms.get("wsub_diff")?;
        let mut pending = vec![dest_unary("~", condition).unwrap_or_else(|| condition.clone())];
        let mut equalities = vec![];
        while let Some(pair) = pending.pop() {
            let Some((guard, rest)) = dest_binary("/\\", &pair) else { continue };
            pending.extend([guard.clone(), rest.clone()]);
            let Some((offset, limit)) = dest_binary("<=", &guard) else { continue };
            if !has_const(&rest, "WSUB") {
                continue;
            }
            let proof = (|| -> Res<Thm> {
                let step = spec(&offset, &spec(&limit, rule)?)?;
                let small = undisch(&step)?;
                let (bound, _) = dest_binary("==>", small.concl()).ok_or("missing upper bound")?;
                let valid = self.script(g, &bound, "{ assumption | arith | arith [WORD_def] }")?;
                let word = mp(&small, &valid)?;
                let conv = Simp::new(&[word])?.conv(&rest)?;
                let updated = rhs(&conv)?;
                if rest == updated {
                    return Err("subtraction is unchanged".into());
                }
                let apply = |p: &Term, change: &Thm| -> Res<Thm> {
                    let both = Thm::assume(p)?;
                    let first = conjunct1(&both)?;
                    let next = Thm::eq_mp(change, &conjunct2(&both)?)?;
                    conj(&first, &prove_hyp(&first, &next)?)
                };
                let forward = apply(&pair, &conv)?;
                let back = apply(forward.concl(), &sym(&conv)?)?;
                Thm::deduct(&back, &forward)
            })();
            if let Ok(th) = proof {
                equalities.push(th);
            }
        }
        if equalities.is_empty() {
            return None;
        }
        Simp::new(&equalities).ok()?.conv(condition).ok()
    }

    fn word_condition(&self, condition: &Term) -> Res<Vec<Thm>> {
        if !has_const(condition, "WADD") && !has_const(condition, "WSUB") {
            return Ok(vec![]);
        }
        let Some(word) = self.thms.get("WORD_def") else { return Ok(vec![]) };
        let defs = ["WADD_def", "WSUB_def", "WORD_def"].iter().filter_map(|s| self.thms.get(*s).cloned()).collect::<Vec<_>>();
        let eq = Simp::new(&defs)?.conv(condition)?;
        if rhs(&eq)? == *condition {
            return Ok(vec![]);
        }
        Ok(vec![word.clone(), Thm::eq_mp(&eq, &Thm::assume(condition)?)?])
    }

    fn single_flag(&self, g: &Goal, condition: &Term) -> Option<Thm> {
        let test = dest_unary("~", condition).unwrap_or_else(|| condition.clone());
        let (sum, expected) = test.dest_eq()?;
        let (left, _) = dest_binary("WADD", sum)?;
        let lemma = match crate::arith::dest_numeral(expected)? {
            2 => "flag_two",
            0 => "flag_none",
            _ => return None,
        };
        let value = match crate::arith::dest_numeral(&left)? {
            0 => term("F").ok()?,
            1 => term("T").ok()?,
            _ => return None,
        };
        let partial = spec(&value, self.thms.get(lemma)?).ok()?;
        let basics = self.simplifier(g, &[], true, false).ok()?;
        let cv = basics.conv(partial.concl()).ok()?;
        let rule = Thm::eq_mp(&cv, &partial).ok()?;
        Simp::based(&[rule], &self.base_rules().ok()?).ok()?.conv(condition).ok()
    }

    fn sx_prem(&self, g: &Goal, defs: &[String], pc: &Term, a: &Term, k: Next) -> Res<Thm> {
        if let Some((l, r)) = a.dest_eq().filter(|(l, _)| super::sepdrive::obs() && head_is(l, "lk")) {
            return self.obs_leaf(g, defs, l, r);
        }
        if tri_parts(a).is_some() {
            return self.sx(&g.to(a), defs, false, k);
        }
        if super::sepdrive::guarded() && has_const(a, "rlive") && !has_const(a, "rtri") {
            return self.read_permission(g, a)
                .map_err(|e| format!("cannot prove a permitted read at {}: {}: {e}", show(pc), show(a)));
        }
        if let Some((c, b)) = dest_binary("==>", a) {
            if tri_parts(&b).is_some() {
                let names: Vec<String> = ["UPDATE_def", "flag_not", "flag_zero", "flag_inv", "flag_two", "flag_none", "flag_one"].iter().filter(|n| **n == "UPDATE_def" || self.thms.contains_key(**n)).map(|n| n.to_string()).collect();
                let cv = match self.simplifier(g, &names, true, true).and_then(|sp| sp.conv(&c)) {
                    Ok(cv) => cv,
                    Err(_) => self.sx_simp(g, defs, &c)?,
                };
                let cv = match self.single_flag(g, &rhs(&cv)?) {
                    Some(next) => Thm::trans(&cv, &next)?,
                    None => cv,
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
                let now = rhs(&cv)?;
                let cv = if has_const(&now, "WSUB") && has_const(&now, "/\\") {
                    match self.guarded_subtractions(g, &now) {
                        Some(step) => Thm::trans(&cv, &step)?,
                        None => cv,
                    }
                } else {
                    cv
                };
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
                if super::sepdrive::driving() && !super::sepdrive::dry() && has_const(&c, "COND") {
                    if let Ok(eq) = self.simplifier(g, &rules[..3], true, false).and_then(|sp| sp.conv(&c)) {
                        let fact = Thm::eq_mp(&eq, &Thm::assume(&c)?)?;
                        if !is_const(fact.concl(), "T") && !sub.asms.iter().any(|(_, x)| x == fact.concl()) {
                            got.extend(conjuncts(&fact)?);
                        }
                    }
                }
                for (_, t) in &g.asms {
                    if let Some((p, _)) = dest_binary("==>", t) {
                        if p == c2 || p == c {
                            got.extend(conjuncts(&mp(&Thm::assume(t)?, &Thm::assume(&p)?)?)?);
                        } else if let Some(pt) = self.implied(&sub, &p, &c2) {
                            got.extend(conjuncts(&mp(&Thm::assume(t)?, &pt)?)?);
                        }
                    }
                }
                got.extend(self.word_condition(&c2)?);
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
                if super::sepdrive::driving() && !super::sepdrive::dry() {
                    let mut with = sub.clone();
                    with.asms.extend(got.iter().map(|th| (String::new(), th.concl().clone())));
                    got.extend(self.dr_chain(&with));
                }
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
                let pushed = self.path_push(g, defs, &c)?;
                let th = self.sx(&sub, defs, false, k);
                super::sepdrive::path_pop(pushed);
                let mut th = th?;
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
        if self.instruction_premise(a) || g.asms.iter().any(|(_, t)| t == a) {
            crate::stats::count("direct premise");
            return Thm::assume(a);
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
                let v = rhs(&eq)?;
                if (head_is(&v, "+") || head_is(&v, "MOD") || head_is(&v, "DIFF")) && v.ty() == &crate::arith::num() {
                    if let Ok(th) = self.script(g, &Term::eq(&v, r)?, "{ arith | { diffs; arith } }") {
                        crate::stats::count("normalized arithmetic premise");
                        return Thm::trans(&eq, &th);
                    }
                }
                if head_is(&v, "WADD") && head_is(r, "+") {
                    if let Ok(th) = self.script(g, &Term::eq(&v, r)?, "apply wadd_small >> { refl | arith [WORD_def] | { diffs; arith [WORD_def] } }") {
                        return Thm::trans(&eq, &th);
                    }
                    let specs = self.spec_openers(g, &strip_app(&v).1);
                    if !specs.is_empty() {
                        if let Ok(th) = self.script(g, &Term::eq(&v, r)?, &format!("apply wadd_small >> {{ refl | {{ cross [{}]; {{ arith [WORD_def] | {{ diffs; arith [WORD_def] }} }} }} }}", specs.join(", "))) {
                            crate::stats::count("word sum by a spec fact");
                            return Thm::trans(&eq, &th);
                        }
                    }
                }
                seen = Some(v);
            }
            let mut more: String = defs.iter().map(|d| format!(", {d}")).collect();
            if self.thms.contains_key("cs_low") && show(l).contains("pow2") {
                more += &(1..64).map(|k| format!(", pw_{k}")).collect::<String>();
            }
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
            if crate::tactic::try_order() {
                let head = format!("{s}; ");
                let lead = texts.iter().take_while(|t| t.starts_with(&head) || **t == s).count();
                let tails: Vec<String> = texts[..lead].iter().filter_map(|t| t.strip_prefix(&head)).map(|t| format!("{{ {t} }}")).collect();
                if lead > 1 && !tails.is_empty() {
                    texts.splice(..lead, [format!("{s}; {{ {} }}", tails.join(" | "))]);
                }
            }
            let (wider, facts) = match &seen {
                Some(v) => self.reads_goal(g, v),
                None => (g.clone(), vec![]),
            };
            for text in &texts {
                if let Ok(mut th) = self.script(&wider, a, &sepfast_reads(&self.thms, &text.replace('@', &more))) {
                    for fact in facts.iter().rev() {
                        th = prove_hyp(fact, &th)?;
                    }
                    return Ok(th);
                }
            }
        }
        let plain = !head_is(a, "!") && !head_is(a, "?");
        if let Ok(cv) = self.sx_simp(g, defs, a) {
            let now = rhs(&cv)?;
            if is_const(&now, "T") {
                return Thm::eq_mp(&sym(&cv)?, &truth()?);
            }
            if plain && super::sepdrive::driving() && now != *a {
                if let Ok(th) = self.script(g, &now, "{ arith | { diffs; arith } | { apply wsub_diff >> { assumption | arith | arith [WORD_def] | { norms; arith } } } | { norms; { arith | { diffs; arith } | { apply wsub_diff >> { assumption | arith } } } } }") {
                    return Thm::eq_mp(&sym(&cv)?, &th);
                }
            }
        }
        if plain {
            for text in ["arith", "diffs; arith", "arith [WORD_def]", "norms; { arith | { diffs; arith } }"] {
                if let Ok(th) = self.script(g, a, text) {
                    return Ok(th);
                }
            }
        }
        if crate::stats::on() {
            crate::stats::add(&format!("sep vc facts={:03}", g.asms.len()), std::time::Duration::ZERO);
        }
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

    fn reads_goal(&self, g: &Goal, t: &Term) -> (Goal, Vec<Thm>) {
        let mut ats = vec![];
        sq_ats(t, &mut ats);
        let mut wider = g.clone();
        let mut facts: Vec<Thm> = vec![];
        for (sq, i) in &ats {
            for th in self.read_facts(g, sq, i) {
                if !wider.asms.iter().any(|(_, x)| x == th.concl()) {
                    wider.asms.push((wider.new_name(), th.concl().clone()));
                    facts.push(th);
                }
            }
        }
        let mut bits = vec![];
        bit_terms(t, &mut bits);
        for (name, x, y) in &bits {
            let Some(th) = self.thms.get(*name) else { continue };
            let Ok(th) = spec(x, th).and_then(|th| spec(y, &th)) else { continue };
            for c in conjuncts(&th).unwrap_or_default() {
                if !wider.asms.iter().any(|(_, x)| x == c.concl()) {
                    wider.asms.push((wider.new_name(), c.concl().clone()));
                    facts.push(c);
                }
            }
        }
        (wider, facts)
    }

    pub(super) fn read_facts(&self, g: &Goal, sq: &Term, i: &Term) -> Vec<Thm> {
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
        crate::fragments::derive(&g, "or", &self.thms, || self.or_facts_from(&g))
    }

    fn guarded_facts(&self, g: &Goal) -> Vec<Thm> {
        let mut out: Vec<Thm> = vec![];
        let bound = |t: &Term| dest_unary("~", t).and_then(|p| dest_binary("<=", &p).map(|(x, _)| x));
        for (_, t) in &g.asms {
            let Some(pair) = dest_unary("~", t) else { continue };
            let Some((a, b)) = dest_binary("/\\", &pair) else { continue };
            for (given, missing, flip) in [(&a, &b, false), (&b, &a, true)] {
                let Some(goal) = dest_unary("~", missing) else { continue };
                if g.asms.iter().any(|(_, h)| *h == goal) || out.iter().any(|h| *h.concl() == goal) {
                    continue;
                }
                let known = if g.asms.iter().any(|(_, h)| h == given) {
                    Thm::assume(given)
                } else if bound(given).is_some_and(|x| g.asms.iter().any(|(_, h)| bound(h).as_ref() == Some(&x))) {
                    self.script(g, given, "{ arith_linear | { diffs; arith_linear } | arith }")
                } else {
                    continue;
                };
                let Ok(known) = known else { continue };
                let proof = (|| -> Res<Thm> {
                    let assumption = Thm::assume(missing)?;
                    let claim = if flip { crate::derive::conj(&assumption, &known)? } else { crate::derive::conj(&known, &assumption)? };
                    let contradiction = mp(&not_elim(&Thm::assume(t)?)?, &claim)?;
                    crate::derive::ccontr(&goal, &contradiction)
                })();
                if let Ok(th) = proof {
                    out.push(th);
                }
            }
        }
        out
    }

    fn or_facts_from(&self, g: &Goal) -> Vec<Thm> {
        let mut out = self.guarded_facts(g);
        for (_, t) in &g.asms {
            let Some((a, b)) = dest_binary("\\/", t) else { continue };
            for (no, yes) in [(&a, &b), (&b, &a)] {
                let Ok(cs) = Thm::assume(no).and_then(|h| conjuncts(&h)) else { continue };
                let flag = cs.iter().find_map(|c| {
                    let (_, r) = c.concl().dest_eq()?;
                    crate::arith::dest_numeral(r)?;
                    let nc = unary("~", c.concl()).ok()?;
                    let th = self.script(g, &nc, "arith_linear").ok()?;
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
        if crate::fragments::defer_implications() {
            crate::cert::used_hint();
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
                let Ok(eq) = self.base_rules().and_then(|b| Simp::based(&[d], &b)).and_then(|sp| sp.conv(l)) else { continue };
                if rhs(&eq).is_ok_and(|x| x == *pick) {
                    out.push(eq);
                    break;
                }
            }
        }
        out
    }

    fn sx_pc(&self, g: &Goal, goal: &Term, p: &Term, off: &Term, r: &Term) -> Res<Option<Thm>> {
        if let Some((left, _)) = goal.dest_eq() {
            if let Some(th) = self.wadd_quick(g, left).filter(|th| th.concl() == goal && th.hyps().iter().all(|h| g.asms.iter().any(|(_, a)| a == h))) {
                crate::stats::count("quick pc");
                return Ok(Some(th));
            }
        }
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

fn bit_terms(t: &Term, out: &mut Vec<(&'static str, Term, Term)>) {
    let (h, a) = strip_app(t);
    for x in &a {
        bit_terms(x, out);
    }
    if a.len() == 2 {
        for (c, n) in [("BAND", "band_facts"), ("BOR", "bor_facts"), ("BXOR", "bxor_facts")] {
            if is_const(&h, c) && !out.iter().any(|(_, x, y)| *x == a[0] && *y == a[1]) {
                out.push((n, a[0].clone(), a[1].clone()));
            }
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specialized_rules_retain_the_requested_existential_binders() -> Res<()> {
        let context = Context::new()?;
        let a = term("?a:bool. a = a")?;
        let t = term("T")?;
        let proof = disch(&t, &exists(&a, &t, &Thm::refl(&t)?)?)?;
        let goal = Goal { asms: Default::default(), concl: term("?requested:bool. requested = requested")? };
        crate::request::begin([("PEL_OPEN_RULES".into(), Some("1".into()))].into());
        let applied = context.apply_source(&goal, "witness", proof, &[], &mut |sub| {
            assert_eq!(sub.concl, t);
            truth()
        });
        crate::request::finish();
        let applied = applied?;
        assert!(applied.hyps().is_empty());
        assert_eq!(crate::syntax::show(applied.concl()), crate::syntax::show(&goal.concl));
        assert!(context.instructions.borrow().contains_key("witness"));
        Ok(())
    }

    #[test]
    fn temporary_registers_exclude_preserved_and_special_slots() -> Res<()> {
        let context = Context::new()?;
        let goal = Goal { asms: Default::default(), concl: term("T")? };
        for reg in ["16", "19", "29", "30", "31", "63", "192", "255", "256", "+2", "02", "1 x"] {
            let result = context.abi_temp(&goal, reg, &mut |_| panic!());
            assert!(matches!(result, Err(ref e) if e.starts_with("expected a ")), "{reg}");
        }
        Ok(())
    }

    #[test]
    fn word_subtraction_requires_both_bounds_in_the_current_goal() -> Res<()> {
        use crate::arith::num;
        use pel_hol::thm::{define, define_type};

        let t = term("T")?;
        define_type("num", "test_abs", "test_rep", &Thm::refl(&t)?)?;
        let x = Term::var("x", num())?;
        let y = Term::var("y", num())?;
        let test = Term::abs(&x, &Term::abs(&y, &t)?)?;
        let op = Term::abs(&x, &Term::abs(&y, &x)?)?;
        define("<=", &test)?;
        define("<", &test)?;
        define("WSUB", &op)?;
        define("DIFF", &op)?;
        let abs = Term::constant("test_abs", Type::fun(Type::bool(), num()))?;
        define("WORD", &Term::app(&abs, &t)?)?;

        let mut context = Context::new()?;
        let rule = term("!a b. b <= a ==> a < WORD ==> WSUB a b = DIFF a b")?;
        context.thms.insert("wsub_diff".into(), Thm::assume(&rule)?);
        let upper = term("limit < WORD")?;
        let pair = term("offset <= limit /\\ count <= WSUB limit offset")?;
        let mut g = Goal { asms: vec![("limit_bound".into(), upper.clone())].into(), concl: pair.clone() };
        for condition in [pair.clone(), term("~(offset <= limit /\\ count <= WSUB limit offset)")?,
            term("k <= n /\\ (offset <= limit /\\ count <= WSUB limit offset)")?] {
            let th = context.guarded_subtractions(&g, &condition).ok_or("missing guarded conversion")?;
            let (before, after) = dest_binary("=", th.concl()).ok_or("expected a conversion")?;
            assert_eq!(before, condition);
            assert!(has_const(&after, "DIFF") && !has_const(&after, "WSUB"));
            assert!(th.hyps().contains(&upper) && th.hyps().contains(&rule));
            assert_eq!(th.hyps().len(), 2);
        }
        for text in ["count <= WSUB limit offset", "offset <= limit /\\ count <= WSUB offset limit",
            "k <= limit /\\ count <= WSUB limit offset", "offset <= limit \\/ count <= WSUB limit offset"] {
            if let Some(th) = context.guarded_subtractions(&g, &term(text)?) {
                assert!(has_const(&rhs(&th)?, "WSUB"));
            }
        }
        g.asms.clear();
        assert!(context.guarded_subtractions(&g, &pair).is_none());
        g.asms.push(("other_bound".to_string(), term("offset < WORD")?));
        assert!(context.guarded_subtractions(&g, &pair).is_none());
        Ok(())
    }

    #[test]
    fn packed_forms_and_little_endian_bytes() -> Res<()> {
        use crate::arith::{mk_numeral, num};
        use pel_hol::thm::{define, define_type};

        let t = term("T")?;
        define_type("num", "byte_abs", "byte_rep", &Thm::refl(&t)?)?;
        let x = Term::var("x", num())?;
        let y = Term::var("y", num())?;
        let op = Term::abs(&x, &Term::abs(&y, &x)?)?;
        define("+", &op)?;
        define("*", &op)?;
        let abs = Term::constant("byte_abs", Type::fun(Type::bool(), num()))?;
        define("0", &Term::app(&abs, &t)?)?;
        define("BIT0", &Term::abs(&x, &x)?)?;
        define("BIT1", &Term::abs(&x, &x)?)?;
        let ldsr = Term::var("Ldsr", num())?;
        let fields = |f: [u128; 7]| f.iter().map(|n| mk_numeral(*n)).collect::<Res<Vec<_>>>();
        define("Ldsr", &mk_numeral(0)?)?;
        let head = Term::constant("Ldsr", num())?;
        assert_eq!(packed_bytes(&head, &fields([3, 1, 11, 0, 11, 3, 0])?), Some(true));
        assert_eq!(packed_bytes(&head, &fields([3, 0, 11, 3, 10, 3, 0])?), Some(false));
        for bad in [[2, 1, 11, 0, 11, 3, 0], [3, 2, 11, 0, 11, 3, 0], [3, 1, 11, 0, 11, 2, 0], [3, 1, 11, 0, 11, 3, 1]] {
            assert_eq!(packed_bytes(&head, &fields(bad)?), None);
        }
        assert_eq!(packed_bytes(&ldsr, &fields([3, 1, 11, 0, 11, 3, 0])?), None);
        for size in 0..4 {
            let op = fields([size, 3, 0, 0, 10, 3, 0])?;
            assert_eq!(super::window_op(&head, &op, false), (size < 2).then_some(super::WindowOp::Signed(1 << size)));
            assert_eq!(super::window_op(&head, &op, true), None);
        }
        for size in 1..=3 {
            let read = fields([size, 1, 11, 0, 10, 3, 0])?;
            let store = fields([size, 0, 11, 3, 10, 3, 0])?;
            assert_eq!(super::window_op(&head, &read, true), Some(super::WindowOp::Read(1 << size)));
            assert_eq!(super::window_op(&head, &store, true), Some(super::WindowOp::Write(1 << size)));
            assert_eq!(super::window_op(&head, &store, false), None);
            assert_eq!(super::window_op(&ldsr, &read, true), None);
            for bad in [[size, 1, 11, 0, 10, 2, 0], [size, 2, 11, 0, 10, 3, 0], [size, 1, 11, 0, 10, 3, 1]] {
                assert_eq!(super::window_op(&head, &fields(bad)?, true), None);
            }
        }
        define("Ldst", &mk_numeral(0)?)?;
        let imm = Term::constant("Ldst", num())?;
        for size in 1..=3 {
            let width = 1 << size;
            for kd in 0..=1 {
                let op = if kd == 0 { super::WindowOp::Write(width) } else { super::WindowOp::Read(width) };
                for sh in 0..=2 {
                    let mode = match sh {
                        0 => Some(super::Addressing::Register),
                        1 => Some(super::Addressing::Scaled),
                        _ => None,
                    };
                    let code = fields([size, kd, 11, 0, 2, 3, sh])?;
                    assert_eq!(super::transfer_op(&head, &code), mode.map(|m| (op, m)));
                    assert_eq!(super::transfer_op(&ldsr, &code), None);
                }
                for off in [0, 1, 4095 << size, 4096 << size] {
                    let code = fields([size, kd, 11, 0, 0, off, 0])?;
                    let valid = off == 0 || off == 4095 << size;
                    assert_eq!(super::transfer_op(&imm, &code[..6]), valid.then_some((op, super::Addressing::Immediate)));
                    assert_eq!(super::transfer_op(&imm, &code), None);
                }
                for bad in [[size, kd, 31, 0, 2, 3, 1], [size, kd, 1, 31, 2, 3, 1], [size, kd, 11, 0, 31, 3, 1],
                            [size, kd, 11, 0, 2, 2, 1], [size, 2, 11, 0, 2, 3, 1], [0, kd, 11, 0, 2, 3, 1]] {
                    assert_eq!(super::transfer_op(&head, &fields(bad)?), None);
                }
            }
        }
        let bytes: Vec<Term> = (0..8).map(|k| Term::var(&format!("b{k}"), num())).collect::<Res<_>>()?;
        let mut sum = bytes[7].clone();
        for b in bytes[..7].iter().rev() {
            sum = num_op("+", b, &num_op("*", &mk_numeral(256)?, &sum)?)?;
        }
        assert_eq!(little_endian(&sum, 8), Some(bytes.clone()));
        assert_eq!(little_endian(&bytes[0], 8), None);
        let wrong = num_op("+", &bytes[0], &num_op("*", &mk_numeral(255)?, &bytes[1])?)?;
        assert_eq!(little_endian(&wrong, 2), None);
        Ok(())
    }

    #[test]
    fn paired_forms_and_scaled_addresses() -> Res<()> {
        use crate::arith::{mk_numeral, num};
        use pel_hol::thm::{define, define_type};

        let t = term("T")?;
        define_type("num", "pair_abs", "pair_rep", &Thm::refl(&t)?)?;
        let x = Term::var("x", num())?;
        let y = Term::var("y", num())?;
        let op = Term::abs(&x, &Term::abs(&y, &x)?)?;
        define("+", &op)?;
        define("*", &op)?;
        let abs = Term::constant("pair_abs", Type::fun(Type::bool(), num()))?;
        define("0", &Term::app(&abs, &t)?)?;
        define("BIT0", &Term::abs(&x, &x)?)?;
        define("BIT1", &Term::abs(&x, &x)?)?;
        let numbers = |f: &[u128]| f.iter().map(|n| mk_numeral(*n)).collect::<Res<Vec<_>>>();
        define("AddR", &mk_numeral(0)?)?;
        define("Ldp", &mk_numeral(0)?)?;
        let add = Term::constant("AddR", num())?;
        let ldp = Term::constant("Ldp", num())?;
        assert_eq!(paired(&add, &numbers(&[1, 0, 0, 0, 12, 0, 11, 3])?), Some("Elem"));
        assert_eq!(paired(&ldp, &numbers(&[2, 1, 11, 13, 12, 0, 0])?), Some("Ldp"));
        assert_eq!(paired(&ldp, &numbers(&[2, 0, 11, 13, 12, 0, 0])?), Some("Stp"));
        for bad in [[1, 0, 0, 0, 12, 0, 11, 2], [0, 0, 0, 0, 12, 0, 11, 3], [1, 1, 0, 0, 12, 0, 11, 3], [1, 0, 1, 0, 12, 0, 11, 3], [1, 0, 0, 1, 12, 0, 11, 3]] {
            assert_eq!(paired(&add, &numbers(&bad)?), None);
        }
        for bad in [[0, 1, 11, 13, 12, 0, 0], [2, 2, 11, 13, 12, 0, 0], [2, 1, 11, 13, 12, 1, 0], [2, 1, 11, 13, 12, 0, 8]] {
            assert_eq!(paired(&ldp, &numbers(&bad)?), None);
        }
        assert_eq!(paired(&add, &numbers(&[2, 1, 11, 13, 12, 0, 0])?), None);
        assert_eq!(paired(&ldp, &numbers(&[1, 0, 0, 0, 12, 0, 11, 3])?), None);
        let a = Term::var("a", num())?;
        let i = Term::var("i", num())?;
        let base = num_op("+", &a, &num_op("*", &mk_numeral(8)?, &i)?)?;
        assert_eq!(scaled(&base, &a), Some(i.clone()));
        assert_eq!(scaled(&base, &i), None);
        assert_eq!(scaled(&num_op("+", &a, &num_op("*", &mk_numeral(4)?, &i)?)?, &a), None);
        assert_eq!(scaled(&a, &a), None);
        Ok(())
    }

    #[test]
    fn direct_premise_requires_the_current_assumption() -> Res<()> {
        let context = Context::new()?;
        let a = term("T = F")?;
        let mut g = Goal { asms: vec![("given".into(), a.clone())].into(), concl: a.clone() };
        let mut stop = |_: &Goal| Err("unsolved".into());
        let th = context.sx_prem(&g, &[], &a, &a, &mut stop)?;
        assert_eq!(th.concl(), &a);
        assert_eq!(th.hyps(), &[a.clone()]);
        assert!(matches!(th.step(), pel_hol::thm::Step::Assume(_)));
        g.asms.clear();
        assert!(context.sx_prem(&g, &[], &a, &a, &mut stop).is_err());
        Ok(())
    }

    #[test]
    fn open_instructions_require_distinct_premises_and_the_current_goal() -> Res<()> {
        let _ = Context::new()?;
        let p = Term::var("p", Type::bool())?;
        let q = Term::var("q", Type::bool())?;
        let assume = Thm::assume(&p)?;
        let body = disch(&q, &disch(&p, &assume)?)?;
        let rule = OpenRule::derive(&body, &premises(body.concl()).0)?.unwrap();
        assert!(OpenRule::derive(&assume, std::slice::from_ref(&p))?.is_none());
        assert!(OpenRule::derive(&body, &[])?.is_none());
        let dup = disch(&p, &disch(&p, &assume)?)?;
        assert!(OpenRule::derive(&dup, &premises(dup.concl()).0)?.is_none());
        let mut m = Match::default();
        let (th, wanted) = rule.specialize(&m, &p)?.unwrap();
        assert_eq!(th.concl(), &p);
        assert_eq!(wanted, [q.clone(), p.clone()]);
        assert!(rule.specialize(&m, &q)?.is_none());
        m.terms.push((q.clone(), p.clone()));
        assert!(rule.specialize(&m, &p)?.is_none());
        m.terms[0].1 = term(r"(\b:bool. b) T")?;
        assert!(rule.specialize(&m, &p)?.is_none());
        m.terms[0].1 = term("T")?;
        let (fresh, wanted) = rule.specialize(&m, &p)?.unwrap();
        assert_eq!(wanted, [term("T")?, p.clone()]);
        assert!(!fresh.hyps().contains(&q));
        assert!(th.hyps().contains(&q));
        Ok(())
    }

    #[test]
    fn instructions_reuse_only_their_current_source() -> Res<()> {
        let context = Context::new()?;
        let input = term("!x. (x /\\ T) = x")?;
        let first = Thm::assume(&input)?;
        let first_rule = context.instruction("rule", &first)?;
        let again = context.instruction("rule", &first.clone())?;
        assert!(std::rc::Rc::ptr_eq(&first_rule, &again));
        let other = Thm::assume(&term("!y. (y /\\ T) = y")?)?;
        assert_eq!(first.concl(), other.concl());
        let renamed = context.instruction("rule", &other)?;
        assert!(!std::rc::Rc::ptr_eq(&first_rule, &renamed));
        assert_eq!(base_name(&renamed.vars[0]), "y");
        let changed = Thm::assume(&term("!z. (z \\/ F) = z")?)?;
        let new_rule = context.instruction("rule", &changed)?;
        assert_eq!(new_rule.body.hyps(), &[changed.concl().clone()]);
        assert_ne!(new_rule.body.hyps(), first_rule.body.hyps());
        let fresh = Context::new()?.instruction("rule", &changed)?;
        assert!(!std::rc::Rc::ptr_eq(&new_rule, &fresh));
        Ok(())
    }
}
