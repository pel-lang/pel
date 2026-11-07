use crate::derive::*;
use crate::meson;
use crate::simp::{basic_rules, match_term, taut, Match, Simp};
use crate::syntax::{is_const, show, term, term_in, Parser, Tok};
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use std::collections::BTreeMap;

#[derive(Clone)]
pub struct Goal {
    pub asms: Vec<(String, Term)>,
    pub concl: Term,
}

#[derive(Clone, Debug)]
pub enum Arg {
    Id(String),
    Str(String),
    List(Vec<String>),
}

#[derive(Clone, Debug)]
pub enum Cmd {
    Tac(String, Vec<Arg>, usize),
    Then(Box<Cmd>, Box<Cmd>),
    Or(Box<Cmd>, Box<Cmd>),
    Repeat(Vec<Cmd>),
    Block(Vec<Cmd>),
    Label(String, Vec<Cmd>),
}

type Next<'a> = &'a mut dyn FnMut(&Goal) -> Res<Thm>;

pub fn parse_cmds(p: &mut Parser, close: &str) -> Res<Vec<Cmd>> {
    let mut out = vec![];
    while !p.eat(close) {
        out.push(parse_cmd(p, close)?);
        while p.eat(";") {}
    }
    Ok(out)
}

fn parse_cmd(p: &mut Parser, close: &str) -> Res<Cmd> {
    if p.eat("{") {
        let block = Cmd::Block(parse_cmds(p, "}")?);
        if p.eat("|") {
            return Ok(Cmd::Or(Box::new(block), Box::new(parse_cmd(p, close)?)));
        }
        return Ok(block);
    }
    let line = p.line();
    let name = p.id()?;
    if name == "repeat" {
        p.need("{")?;
        return Ok(Cmd::Repeat(parse_cmds(p, "}")?));
    }
    if name == "label" {
        let text = match p.peek().cloned() {
            Some(Tok::Str(s)) => {
                p.pos += 1;
                s
            }
            other => return Err(format!("line {}: label needs a text, found {other:?}", p.line())),
        };
        p.need("{")?;
        let block = Cmd::Label(text, parse_cmds(p, "}")?);
        if p.eat("|") {
            return Ok(Cmd::Or(Box::new(block), Box::new(parse_cmd(p, close)?)));
        }
        return Ok(block);
    }
    let mut args = vec![];
    while p.line() == line && !p.at(";") && !p.at("{") && !p.at(close) && !p.at(">>") && !p.at("|") {
        match p.peek().cloned() {
            Some(Tok::Id(s)) => {
                p.pos += 1;
                args.push(Arg::Id(s));
            }
            Some(Tok::Str(s)) => {
                p.pos += 1;
                args.push(Arg::Str(s));
            }
            Some(Tok::Sym(s)) if s == "[" => {
                p.pos += 1;
                let mut list = vec![];
                while !p.eat("]") {
                    list.push(p.id()?);
                    p.eat(",");
                }
                args.push(Arg::List(list));
            }
            other => return Err(format!("line {}: unexpected {other:?}", p.line())),
        }
    }
    let cmd = Cmd::Tac(name, args, line);
    if p.eat("|") {
        return Ok(Cmd::Or(Box::new(cmd), Box::new(parse_cmd(p, close)?)));
    }
    match p.eat(">>") {
        true => Ok(Cmd::Then(Box::new(cmd), Box::new(parse_cmd(p, close)?))),
        false => Ok(cmd),
    }
}

impl Goal {
    pub fn show(&self) -> String {
        let mut out = String::new();
        for (n, t) in &self.asms {
            out.push_str(&format!("    {n}: {}\n", show(t)));
        }
        out + &format!("    |- {}", show(&self.concl))
    }

    fn to(&self, concl: &Term) -> Goal {
        Goal { asms: self.asms.clone(), concl: concl.clone() }
    }

    fn free(&self) -> Vec<Term> {
        let mut out = vec![];
        self.asms.iter().for_each(|(_, t)| t.free_vars(&mut out));
        self.concl.free_vars(&mut out);
        out
    }

    fn fresh_var(&self, hint: &str, ty: &Type) -> Res<Term> {
        let mut name = hint.split('%').next().unwrap_or("x").to_string();
        let free = self.free();
        let taken = |n: &str| {
            pel_hol::term::const_type(n).is_some()
                || free.iter().any(|v| matches!(v.kind(), Kind::Var(m) if &**m == n))
        };
        while taken(&name) {
            name.push('\'');
        }
        Term::var(&name, ty.clone())
    }

    fn open(&self, op: &str, t: &Term) -> Res<Option<(Term, Term)>> {
        let Some(f) = dest_unary(op, t) else { return Ok(None) };
        let Kind::Abs(hint, _) = f.kind() else { return Ok(None) };
        let goal = Goal {
            asms: self.asms.iter().cloned().chain([(String::new(), t.clone())]).collect(),
            concl: self.concl.clone(),
        };
        let x = goal.fresh_var(hint, f.ty().dest_fun().ok_or("bad quantifier")?.0)?;
        let body = f.open(&x)?;
        Ok(Some((x, body)))
    }

    fn new_name(&self) -> String {
        let used = |n: &usize| !self.asms.iter().any(|(m, _)| *m == format!("h{n}"));
        format!("h{}", (1..).find(used).unwrap_or(0))
    }
}

pub struct Context {
    pub thms: BTreeMap<String, Thm>,
    pub simpset: Vec<Thm>,
    pub failed: std::cell::RefCell<Vec<(Term, Vec<Term>)>>,
    pub run_defs: std::cell::RefCell<Vec<String>>,
    pub base: std::cell::RefCell<(usize, std::rc::Rc<Vec<std::rc::Rc<crate::simp::Rule>>>)>,
}

impl Context {
    pub fn new() -> Res<Context> {
        let simpset = basic_rules()?.iter().map(pel_hol::trace::seal).collect::<Res<_>>()?;
        Ok(Context { thms: BTreeMap::new(), simpset, failed: Default::default(), run_defs: Default::default(), base: Default::default() })
    }

    pub fn prove(&self, t: &Term, cmds: &[Cmd]) -> Res<Thm> {
        let th = self.run(&Goal { asms: vec![], concl: t.clone() }, cmds)?;
        match th.hyps().is_empty() && th.concl() == t {
            true => Ok(th),
            false => Err(format!("the proof gives a different theorem: {}", show(th.concl()))),
        }
    }

    pub fn run(&self, g: &Goal, cmds: &[Cmd]) -> Res<Thm> {
        self.chain(g, cmds, &mut |sub| Err(format!("unsolved goal:\n{}", sub.show())))
    }

    fn chain(&self, g: &Goal, cmds: &[Cmd], k: Next) -> Res<Thm> {
        let Some((first, rest)) = cmds.split_first() else { return k(g) };
        if let (Cmd::Tac(name, args, _), Some(Cmd::Block(b))) = (first, rest.first()) {
            if name == "at_state" && args.is_empty() {
                let st = mach_state(&g.concl).ok_or_else(|| format!("at_state: the goal has no reaches:\n{}", g.show()))?;
                let (head, parts) = crate::syntax::strip_app(&st);
                if !is_const(&head, "Mach") || parts.len() != 5 {
                    return Err("at_state: the state is not Mach r z c p h".into());
                }
                let names = ["$R", "$Z", "$C", "$P", "$H"];
                let mut subs: Vec<(&str, String)> = names.iter().zip(&parts).map(|(n, t)| (*n, format!("({})", show(t)))).collect();
                if let Ok(Some((x, body))) = g.open("?", &g.concl) {
                    if let Some((_, b)) = dest_binary("/\\", &body) {
                        subs.push(("$G", format!("({})", show(&Term::abs(&x, &b)?))));
                    }
                }
                let mut cmds = fill_cmds(b, &subs);
                cmds.extend(rest[1..].iter().cloned());
                return self.chain(g, &cmds, k);
            }
        }
        if let Cmd::Block(inner) = first {
            return self.run(g, inner);
        }
        let blocks = rest.iter().take_while(|c| matches!(c, Cmd::Block(_))).count();
        let mut n = 0;
        self.step(g, first, &mut |sub| {
            n += 1;
            match rest[..blocks].get(n - 1) {
                Some(Cmd::Block(b)) => self.run(sub, b),
                _ => self.chain(sub, &rest[blocks..], k),
            }
        })
    }

    fn step(&self, g: &Goal, cmd: &Cmd, k: Next) -> Res<Thm> {
        match cmd {
            Cmd::Then(a, b) => self.step(g, a, &mut |sub| self.step(sub, b, k)),
            Cmd::Or(a, b) => self.step(g, a, k).or_else(|ea| {
                if ea.contains("out of time") {
                    return Err(ea);
                }
                self.step(g, b, k).map_err(|eb| match eb.contains("the address is not") {
                    true => ea,
                    false => eb,
                })
            }),
            Cmd::Block(b) => self.run(g, b),
            Cmd::Label(text, b) => {
                let secs = std::env::var("PEL_LABEL_SECS").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
                let old = crate::auto::deadline(None);
                crate::auto::deadline(old.or(Some(std::time::Instant::now() + std::time::Duration::from_secs(secs))));
                let start = std::time::Instant::now();
                let got = self.run(g, b);
                crate::auto::deadline(old);
                if start.elapsed().as_secs() >= 3 && std::env::var("PEL_TRACE").is_ok() {
                    eprintln!("label: {:.1}s {text}", start.elapsed().as_secs_f64());
                }
                got.map_err(|e| {
                    let e = match e.contains("[source: ") {
                        true => e,
                        false => format!("[source: {text}] {e}"),
                    };
                    match crate::auto::late() {
                        true => crate::auto::first_late(&e),
                        false => e,
                    }
                })
            }
            Cmd::Repeat(b) => {
                let again = self.chain(g, b, &mut |sub| self.step(sub, cmd, k));
                again.or_else(|_| k(g))
            }
            Cmd::Tac(name, args, line) => {
                let mut inner = false;
                if std::env::var("PEL_TRACE").is_ok() && ["auto", "paths", "run_to", "words", "meson"].contains(&name.as_str()) {
                    eprintln!("start: line {line} {name}");
                    if std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") && name != "run_to" {
                        eprintln!("goal: {} facts |- {}", g.asms.len(), show(&g.concl).chars().take(300).collect::<String>());
                        eprintln!("args: {args:?}");
                        if std::env::var("PEL_DUMP").is_ok() && g.asms.len() < 40 {
                            for (n, t) in &g.asms {
                                eprintln!("dump: {n}: {t:?}");
                            }
                            eprintln!("dump: |- {:?}", g.concl);
                        }
                    }
                }
                let start = std::time::Instant::now();
                let mut later = std::time::Duration::ZERO;
                let mut wrapped = |sub: &Goal| {
                    let t = std::time::Instant::now();
                    let r = k(sub);
                    later += t.elapsed();
                    inner |= r.is_err();
                    r
                };
                let result = self.tactic(g, name, args, &mut wrapped);
                let own = start.elapsed().saturating_sub(later);
                if std::env::var("PEL_TRACE").is_ok() {
                    trace(*line, name, own.as_secs_f64());
                }
                result.map_err(|e| match inner {
                    true => e,
                    false => format!("line {line}: {name}: {e}\n{}", g.show()),
                })
            }
        }
    }

    pub fn lookup(&self, g: &Goal, name: &str) -> Res<Thm> {
        if let Some((_, t)) = g.asms.iter().find(|(n, _)| n == name) {
            return Thm::assume(t);
        }
        self.thms.get(name).cloned().ok_or_else(|| format!("unknown fact {name}"))
    }

    fn parse(&self, g: &Goal, text: &str, want: Option<&Type>) -> Res<Term> {
        term_in(&format!("({text})"), &g.free(), want)
    }

    pub fn add(&self, g: &Goal, name: Option<&str>, th: &Thm, k: Next) -> Res<Thm> {
        let c = th.concl().clone();
        if dest_binary("/\\", &c).is_some() && name.is_none() {
            let (a, b) = (conjunct1(th)?, conjunct2(th)?);
            return self.add(g, None, &a, &mut |sub| self.add(sub, None, &b, k));
        }
        if name.is_none() {
            if let Some((x, body)) = g.open("?", &c)? {
                let r = self.add(g, None, &Thm::assume(&body)?, k)?;
                return choose(&x, th, &r);
            }
        }
        if is_const(&c, "T") || g.asms.iter().any(|(_, t)| *t == c) && name.is_none() {
            return k(g);
        }
        let mut sub = g.clone();
        sub.asms.push((name.map_or_else(|| g.new_name(), String::from), c));
        prove_hyp(th, &k(&sub)?)
    }

    fn special(&self, g: &Goal, mut th: Thm, args: &[Arg]) -> Res<Thm> {
        for a in args {
            let Arg::Str(text) = a else { return Err("expected a quoted term".into()) };
            let f = dest_unary("!", th.concl()).ok_or("too many arguments")?;
            let want = f.ty().dest_fun().ok_or("bad quantifier")?.0.clone();
            let t = self.parse(g, text, None)?;
            if *t.ty() == want {
                th = spec(&t, &th)?;
                continue;
            }
            let mut m = vec![];
            if th.hyps().is_empty() && want.matches(t.ty(), &mut m) {
                th = spec(&t, &Thm::inst_type(&m, &th)?)?;
            } else {
                th = spec(&self.parse(g, text, Some(&want))?, &th)?;
            }
        }
        Ok(th)
    }

    fn base_rules(&self) -> Res<std::rc::Rc<Vec<std::rc::Rc<crate::simp::Rule>>>> {
        let mut cell = self.base.borrow_mut();
        if cell.0 != self.simpset.len() {
            *cell = (self.simpset.len(), std::rc::Rc::new(Simp::rules(&self.simpset)?));
        }
        Ok(cell.1.clone())
    }

    pub fn simplifier(&self, g: &Goal, list: &[String], base: bool, asms: bool) -> Res<Simp> {
        let mut thms = vec![];
        for n in list {
            thms.push(self.lookup(g, n)?);
        }
        if asms {
            for (_, t) in &g.asms {
                thms.push(Thm::assume(t)?);
            }
        }
        let s = match base {
            true => Simp::over(&thms, &self.base_rules()?)?,
            false => Simp::new(&thms)?,
        };
        Ok(match (self.thms.get("imp_cong"), base) {
            (Some(c), true) => s.with_cong(spec_all_named(c)?),
            _ => s,
        })
    }

    fn cases(&self, g: &Goal, th: &Thm, k: Next) -> Res<Thm> {
        match dest_binary("\\/", th.concl()) {
            Some((a, b)) => {
                let left = self.cases(g, &Thm::assume(&a)?, k)?;
                let right = self.cases(g, &Thm::assume(&b)?, k)?;
                disj_cases(th, &left, &right)
            }
            None => self.add(g, None, th, k),
        }
    }

    fn conj_goals(&self, g: &Goal, t: &Term, k: Next) -> Res<Thm> {
        match dest_binary("/\\", t) {
            Some((a, b)) => conj(&self.conj_goals(g, &a, k)?, &self.conj_goals(g, &b, k)?),
            None => k(&g.to(t)),
        }
    }

    fn run_to(&self, g: &Goal, targets: &[Term], n: usize, k: Next) -> Res<Thm> {
        let Some(pc) = mach_pc(&g.concl) else {
            return Err(format!("run_to: after {n} steps the goal has no Mach state:\n{}", g.show()));
        };
        if let Some((eq, script)) = wadd_fact(&pc)? {
            let script = script.replace("ARITH", "{ arith | { unfold [WORD_def]; arith } }");
            let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
            let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
            let th = self.run(&Goal { asms: g.asms.clone(), concl: eq }, &cmds)?;
            let rules = [Arg::List(vec![])];
            return self.add(g, None, &th, &mut |sub| {
                self.tactic(sub, "simp", &rules, &mut |sub| self.run_to(sub, targets, n, k))
            });
        }
        if let Some(state) = mach_state(&g.concl) {
            let hyps: Vec<Term> = g.asms.iter().map(|(_, t)| t.clone()).collect();
            for (t, eq, script, extra) in word_ops(&state)? {
                let key = (t, hyps.clone());
                if self.failed.borrow().contains(&key) {
                    continue;
                }
                let defs = self.run_defs.borrow().join(", ");
                let all = match defs.is_empty() {
                    true => "WORD_def".to_string(),
                    false => format!("{defs}, WORD_def"),
                };
                let fallback = format!("{{ arith | {{ unfold [WORD_def]; arith }} | auto [{all}] }}");
                let script = script.replace("ARITH", &fallback);
                let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
                let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                self.failed.borrow_mut().push(key);
                let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: eq }, &cmds) else {
                    continue;
                };
                let mut facts = vec![th];
                if let Some(x) = extra {
                    let toks = crate::syntax::lex(&format!("apply diff_spec; {fallback}\nqed"))?;
                    let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                    facts.push(self.run(&Goal { asms: g.asms.clone(), concl: x }, &cmds)?);
                }
                let (a, b) = (facts[0].clone(), facts.get(1).cloned());
                return self.add(g, None, &a, &mut |sub| match &b {
                    Some(b) => self.add(sub, None, b, &mut |sub| self.settle(sub, &mut |sub| self.run_to(sub, targets, n, k))),
                    None => self.settle(sub, &mut |sub| self.run_to(sub, targets, n, k)),
                });
            }
            let (head, args) = crate::syntax::strip_app(&state);
            if is_const(&head, "COND") && args.len() == 3 {
                let c = args[0].clone();
                let defs = self.run_defs.borrow().join(", ");
                let script = match defs.is_empty() {
                    true => "auto 300".to_string(),
                    false => format!("{{ auto 300 | auto 300 [{defs}] }}"),
                };
                let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
                let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                let th = self
                    .run(&Goal { asms: g.asms.clone(), concl: c.clone() }, &cmds)
                    .map_err(|_| format!("run_to: after {n} steps the next state needs {}\n{}", show(&c), g.show()))?;
                let rules = [Arg::List(vec![])];
                return self.add(g, None, &th, &mut |sub| {
                    self.tactic(sub, "simp", &rules, &mut |sub| self.run_to(sub, targets, n, k))
                });
            }
        }
        if n > 0 && targets.contains(&pc) {
            return k(g);
        }
        if has_const(&pc, "COND") {
            let c = inner_cond(&pc).ok_or("run_to: no condition")?;
            let known = |t: &Term| g.asms.iter().any(|(_, a)| a == t);
            if known(&c) || unary("~", &c).is_ok_and(|nc| known(&nc)) {
                let rules = [Arg::List(vec![])];
                return self.tactic(g, "simp", &rules, &mut |sub| match mach_pc(&sub.concl) {
                    Some(p) if inner_cond(&p).as_ref() == Some(&c) => {
                        Err(format!("run_to: the address still depends on {}", show(&c)))
                    }
                    _ => self.run_to(sub, targets, n, k),
                });
            }
            return self.cases(g, &em(&c)?, &mut |sub| self.run_to(sub, targets, n, k));
        }
        if n >= 4096 {
            return Err("run_to: 4096 steps without reaching an address".into());
        }
        let step = [Arg::Id("reach_go".into())];
        let rules = [Arg::List(vec!["go_def".into(), "update_same".into()])];
        let mut inner = false;
        let r = self.tactic(g, "apply", &step, &mut |sub| {
            inner = true;
            self.tactic(sub, "simp", &rules, &mut |sub| self.run_to(sub, targets, n + 1, k))
        });
        match (r, inner) {
            (Err(e), false) => Err(format!("run_to: step {} at {}: {e}\n{}", n + 1, show(&pc), g.show())),
            (r, _) => r,
        }
    }

    fn rewrite_all(&self, g: &Goal, s: &Simp, i: usize, k: Next) -> Res<Thm> {
        let Some((name, t)) = g.asms.get(i).cloned() else { return k(g) };
        match s.conv(&t) {
            Ok(c) if rhs(&c)? != t => {
                let th = Thm::eq_mp(&c, &Thm::assume(&t)?)?;
                let mut sub = g.clone();
                sub.asms[i] = (name, th.concl().clone());
                let got = self.rewrite_all(&sub, s, i + 1, k)?;
                prove_hyp(&th, &got)
            }
            _ => self.rewrite_all(g, s, i + 1, k),
        }
    }

    fn diffs_step(&self, g: &Goal, found: &[Term], i: usize, k: Next) -> Res<Thm> {
        let Some(d) = found.get(i) else { return k(g) };
        let (_, args) = crate::syntax::strip_app(d);
        let want = binary("=", &args[0], &num_op("+", &args[1], d)?)?;
        if g.asms.iter().any(|(_, t)| *t == want) {
            return self.diffs_step(g, found, i + 1, k);
        }
        let toks = crate::syntax::lex("apply diff_spec; arith\nqed")?;
        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
        match self.run(&Goal { asms: g.asms.clone(), concl: want }, &cmds) {
            Ok(th) => self.add(g, None, &th, &mut |sub| self.diffs_step(sub, found, i + 1, k)),
            Err(_) => self.diffs_step(g, found, i + 1, k),
        }
    }

    fn add_role(&self, g: &Goal, role: &str, count: &std::cell::Cell<usize>, th: &Thm, k: Next) -> Res<Thm> {
        if dest_binary("/\\", th.concl()).is_some() {
            let (a, b) = (conjunct1(th)?, conjunct2(th)?);
            return self.add_role(g, role, count, &a, &mut |sub| self.add_role(sub, role, count, &b, k));
        }
        let n = count.get();
        count.set(n + 1);
        let r = self.add(g, Some(&format!("{role}_{n}")), th, k);
        count.set(n);
        r
    }

    fn add_all(&self, g: &Goal, facts: &[Thm], k: Next) -> Res<Thm> {
        match facts.split_first() {
            None => k(g),
            Some((first, rest)) => self.add(g, None, first, &mut |sub| self.add_all(sub, rest, k)),
        }
    }

    fn settle(&self, g: &Goal, k: Next) -> Res<Thm> {
        let rules = [Arg::List(vec![])];
        let mut called = false;
        let r = self.tactic(g, "simp", &rules, &mut |sub| {
            called = true;
            k(sub)
        });
        match r {
            Err(e) if !called && e.contains("nothing to simplify") => k(g),
            r => r,
        }
    }

    fn apply(&self, g: &Goal, start: &Thm, k: Next) -> Res<Thm> {
        let start = &beta_rule(start)?;
        let goal_beta = beta_norm(&g.concl)?;
        let goal = rhs(&goal_beta)?;
        let (mut vars, mut steps, mut t) = (vec![], vec![], start.concl().clone());
        let mut missing: Vec<String> = vec![];
        loop {
            let mut m = Match::default();
            let hit = match_term(&t, &goal, &vars, &mut vec![], &mut m);
            let free_types = start.hyps().is_empty()
                || m.types.iter().all(|(n, t)| *t == Type::Var(n.clone()));
            let bound = steps.iter().flatten().all(|v| m.get(v).is_some());
            if hit && free_types && !bound && missing.is_empty() {
                for v in steps.iter().flatten() {
                    if m.get(v).is_none() {
                        missing.push(show(v).split('%').next().unwrap_or_default().to_string());
                    }
                }
            }
            if hit && free_types && bound {
                let th = match start.hyps().is_empty() {
                    true => Thm::inst_type(&m.types, start)?,
                    false => start.clone(),
                };
                let mut th = th;
                for s in &steps {
                    th = match s {
                        Some(v) => spec(m.get(v).ok_or("unbound variable")?, &th)?,
                        None => {
                            if dest_unary("~", th.concl()).is_some() {
                                th = not_elim(&th)?;
                            }
                            let (a, _) = dest_binary("==>", th.concl()).ok_or("apply")?;
                            let beta = beta_norm(&a)?;
                            let got = self.conj_goals(g, &rhs(&beta)?, k)?;
                            mp(&th, &Thm::eq_mp(&sym(&beta)?, &got)?)?
                        }
                    };
                }
                return Thm::eq_mp(&sym(&goal_beta)?, &beta_rule(&th)?);
            }
            if let Some((x, body)) = open_quant("!", &t) {
                vars.push(x.clone());
                steps.push(Some(x));
                t = body;
            } else if let Some((_, b)) = dest_binary("==>", &t) {
                steps.push(None);
                t = b;
            } else if dest_unary("~", &t).is_some() && is_const(&goal, "F") {
                steps.push(None);
                t = goal.clone();
            } else if !missing.is_empty() {
                return Err(format!(
                    "the fact matches the goal, but {} appear only in its premises; give them in order, as apply name \"...\"",
                    missing.join(", ")
                ));
            } else {
                return Err("the fact does not match the goal".into());
            }
        }
    }

    fn tactic(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        let list = |args: &[Arg]| -> Vec<String> {
            args.iter().flat_map(|a| if let Arg::List(l) = a { l.clone() } else { vec![] }).collect()
        };
        match (name, args) {
            ("intro", []) => self.intro(g, usize::MAX, k),
            ("intro1", []) => self.intro(g, 1, k),
            ("intro_as", args) if !args.is_empty() => {
                let names: Vec<String> = args
                    .iter()
                    .map(|a| match a {
                        Arg::Str(t) | Arg::Id(t) => Ok(t.clone()),
                        _ => Err("intro_as: expected names".to_string()),
                    })
                    .collect::<Res<_>>()?;
                self.intro_as(g, &names, k)
            }
            ("intro_role", [Arg::Str(role) | Arg::Id(role)]) => {
                let (a, b) = dest_binary("==>", &g.concl).ok_or("intro_role: the goal is not an implication")?;
                let count = std::cell::Cell::new(0usize);
                let got = self.add_role(&g.to(&b), role, &count, &Thm::assume(&a)?, k)?;
                disch(&a, &got)
            }
            ("split_role", [Arg::Id(n), Arg::Str(role) | Arg::Id(role)]) => {
                let th = self.lookup(g, n)?;
                self.add_role(g, role, &std::cell::Cell::new(0usize), &th, k)
            }
            ("split", []) => {
                if let Some((a, b)) = dest_binary("/\\", &g.concl) {
                    return conj(&k(&g.to(&a))?, &k(&g.to(&b))?);
                }
                match g.concl.dest_eq() {
                    Some((a, b)) if *a.ty() == Type::bool() => {
                        let there = k(&g.to(&binary("==>", a, b)?))?;
                        imp_antisym(&there, &k(&g.to(&binary("==>", b, a)?))?)
                    }
                    _ => Err("expected a conjunction or an equivalence".into()),
                }
            }
            ("conjs", []) => self.conj_goals(g, &g.concl, k),
            ("focus", args) => {
                let keep = list(args);
                let noise = [
                    "UPDATE", "pushed", "WADD", "WSUB", "WMUL", "moves_on", "reaches", "installed", "fine", "stack", "outer", "pickm",
                    "pick", "safe", "meets", "tame", "owned", "Mach", "at",
                ];
                let mut sub = g.clone();
                sub.asms.retain(|(name, t)| {
                    let quantified = dest_unary("!", t).is_some();
                    !noise.iter().any(|n| has_const(t, n))
                        && !mentions_code(t)
                        && !scratch(t)
                        && !generated(name)
                        && (!quantified || keep.iter().any(|k| name.starts_with(k.as_str())))
                });
                if std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") {
                    eprintln!("focus: {} facts", sub.asms.len());
                    for (n, t) in &sub.asms {
                        eprintln!("focus:   {n}: {}", show(t).chars().take(160).collect::<String>());
                    }
                    eprintln!("focus: |- {}", show(&sub.concl).chars().take(200).collect::<String>());
                }
                k(&sub)
            }
            ("words", args) => {
                let defs = list(args);
                let all = match defs.is_empty() {
                    true => "WORD_def".to_string(),
                    false => format!("{}, WORD_def", defs.join(", ")),
                };
                let fallback = format!("{{ arith | {{ unfold [WORD_def]; arith }} | auto [{all}] }}");
                let mut terms: Vec<Term> = g.asms.iter().map(|(_, t)| t.clone()).collect();
                terms.push(g.concl.clone());
                let mut tried: Vec<Term> = vec![];
                let mut facts: Vec<Thm> = vec![];
                for t in &terms {
                    if let Some((l, _)) = t.dest_eq() {
                        let (head, _) = crate::syntax::strip_app(&l);
                        if ["WSUB", "WADD", "WMUL", "WDIV"].iter().any(|n| is_const(&head, n)) {
                            continue;
                        }
                    }
                    for (op, eq, script, extra) in word_ops(t)? {
                        if tried.contains(&op) {
                            continue;
                        }
                        tried.push(op);
                        let script = script.replace("ARITH", &fallback);
                        let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
                        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                        let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: eq }, &cmds) else { continue };
                        facts.push(th);
                        if let Some(x) = extra {
                            let toks = crate::syntax::lex(&format!("apply diff_spec; {fallback}\nqed"))?;
                            let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                            if let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: x }, &cmds) {
                                facts.push(th);
                            }
                        }
                    }
                }
                self.add_all(g, &facts, k)
            }
            ("paths", args) => {
                let mut names: Vec<String> = list(args).into_iter().filter(|n| !folded(n)).collect();
                names.push("cond_imp".into());
                let mut thms = vec![];
                for n in &names {
                    thms.push(self.lookup(g, n)?);
                }
                for (_, t) in &g.asms {
                    if let Some((l, r)) = t.dest_eq() {
                        if matches!(r.kind(), Kind::Var(..)) && matches!(l.kind(), Kind::App(f, _) if matches!(f.kind(), Kind::Var(..))) {
                            thms.push(Thm::assume(t)?);
                        }
                    }
                }
                let mut s = Simp::over(&thms, &self.base_rules()?)?;
                if let Some(c) = self.thms.get("imp_cong") {
                    s = s.with_cong(spec_all_named(c)?);
                }
                let eq = s.conv(&g.concl)?;
                let new = rhs(&eq)?;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                Thm::eq_mp(&sym(&eq)?, &self.paths(&g.to(&new), args)?)
            }
            ("left", []) | ("right", []) => {
                let (a, b) = dest_binary("\\/", &g.concl).ok_or("expected a disjunction")?;
                match name {
                    "left" => disj1(&k(&g.to(&a))?, &b),
                    _ => disj2(&a, &k(&g.to(&b))?),
                }
            }
            ("exists", list) => {
                let Some((Arg::Str(text), rest)) = list.split_first() else {
                    return k(g);
                };
                let f = dest_unary("?", &g.concl).ok_or("expected an existential goal")?;
                let t = self.parse(g, text, Some(f.ty().dest_fun().ok_or("exists")?.0))?;
                let body = match f.kind() {
                    Kind::Abs(..) => f.open(&t)?,
                    _ => Term::app(&f, &t)?,
                };
                let beta = beta_norm(&body)?;
                let got = match rest.is_empty() {
                    true => k(&g.to(&rhs(&beta)?))?,
                    false => self.tactic(&g.to(&rhs(&beta)?), "exists", rest, k)?,
                };
                exists(&g.concl, &t, &Thm::eq_mp(&sym(&beta)?, &got)?)
            }
            ("assumption", []) => match g.asms.iter().find(|(_, t)| *t == g.concl) {
                Some((_, t)) => Thm::assume(t),
                None => Err("no assumption matches".into()),
            },
            ("absurd", []) => {
                for (_, t) in &g.asms {
                    if is_const(t, "F") {
                        return contr(&g.concl, &Thm::assume(t)?);
                    }
                    let no = unary("~", t)?;
                    if g.asms.iter().any(|(_, u)| *u == no) {
                        let f = mp(&not_elim(&Thm::assume(&no)?)?, &Thm::assume(t)?)?;
                        return contr(&g.concl, &f);
                    }
                }
                Err("no contradiction in the assumptions".into())
            }
            ("contradiction", []) => {
                let no = unary("~", &g.concl)?;
                let f = term("F")?;
                let got = self.add(g, None, &Thm::assume(&no)?, &mut |sub| k(&sub.to(&f)))?;
                ccontr(&g.concl, &got)
            }
            ("cases", [Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                self.cases(g, &em(&t)?, k)
            }
            ("cases", [Arg::Id(n), rest @ ..]) => {
                let th = self.special(g, self.lookup(g, n)?, rest)?;
                let mut sub = g.clone();
                if rest.is_empty() {
                    sub.asms.retain(|(m, _)| m != n);
                }
                self.cases(&sub, &th, k)
            }
            ("use", [Arg::Id(n), rest @ ..]) => {
                let mut th = beta_rule(&self.special(g, self.lookup(g, n)?, rest)?)?;
                while let Some((a, _)) = dest_binary("==>", th.concl()) {
                    match self.holds(g, &a)? {
                        Some(got) => th = mp(&th, &got)?,
                        None => break,
                    }
                }
                self.add(g, None, &beta_rule(&th)?, k)
            }
            ("have" | "obtain", [Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = k(&g.to(&t))?;
                let fresh = g.new_name();
                self.add(g, (name == "have").then_some(fresh.as_str()), &th, k)
            }
            ("have", [Arg::Id(label), Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = k(&g.to(&t))?;
                self.add(g, Some(label), &th, k)
            }
            ("note", [Arg::Id(label), Arg::Id(n), rest @ ..]) => {
                let mut th = beta_rule(&self.special(g, self.lookup(g, n)?, rest)?)?;
                while let Some((a, _)) = dest_binary("==>", th.concl()) {
                    match self.holds(g, &a)? {
                        Some(got) => th = mp(&th, &got)?,
                        None => break,
                    }
                }
                self.add(g, Some(label), &beta_rule(&th)?, k)
            }
            ("run_to", args) if !args.is_empty() => {
                let mut targets = vec![];
                *self.run_defs.borrow_mut() = vec![];
                for a in args {
                    match a {
                        Arg::Str(text) => targets.push(self.parse(g, text, None)?),
                        Arg::List(l) => *self.run_defs.borrow_mut() = l.clone(),
                        _ => return Err("run_to: expected quoted addresses and a list of definitions".into()),
                    }
                }
                self.run_to(g, &targets, 0, k)
            }
            ("apply_pred", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_pred: the goal is not !x. ...")?;
                let (_, rest) = dest_binary("==>", &body).ok_or("apply_pred: the goal is not !x. A ==> B")?;
                let at = find_update(&rest, &x).ok_or("apply_pred: no UPDATE at an index that depends on the variable")?;
                let y = Term::var("y%pred", at.ty().clone())?;
                let p = Term::abs(&x, &Term::abs(&y, &replace_sub(&rest, &at, &y)?)?)?;
                let th = spec(&p, &self.lookup(g, n)?)?;
                self.apply(g, &th, k)
            }
            ("apply_upd", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_upd: the goal is not !x. ...")?;
                let (cond, rest) = dest_binary("==>", &body).ok_or("apply_upd: the goal is not !x. A ==> B")?;
                let at = find_update(&rest, &x).ok_or("apply_upd: no UPDATE at an index that depends on the variable")?;
                let y = Term::var("y%pred", at.ty().clone())?;
                let c = Term::abs(&x, &cond)?;
                let p = Term::abs(&x, &Term::abs(&y, &replace_sub(&rest, &at, &y)?)?)?;
                let th = spec(&p, &spec(&c, &self.lookup(g, n)?)?)?;
                self.apply(g, &th, k)
            }
            ("apply_rhs", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_rhs: the goal is not !x. ...")?;
                let mut t = body;
                while let Some((_, b)) = dest_binary("==>", &t) {
                    t = b;
                }
                let (_, r) = dest_binary("=", &t).ok_or("apply_rhs: the goal does not end in an equation")?;
                let th = spec(&Term::abs(&x, &r)?, &self.lookup(g, n)?)?;
                self.apply(g, &th, k)
            }
            ("at_pc", [Arg::Str(text)]) => {
                let want = self.parse(g, text, None)?;
                match mach_pc(&g.concl) {
                    Some(pc) if pc == want => k(g),
                    _ => Err(format!("the address is not {text}")),
                }
            }
            ("apply", [Arg::Id(n), rest @ ..]) => {
                let th = self.special(g, self.lookup(g, n)?, rest)?;
                self.apply(g, &th, k)
            }
            ("revert", [Arg::Id(n)]) => {
                let at = g.asms.iter().position(|(m, _)| m == n).ok_or("unknown assumption")?;
                let mut sub = g.clone();
                let (_, t) = sub.asms.remove(at);
                sub.concl = binary("==>", &t, &g.concl)?;
                undisch(&k(&sub)?)
            }
            ("gen", [Arg::Str(text)]) => {
                let x = self.parse(g, text, None)?;
                if g.asms.iter().any(|(_, t)| t.has_free(&x)) {
                    return Err("the variable is free in an assumption".into());
                }
                spec(&x, &k(&g.to(&quant("!", &x, &g.concl)?))?)
            }
            ("forget_since", [Arg::Id(mark)]) => {
                let at = g.asms.iter().position(|(n, _)| n == mark).ok_or_else(|| format!("unknown fact {mark}"))?;
                let auto = |n: &str| n.strip_prefix('h').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
                let mut sub = g.clone();
                let mut i = 0;
                sub.asms.retain(|(n, t)| {
                    i += 1;
                    i <= at + 1 || !auto(n) || mentions_code(t)
                });
                k(&sub)
            }
            ("clear", names) => {
                let mut sub = g.clone();
                let drop = |n: &String| names.iter().any(|a| matches!(a, Arg::Id(m) if m == n));
                sub.asms.retain(|(n, _)| !drop(n));
                k(&sub)
            }
            ("ext", []) => {
                let (l, r) = g.concl.dest_eq().ok_or("expected an equation")?;
                let ty = l.ty().dest_fun().ok_or("expected functions")?.0.clone();
                let x = g.fresh_var("x", &ty)?;
                let (a, b) = (Term::app(l, &x)?, Term::app(r, &x)?);
                let eq = Term::eq(&a, &b)?;
                let beta = beta_norm(&eq)?;
                let got = k(&g.to(&rhs(&beta)?))?;
                ext(&x, &Thm::eq_mp(&sym(&beta)?, &got)?)
            }
            ("simp" | "unfold" | "rewrite", args) => {
                let s = self.simplifier(g, &list(args), name == "simp", name == "simp")?;
                let eq = s.conv(&g.concl)?;
                let new = rhs(&eq)?;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                if let Some((l, _)) = new.dest_eq().filter(|(l, r)| l == r) {
                    return Thm::eq_mp(&sym(&eq)?, &Thm::refl(l)?);
                }
                if new == g.concl {
                    return Err("nothing to simplify".into());
                }
                Thm::eq_mp(&sym(&eq)?, &k(&g.to(&new))?)
            }
            ("simp_at" | "unfold_at", [Arg::Id(n), rest @ ..]) => {
                let th = self.lookup(g, n)?;
                let mut sub = g.clone();
                sub.asms.retain(|(m, _)| m != n);
                let base = name == "simp_at";
                let eq = self.simplifier(&sub, &list(rest), base, base)?.conv(th.concl())?;
                let th = Thm::eq_mp(&eq, &th)?;
                match is_const(th.concl(), "F") {
                    true => contr(&g.concl, &th),
                    false => self.add(&sub, None, &th, k),
                }
            }
            ("simp_keep", [Arg::Id(n), rest @ ..]) => {
                let th = self.lookup(g, n)?;
                let mut sub = g.clone();
                sub.asms.retain(|(m, _)| m != n);
                let eq = self.simplifier(&sub, &list(rest), true, false)?.conv(th.concl())?;
                let th = Thm::eq_mp(&eq, &th)?;
                match is_const(th.concl(), "F") {
                    true => contr(&g.concl, &th),
                    false => self.add(&sub, Some(n), &th, k),
                }
            }
            ("diffs", []) => {
                let mut found = vec![];
                for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
                    collect_diffs(t, &mut found);
                }
                self.diffs_step(g, &found, 0, k)
            }
            ("simp_all", args) => {
                let mut thms = vec![];
                for n in list(args) {
                    thms.push(self.lookup(g, &n)?);
                }
                let s = Simp::new(&thms)?;
                self.rewrite_all(g, &s, 0, &mut |sub| match s.conv(&sub.concl) {
                    Ok(c) if rhs(&c)? != sub.concl => {
                        let new = rhs(&c)?;
                        Thm::eq_mp(&sym(&c)?, &k(&sub.to(&new))?)
                    }
                    _ => k(sub),
                })
            }
            ("antisym", []) => {
                let les: Vec<(Term, Term)> = g.asms.iter().filter_map(|(_, t)| dest_binary("<=", t)).collect();
                let pair = les.iter().find(|(a, b)| a != b && les.iter().any(|(c, d)| c == b && d == a) && !matches!(b.kind(), Kind::Const(_)));
                let Some((a, b)) = pair.cloned() else { return k(g) };
                let (big, small) = match crate::arith::dest_numeral(&a) {
                    Some(_) => (b.clone(), a.clone()),
                    None => (a.clone(), b.clone()),
                };
                let want = binary("=", &big, &small)?;
                let toks = crate::syntax::lex("arith\nqed")?;
                let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                let eq = self.run(&Goal { asms: g.asms.clone(), concl: want }, &cmds)?;
                let s = Simp::new(&[eq])?;
                self.rewrite_all(g, &s, 0, &mut |sub| {
                    let c = s.conv(&sub.concl);
                    match c {
                        Ok(c) if rhs(&c)? != sub.concl => {
                            let new = rhs(&c)?;
                            Thm::eq_mp(&sym(&c)?, &self.tactic(&sub.to(&new), "antisym", &[], k)?)
                        }
                        _ => self.tactic(sub, "antisym", &[], k),
                    }
                })
            }
            ("meson" | "by", args) => {
                let mut facts = vec![];
                for n in list(args) {
                    facts.push(self.lookup(g, &n)?);
                }
                for (_, t) in g.asms.iter().filter(|_| name == "meson") {
                    facts.push(Thm::assume(t)?);
                }
                facts.push(Thm::assume(&unary("~", &g.concl)?)?);
                ccontr(&g.concl, &meson::refute(&self.nnf()?, &facts, 24)?)
            }
            ("arith", args) => {
                let mut facts = vec![];
                for n in list(args) {
                    facts.push(self.lookup(g, &n)?);
                }
                for (_, t) in &g.asms {
                    facts.push(Thm::assume(t)?);
                }
                crate::arith::prove(&g.concl, &facts)
            }
            ("auto", args) => {
                let s = self.simplifier(g, &list(args), true, false)?;
                let mut facts = vec![];
                for (_, t) in &g.asms {
                    facts.push(Thm::eq_mp(&s.conv(t)?, &Thm::assume(t)?)?);
                }
                let eq = s.conv(&g.concl)?;
                let names = ["nnf_not_not", "nnf_imp", "nnf_iff", "nnf_not_and", "nnf_not_or", "nnf_not_all", "nnf_not_ex"];
                let mut rules = basic_rules()?;
                for n in names {
                    rules.push(self.lookup(g, n)?);
                }
                for n in ["cond_app", "cond_true", "cond_false"] {
                    if let Some(t) = self.thms.get(n) {
                        rules.push(t.clone());
                    }
                }
                let auto = crate::auto::Auto {
                    nnf: &Simp::new(&rules)?,
                    diff: self.thms.get("diff_spec").cloned(),
                    cond: self.thms.get("cond_split").cloned(),
                    div: self.thms.get("div_mod").cloned(),
                    split: self.thms.get("le_or_next").cloned(),
                    zero: self.thms.get("zero_or_more").cloned(),
                    bits: [("BAND", "band_facts"), ("BOR", "bor_facts"), ("BXOR", "bxor_facts")]
                        .into_iter()
                        .filter_map(|(c, n)| self.thms.get(n).map(|t| (c, t.clone())))
                        .collect(),
                    budget: std::cell::Cell::new(
                        args.iter()
                            .find_map(|a| if let Arg::Id(n) = a { n.parse::<usize>().ok() } else { None })
                            .unwrap_or(2000),
                    ),
                    uses: Default::default(),
                };
                Thm::eq_mp(&sym(&eq)?, &auto.prove(&rhs(&eq)?, &facts)?)
            }
            ("taut", []) => {
                let mut t = g.concl.clone();
                for (_, a) in g.asms.iter().rev() {
                    t = binary("==>", a, &t)?;
                }
                g.asms.iter().try_fold(taut(&t)?, |th, _| undisch(&th))
            }
            ("fail", []) => Err("stopped here".into()),
            _ => Err("unknown tactic or bad arguments".into()),
        }
    }

    fn holds(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        if let Some((a, b)) = dest_binary("/\\", t) {
            return match (self.holds(g, &a)?, self.holds(g, &b)?) {
                (Some(a), Some(b)) => conj(&a, &b).map(Some),
                _ => Ok(None),
            };
        }
        if let Some((a, b)) = t.dest_eq() {
            if a == b {
                return Thm::refl(a).map(Some);
            }
        }
        match g.asms.iter().find(|(_, u)| u == t) {
            Some((_, t)) => Thm::assume(t).map(Some),
            None => Ok(None),
        }
    }

    pub fn nnf(&self) -> Res<Simp> {
        let mut thms = vec![];
        for (n, th) in &self.thms {
            if n.starts_with("nnf_") {
                thms.push(th.clone());
            }
        }
        thms.extend(basic_rules()?);
        Simp::new(&thms)
    }

    fn paths(&self, g: &Goal, args: &[Arg]) -> Res<Thm> {
        if let Some((a, b)) = dest_binary("/\\", &g.concl) {
            return conj(&self.paths(&g.to(&a), args)?, &self.paths(&g.to(&b), args)?);
        }
        let open = dest_unary("!", &g.concl).is_some() || dest_binary("==>", &g.concl).is_some();
        if open {
            return self.intro(g, 1, &mut |h| self.paths(h, args));
        }
        let first: Vec<Arg> = args
            .iter()
            .map(|a| match a {
                Arg::List(l) => Arg::List(l.iter().filter(|n| !folded(n)).cloned().collect()),
                Arg::Id(n) if n.parse::<usize>().is_ok() => Arg::Id("300".into()),
                other => other.clone(),
            })
            .chain(std::iter::once(Arg::Id("300".into())))
            .collect();
        if let Ok(th) = self.tactic(g, "auto", &first, &mut |_| Err("auto left a goal".into())) {
            return Ok(th);
        }
        self.tactic(g, "auto", args, &mut |_| Err("auto left a goal".into()))
            .map_err(|e| format!("{e}\n  in the case\n{}", g.show()))
    }

    fn intro_as(&self, g: &Goal, names: &[String], k: Next) -> Res<Thm> {
        let Some((first, rest)) = names.split_first() else { return k(g) };
        let f = dest_unary("!", &g.concl).ok_or("intro_as: the goal is not !x. ...")?;
        let ty = f.ty().dest_fun().ok_or("bad quantifier")?.0.clone();
        let x = g.fresh_var(first, &ty)?;
        if show(&x) != *first {
            return Err(format!("intro_as: the name {first} is taken"));
        }
        let body = f.open(&x)?;
        gen(&x, &self.intro_as(&g.to(&body), rest, k)?)
    }

    fn intro(&self, g: &Goal, limit: usize, k: Next) -> Res<Thm> {
        if limit == 0 {
            return k(g);
        }
        if let Some((x, body)) = g.open("!", &g.concl)? {
            return gen(&x, &self.intro(&g.to(&body), limit - 1, k)?);
        }
        let (a, b, negated) = match (dest_binary("==>", &g.concl), dest_unary("~", &g.concl)) {
            (Some((a, b)), _) => (a, b, false),
            (_, Some(a)) => (a, term("F")?, true),
            _ => return k(g),
        };
        let sub = g.to(&b);
        let got = self.add(&sub, None, &Thm::assume(&a)?, &mut |s| self.intro(s, limit - 1, k))?;
        let th = disch(&a, &got)?;
        match negated {
            true => not_intro(&th),
            false => Ok(th),
        }
    }
}

fn folded(name: &str) -> bool {
    name.starts_with("spec_") && name.ends_with("_def")
}

fn spec_all_named(th: &Thm) -> Res<Thm> {
    let mut th = th.clone();
    for n in ["p", "p'", "q", "q'"] {
        th = spec(&bvar(n)?, &th)?;
    }
    Ok(th)
}

static TRACE: std::sync::Mutex<Option<(std::time::Instant, Vec<(usize, String, usize, f64)>)>> = std::sync::Mutex::new(None);

fn trace(line: usize, name: &str, secs: f64) {
    if secs > 1.0 && std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("done: line {line} {name} {secs:.1}s");
    }
    let mut guard = TRACE.lock().unwrap_or_else(|e| e.into_inner());
    let (last, rows) = guard.get_or_insert_with(|| (std::time::Instant::now(), vec![]));
    match rows.iter_mut().find(|r| r.0 == line && r.1 == name) {
        Some(r) => {
            r.2 += 1;
            r.3 += secs;
        }
        None => rows.push((line, name.to_string(), 1, secs)),
    }
    if last.elapsed().as_secs() >= 30 {
        *last = std::time::Instant::now();
        let mut top = rows.clone();
        top.sort_by(|a, b| b.3.total_cmp(&a.3));
        eprintln!("trace: ----");
        for r in top.iter().take(12) {
            eprintln!("trace: line {} {} x{} {:.1}s", r.0, r.1, r.2, r.3);
        }
    }
}

fn fill_cmds(cs: &[Cmd], subs: &[(&str, String)]) -> Vec<Cmd> {
    let mut out = vec![];
    let mut inner = false;
    for c in cs {
        let keep = inner && matches!(c, Cmd::Block(_));
        inner = matches!(c, Cmd::Tac(n, a, _) if n == "at_state" && a.is_empty());
        out.push(if keep { c.clone() } else { fill_cmd(c, subs) });
    }
    out
}

fn fill_cmd(c: &Cmd, subs: &[(&str, String)]) -> Cmd {
    let fill = |t: &str| subs.iter().fold(t.to_string(), |acc, (n, v)| acc.replace(n, v));
    match c {
        Cmd::Tac(n, args, line) => Cmd::Tac(
            n.clone(),
            args.iter()
                .map(|a| match a {
                    Arg::Str(t) => Arg::Str(fill(t)),
                    other => other.clone(),
                })
                .collect(),
            *line,
        ),
        Cmd::Then(a, b) => Cmd::Then(Box::new(fill_cmd(a, subs)), Box::new(fill_cmd(b, subs))),
        Cmd::Or(a, b) => Cmd::Or(Box::new(fill_cmd(a, subs)), Box::new(fill_cmd(b, subs))),
        Cmd::Repeat(b) => Cmd::Repeat(fill_cmds(b, subs)),
        Cmd::Block(b) => Cmd::Block(fill_cmds(b, subs)),
        Cmd::Label(t, b) => Cmd::Label(t.clone(), fill_cmds(b, subs)),
    }
}

fn mach_pc(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "Mach") && args.len() == 5 {
        return Some(args[3].clone());
    }
    match t.kind() {
        Kind::App(a, b) => mach_pc(a).or_else(|| mach_pc(b)),
        Kind::Abs(_, b) => mach_pc(b),
        _ => None,
    }
}

fn scratch(t: &Term) -> bool {
    let mut vars = vec![];
    t.free_vars(&mut vars);
    let call_var = |v: &Term| {
        let n = show(v);
        let digits = |r: &str| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit());
        n.strip_prefix("gz").is_some_and(digits) || n.strip_prefix('g').is_some_and(digits)
    };
    if vars.iter().any(call_var) {
        return true;
    }
    false
}

fn generated(name: &str) -> bool {
    let digits = |r: &str| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit());
    let mut parts = name.splitn(2, '_');
    let head = parts.next().unwrap_or("");
    let tail = parts.next();
    let numbered = |p: char| head.strip_prefix(p).is_some_and(digits) && tail.is_some_and(digits);
    numbered('k') || numbered('c') || (head.strip_prefix('t').is_some_and(digits) && tail.is_none())
}

fn any_bound(t: &Term) -> bool {
    match t.kind() {
        Kind::Bound(_) => true,
        Kind::App(a, b) => any_bound(a) || any_bound(b),
        Kind::Abs(_, b) => any_bound(b),
        _ => false,
    }
}

fn collect_diffs(t: &Term, out: &mut Vec<Term>) {
    let (head, args) = crate::syntax::strip_app(t);
    for a in &args {
        collect_diffs(a, out);
    }
    if let Kind::Abs(_, b) = t.kind() {
        collect_diffs(b, out);
    }
    if is_const(&head, "DIFF") && args.len() == 2 && !args.iter().any(any_bound) && !out.contains(t) {
        out.push(t.clone());
    }
}

fn mentions_code(t: &Term) -> bool {
    match t.dest_eq() {
        Some((l, _)) => matches!(l.kind(), Kind::App(f, _) if matches!(f.kind(), Kind::Var(_)) && show(f) == "f"),
        None => false,
    }
}

fn has_const(t: &Term, name: &str) -> bool {
    match t.kind() {
        Kind::Const(_) => is_const(t, name),
        Kind::App(a, b) => has_const(a, name) || has_const(b, name),
        Kind::Abs(_, b) => has_const(b, name),
        _ => false,
    }
}

fn wadd_fact(pc: &Term) -> Res<Option<(Term, String)>> {
    let (head, args) = crate::syntax::strip_app(pc);
    if !is_const(&head, "WADD") || args.len() != 2 {
        return Ok(None);
    }
    let (a, b) = (&args[0], &args[1]);
    let Some(off) = crate::arith::dest_numeral(b) else { return Ok(None) };
    let (base, n) = match crate::syntax::strip_app(a) {
        (h, v) if is_const(&h, "+") && v.len() == 2 => match crate::arith::dest_numeral(&v[1]) {
            Some(n) => (Some(v[0].clone()), n),
            None => (Some(a.clone()), 0),
        },
        _ => match crate::arith::dest_numeral(a) {
            Some(n) => (None, n),
            None => (Some(a.clone()), 0),
        },
    };
    let word: u128 = 1 << 64;
    let (m, back) = match off < word / 2 {
        true => (n + off, false),
        false if n >= word - off => (n - (word - off), true),
        false => return Ok(None),
    };
    let c = match (&base, m) {
        (Some(x), 0) => x.clone(),
        (Some(x), m) => {
            let ty = x.ty().clone();
            let plus = Term::constant("+", Type::fun(ty.clone(), Type::fun(ty.clone(), ty)))?;
            Term::app(&Term::app(&plus, x)?, &crate::arith::mk_numeral(m)?)?
        }
        (None, m) => crate::arith::mk_numeral(m)?,
    };
    let eq = binary("=", pc, &c)?;
    let script = match back {
        false => "apply wadd_small >> ARITH".to_string(),
        true => format!(
            "unfold [WADD_def]; apply arith_mod \"{} + {}\" \"WORD\" \"1\" \"{}\" {{ simp [WORD_def]; arith }} {{ arith }}",
            show(a),
            show(b),
            show(&c)
        ),
    };
    Ok(Some((eq, script)))
}

fn inner_cond(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "COND") && args.len() == 3 {
        return inner_cond(&args[0]).or_else(|| Some(args[0].clone()));
    }
    match t.kind() {
        Kind::App(a, b) => inner_cond(a).or_else(|| inner_cond(b)),
        _ => None,
    }
}

fn mach_state(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "reaches") && args.len() == 5 {
        return Some(args[3].clone());
    }
    match t.kind() {
        Kind::App(a, b) => mach_state(a).or_else(|| mach_state(b)),
        Kind::Abs(_, b) => mach_state(b),
        _ => None,
    }
}

fn num_op(op: &str, a: &Term, b: &Term) -> Res<Term> {
    let ty = a.ty().clone();
    let c = Term::constant(op, Type::fun(ty.clone(), Type::fun(ty.clone(), ty)))?;
    Term::app(&Term::app(&c, a)?, b)
}

fn word_ops(t: &Term) -> Res<Vec<(Term, Term, String, Option<Term>)>> {
    let mut out = vec![];
    let mut seen = vec![];
    collect_word_ops(t, &mut seen);
    for t in seen {
        let (head, args) = crate::syntax::strip_app(&t);
        let (a, b) = (&args[0], &args[1]);
        if is_const(&head, "WSUB") {
            let d = num_op("DIFF", a, b)?;
            let eq = binary("=", &t, &d)?;
            let extra = binary("=", a, &num_op("+", b, &d)?)?;
            out.push((t.clone(), eq, "apply wsub_diff >> ARITH".to_string(), Some(extra)));
        } else if is_const(&head, "WDIV") {
            let eq = binary("=", &t, &num_op("DIV", a, b)?)?;
            out.push((t.clone(), eq, "apply wdiv_pos >> ARITH".to_string(), None));
        } else if is_const(&head, "WMUL") {
            let value = match (crate::arith::dest_numeral(a), crate::arith::dest_numeral(b)) {
                (Some(x), Some(y)) if x.checked_mul(y).is_some_and(|v| v < 1 << 64) => crate::arith::mk_numeral(x * y)?,
                _ => num_op("*", a, b)?,
            };
            let eq = binary("=", &t, &value)?;
            out.push((t.clone(), eq, "apply wmul_small { simp | arith } { { unfold [WORD_def]; arith } | ARITH }".to_string(), None));
        } else if let Some((eq, script)) = wadd_fact(&t)? {
            out.push((t.clone(), eq, script, None));
        } else {
            let eq = binary("=", &t, &num_op("+", a, b)?)?;
            out.push((t.clone(), eq, "apply wadd_plus >> ARITH".to_string(), None));
        }
    }
    Ok(out)
}

fn collect_word_ops(t: &Term, out: &mut Vec<Term>) -> bool {
    let (head, args) = crate::syntax::strip_app(t);
    let mut inner = false;
    for a in &args {
        inner |= collect_word_ops(a, out);
    }
    if let Kind::Abs(_, b) = t.kind() {
        return collect_word_ops(b, out);
    }
    let word = ["WSUB", "WADD", "WMUL", "WDIV"].iter().any(|n| is_const(&head, n)) && args.len() == 2;
    if word && !inner && !out.contains(t) {
        out.push(t.clone());
    }
    inner || word
}

fn find_update(t: &Term, x: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "UPDATE") && args.len() == 4 && args[3].has_free(x) {
        return Some(t.clone());
    }
    match t.kind() {
        Kind::App(a, b) => find_update(a, x).or_else(|| find_update(b, x)),
        _ => None,
    }
}

fn replace_sub(t: &Term, from: &Term, to: &Term) -> Res<Term> {
    if t == from {
        return Ok(to.clone());
    }
    match t.kind() {
        Kind::App(a, b) => Term::app(&replace_sub(a, from, to)?, &replace_sub(b, from, to)?),
        Kind::Abs(name, _) => {
            let ty = t.ty().dest_fun().ok_or("replace: bad abstraction")?.0.clone();
            let v = Term::var(&format!("{name}%sub"), ty)?;
            let body = t.open(&v)?;
            Term::abs(&v, &replace_sub(&body, from, to)?)
        }
        _ => Ok(t.clone()),
    }
}
