use crate::arith;
use crate::derive::*;
use crate::simp::Simp;
use crate::syntax::{is_const, strip_app, term};
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use std::cell::Cell;

pub struct Auto<'a> {
    pub nnf: &'a Simp,
    pub diff: Option<Thm>,
    pub cond: Option<Thm>,
    pub div: Option<Thm>,
    pub split: Option<Thm>,
    pub zero: Option<Thm>,
    pub bits: Vec<(&'static str, Thm)>,
    pub budget: Cell<usize>,
    pub uses: std::cell::RefCell<Vec<(Term, usize)>>,
}

#[derive(Clone, Default)]
struct Branch {
    todo: Vec<Thm>,
    lits: Vec<Thm>,
    alls: Vec<Thm>,
    ors: Vec<Thm>,
    seen: Vec<Term>,
    made: Vec<Term>,
    ladder: Vec<Term>,
    pending: Vec<Thm>,
    tried: Vec<(Term, usize)>,
    checked: usize,
    rounds: usize,
}

fn is_num(ty: &Type) -> bool {
    matches!(ty, Type::App(n, args) if &**n == "num" && args.is_empty())
}

fn walk(t: &Term, f: &mut dyn FnMut(&Term)) {
    f(t);
    match t.kind() {
        Kind::App(a, b) => {
            walk(a, f);
            walk(b, f);
        }
        Kind::Abs(_, b) => walk(b, f),
        _ => {}
    }
}

fn read(t: &Term) -> Option<(Term, Term)> {
    let Kind::App(f, i) = t.kind() else { return None };
    let (head, _) = strip_app(f);
    let usable = matches!(head.kind(), Kind::Var(_)) && f.is_closed() && i.is_closed();
    (usable && is_num(i.ty()) && is_num(t.ty())).then(|| (f.clone(), i.clone()))
}

fn named(t: &Term) -> Option<(Term, Term)> {
    let Kind::App(f, i) = t.kind() else { return None };
    let (head, _) = strip_app(f);
    let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"));
    (spec && f.is_closed() && i.is_closed() && is_num(i.ty())).then(|| (f.clone(), i.clone()))
}

fn applied(t: &Term) -> Option<(Term, Term)> {
    let Kind::App(f, i) = t.kind() else { return None };
    let plain = matches!(f.kind(), Kind::Var(_)) && i.is_closed() && is_num(i.ty());
    read(t).or_else(|| (plain && *t.ty() == Type::bool()).then(|| (f.clone(), i.clone()))).or_else(|| {
        let (head, args) = strip_app(t);
        let first = args.first().filter(|a| a.is_closed() && is_num(a.ty()))?;
        (matches!(head.kind(), Kind::Var(_)) && args.len() > 1 && *t.ty() == Type::bool())
            .then(|| (head.clone(), first.clone()))
    })
}

fn matching(p: &Term, t: &Term, x: &Term) -> Option<Option<Term>> {
    if p == x {
        return (p.ty() == t.ty() && t.is_closed()).then(|| Some(t.clone()));
    }
    if !p.has_free(x) {
        return (p == t).then_some(None);
    }
    let join = |a: Option<Term>, b: Option<Term>| match (a, b) {
        (Some(a), Some(b)) => (a == b).then_some(Some(a)),
        (Some(a), None) | (None, Some(a)) => Some(Some(a)),
        (None, None) => Some(None),
    };
    match (p.kind(), t.kind()) {
        (Kind::App(f, a), Kind::App(g, b)) => join(matching(f, g, x)?, matching(a, b, x)?),
        (Kind::Abs(_, a), Kind::Abs(_, b)) => matching(a, b, x),
        _ => None,
    }
}

fn opposite(a: &Thm, b: &Thm) -> Res<Option<Thm>> {
    for (no, yes) in [(a, b), (b, a)] {
        if dest_unary("~", no.concl()).is_some_and(|t| t == *yes.concl()) {
            return mp(&not_elim(no)?, yes).map(Some);
        }
    }
    Ok(None)
}

fn disjuncts(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("\\/", t) {
        Some((a, b)) => {
            disjuncts(&a, out);
            disjuncts(&b, out);
        }
        None => out.push(t.clone()),
    }
}

thread_local! {
    static DEADLINE: Cell<Option<std::time::Instant>> = const { Cell::new(None) };
    static LATE: Cell<bool> = const { Cell::new(false) };
}

pub fn deadline(at: Option<std::time::Instant>) -> Option<std::time::Instant> {
    DEADLINE.with(|d| d.replace(at))
}

thread_local! {
    static FIRST: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

pub fn first_late(e: &str) -> String {
    FIRST.with(|f| f.borrow_mut().get_or_insert_with(|| e.to_string()).clone())
}

pub fn late() -> bool {
    if LATE.with(|l| l.get()) {
        return true;
    }
    let over = DEADLINE.with(|d| d.get()).is_some_and(|at| std::time::Instant::now() > at);
    if over {
        LATE.with(|l| l.set(true));
    }
    over
}

impl Auto<'_> {
    pub fn prove(&self, goal: &Term, facts: &[Thm]) -> Res<Thm> {
        if is_const(goal, "T") {
            return truth();
        }
        if let Some((x, body)) = open_quant("!", goal) {
            return gen(&x, &self.prove(&body, facts)?);
        }
        if let Some((a, b)) = dest_binary("==>", goal) {
            let mut more = facts.to_vec();
            more.push(Thm::assume(&a)?);
            return disch(&a, &self.prove(&b, &more)?);
        }
        if let Some((a, b)) = dest_binary("/\\", goal) {
            return conj(&self.prove(&a, facts)?, &self.prove(&b, facts)?);
        }
        let mut all = vec![];
        for th in facts {
            all.extend(conjuncts(th)?);
        }
        let swaps: Vec<Thm> = all
            .iter()
            .filter(|t| t.concl().dest_eq().is_some_and(|(l, _)| l.ty().dest_fun().is_some()))
            .cloned()
            .collect();
        all.push(Thm::assume(&unary("~", goal)?)?);
        let swap = Simp::new(&swaps)?;
        let mut b = Branch::default();
        for th in all {
            let th = Thm::eq_mp(&swap.conv(th.concl())?, &th)?;
            b.todo.push(Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?);
        }
        if std::env::var("PEL_AUTO").is_ok() {
            for t in &b.todo {
                eprintln!("todo: {}", crate::syntax::show(t.concl()));
            }
        }
        let got = self.refute(b).map_err(|e| format!("{e}\n  while proving {}", crate::syntax::show(goal)))?;
        ccontr(goal, &got)
    }

    fn report(&self, b: &Branch) -> String {
        let short = |t: &Term| {
            let text = crate::syntax::show(t);
            match text.char_indices().nth(160) {
                Some((i, _)) => format!("{}...", &text[..i]),
                None => text,
            }
        };
        let mut uses = self.uses.borrow().clone();
        uses.sort_by(|a, b| b.1.cmp(&a.1));
        let mut out = String::from("auto ran out of budget");
        if !uses.is_empty() {
            out += "\n  most used facts:";
            for (t, n) in uses.iter().take(5) {
                out += &format!("\n    {n} times: {}", short(t));
            }
        }
        let unused: Vec<&Thm> = b.alls.iter().filter(|a| !uses.iter().any(|(u, _)| u == a.concl())).collect();
        if !unused.is_empty() {
            out += "\n  facts never used:";
            for a in unused.iter().take(8) {
                out += &format!("\n    unused: {}", short(a.concl()));
            }
        }
        out
    }

    fn refute(&self, mut b: Branch) -> Res<Thm> {
        if late() {
            return Err("out of time".into());
        }
        match self.budget.get() {
            0 => return Err(self.report(&b)),
            n => self.budget.set(n - 1),
        }
        if std::env::var("PEL_AUTO").is_ok() {
            eprintln!("refute: budget {} lits {} ors {} alls {} todo {} rounds {}", self.budget.get(), b.lits.len(), b.ors.len(), b.alls.len(), b.todo.len(), b.rounds);
        }
        while let Some(th) = b.todo.pop() {
            let c = th.concl().clone();
            if is_const(&c, "F") {
                return Ok(th);
            }
            if is_const(&c, "T") || b.seen.contains(&c) {
                continue;
            }
            b.seen.push(c.clone());
            if dest_binary("/\\", &c).is_some() {
                b.todo.push(conjunct2(&th)?);
                b.todo.push(conjunct1(&th)?);
            } else if let Some((x, body)) = open_quant("?", &c) {
                b.todo.push(Thm::assume(&body)?);
                return choose(&x, &th, &self.refute(b)?);
            } else if dest_unary("!", &c).is_some() {
                b.alls.push(th);
            } else if dest_binary("\\/", &c).is_some() {
                b.ors.push(th);
            } else {
                for old in &b.lits {
                    if let Some(f) = opposite(old, &th)? {
                        return Ok(f);
                    }
                }
                b.lits.push(th);
            }
        }
        if let Some(f) = self.conflict(&b.lits)? {
            return Ok(f);
        }
        if self.congruence(&mut b)? || self.differences(&mut b)? {
            return self.refute(b);
        }
        if let Some((i, open)) = self.pick(&b)? {
            if open <= 1 || b.rounds >= 4 {
                return self.split(b, i);
            }
        }
        if b.rounds < 4 && self.instantiate(&mut b)? {
            b.rounds += 1;
            return self.refute(b);
        }
        if let Some((i, _)) = self.pick(&b)? {
            return self.split(b, i);
        }
        let shown: Vec<String> = b.lits.iter().map(|t| crate::syntax::show(t.concl())).collect();
        Err(format!("auto is stuck with\n    {}", shown.join("\n    ")))
    }

    fn conflict(&self, lits: &[Thm]) -> Res<Option<Thm>> {
        if let Ok(f) = arith::prove(&term("F")?, lits) {
            return Ok(Some(f));
        }
        for no in lits {
            let Some(t) = dest_unary("~", no.concl()) else { continue };
            if t.dest_eq().is_some_and(|(l, _)| is_num(l.ty())) {
                if let Ok(eq) = arith::prove(&t, lits) {
                    return mp(&not_elim(no)?, &eq).map(Some);
                }
            }
        }
        Ok(None)
    }

    fn congruence(&self, b: &mut Branch) -> Res<bool> {
        let mut reads: Vec<(Term, Term)> = vec![];
        for th in &b.lits {
            walk(th.concl(), &mut |t| {
                if let Some(r) = read(t).or_else(|| named(t)).filter(|r| !reads.contains(r)) {
                    reads.push(r);
                }
            });
        }
        let mut found = false;
        let mut calls: Vec<Term> = vec![];
        for th in &b.lits {
            walk(th.concl(), &mut |t| {
                let (head, args) = strip_app(t);
                let wanted = matches!(head.kind(), Kind::Const(n) if matches!(&**n, "DIV" | "MOD" | "BAND" | "BOR" | "BXOR") || n.starts_with("spec_"));
                let spec_bool = *t.ty() == Type::bool()
                    && matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"))
                    || *t.ty() == Type::bool() && matches!(head.kind(), Kind::Var(..));
                let wanted = wanted || matches!(head.kind(), Kind::Var(..)) && *t.ty() == Type::bool();
                if wanted && args.len() > 1 && t.is_closed() && (is_num(t.ty()) || spec_bool) && !calls.contains(t) {
                    calls.push(t.clone());
                }
            });
        }
        for (n, t) in calls.iter().enumerate() {
            let (head, args) = strip_app(t);
            for u in &calls[..n] {
                let (other, more) = strip_app(u);
                if head != other || args.len() != more.len() {
                    continue;
                }
                let want = Term::eq(t, u)?;
                if b.seen.contains(&want) || b.lits.iter().any(|l| *l.concl() == want) {
                    continue;
                }
                let now = b.lits.len();
                if b.tried.iter().any(|(w, n)| *w == want && *n == now) {
                    continue;
                }
                b.tried.retain(|(w, _)| *w != want);
                b.tried.push((want.clone(), now));
                let mut th = Some(Thm::refl(&head)?);
                for (a, c) in args.iter().zip(&more) {
                    let eq = if a == c {
                        Some(Thm::refl(a)?)
                    } else if is_num(a.ty()) {
                        arith::prove(&Term::eq(a, c)?, &b.lits).ok()
                    } else {
                        None
                    };
                    th = match (th, eq) {
                        (Some(f), Some(e)) => Some(Thm::comb(&f, &e)?),
                        _ => None,
                    };
                }
                if let Some(th) = th {
                    let th = Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?;
                    b.todo.push(th);
                    found = true;
                }
            }
        }
        for (n, (f, i)) in reads.iter().enumerate() {
            for (g, j) in &reads[..n] {
                let both = arith::dest_numeral(i).is_some() && arith::dest_numeral(j).is_some();
                if f != g || both {
                    continue;
                }
                let want = Term::eq(&Term::app(f, i)?, &Term::app(f, j)?)?;
                if b.seen.contains(&want) {
                    continue;
                }
                if let Ok(eq) = arith::prove(&Term::eq(i, j)?, &b.lits) {
                    b.todo.push(ap_term(f, &eq)?);
                    found = true;
                }
            }
        }
        Ok(found)
    }

    fn differences(&self, b: &mut Branch) -> Res<bool> {
        let mut found: Vec<Term> = vec![];
        for th in &b.lits {
            walk(th.concl(), &mut |t| {
                if t.is_closed() && is_num(t.ty()) && !found.contains(t) {
                    found.push(t.clone());
                }
            });
        }
        let mut facts = vec![];
        let mut keep = vec![];
        let fresh = b.lits.len() != b.checked;
        b.checked = b.lits.len();
        let waiting = if fresh { std::mem::take(&mut b.pending) } else { vec![] };
        for th in waiting {
            let pos = dest_binary("==>", th.concl()).map(|(p, _)| p);
            match pos.map(|p| arith::prove(&p, &b.lits)) {
                Some(Ok(le)) => facts.push(mp(&th, &le)?),
                _ => keep.push(th),
            }
        }
        if fresh {
            b.pending = keep;
        }
        if let Some(rule) = &self.split {
            let mut fresh = vec![];
            for th in &b.lits {
                if let Some((n, t)) = dest_binary("<=", th.concl()) {
                    if arith::dest_numeral(&n).is_some() && dest_binary("DIV", &t).is_some() && !b.ladder.contains(&t) {
                        facts.push(spec(&n, &spec(&t, rule)?)?);
                        fresh.push(t);
                    }
                }
            }
            b.ladder.extend(fresh);
        }
        for t in &found {
            if let (Some(rule), Some((x, y))) = (&self.diff, dest_binary("DIFF", t)) {
                let th = spec(&y, &spec(&x, rule)?)?;
                let pos = dest_binary("==>", th.concl()).map(|(p, _)| p);
                match pos.map(|p| arith::prove(&p, &b.lits)) {
                    Some(Ok(le)) => facts.push(mp(&th, &le)?),
                    _ => {
                        if !b.pending.iter().any(|o| o.concl() == th.concl()) && !b.made.contains(th.concl()) {
                            b.pending.push(th.clone());
                        }
                        facts.push(th)
                    }
                }
            }
            let (head, args) = strip_app(t);
            if let (Some(rule), true, [c, x, y]) = (&self.cond, is_const(&head, "COND"), &args[..]) {
                facts.push(spec(y, &spec(x, &spec(c, rule)?)?)?);
            }
            let quotient = dest_binary("DIV", t);
            if let (Some(rule), Some((x, y))) = (&self.div, quotient.clone().or(dest_binary("MOD", t))) {
                if arith::dest_numeral(&y).is_some_and(|n| n > 0) {
                    let th = spec(&y, &spec(&x, rule)?)?;
                    let (pos, _) = dest_binary("==>", th.concl()).ok_or("bad division rule")?;
                    facts.push(mp(&th, &arith::prove(&pos, &[])?)?);
                }
            }
            if let (Some(rule), Some(_)) = (&self.zero, quotient) {
                facts.push(spec(t, rule)?);
            }
            for (name, rule) in &self.bits {
                if let Some((x, y)) = dest_binary(name, t) {
                    facts.push(spec(&y, &spec(&x, rule)?)?);
                }
            }
        }
        let before = b.todo.len();
        for th in facts {
            if b.made.contains(th.concl()) {
                continue;
            }
            b.made.push(th.concl().clone());
            let th = Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?;
            let known = b.seen.contains(th.concl()) || b.lits.iter().any(|t| t.concl() == th.concl());
            if !known && !is_const(th.concl(), "T") && !b.todo.iter().any(|t| t.concl() == th.concl()) {
                b.todo.push(th);
            }
        }
        Ok(b.todo.len() > before)
    }

    fn pick(&self, b: &Branch) -> Res<Option<(usize, usize)>> {
        let mut best: Option<(usize, usize)> = None;
        for (i, th) in b.ors.iter().enumerate() {
            let mut parts = vec![];
            disjuncts(th.concl(), &mut parts);
            if parts.iter().any(|p| b.seen.contains(p)) {
                continue;
            }
            let mut open = 0;
            for p in &parts {
                let mut lits = b.lits.clone();
                lits.extend(conjuncts(&Thm::assume(p)?)?);
                let last = &lits[b.lits.len()..];
                let mut closed = false;
                for (a, c) in last.iter().flat_map(|a| b.lits.iter().map(move |c| (a, c))) {
                    closed = closed || opposite(a, c)?.is_some();
                }
                if !closed && self.conflict(&lits)?.is_none() {
                    open += 1;
                }
            }
            if best.map_or(true, |(_, n)| open < n) {
                best = Some((i, open));
            }
            if open <= 1 {
                break;
            }
        }
        Ok(best)
    }

    fn split(&self, mut b: Branch, i: usize) -> Res<Thm> {
        let th = b.ors.remove(i);
        let (x, y) = dest_binary("\\/", th.concl()).ok_or("expected a disjunction")?;
        let side = |t: &Term| -> Res<Thm> {
            let mut c = b.clone();
            c.todo.push(Thm::assume(t)?);
            self.refute(c)
        };
        disj_cases(&th, &side(&x)?, &side(&y)?)
    }

    fn instantiate(&self, b: &mut Branch) -> Res<bool> {
        let mut reads: Vec<(Term, Term)> = vec![];
        for th in b.lits.iter().chain(&b.ors) {
            walk(th.concl(), &mut |t| {
                if let Some(r) = applied(t).filter(|r| !reads.contains(r)) {
                    reads.push(r);
                }
            });
        }
        let mut apps: Vec<(Term, Vec<Term>)> = vec![];
        for th in b.lits.iter().chain(&b.ors) {
            walk(th.concl(), &mut |t| {
                let (head, args) = strip_app(t);
                let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"));
                let var = matches!(head.kind(), Kind::Var(_)) && *t.ty() == Type::bool();
                if (var || spec) && !args.is_empty() && args.iter().all(|a| a.is_closed()) && !apps.contains(&(head.clone(), args.clone())) {
                    apps.push((head.clone(), args));
                }
            });
        }
        let mut found = false;
        for th in &b.alls {
            let Some((x, body)) = open_quant("!", th.concl()) else { continue };
            let mut heads: Vec<Term> = vec![];
            let mut patterns: Vec<(Term, Term)> = vec![];
            walk(&body, &mut |t| {
                if let Some((f, i)) = applied(t) {
                    if i.has_free(&x) && !heads.contains(&f) {
                        heads.push(f.clone());
                    }
                    if i.has_free(&x) && !patterns.contains(&(f.clone(), i.clone())) {
                        patterns.push((f, i));
                    }
                }
            });
            let mut picks: Vec<Term> = vec![];
            for (f, i) in &reads {
                for (g, p) in &patterns {
                    if g != f || p == &x {
                        continue;
                    }
                    let v = match matching(p, i, &x) {
                        Some(Some(v)) => Some(v),
                        _ => solve_add(p, i, &x),
                    };
                    if let Some(v) = v.filter(|v| !picks.contains(v)) {
                        picks.push(v);
                    }
                }
            }
            for (f, i) in &reads {
                if *x.ty() == *i.ty() && heads.contains(f) && !picks.contains(i) {
                    picks.push(i.clone());
                }
            }
            walk(&body, &mut |t| {
                if let Some((l, r)) = t.dest_eq() {
                    if *l == x && !r.has_free(&x) && r.is_closed() && !picks.contains(r) {
                        picks.push(r.clone());
                    }
                }
            });
            walk(&body, &mut |t| {
                let (head, args) = strip_app(t);
                let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"));
                if !spec && (!matches!(head.kind(), Kind::Var(_)) || *t.ty() != Type::bool()) {
                    return;
                }
                for (i, arg) in args.iter().enumerate() {
                    if !arg.has_free(&x) {
                        continue;
                    }
                    for (h, other) in &apps {
                        if *h != head || other.len() != args.len() {
                            continue;
                        }
                        if let Some(Some(v)) = matching(arg, &other[i], &x) {
                            if !picks.contains(&v) {
                                picks.push(v);
                            }
                        }
                    }
                }
            });
            let mut called = false;
            walk(&body, &mut |t| {
                if let Some((f, _)) = applied(t) {
                    called |= f == x;
                }
            });
            if called {
                for (f, _) in &reads {
                    if *f.ty() == *x.ty() && f.is_closed() && !picks.contains(f) {
                        picks.push(f.clone());
                    }
                }
            }
            for t in picks {
                let got = beta_rule(&spec(&t, th)?)?;
                let got = Thm::eq_mp(&self.nnf.conv(got.concl())?, &got)?;
                if !b.seen.contains(got.concl()) && !b.todo.iter().any(|o| o.concl() == got.concl()) {
                    b.todo.push(got);
                    found = true;
                    let mut uses = self.uses.borrow_mut();
                    match uses.iter_mut().find(|(u, _)| u == th.concl()) {
                        Some(u) => u.1 += 1,
                        None => uses.push((th.concl().clone(), 1)),
                    }
                }
            }
        }
        Ok(found)
    }
}

fn summands(t: &Term, out: &mut Vec<Term>) -> Option<Term> {
    let (head, args) = strip_app(t);
    if matches!(head.kind(), Kind::Const(n) if n.as_ref() == "+") && args.len() == 2 {
        let plus = summands(&args[0], out);
        summands(&args[1], out);
        return plus.or(Some(head));
    }
    out.push(t.clone());
    None
}

fn solve_add(p: &Term, t: &Term, x: &Term) -> Option<Term> {
    let (mut fixed, mut have) = (vec![], vec![]);
    let plus = summands(p, &mut fixed)?;
    summands(t, &mut have);
    let at = fixed.iter().position(|s| s == x)?;
    fixed.remove(at);
    if fixed.iter().any(|s| s.has_free(x)) {
        return None;
    }
    for s in &fixed {
        let k = have.iter().position(|h| h == s)?;
        have.remove(k);
    }
    let mut rest = have.into_iter();
    let first = rest.next()?;
    rest.try_fold(first, |acc, s| Term::app(&Term::app(&plus, &acc).ok()?, &s).ok())
        .filter(|v| v.is_closed())
}
