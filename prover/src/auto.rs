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
    pub apart: Vec<(Vec<Term>, Thm)>,
    pub prep: &'a Simp,
    pub cond: Option<Thm>,
    pub div: Option<Thm>,
    pub split: Option<Thm>,
    pub zero: Option<Thm>,
    pub bits: Vec<(&'static str, Thm)>,
    pub budget: Cell<usize>,
    pub uses: std::cell::RefCell<Vec<(Term, usize)>>,
    pub seq: Option<[Thm; 3]>,
    pub ext: Vec<(Thm, String)>,
    pub cases: Vec<Thm>,
    pub choice: Option<Thm>,
}

#[derive(Clone, Default)]
struct Index {
    focused: bool,
    literals: usize,
    reads: Vec<(Term, Term)>,
    numbers: Vec<Term>,
    calls: Vec<Term>,
}

impl Index {
    fn visitor(&self, operands: bool) -> fn(&Term, &mut dyn FnMut(&Term)) {
        match (self.focused, operands) {
            (false, _) => walk,
            (true, true) => |t, f| visible(t, true, f),
            (true, false) => |t, f| visible(t, false, f),
        }
    }

    fn fresh(&self) -> Index {
        Index { focused: self.focused, ..Index::default() }
    }

    fn extend(&mut self, lits: &[Thm], ext: &[(Thm, String)], cases: &[Thm]) {
        let visit = self.visitor(true);
        for th in &lits[self.literals..] {
            visit(th.concl(), &mut |t| {
                if let Some(r) = read(t).or_else(|| named(t, ext)).filter(|r| !self.reads.contains(r)) {
                    self.reads.push(r);
                }
                if t.is_closed() && is_num(t.ty()) && !self.numbers.contains(t) {
                    self.numbers.push(t.clone());
                }
                let Kind::App(f, _) = t.kind() else { return };
                let head = app_head(f);
                let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"));
                let bit_op = matches!(head.kind(), Kind::Const(n) if matches!(&**n, "DIV" | "MOD" | "BAND" | "BOR" | "BXOR"));
                let predicate = (spec || matches!(head.kind(), Kind::Var(..))) && *t.ty() == Type::bool();
                let pointwise = spec && ext.iter().map(|r| &r.0).chain(cases).any(|r| fits(r, t));
                if (bit_op || spec || predicate)
                    && (matches!(f.kind(), Kind::App(_, _)) || pointwise || predicate)
                    && (is_num(t.ty()) || predicate || pointwise)
                    && t.is_closed()
                    && !self.calls.contains(t)
                {
                    self.calls.push(t.clone());
                }
            });
        }
        self.literals = lits.len();
    }
}

#[derive(Clone, Default)]
struct Branch {
    index: Index,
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
    late: usize,
    nonlinear: bool,
}

fn is_num(ty: &Type) -> bool {
    matches!(ty, Type::App(n, args) if &**n == "num" && args.is_empty())
}

fn is_seq(ty: &Type) -> bool {
    matches!(ty, Type::App(n, args) if &**n == "seq" && args.is_empty())
}

fn inside(x: &Term, t: &Term) -> bool {
    let mut found = false;
    walk(t, &mut |u| found |= u == x);
    found
}

fn same_seqs(all: &[Thm]) -> Res<Vec<Thm>> {
    let mut rules: Vec<(Term, Term, Thm)> = vec![];
    for th in all {
        let Some((l, r)) = th.concl().dest_eq().filter(|(l, _)| is_seq(l.ty())) else { continue };
        if l == r || !l.is_closed() || !r.is_closed() {
            continue;
        }
        for (from, to, eq) in [(l.clone(), r.clone(), th.clone()), (r.clone(), l.clone(), sym(th)?)] {
            let name = matches!(from.kind(), Kind::Var(_));
            let fine = name && !inside(&from, &to) && rules.iter().all(|(f, t, _)| !inside(f, &to) && !inside(&from, t) && *f != from);
            if fine {
                rules.push((from, to, eq));
                break;
            }
        }
    }
    Ok(rules.into_iter().map(|r| r.2).collect())
}

pub fn constants(t: &Term, out: &mut Vec<String>, types: &mut Vec<String>) {
    fn heads(ty: &Type, out: &mut Vec<String>) {
        if let Type::App(n, args) = ty {
            if !out.iter().any(|o| o == n.as_ref()) {
                out.push(n.to_string());
            }
            args.iter().for_each(|a| heads(a, out));
        }
    }
    walk(t, &mut |u| match u.kind() {
        Kind::Const(n) => {
            if !out.iter().any(|o| o == n.as_ref()) {
                out.push(n.to_string());
                heads(u.ty(), types);
            }
        }
        Kind::Var(_) => heads(u.ty(), types),
        _ => {}
    });
}

fn at_types(rule: &Thm, x: &Term) -> Res<Option<Thm>> {
    let Some((v, _)) = open_quant("!", rule.concl()) else { return Ok(None) };
    let mut types = vec![];
    if !v.ty().matches(x.ty(), &mut types) {
        return Ok(None);
    }
    Ok(Some(match types.is_empty() {
        true => rule.clone(),
        false => Thm::inst_type(&types, rule)?,
    }))
}

pub fn unfolded(s: &Simp, ext: &[(Thm, String)], terms: &[Term]) -> Res<Vec<Thm>> {
    if ext.is_empty() {
        return Ok(vec![]);
    }
    let mut seen: Vec<Term> = vec![];
    for t in terms {
        walk(t, &mut |u| {
            let (head, args) = strip_app(u);
            let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_"));
            if spec && !args.is_empty() && u.is_closed() && ext.iter().any(|(r, _)| fits(r, u)) && !seen.contains(u) {
                seen.push(u.clone());
            }
        });
    }
    let mut out = vec![];
    for u in seen {
        let eq = s.conv(&u)?;
        if rhs(&eq)? != u {
            out.push(eq);
        }
    }
    Ok(out)
}

fn fits(rule: &Thm, x: &Term) -> bool {
    open_quant("!", rule.concl()).is_some_and(|(v, _)| v.ty().matches(x.ty(), &mut vec![]))
}

fn exchanged(t: &Term, from: &Term, eq: &Thm) -> Res<Thm> {
    if t == from {
        return Ok(eq.clone());
    }
    if !inside(from, t) {
        return Thm::refl(t);
    }
    match t.kind() {
        Kind::App(f, a) => Thm::comb(&exchanged(f, from, eq)?, &exchanged(a, from, eq)?),
        Kind::Abs(hint, _) => {
            let arg = t.ty().dest_fun().ok_or("bad abstraction")?.0;
            let v = fresh(hint, arg)?;
            Thm::abs(&v, &exchanged(&t.open(&v)?, from, eq)?)
        }
        _ => Thm::refl(t),
    }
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

fn closed_choice(t: &Term) -> Option<(&Term, &Term, &Term)> {
    let Kind::App(f, no) = t.kind() else { return None };
    let Kind::App(f, yes) = f.kind() else { return None };
    let Kind::App(head, guard) = f.kind() else { return None };
    (is_const(head, "COND") && t.is_closed()).then_some((guard, yes, no))
}

fn choice(t: &Term) -> Option<(&Term, &Term, &Term)> {
    closed_choice(t).filter(|_| is_num(t.ty()))
}

fn conditional(t: &Term) -> bool {
    match t.kind() {
        Kind::App(f, x) => choice(t).is_some() || conditional(f) || conditional(x),
        Kind::Abs(_, b) => conditional(b),
        _ => false,
    }
}

fn nested_choice(t: &Term) -> bool {
    if let Some((guard, yes, no)) = choice(t) {
        return conditional(yes) || conditional(no) || nested_choice(guard);
    }
    match t.kind() {
        Kind::App(f, x) => nested_choice(f) || nested_choice(x),
        Kind::Abs(_, b) => nested_choice(b),
        _ => false,
    }
}

fn visible(t: &Term, operands: bool, f: &mut dyn FnMut(&Term)) {
    f(t);
    if let Some((guard, yes, no)) = choice(t) {
        visible(guard, operands, f);
        if operands {
            visible(yes, false, f);
            visible(no, false, f);
        }
        return;
    }
    match t.kind() {
        Kind::App(a, b) => {
            visible(a, operands, f);
            visible(b, operands, f);
        }
        Kind::Abs(_, b) => visible(b, operands, f),
        _ => {}
    }
}

fn app_head(mut t: &Term) -> &Term {
    while let Kind::App(f, _) = t.kind() {
        t = f;
    }
    t
}

fn read(t: &Term) -> Option<(Term, Term)> {
    let Kind::App(f, i) = t.kind() else { return None };
    let head = app_head(f);
    let known = matches!(head.kind(), Kind::Var(_)) || matches!(head.kind(), Kind::Const(n) if n.as_ref() == "load" || n.as_ref() == "sq_at" || n.starts_with("word_"));
    let usable = known && f.is_closed() && i.is_closed();
    (usable && is_num(i.ty()) && is_num(t.ty())).then(|| (f.clone(), i.clone()))
}

fn named(t: &Term, points: &[(Thm, String)]) -> Option<(Term, Term)> {
    let Kind::App(f, i) = t.kind() else { return None };
    let head = app_head(f);
    let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_") || points.iter().any(|(_, p)| p == n.as_ref()));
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

fn chain(start: &Term, end: &Term, lits: &[Thm]) -> Res<Option<Thm>> {
    if start == end {
        return Thm::refl(start).map(Some);
    }
    let mut path: Vec<(&Term, Option<Thm>)> = vec![(start, None)];
    let mut i = 0;
    while i < path.len() {
        let (at, prefix) = path[i].clone();
        i += 1;
        for th in lits {
            let Some((l, r)) = th.concl().dest_eq() else { continue };
            let to = if at == l { r } else if at == r { l } else { continue };
            if path.iter().any(|(t, _)| *t == to) {
                continue;
            }
            let step = if at == l { th.clone() } else { sym(th)? };
            let eq = match &prefix {
                Some(left) => Thm::trans(left, &step)?,
                None => step,
            };
            if to == end {
                return Ok(Some(eq));
            }
            path.push((to, Some(eq)));
        }
    }
    Ok(None)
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
    static STEPS: Cell<Option<u64>> = const { Cell::new(None) };
    static EXTRA: Cell<u64> = const { Cell::new(0) };
}

pub fn tick(n: u64) {
    EXTRA.with(|e| e.set(e.get() + n));
}

pub fn work() -> u64 {
    pel_hol::thm::made() + EXTRA.with(|e| e.get())
}

pub fn step_limit(at: Option<u64>) -> Option<u64> {
    STEPS.with(|d| d.replace(at))
}

pub fn label_steps() -> u64 {
    crate::request::var("PEL_LABEL_STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(120_000_000)
}

pub fn label_secs() -> Option<u64> {
    std::env::var("PEL_LABEL_SECS").ok().and_then(|v| v.parse().ok())
}

pub struct Limit(Option<std::time::Instant>, Option<u64>);

pub fn limit(part: u64) -> Limit {
    let (old, steps) = (deadline(None), step_limit(None));
    let own = label_secs().map(|s| std::time::Instant::now() + std::time::Duration::from_secs((s / part).max(2)));
    let mine = work().saturating_add(label_steps() / part);
    match part {
        1 => {
            deadline(old.or(own));
            step_limit(steps.or(Some(mine)));
        }
        _ => {
            deadline(match (old, own) {
                (Some(o), Some(w)) => Some(o.min(w)),
                (o, w) => o.or(w),
            });
            step_limit(Some(steps.map_or(mine, |s| s.min(mine))));
        }
    }
    Limit(old, steps)
}

pub fn share(part: u64) -> Limit {
    let mine = work().saturating_add(label_steps() / part);
    let steps = step_limit(None);
    step_limit(Some(steps.map_or(mine, |s| s.min(mine))));
    Limit(DEADLINE.with(|d| d.get()), steps)
}

impl Limit {
    pub fn end(&self) {
        deadline(self.0);
        step_limit(self.1);
    }

    pub fn outside<R>(&self, f: impl FnOnce() -> R) -> R {
        let inner = (deadline(self.0), step_limit(self.1), LATE.with(|l| l.replace(false)));
        let got = f();
        deadline(inner.0);
        step_limit(inner.1);
        LATE.with(|l| l.set(inner.2 || l.get()));
        got
    }

    pub fn outer_open(&self) -> bool {
        self.0.map_or(true, |o| std::time::Instant::now() <= o) && self.1.map_or(true, |s| work() <= s)
    }
}

pub fn bounded() -> bool {
    DEADLINE.with(|d| d.get().is_some()) || STEPS.with(|d| d.get().is_some())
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

pub fn revive() {
    LATE.with(|l| l.set(false));
}

pub fn late() -> bool {
    if LATE.with(|l| l.get()) {
        return true;
    }
    let over = DEADLINE.with(|d| d.get()).is_some_and(|at| std::time::Instant::now() > at)
        || STEPS.with(|d| d.get()).is_some_and(|at| work() > at);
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
        if let (Some([_, _, ext]), Some((l, r))) = (&self.seq, goal.dest_eq().filter(|(l, r)| is_seq(l.ty()) && l != r)) {
            let imp = spec(r, &spec(l, ext)?)?;
            let (a, _) = dest_binary("==>", imp.concl()).ok_or("sq_ext is not an implication")?;
            let eq = self.prep.conv(&a)?;
            return mp(&imp, &Thm::eq_mp(&sym(&eq)?, &self.prove(&rhs(&eq)?, facts)?)?);
        }
        let mut all = vec![];
        for th in facts {
            all.extend(conjuncts(th)?);
        }
        let mut swaps: Vec<Thm> = all
            .iter()
            .filter(|t| t.concl().dest_eq().is_some_and(|(l, _)| l.ty().dest_fun().is_some()))
            .cloned()
            .collect();
        swaps.extend(same_seqs(&all)?);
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
        let result = if self.cond.is_some() && nested_choice(goal) {
            let mut focused = b.clone();
            focused.index.focused = true;
            let attempt = self.refute(focused);
            if attempt.is_err() && self.budget.get() > 0 && !late() {
                self.refute(b)
            } else {
                attempt
            }
        } else {
            self.refute(b)
        };
        let got = result.map_err(|e| {
            let example = match arith::example(goal, facts) {
                Some(x) => format!("\n  example: {x}"),
                None => String::new(),
            };
            format!("{e}\n  while proving {}{example}", crate::syntax::show(goal))
        })?;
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
                b.todo.extend(self.seqs(&th)?);
                b.lits.push(th);
            }
        }
        if let Some(f) = self.conflict(&b.lits)? {
            return Ok(f);
        }
        if self.congruence(&mut b)? || self.differences(&mut b)? {
            return self.refute(b);
        }
        if let Some((x, n, lit)) = self.small(&b)? {
            return self.each(&b, &x, n, &lit);
        }
        if let Some((i, open)) = self.pick(&b)? {
            if open <= 1 || b.rounds >= 4 {
                return self.split(b, i);
            }
        }
        if b.rounds < 4 {
            let found = self.instantiate(&mut b, 0)?;
            b.late = b.alls.len();
            if found {
                b.rounds += 1;
                return self.refute(b);
            }
        } else if b.rounds < 6 && b.late < b.alls.len() {
            let from = b.late;
            b.late = b.alls.len();
            if self.instantiate(&mut b, from)? {
                b.rounds += 1;
                return self.refute(b);
            }
        }
        if let Some((i, _)) = self.pick(&b)? {
            return self.split(b, i);
        }
        if let Some(c) = self.substitute(&b)? {
            return self.refute(c);
        }
        if self.case_split(&mut b)? {
            return self.refute(b);
        }
        if !b.nonlinear {
            b.nonlinear = true;
            let terms: Vec<&Term> = b.lits.iter().chain(&b.ors).map(|t| t.concl()).collect();
            if !crate::nonlinear::products(&terms).is_empty() {
                let found = crate::nonlinear::instances(None, &b.lits)?;
                if !found.is_empty() {
                    for th in found {
                        b.todo.push(Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?);
                    }
                    return self.refute(b);
                }
            }
        }
        let shown: Vec<String> = b.lits.iter().map(|t| crate::syntax::show(t.concl())).collect();
        Err(format!("auto is stuck with\n    {}", shown.join("\n    ")))
    }

    fn seqs(&self, th: &Thm) -> Res<Vec<Thm>> {
        let c = th.concl();
        let mut out = vec![];
        let (pos, eq) = match dest_unary("~", c) {
            Some(t) => (false, t),
            None => (true, c.clone()),
        };
        if let Some((l, r)) = eq.dest_eq().filter(|(l, r)| l != r && l.is_closed() && r.is_closed()) {
            for (rule, _) in &self.ext {
                let Some(rule) = at_types(rule, l)? else { continue };
                let iff = spec(r, &spec(l, &rule)?)?;
                match pos {
                    true => out.push(Thm::eq_mp(&iff, th)?),
                    false => {
                        let p = rhs(&iff)?;
                        let back = Thm::eq_mp(&sym(&iff)?, &Thm::assume(&p)?)?;
                        out.push(not_intro(&disch(&p, &mp(&not_elim(th)?, &back)?)?)?);
                    }
                }
                break;
            }
        }
        fn seq(t: &Term) -> Option<(Term, Term)> {
            t.dest_eq().filter(|(l, r)| is_seq(l.ty()) && l != r).map(|(l, r)| (l.clone(), r.clone()))
        }
        if let (Some([len, at, _]), Some((l, r))) = (&self.seq, seq(c)) {
            for rule in [len, at] {
                out.push(mp(&spec(&r, &spec(&l, rule)?)?, th)?);
            }
        } else if let (Some([_, _, ext]), Some((l, r))) = (&self.seq, dest_unary("~", c).and_then(|t| seq(&t))) {
            let imp = spec(&r, &spec(&l, ext)?)?;
            let (a, _) = dest_binary("==>", imp.concl()).ok_or("sq_ext is not an implication")?;
            let f = mp(&not_elim(th)?, &mp(&imp, &Thm::assume(&a)?)?)?;
            out.push(not_intro(&disch(&a, &f)?)?);
        }
        let mut done = vec![];
        for t in out {
            let t = Thm::eq_mp(&self.prep.conv(t.concl())?, &t)?;
            done.push(Thm::eq_mp(&self.nnf.conv(t.concl())?, &t)?);
        }
        Ok(done)
    }

    fn ctor(&self, t: &Term) -> bool {
        let (head, _) = strip_app(t);
        let Kind::Const(n) = head.kind() else { return false };
        self.cases.iter().any(|c| {
            let Some((_, body)) = open_quant("!", c.concl()) else { return false };
            let mut parts = vec![];
            disjuncts(&body, &mut parts);
            parts.iter().any(|p| {
                let mut p = p.clone();
                while let Some((_, q)) = open_quant("?", &p) {
                    p = q;
                }
                p.dest_eq().is_some_and(|(_, r)| matches!(strip_app(r).0.kind(), Kind::Const(m) if m == n))
            })
        })
    }

    fn substitute(&self, b: &Branch) -> Res<Option<Branch>> {
        for (k, th) in b.lits.iter().enumerate() {
            let Some((l, r)) = th.concl().dest_eq() else { continue };
            let fixed = |x: &Term, n: &Term| matches!(x.kind(), Kind::Var(_)) && is_num(x.ty()) && arith::dest_numeral(n).is_some();
            let (from, eq) = match (self.ctor(l), self.ctor(r)) {
                _ if fixed(l, r) => (l.clone(), th.clone()),
                _ if fixed(r, l) => (r.clone(), sym(th)?),
                (false, true) => (l.clone(), th.clone()),
                (true, false) => (r.clone(), sym(th)?),
                _ => continue,
            };
            let others = || b.lits.iter().enumerate().filter(move |(j, _)| *j != k).map(|p| p.1).chain(&b.ors).chain(&b.alls);
            if !from.is_closed() || b.made.contains(th.concl()) || !others().any(|o| inside(&from, o.concl())) {
                continue;
            }
            let mut c = Branch { index: b.index.fresh(), rounds: b.rounds, late: b.late, made: b.made.clone(), ..Branch::default() };
            c.made.push(th.concl().clone());
            for o in others() {
                let o = Thm::eq_mp(&exchanged(o.concl(), &from, &eq)?, o)?;
                let o = Thm::eq_mp(&self.prep.conv(o.concl())?, &o)?;
                c.todo.push(Thm::eq_mp(&self.nnf.conv(o.concl())?, &o)?);
            }
            c.todo.push(th.clone());
            return Ok(Some(c));
        }
        Ok(None)
    }

    fn choose_value(&self, t: &Term) -> Res<Option<Thm>> {
        let Some(rule) = &self.choice else { return Ok(None) };
        let Some((guard, yes, no)) = closed_choice(t) else { return Ok(None) };
        if is_num(t.ty()) || *t.ty() == Type::bool() {
            return Ok(None);
        }
        let Some(th) = at_types(&spec(guard, rule)?, yes)? else { return Ok(None) };
        spec(no, &spec(yes, &th)?).map(Some)
    }

    fn case_split(&self, b: &mut Branch) -> Res<bool> {
        if self.cases.is_empty() && self.choice.is_none() {
            return Ok(false);
        }
        let mut found: Vec<Term> = vec![];
        let mut conds: Vec<Term> = vec![];
        for th in b.lits.iter().chain(&b.ors) {
            walk(th.concl(), &mut |t| {
                if closed_choice(t).is_some() && !is_num(t.ty()) && *t.ty() != Type::bool() {
                    conds.push(t.clone());
                }
                if self.cases.is_empty() {
                    return;
                }
                let (head, args) = strip_app(t);
                if matches!(head.kind(), Kind::Const(n) if n.ends_with("_case")) {
                    found.extend(args.first().cloned());
                } else if let Some((l, r)) = t.dest_eq() {
                    found.push(l.clone());
                    found.push(r.clone());
                }
            });
        }
        for t in conds {
            let Some(th) = self.choose_value(&t)? else { continue };
            if !b.made.contains(th.concl()) {
                b.made.push(th.concl().clone());
                b.todo.push(Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?);
                return Ok(true);
            }
        }
        for t in found {
            if !t.is_closed() || self.ctor(&t) {
                continue;
            }
            for rule in &self.cases {
                let Some(rule) = at_types(rule, &t)? else { continue };
                let th = spec(&t, &rule)?;
                if b.made.contains(th.concl()) {
                    break;
                }
                b.made.push(th.concl().clone());
                b.todo.push(Thm::eq_mp(&self.nnf.conv(th.concl())?, &th)?);
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn each(&self, b: &Branch, x: &Term, n: u128, below: &Thm) -> Res<Thm> {
        let k = arith::mk_numeral(n - 1)?;
        let low = binary("<", x, &k)?;
        let high = unary("~", &low)?;
        let given = arith::prove(&Term::eq(x, &k)?, &[below.clone(), Thm::assume(&high)?])?;
        let mut c = Branch { index: b.index.fresh(), rounds: b.rounds, late: b.late, ..Branch::default() };
        for th in b.lits.iter().chain(&b.ors).chain(&b.alls) {
            let th = Thm::eq_mp(&replaced(th.concl(), x, &given)?, th)?;
            c.todo.push(Thm::eq_mp(&self.prep.conv(th.concl())?, &th)?);
        }
        let top = self.refute(c)?;
        let rest = match n {
            1 => arith::prove(&high, &[])?,
            _ => not_intro(&disch(&low, &self.each(b, x, n - 1, &Thm::assume(&low)?)?)?)?,
        };
        prove_hyp(&rest, &top)
    }

    fn small(&self, b: &Branch) -> Res<Option<(Term, u128, Thm)>> {
        let mut best: Option<(Term, u128, Thm)> = None;
        for th in &b.lits {
            let Some((x, n)) = dest_binary("<", th.concl()) else { continue };
            let Some(n) = arith::dest_numeral(&n) else { continue };
            if !matches!(x.kind(), Kind::Var(..)) || n == 0 {
                continue;
            }
            match &best {
                Some((y, m, _)) if *y != x || *m <= n => {}
                _ => best = Some((x, n, th.clone())),
            }
        }
        Ok(best.filter(|b| b.1 <= 4))
    }

    fn conflict(&self, lits: &[Thm]) -> Res<Option<Thm>> {
        if let Ok(f) = arith::prove(&term("F")?, lits) {
            return Ok(Some(f));
        }
        for no in lits {
            let Some(t) = dest_unary("~", no.concl()) else { continue };
            let Some((x, y)) = t.dest_eq().filter(|(x, _)| !is_num(x.ty()) && *x.ty() != Type::bool()) else { continue };
            if let Some(eq) = chain(x, y, lits)? {
                return mp(&not_elim(no)?, &eq).map(Some);
            }
        }
        let mut unequal = lits.iter().filter_map(|no| {
            let t = dest_unary("~", no.concl())?;
            is_num(t.dest_eq()?.0.ty()).then_some((no, t))
        }).peekable();
        if unequal.peek().is_some() && arith::apart_possible(lits) {
            crate::stats::count("auto skip disequalities");
            return Ok(None);
        }
        for (no, t) in unequal {
            crate::stats::count("auto try disequality");
            if let Ok(eq) = arith::prove(&t, lits) {
                return mp(&not_elim(no)?, &eq).map(Some);
            }
        }
        Ok(None)
    }

    fn congruence(&self, b: &mut Branch) -> Res<bool> {
        b.index.extend(&b.lits, &self.ext, &self.cases);
        let reads = &b.index.reads;
        let calls = &b.index.calls;
        let mut found = false;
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
                    } else if let Some(l) = b.lits.iter().find(|l| l.concl().dest_eq().is_some_and(|(x, y)| (x == a && y == c) || (x == c && y == a))) {
                        Some(if l.concl().dest_eq().is_some_and(|(x, _)| x == a) { l.clone() } else { sym(l)? })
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
        let values = arith::separate(&b.lits, reads);
        for (n, (f, i)) in reads.iter().enumerate() {
            for (m, (g, j)) in reads[..n].iter().enumerate() {
                let both = arith::dest_numeral(i).is_some() && arith::dest_numeral(j).is_some();
                if f != g || both {
                    continue;
                }
                if values.iter().any(|v| v[m] != v[n]) {
                    crate::stats::count("auto separated");
                    continue;
                }
                let want = Term::eq(&Term::app(f, i)?, &Term::app(f, j)?)?;
                if b.seen.contains(&want) {
                    continue;
                }
                crate::stats::count("auto read");
                if let Ok(eq) = arith::prove(&Term::eq(i, j)?, &b.lits) {
                    crate::stats::count("auto read closed");
                    b.todo.push(ap_term(f, &eq)?);
                    found = true;
                }
            }
        }
        Ok(found)
    }

    fn differences(&self, b: &mut Branch) -> Res<bool> {
        let found = &b.index.numbers;
        let mut facts = vec![];
        let mut keep = vec![];
        let fresh = b.lits.len() != b.checked;
        if self.choice.is_some() {
            for th in &b.lits[b.checked..] {
                let neg = dest_unary("~", th.concl());
                if let Some((l, r)) = neg.as_ref().unwrap_or(th.concl()).dest_eq() {
                    for v in [l, r] {
                        if let Some(split) = self.choose_value(v)? {
                            facts.push(split);
                        }
                    }
                }
            }
        }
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
        for t in found {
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
            for (vars, rule) in &self.apart {
                let Some((_, eq)) = dest_binary("==>", rule.concl()) else { continue };
                let Some((lhs, _)) = eq.dest_eq() else { continue };
                let mut m = crate::simp::Match::default();
                if crate::simp::match_term(&lhs, t, vars, &mut vec![], &mut m) {
                    if let Ok(th) = m.instantiate(rule) {
                        match self.prep.conv(th.concl()).and_then(|eq| Thm::eq_mp(&eq, &th)) {
                            Ok(done) => facts.push(done),
                            Err(_) => facts.push(th),
                        }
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

    fn instantiate(&self, b: &mut Branch, from: usize) -> Res<bool> {
        let visit = b.index.visitor(false);
        let mut reads: Vec<(Term, Term)> = vec![];
        for th in b.lits.iter().chain(&b.ors) {
            visit(th.concl(), &mut |t| {
                if let Some(r) = applied(t).filter(|r| !reads.contains(r)) {
                    reads.push(r);
                }
            });
        }
        let mut apps: Vec<(Term, Vec<Term>)> = vec![];
        for th in b.lits.iter().chain(&b.ors) {
            visit(th.concl(), &mut |t| {
                let (head, args) = strip_app(t);
                let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_") || self.ext.iter().any(|(_, p)| p == n.as_ref()));
                let var = matches!(head.kind(), Kind::Var(_)) && *t.ty() == Type::bool();
                if (var || spec) && !args.is_empty() && args.iter().all(|a| a.is_closed()) && !apps.contains(&(head.clone(), args.clone())) {
                    apps.push((head.clone(), args));
                }
            });
        }
        let mut found = false;
        for th in &b.alls[from..] {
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
            let mut same: Vec<(Term, Thm)> = vec![];
            for (f, i) in &reads {
                for (g, p) in &patterns {
                    if g != f || p == &x {
                        continue;
                    }
                    let v = match matching(p, i, &x) {
                        Some(Some(v)) => Some(v),
                        _ => solve_add(p, i, &x).or_else(|| {
                            let v = solve_scaled(p, i, &x)?;
                            let at = Thm::inst(&[(x.clone(), v.clone())], &Thm::refl(p).ok()?).ok()?;
                            let at = at.concl().dest_eq()?.0.clone();
                            let eq = arith::prove(&Term::eq(&at, i).ok()?, &[]).ok()?;
                            same.push((v.clone(), eq));
                            Some(v)
                        }),
                    };
                    if let Some(v) = v.filter(|v| !picks.contains(v)) {
                        picks.push(v);
                    }
                }
            }
            for (f, i) in &reads {
                let direct = patterns.iter().any(|(g, p)| g == f && *p == x);
                if *x.ty() == *i.ty() && direct && !picks.contains(i) {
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
                let spec = matches!(head.kind(), Kind::Const(n) if n.starts_with("spec_") || self.ext.iter().any(|(_, p)| p == n.as_ref()));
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
                let eqs: Vec<Thm> = same.iter().filter(|(v, _)| *v == t).map(|(_, e)| e.clone()).collect();
                let got = match eqs.is_empty() {
                    true => got,
                    false => Thm::eq_mp(&Simp::new(&eqs)?.conv(got.concl())?, &got)?,
                };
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

fn replaced(t: &Term, x: &Term, eq: &Thm) -> Res<Thm> {
    if t == x {
        return Ok(eq.clone());
    }
    if !t.has_free(x) {
        return Thm::refl(t);
    }
    match t.kind() {
        Kind::App(f, a) => Thm::comb(&replaced(f, x, eq)?, &replaced(a, x, eq)?),
        Kind::Abs(hint, _) => {
            let arg = t.ty().dest_fun().ok_or("bad abstraction")?.0;
            let v = fresh(hint, arg)?;
            Thm::abs(&v, &replaced(&t.open(&v)?, x, eq)?)
        }
        _ => Thm::refl(t),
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

fn slope(s: &Term, x: &Term) -> Option<(u128, u128)> {
    if s == x {
        return Some((1, 0));
    }
    if let Some(n) = arith::dest_numeral(s) {
        return Some((0, n));
    }
    let (head, args) = strip_app(s);
    let Kind::Const(op) = head.kind() else { return None };
    if args.len() != 2 {
        return None;
    }
    let (a, b) = (slope(&args[0], x)?, slope(&args[1], x)?);
    match op.as_ref() {
        "+" => Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?)),
        "*" if a.0 == 0 => Some((a.1.checked_mul(b.0)?, a.1.checked_mul(b.1)?)),
        "*" if b.0 == 0 => Some((b.1.checked_mul(a.0)?, b.1.checked_mul(a.1)?)),
        _ => None,
    }
}

fn solve_scaled(p: &Term, t: &Term, x: &Term) -> Option<Term> {
    let (mut fixed, mut have) = (vec![], vec![]);
    summands(p, &mut fixed);
    summands(t, &mut have);
    let scale = |s: &Term| slope(s, x).filter(|p| p.0 > 0);
    let at = fixed.iter().position(|s| scale(s).is_some())?;
    let (c, shift) = scale(&fixed.remove(at))?;
    if fixed.iter().any(|s| s.has_free(x)) || !is_num(x.ty()) {
        return None;
    }
    let (mut want, mut got) = (shift, 0u128);
    for s in &fixed {
        match arith::dest_numeral(s) {
            Some(n) => want = want.checked_add(n)?,
            None => {
                let k = have.iter().position(|h| h == s)?;
                have.remove(k);
            }
        }
    }
    for h in &have {
        got = got.checked_add(arith::dest_numeral(h)?)?;
    }
    let left = got.checked_sub(want)?;
    (left % c == 0).then(|| arith::mk_numeral(left / c).ok()).flatten()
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

#[cfg(test)]
mod tests {
    use super::*;

    fn literal(name: &str) -> Res<Thm> {
        let flag = Term::var(name, Type::bool())?;
        let test = Term::var("p", Type::fun(Type::bool(), Type::bool()))?;
        Thm::assume(&Term::app(&test, &flag)?)
    }

    #[test]
    fn conditional_indexes_expose_selected_terms_without_losing_the_full_search() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        script.load("define COND c (a:'a) b = @x. ((c <=> T) ==> x = a) /\\ ((c <=> F) ==> x = b);")?;
        pel_hol::thm::define_type("num", "test_abs", "test_rep", &Thm::refl(&term("T")?)?)?;
        let goal = term("(if p then (x:num) else if q then y else z) = w")?;
        assert!(nested_choice(&goal));
        assert!(!nested_choice(&term("if p then (x:num) else y")?));
        assert!(!conditional(&term("if p then T else F")?));
        assert!(!conditional(&term("!x:num. (if p then x else y) = w")?));
        let vars = |index: &Index, operands, t: &Term| {
            let mut seen = vec![];
            index.visitor(operands)(t, &mut |u| {
                if let Kind::Var(name) = u.kind() {
                    seen.push(name.to_string());
                }
            });
            seen
        };
        let full = Index::default();
        let focused = Index { focused: true, ..Index::default() };
        assert_eq!(vars(&full, false, &goal), ["p", "x", "q", "y", "z", "w"]);
        assert_eq!(vars(&focused, true, &goal), ["p", "x", "q", "w"]);
        assert_eq!(vars(&focused.fresh(), false, &goal), ["p", "w"]);
        let selected = term("if q then (y:num) else z")?;
        assert_eq!(vars(&focused, true, &selected), ["q", "y", "z"]);
        assert_eq!(vars(&focused, false, &term("(y:num)")?), ["y"]);
        Ok(())
    }

    #[test]
    fn branch_index_is_local_and_stable() -> Res<()> {
        let mut base = Branch::default();
        base.lits.push(literal("a")?);
        base.index.extend(&base.lits, &[], &[]);
        let mut left = base.clone();
        let mut right = base.clone();
        left.lits.push(literal("b")?);
        right.lits.push(literal("c")?);
        for branch in [&mut left, &mut right] {
            branch.index.extend(&branch.lits, &[], &[]);
            branch.index.extend(&branch.lits, &[], &[]);
            let mut fresh = Index::default();
            fresh.extend(&branch.lits, &[], &[]);
            assert_eq!(branch.index.literals, 2);
            assert_eq!(branch.index.calls.len(), 2);
            assert!(branch.index.calls == fresh.calls);
        }
        assert_eq!(base.index.calls.len(), 1);
        assert!(left.index.calls != right.index.calls);
        let reset = Branch { rounds: left.rounds, made: left.made, ..Branch::default() };
        assert!(reset.index.calls.is_empty());
        Ok(())
    }
}
