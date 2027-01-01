use crate::derive::*;
use crate::syntax::{is_const, strip_app, term};
use crate::Res;
use pel_hol::term::{Kind, Name, Term, Type};
use pel_hol::thm::Thm;
use std::cell::{Cell, OnceCell};
use std::hash::BuildHasher;
use std::rc::Rc;

#[derive(Default, Clone)]
pub struct Match {
    pub types: Vec<(Name, Type)>,
    pub terms: Vec<(Term, Term)>,
}

impl Match {
    pub fn get(&self, v: &Term) -> Option<&Term> {
        self.terms.iter().find(|(x, _)| x == v).map(|p| &p.1)
    }

    fn bind(&mut self, v: &Term, t: Term) -> bool {
        match self.get(v) {
            Some(old) => *old == t,
            None => {
                self.terms.push((v.clone(), t));
                true
            }
        }
    }

    pub fn instantiate(&self, th: &Thm) -> Res<Thm> {
        if self.types.iter().all(|(n, t)| matches!(t, Type::Var(x) if x == n)) {
            return Thm::inst(&self.terms, th);
        }
        let typed = Thm::inst_type(&self.types, th)?;
        let mut map = Vec::with_capacity(self.terms.len());
        for (v, t) in &self.terms {
            let Kind::Var(n) = v.kind() else { return Err("bad match".into()) };
            map.push((Term::var(n, v.ty().subst(&self.types))?, t.clone()));
        }
        Thm::inst(&map, &typed)
    }
}

thread_local! {
    static MONO: Cell<bool> = const { Cell::new(false) };
}

fn term_tyvars(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(_) => tyvars(t.ty()),
        Kind::App(f, x) => term_tyvars(f) || term_tyvars(x),
        Kind::Abs(_, b) => term_tyvars(b),
        _ => false,
    }
}

fn tyvars(t: &Type) -> bool {
    match t {
        Type::Var(_) => true,
        Type::App(_, args) => args.iter().any(tyvars),
    }
}

pub fn match_term(
    pat: &Term,
    t: &Term,
    vars: &[Term],
    locals: &mut Vec<(Term, Term)>,
    m: &mut Match,
) -> bool {
    let outside = |t: &Term, locals: &[(Term, Term)]| !locals.iter().any(|(_, y)| t.has_free(y));
    if let Kind::Var(_) = pat.kind() {
        if let Some((_, y)) = locals.iter().find(|(x, _)| x == pat) {
            return y == t;
        }
        if vars.contains(pat) {
            return pat.ty().matches(t.ty(), &mut m.types) && outside(t, locals) && m.bind(pat, t.clone());
        }
        return pat == t;
    }
    if !locals.is_empty() {
        let (head, args) = strip_app(pat);
        let found: Option<Vec<Term>> = args
            .iter()
            .map(|a| locals.iter().find(|(x, _)| x == a).map(|p| p.1.clone()))
            .collect();
        if let (true, Some(found)) = (vars.contains(&head), found) {
            let distinct = (0..found.len()).all(|i| !found[..i].contains(&found[i]));
            if distinct && pat.ty().matches(t.ty(), &mut m.types) {
                let lam = found.iter().rev().try_fold(t.clone(), |b, x| match b.kind() {
                    Kind::App(f, y) if y == x && !f.has_free(x) => Ok(f.clone()),
                    _ => Term::abs(x, &b),
                });
                return match lam {
                    Ok(lam) => {
                        head.ty().matches(lam.ty(), &mut m.types)
                            && outside(&lam, locals)
                            && m.bind(&head, lam)
                    }
                    Err(_) => false,
                };
            }
        }
    }
    match (pat.kind(), t.kind()) {
        (Kind::Const(a), Kind::Const(b)) => match MONO.with(|c| c.get()) || !tyvars(pat.ty()) {
            true => pat == t,
            false => a == b && pat.ty().matches(t.ty(), &mut m.types),
        },
        (Kind::App(f, x), Kind::App(g, y)) => {
            match_term(f, g, vars, locals, m) && match_term(x, y, vars, locals, m)
        }
        (Kind::Abs(..), Kind::Abs(..)) => {
            let (Some((a, _)), Some((b, _))) = (pat.ty().dest_fun(), t.ty().dest_fun()) else {
                return false;
            };
            if !a.matches(b, &mut m.types) {
                return false;
            }
            let (Ok(x), Ok(y)) = (fresh("x", a), fresh("y", b)) else { return false };
            let (Ok(p), Ok(q)) = (pat.open(&x), t.open(&y)) else { return false };
            locals.push((x, y));
            let ok = match_term(&p, &q, vars, locals, m);
            locals.pop();
            ok
        }
        _ => false,
    }
}

thread_local! {
    static FUEL: Cell<u32> = const { Cell::new(16_000_000) };
}

pub(crate) enum Hooked {
    Read(Thm),
    Keep,
}

type Reads = fn(&Term) -> Res<Option<Hooked>>;

thread_local! {
    static READS: Cell<Option<Reads>> = const { Cell::new(None) };
}

pub(crate) fn reads(hook: Option<Reads>) -> Option<Reads> {
    READS.replace(hook)
}

pub fn fuel(n: u32) -> u32 {
    FUEL.with(|f| f.replace(n))
}

pub enum Rule {
    Ready(Compiled),
    Delayed(Delayed),
}

enum Guard {
    Apart(Head, Head),
    Apply(Head, Option<(usize, Head)>),
}

pub struct Delayed {
    guard: Guard,
    source: Law,
    start: usize,
    compiled: OnceCell<Res<Vec<Compiled>>>,
}

enum Law {
    Ready(Equation),
    Missing(Rc<Cell<bool>>),
}

pub(crate) struct Deferred {
    left: (String, usize),
    right: (String, usize),
    variables: usize,
    key: u64,
}

enum Interest {
    Original(Thm),
    Needed,
    Missing(Rc<Cell<bool>>),
}

#[derive(Default)]
pub(crate) struct Interests(pel_hol::term::FxMap<u64, Interest>);

thread_local! {
    static INTERESTS: std::cell::RefCell<Interests> = Default::default();
}

impl Interests {
    pub(crate) fn observe(&mut self, law: &Deferred, source: &Thm) {
        self.0
            .entry(law.key)
            .and_modify(|slot| *slot = Interest::Needed)
            .or_insert_with(|| Interest::Original(source.clone()));
    }

    pub(crate) fn hide(&mut self, law: &Deferred, missed: &Rc<Cell<bool>>) {
        self.0.insert(law.key, Interest::Missing(missed.clone()));
    }

    pub(crate) fn enter(self) -> impl Drop {
        struct Restore(Option<Interests>);
        impl Drop for Restore {
            fn drop(&mut self) {
                INTERESTS.set(self.0.take().unwrap_or_default());
            }
        }
        Restore(Some(INTERESTS.replace(self)))
    }

    fn access(th: &Thm, selected: bool) {
        INTERESTS.with_borrow_mut(|active| {
            if active.0.is_empty() {
                return;
            }
            let Some(slot) = active.0.get_mut(&Deferred::key(th)) else {
                return;
            };
            match slot {
                Interest::Original(original)
                    if selected || !std::ptr::eq(original.step(), th.step()) =>
                {
                    *slot = Interest::Needed;
                }
                Interest::Missing(missed) => missed.set(true),
                _ => (),
            }
        });
    }
}

impl Deferred {
    fn key(th: &Thm) -> u64 {
        pel_hol::term::FxBuild::default().hash_one(th.concl())
    }

    pub(crate) fn needed(&self) -> bool {
        INTERESTS.with_borrow(|active| matches!(active.0.get(&self.key), Some(Interest::Needed)))
    }

    pub(crate) fn describe(source: &Thm) -> Option<Self> {
        if source.concl().has_redex() {
            return None;
        }
        let ((a, n), (b, m), variables) = Delayed::apart_heads(source)?;
        Some(Self {
            left: (a.to_string(), n),
            right: (b.to_string(), m),
            variables,
            key: Self::key(source),
        })
    }

    pub(crate) fn bytes(&self) -> usize {
        self.left.0.len() + self.right.0.len()
    }

    fn rule(&self, missed: &Rc<Cell<bool>>) -> Rc<Rule> {
        Rc::new(Rule::Delayed(Delayed {
            guard: Guard::Apart(
                (self.left.0.as_str().into(), self.left.1),
                (self.right.0.as_str().into(), self.right.1),
            ),
            source: Law::Missing(missed.clone()),
            start: reserve_names(self.variables),
            compiled: OnceCell::new(),
        }))
    }
}

fn quantified(mut t: &Term) -> (&Term, usize) {
    let mut count = 0;
    while let Kind::App(q, f) = t.kind() {
        if !is_const(q, "!") {
            break;
        }
        let Kind::Abs(_, b) = f.kind() else { break };
        t = b;
        count += 1;
    }
    (t, count)
}

impl Delayed {
    fn apart_heads(source: &Thm) -> Option<(Head, Head, usize)> {
        let (t, count) = quantified(source.concl());
        if count == 0 {
            return None;
        }
        let negated = dest_unary("~", t)?;
        let (x, y) = negated.dest_eq()?;
        Some((head(x)?, head(y)?, count))
    }

    fn apart(source: &Thm) -> Option<Self> {
        let (left, right, count) = Self::apart_heads(source)?;
        Some(Self {
            guard: Guard::Apart(left, right),
            source: Law::Ready(Equation::new(source.clone())),
            start: reserve_names(count),
            compiled: OnceCell::new(),
        })
    }

    fn application(term: &Term) -> Option<(Guard, usize)> {
        fn mark(t: &Term, variables: &mut [bool]) {
            match t.kind() {
                Kind::Bound(i) if (*i as usize) < variables.len() => variables[*i as usize] = true,
                Kind::App(f, x) => {
                    mark(f, variables);
                    mark(x, variables);
                }
                _ => (),
            }
        }
        let (body, count) = quantified(term);
        if count == 0 {
            return None;
        }
        let (left, right) = body.dest_eq()?;
        let (op, arity) = shape(left);
        let Kind::Const(name) = op.kind() else { return None };
        let mut variables = vec![false; count];
        mark(left, &mut variables);
        if variables.contains(&false) || occurs(op, right) {
            return None;
        }
        let mut at = left;
        let arg = (0..arity).find_map(|n| {
            let Kind::App(f, x) = at.kind() else { return None };
            at = f;
            Some((n, head(x)?))
        });
        Some((Guard::Apply((name.clone(), arity), arg), count))
    }

    fn fits(&self, mut t: &Term) -> bool {
        let Guard::Apply(_, Some((n, expected))) = &self.guard else { return true };
        for _ in 0..*n {
            let Kind::App(f, _) = t.kind() else { return false };
            t = f;
        }
        matches!(t.kind(), Kind::App(_, x) if head(x).as_ref() == Some(expected))
    }

    fn compile(&self) -> Res<Vec<Compiled>> {
        let mut equation = match &self.source {
            Law::Ready(eq) => {
                Interests::access(&eq.source, true);
                eq.clone()
            }
            Law::Missing(missed) => {
                missed.set(true);
                return Err("proof requires complete imports".into());
            }
        };
        let mut vars = Vec::new();
        while let Some(f) = dest_unary("!", &equation.conclusion) {
            let Kind::Abs(hint, _) = f.kind() else { return Err("bad quantified rewrite".into()) };
            let ty = f.ty().dest_fun().ok_or("bad quantified type")?.0;
            let x = Term::var(&numbered(hint, self.start + vars.len() + 1), ty.clone())?;
            let body = f.open(&x)?;
            vars.push(x.clone());
            equation = equation.step(Step::Specialize(x), body);
        }
        let mut out = Vec::new();
        rules_into(equation, vars, vec![], &mut |r| out.push(r))?;
        Ok(out)
    }
}

pub struct Compiled {
    vars: Vec<Term>,
    lhs: Term,
    head: Option<(Name, usize)>,
    equation: Equation,
    conds: Vec<Term>,
    proof: OnceCell<Res<Rewrite>>,
    ordered: bool,
    mono: bool,
    ground: bool,
    args: Vec<Arg>,
    still: bool,
}

#[derive(Clone)]
enum Step {
    Specialize(Term),
    Left,
    Right,
    Undisch,
    Sym,
    Truth,
    False,
    Flip,
}

#[derive(Clone)]
struct Equation {
    source: Thm,
    conclusion: Term,
    steps: Vec<Step>,
}

struct Rewrite {
    open: Thm,
    thm: Thm,
    wants: Vec<Thm>,
}

impl Equation {
    fn new(source: Thm) -> Equation {
        Equation { conclusion: source.concl().clone(), source, steps: vec![] }
    }

    fn step(mut self, op: Step, conclusion: Term) -> Self {
        self.steps.push(op);
        self.conclusion = conclusion;
        self
    }

    fn prove(&self, conds: &[Term]) -> Res<Rewrite> {
        let mut t = self.source.clone();
        for op in &self.steps {
            t = match op {
                Step::Specialize(x) => spec(x, &t)?,
                Step::Left => conjunct1(&t)?,
                Step::Right => conjunct2(&t)?,
                Step::Undisch => undisch(&t)?,
                Step::Sym => sym(&t)?,
                Step::Truth => eqt_intro(&t)?,
                Step::False => eqf_intro(&t)?,
                Step::Flip => {
                    let eq = dest_unary("~", t.concl()).ok_or("expected a negation")?;
                    let (x, y) = eq.dest_eq().ok_or("expected an equation")?;
                    let flipped = Thm::assume(&Term::eq(y, x)?)?;
                    let no = mp(&not_elim(&t)?, &sym(&flipped)?)?;
                    eqf_intro(&not_intro(&disch(flipped.concl(), &no)?)?)?
                }
            };
        }
        if t.concl() != &self.conclusion {
            return Err("rewrite rule differs from its derived equation".into());
        }
        let thm = conds.iter().rev().try_fold(t.clone(), |th, c| disch(c, &th))?;
        let wants = conds.iter().map(Thm::assume).collect::<Res<_>>()?;
        Ok(Rewrite { open: t, thm, wants })
    }
}

enum Arg {
    Any,
    Same(Term),
    Head(Name, usize),
}

impl Arg {
    fn of(t: &Term, vars: &[Term]) -> Arg {
        if plain(t, vars) {
            return Arg::Same(t.clone());
        }
        match shape(t) {
            (h, arity) => match h.kind() {
                Kind::Const(n) => Arg::Head(n.clone(), arity),
                _ => Arg::Any,
            },
        }
    }

    fn fits(&self, t: &Term) -> bool {
        match self {
            Arg::Any => true,
            Arg::Same(p) => p == t,
            Arg::Head(n, k) => match shape(t) {
                (h, arity) => arity == *k && matches!(h.kind(), Kind::Const(m) if m == n),
            },
        }
    }
}

fn settled(t: &Term, vars: &[Term]) -> bool {
    match t.kind() {
        Kind::App(f, x) => {
            let applied = match shape(f).0 {
                h if matches!(h.kind(), Kind::Abs(..)) => false,
                h => !vars.contains(h),
            };
            applied && settled(f, vars) && settled(x, vars)
        }
        Kind::Abs(_, b) => settled(b, vars),
        _ => true,
    }
}

fn plain(t: &Term, vars: &[Term]) -> bool {
    match t.kind() {
        Kind::Var(_) => !vars.contains(t),
        Kind::Const(_) => !tyvars(t.ty()),
        Kind::App(f, x) => plain(f, vars) && plain(x, vars),
        _ => false,
    }
}

impl Compiled {
    fn made(&self, m: &Match, th: &Thm) -> Res<Thm> {
        let th = m.instantiate(th)?;
        match self.still {
            true => Ok(th),
            false => beta_rule(&th),
        }
    }

    fn fits(&self, t: &Term) -> bool {
        let mut t = t;
        self.args.iter().all(|a| match t.kind() {
            Kind::App(f, x) => {
                t = f;
                a.fits(x)
            }
            _ => true,
        })
    }
}

fn abs_tyvars(t: &Term) -> bool {
    match t.kind() {
        Kind::App(f, x) => abs_tyvars(f) || abs_tyvars(x),
        Kind::Abs(_, b) => tyvars(t.ty()) || abs_tyvars(b),
        _ => false,
    }
}

fn schedule(th: Equation, out: &mut Vec<Rc<Rule>>) -> Res<()> {
    if let Some((l, r)) = dest_binary("/\\", &th.conclusion) {
        schedule(th.clone().step(Step::Left, l), out)?;
        return schedule(th.step(Step::Right, r), out);
    }
    if let Some((guard, count)) = Delayed::application(&th.conclusion) {
        out.push(Rc::new(Rule::Delayed(Delayed {
            guard,
            source: Law::Ready(th),
            start: reserve_names(count),
            compiled: OnceCell::new(),
        })));
        Ok(())
    } else {
        rules_into(th, vec![], vec![], &mut |r| out.push(Rc::new(Rule::Ready(r))))
    }
}

fn rules_into(th: Equation, vars: Vec<Term>, conds: Vec<Term>, out: &mut dyn FnMut(Compiled)) -> Res<()> {
    let c = th.conclusion.clone();
    if let Some((x, body)) = open_quant("!", &c) {
        let mut vars = vars;
        vars.push(x.clone());
        return rules_into(th.step(Step::Specialize(x), body), vars, conds, out);
    }
    if let Some((a, b)) = dest_binary("/\\", &c) {
        rules_into(th.clone().step(Step::Left, a), vars.clone(), conds.clone(), out)?;
        return rules_into(th.step(Step::Right, b), vars, conds, out);
    }
    if let Some((a, b)) = dest_binary("==>", &c) {
        let mut conds = conds;
        conds.push(a);
        return rules_into(th.step(Step::Undisch, b), vars, conds, out);
    }
    let usable = |l: &Term, r: &Term| {
        let mut free = vec![];
        l.free_vars(&mut free);
        let covers = |t: &Term| vars.iter().all(|v| !t.has_free(v) || free.contains(v));
        !vars.contains(l) && l != r && covers(r) && conds.iter().all(covers)
    };
    let eq = match c.dest_eq() {
        Some((l, r)) if usable(l, r) && !occurs(l, r) => th.clone(),
        Some((l, r)) if usable(r, l) && !occurs(r, l) => th.clone().step(Step::Sym, Term::eq(r, l)?),
        _ if is_const(&c, "T") => return Ok(()),
        _ => match dest_unary("~", &c) {
            Some(a) => th.clone().step(Step::False, Term::eq(&a, &Term::constant("F", Type::bool())?)?),
            None => th.clone().step(Step::Truth, Term::eq(&c, &Term::constant("T", Type::bool())?)?),
        },
    };
    let (l, r) = eq.conclusion.dest_eq().ok_or("bad rewrite rule")?;
    if !usable(l, r) {
        return Ok(());
    }
    let mut m = Match::default();
    let ordered = match_term(l, r, &vars, &mut vec![], &mut m)
        && m.terms.iter().all(|(_, t)| vars.contains(t));
    if let (Some(a), false) = (dest_unary("~", &c), ordered) {
        if let Some((x, y)) = a.dest_eq() {
            let back = Term::eq(&Term::eq(y, x)?, &Term::constant("F", Type::bool())?)?;
            push_rule(th.step(Step::Flip, back), &vars, &conds, false, out)?;
        }
    }
    push_rule(eq, &vars, &conds, ordered, out)
}

fn push_rule(eq: Equation, vars: &[Term], conds: &[Term], ordered: bool, out: &mut dyn FnMut(Compiled)) -> Res<()> {
    let (lhs, _) = eq.conclusion.dest_eq().ok_or("bad rewrite rule")?;
    let lhs = lhs.clone();
    let head = match shape(&lhs) {
        (h, arity) => match h.kind() {
            Kind::Const(n) => Some((n.clone(), arity)),
            _ => None,
        },
    };
    let mono = !term_tyvars(&lhs);
    let ground = vars.is_empty() && mono && !abs_tyvars(&lhs);
    let still = settled(&eq.conclusion, vars) && conds.iter().all(|c| settled(c, vars));
    let mut args = vec![];
    if head.is_some() {
        let mut at = &lhs;
        while let Kind::App(f, x) = at.kind() {
            args.push(Arg::of(x, vars));
            at = f;
        }
    }
    out(Compiled {
        vars: vars.to_vec(), conds: conds.to_vec(), lhs, head, equation: eq,
        proof: OnceCell::new(), ordered, mono, ground, args, still,
    });
    Ok(())
}

fn shape(t: &Term) -> (&Term, usize) {
    let (mut head, mut arity) = (t, 0);
    while let Kind::App(f, _) = head.kind() {
        head = f;
        arity += 1;
    }
    (head, arity)
}

fn occurs(l: &Term, r: &Term) -> bool {
    l == r
        || match r.kind() {
            Kind::App(f, x) => occurs(l, f) || occurs(l, x),
            Kind::Abs(_, b) => occurs(l, b),
            _ => false,
        }
}

fn size(t: &Term) -> usize {
    match t.kind() {
        Kind::App(f, x) => 1 + size(f) + size(x),
        Kind::Abs(_, b) => 1 + size(b),
        _ => 1,
    }
}

fn smaller(a: &Term, b: &Term) -> bool {
    let key = |t: &Term| (size(t), crate::syntax::show(t));
    key(a) < key(b)
}

thread_local! {
    static PENDING: Cell<u32> = const { Cell::new(0) };
    static CHAIN: std::cell::RefCell<std::collections::HashSet<Term, pel_hol::term::FxBuild>> = Default::default();
}

const SEAL_AFTER: u32 = 1000;
const CYCLE: &str = "simp: the rewrite rules turn ";

type Head = (Name, usize);

fn head(t: &Term) -> Option<Head> {
    let (h, k) = shape(t);
    match h.kind() {
        Kind::Const(n) => Some((n.clone(), k)),
        _ => None,
    }
}

impl Arg {
    fn head(&self) -> Option<Head> {
        match self {
            Self::Any => None,
            Self::Head(name, arity) => Some((name.clone(), *arity)),
            Self::Same(t) => head(t),
        }
    }
}

#[derive(Default)]
struct Branch {
    by: pel_hol::term::FxMap<Head, Vec<usize>>,
    rest: Vec<usize>,
}

#[derive(Default)]
struct Bucket {
    indices: Vec<usize>,
    branch: OnceCell<Box<Branch>>,
}

impl Bucket {
    fn select(&self, all: &[Rc<Rule>], t: &Term) -> (&[usize], &[usize]) {
        if self.indices.len() < 64 {
            return (&self.indices, &[]);
        }
        let Kind::App(_, x) = t.kind() else { return (&self.indices, &[]) };
        let branch = self.branch.get_or_init(|| {
            let mut b = Box::<Branch>::default();
            for &i in &self.indices {
                let key = match all[i].as_ref() {
                    Rule::Ready(rule) => rule.args.first().and_then(Arg::head),
                    Rule::Delayed(_) => None,
                };
                match key {
                    Some(key) => b.by.entry(key).or_default().push(i),
                    None => b.rest.push(i),
                }
            }
            b
        });
        let group = head(x).and_then(|key| branch.by.get(&key));
        (group.map_or(&[], Vec::as_slice), &branch.rest)
    }
}

pub(crate) struct RuleSet {
    all: Vec<Rc<Rule>>,
    suffix: Option<Rc<RuleSet>>,
    by: pel_hol::term::FxMap<Head, Bucket>,
    free: Vec<usize>,
    pairs: pel_hol::term::FxMap<(Head, Head), Vec<usize>>,
    ground: std::collections::HashMap<Term, Vec<usize>, pel_hol::term::FxBuild>,
}

impl RuleSet {
    fn matches(&self, rules: &[Rc<Rule>]) -> bool {
        self.all.len() == rules.len() && (self.all.as_ptr() == rules.as_ptr()
            || self.all.iter().zip(rules).all(|(a, b)| Rc::ptr_eq(a, b)))
    }

    fn new(all: Vec<Rc<Rule>>, suffix: Option<Rc<RuleSet>>) -> RuleSet {
        let mut by: pel_hol::term::FxMap<Head, Bucket> = Default::default();
        let mut free = vec![];
        let mut ground: std::collections::HashMap<Term, Vec<usize>, pel_hol::term::FxBuild> = Default::default();
        let mut pairs: pel_hol::term::FxMap<(Head, Head), Vec<usize>> = Default::default();
        for (i, rule) in all.iter().enumerate() {
            let rule = match rule.as_ref() {
                Rule::Ready(rule) => rule,
                Rule::Delayed(law) => {
                    match &law.guard {
                        Guard::Apart(left, right) => {
                            pairs.entry((left.clone(), right.clone())).or_default().push(i);
                            if left != right {
                                pairs.entry((right.clone(), left.clone())).or_default().push(i);
                            }
                        }
                        Guard::Apply(key, _) => by.entry(key.clone()).or_default().indices.push(i),
                    }
                    continue;
                }
            };
            if rule.ground {
                ground.entry(rule.lhs.clone()).or_default().push(i);
                continue;
            }
            match &rule.head {
                Some(key) => by.entry(key.clone()).or_default().indices.push(i),
                None => free.push(i),
            }
        }
        RuleSet { all, by, free, pairs, ground, suffix }
    }
}

type Known<K> = std::cell::RefCell<std::collections::HashMap<K, Vec<Rc<Rule>>, pel_hol::term::FxBuild>>;

thread_local! {
    static MADE: Known<Term> = Default::default();
    static HELD: Known<(Term, Rc<[Term]>)> = Default::default();
}

type Memo = Rc<std::cell::RefCell<pel_hol::term::FxMap<Term, Option<Thm>>>>;

struct Prepared {
    inputs: Option<Vec<Thm>>,
    base: Rc<RuleSet>,
    plain: Memo,
    congruent: Option<(Rc<Thm>, Memo)>,
}

thread_local! {
    static PREPARED: std::cell::RefCell<Vec<Prepared>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn clear_prepared() {
    PREPARED.with(|bank| bank.borrow_mut().clear());
}

fn memo(m: &mut Memo) -> Memo {
    if m.borrow().len() > 4096 {
        *m = Default::default();
    }
    m.clone()
}

fn reuse(thms: &[Thm], rest: &[Rc<Rule>]) -> Option<(Rc<RuleSet>, Memo)> {
    if rest.is_empty() || thms.len() > 2048 {
        return None;
    }
    PREPARED.with_borrow_mut(|bank| {
        let index = bank.iter().rposition(|p| {
            let Some(prev) = &p.inputs else { return false };
            prev.len() == thms.len()
                && prev.iter().zip(thms).all(|(a,b)| {
                    std::ptr::eq(a.step(), b.step()) || a.concl() == b.concl() && a.hyps() == b.hyps()
                })
                && p.base.suffix.as_ref().is_some_and(|s| s.matches(rest))
        })?;
        let mut entry = bank.remove(index);
        let result = (entry.base.clone(), memo(&mut entry.plain));
        bank.push(entry);
        crate::stats::count("reused simplifier inputs");
        Some(result)
    })
}

fn prepared(all: Vec<Rc<Rule>>, thms: &[Thm], suffix: Option<Rc<RuleSet>>) -> (Rc<RuleSet>, Memo) {
    if all.len() + suffix.as_ref().map_or(0, |s| s.all.len()) < 4 {
        return (Rc::new(RuleSet::new(all, suffix)), Default::default());
    }
    PREPARED.with(|bank| {
        let mut bank = bank.borrow_mut();
        let found = bank.iter().rposition(|p| {
            p.base.matches(&all) && match (&p.base.suffix, &suffix) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b) || a.matches(&b.all),
                _ => false,
            }
        });
        let mut entry = if let Some(index) = found {
            crate::stats::count("reuse rules");
            bank.remove(index)
        } else {
            crate::stats::count("index rules");
            if bank.len() == 16 {
                bank.remove(0);
            }
            Prepared {
                inputs: None,
                base: Rc::new(RuleSet::new(all, suffix)),
                plain: Default::default(),
                congruent: None,
            }
        };
        if entry.base.suffix.is_some() && thms.len() <= 2048 {
            entry.inputs = Some(thms.to_vec());
        }
        let map = memo(&mut entry.plain);
        let base = entry.base.clone();
        bank.push(entry);
        (base, map)
    })
}

fn congruent(base: &Rc<RuleSet>, rule: &Rc<Thm>) -> Memo {
    PREPARED.with(|bank| {
        let mut bank = bank.borrow_mut();
        let Some(p) = bank.iter_mut().rev().find(|p| Rc::ptr_eq(&p.base, base)) else {
            return Default::default();
        };
        if let Some((old, map)) = &mut p.congruent {
            if old.concl() == rule.concl() && old.hyps() == rule.hyps() {
                return memo(map);
            }
        }
        let map = Memo::default();
        p.congruent = Some((rule.clone(), map.clone()));
        map
    })
}

pub fn forget() {
    clear_prepared();
    MADE.with(|m| *m.borrow_mut() = Default::default());
    HELD.with(|m| *m.borrow_mut() = Default::default());
}

pub struct Simp {
    base: Rc<RuleSet>,
    rules: Vec<Rc<Compiled>>,
    cong: Option<Rc<Thm>>,
    depth: u32,
    seal_after: u32,
    fuel: Rc<Cell<u32>>,
    memo: Memo,
}

impl Simp {
    pub fn cycle(error: &str) -> bool {
        error.starts_with(CYCLE)
    }

    pub fn new(thms: &[Thm]) -> Res<Simp> {
        Simp::over(thms, &[])
    }

    pub fn rules(thms: &[Thm]) -> Res<Vec<Rc<Rule>>> {
        Self::compile(thms, false)
    }

    fn compile(thms: &[Thm], prepared: bool) -> Res<Vec<Rc<Rule>>> {
        let mut all = vec![];
        for t in thms {
            if !t.hyps().is_empty() {
                let key = t.statement();
                if HELD.with_borrow(|m| m.get(&key).map(|known| all.extend_from_slice(known)).is_some()) {
                    continue;
                }
                let mut own = vec![];
                rules_into(Equation::new(beta_rule(t)?), vec![], vec![], &mut |r| own.push(Rc::new(Rule::Ready(r))))?;
                all.extend_from_slice(&own);
                HELD.with_borrow_mut(|m| {
                    if m.len() > 20_000 {
                        m.clear();
                    }
                    m.insert(key, own);
                });
                continue;
            }
            Interests::access(t, false);
            if MADE.with_borrow(|m| m.get(t.concl()).map(|known| all.extend_from_slice(known)).is_some()) {
                continue;
            }
            let mut own = vec![];
            let normal = beta_rule(t)?;
            match Delayed::apart(&normal) {
                Some(pair) => own.push(Rc::new(Rule::Delayed(pair))),
                None if prepared => schedule(Equation::new(normal), &mut own)?,
                None => rules_into(Equation::new(normal), vec![], vec![], &mut |r| own.push(Rc::new(Rule::Ready(r))))?,
            }
            all.extend_from_slice(&own);
            MADE.with_borrow_mut(|m| m.insert(t.concl().clone(), own));
        }
        Ok(all)
    }

    pub(crate) fn defaults(
        mut thms: &[Thm],
        deferred: &[(usize, std::sync::Arc<Deferred>)],
        missed: &Rc<Cell<bool>>,
        prepared: bool,
    ) -> Res<Rc<RuleSet>> {
        if deferred.is_empty() {
            return Ok(Rc::new(RuleSet::new(Self::compile(thms, prepared)?, None)));
        }
        let mut all = Vec::with_capacity(thms.len() + deferred.len());
        for (older, law) in deferred.iter().rev() {
            let (next, tail) = thms.split_at(thms.len() - older);
            if !next.is_empty() {
                all.extend(Self::compile(next, prepared)?);
            }
            all.push(law.rule(missed));
            thms = tail;
        }
        all.extend(Self::compile(thms, prepared)?);
        Ok(Rc::new(RuleSet::new(all, None)))
    }

    pub(crate) fn based(thms: &[Thm], suffix: &Rc<RuleSet>) -> Res<Simp> {
        Self::build(thms, Some(suffix))
    }

    pub fn over(thms: &[Thm], rest: &[Rc<Rule>]) -> Res<Simp> {
        let suffix = (!rest.is_empty()).then(|| Rc::new(RuleSet::new(rest.to_vec(), None)));
        Self::build(thms, suffix.as_ref())
    }

    fn build(thms: &[Thm], suffix: Option<&Rc<RuleSet>>) -> Res<Simp> {
        let (base, memo) = match suffix.and_then(|s| reuse(thms, &s.all)) {
            Some(pair) => pair,
            None => prepared(Simp::rules(thms)?, thms, suffix.cloned()),
        };
        Ok(Simp { base, rules: vec![], cong: None, depth: 3, seal_after: SEAL_AFTER, fuel: Rc::new(Cell::new(FUEL.with(|f| f.get()))), memo })
    }

    pub(crate) fn restart(&mut self) -> Simp {
        Simp {
            base: self.base.clone(),
            rules: self.rules.clone(),
            cong: self.cong.clone(),
            depth: self.depth,
            seal_after: self.seal_after,
            fuel: Rc::new(Cell::new(FUEL.with(|f| f.get()))),
            memo: memo(&mut self.memo),
        }
    }

    pub fn for_image(mut self) -> Simp {
        self.memo = Default::default();
        self.seal_after = 32_768;
        self
    }

    pub fn with_cong(mut self, cong: Thm) -> Simp {
        let rule = Rc::new(cong);
        self.memo = if self.rules.is_empty() && self.seal_after == SEAL_AFTER {
            congruent(&self.base, &rule)
        } else {
            Default::default()
        };
        self.cong = Some(rule);
        self
    }

    pub fn add(&mut self, th: &Thm) -> Res<()> {
        if let Some(private) = Rc::get_mut(&mut self.memo) {
            private.get_mut().clear();
        } else {
            self.memo = Default::default();
        }
        rules_into(Equation::new(beta_rule(th)?), vec![], vec![], &mut |r| self.rules.push(Rc::new(r)))
    }

    fn child(&self) -> Simp {
        Simp {
            base: self.base.clone(),
            rules: self.rules.clone(),
            cong: self.cong.clone(),
            depth: self.depth,
            seal_after: self.seal_after,
            fuel: self.fuel.clone(),
            memo: Default::default(),
        }
    }

    pub fn conv(&self, t: &Term) -> Res<Thm> {
        match self.norm(t)? {
            Some(th) => Ok(th),
            None => Thm::refl(t),
        }
    }

    fn then(&self, first: Option<Thm>, t: &Term) -> Res<Option<Thm>> {
        let Some(first) = first else { return Ok(None) };
        let next = rhs(&first)?;
        if next == *t {
            return Ok(None);
        }
        Ok(Some(match self.norm(&next)? {
            Some(rest) => Thm::trans(&first, &rest)?,
            None => first,
        }))
    }

    fn norm(&self, t: &Term) -> Res<Option<Thm>> {
        if let Some(done) = self.memo.borrow().get(t) {
            return Ok(done.clone());
        }
        let th = self.fresh_norm(t)?;
        self.memo.borrow_mut().insert(t.clone(), th.clone());
        Ok(th)
    }

    fn fresh_norm(&self, t: &Term) -> Res<Option<Thm>> {
        if !CHAIN.with(|c| c.borrow_mut().insert(t.clone())) {
            let shown: String = crate::syntax::show(t).chars().take(200).collect();
            return Err(format!("{CYCLE}{shown} back into a term that holds it (a hypothesis or a [simp] rule rewrites in a circle)"));
        }
        let th = self.fresh_reduce(t);
        CHAIN.with(|c| c.borrow_mut().remove(t));
        th
    }

    fn fresh_reduce(&self, t: &Term) -> Res<Option<Thm>> {
        let start = PENDING.get();
        PENDING.set(start + 1);
        let th = self.reduce(t)?;
        if th.is_none() {
            PENDING.set(start);
            return Ok(None);
        }
        if PENDING.get() - start <= self.seal_after {
            return Ok(th);
        }
        PENDING.set(start);
        th.map(|th| pel_hol::trace::seal(&th)).transpose()
    }

    fn reduce(&self, t: &Term) -> Res<Option<Thm>> {
        if crate::arith::ready() && crate::arith::dest_numeral(t).is_some_and(|n| n > 0) {
            return Ok(None);
        }
        if self.fuel.get() == 0 {
            return Err("simp ran out of fuel (the rules may loop)".into());
        }
        self.fuel.set(self.fuel.get() - 1);
        if let Some(hook) = READS.get() {
            match hook(t)? {
                Some(Hooked::Read(th)) if rhs(&th)? != *t => {
                    let next = rhs(&th)?;
                    return Ok(Some(match self.norm(&next)? {
                        Some(rest) => Thm::trans(&th, &rest)?,
                        None => th,
                    }));
                }
                Some(Hooked::Keep) => return self.inside(t),
                _ => {}
            }
        }
        if let Some(th) = self.branch(t)? {
            return Ok(Some(th));
        }
        let sub = self.inside(t)?;
        let now = match &sub {
            Some(th) => rhs(th)?,
            None => t.clone(),
        };
        let top = self.top(&now)?;
        let rest = self.then(top, &now)?;
        Ok(match (sub, rest) {
            (Some(a), Some(b)) => Some(Thm::trans(&a, &b)?),
            (a, b) => a.or(b),
        })
    }

    fn branch(&self, t: &Term) -> Res<Option<Thm>> {
        let Kind::App(left, no) = t.kind() else { return Ok(None) };
        let Kind::App(if_part, yes) = left.kind() else { return Ok(None) };
        let Kind::App(head, test) = if_part.kind() else { return Ok(None) };
        if !is_const(head, "COND") {
            return Ok(None);
        }
        let Some(cond) = self.norm(test)? else { return Ok(None) };
        let value = rhs(&cond)?;
        if !is_const(&value, "T") && !is_const(&value, "F") {
            return Ok(None);
        }
        let chosen = ap_thm(&ap_thm(&ap_term(head, &cond)?, yes)?, no)?;
        let now = rhs(&chosen)?;
        let Some(top) = self.top(&now)? else { return Ok(None) };
        let th = Thm::trans(&chosen, &top)?;
        let next = rhs(&top)?;
        Ok(Some(match self.norm(&next)? {
            Some(rest) => Thm::trans(&th, &rest)?,
            None => th,
        }))
    }

    fn inside(&self, t: &Term) -> Res<Option<Thm>> {
        if let (Some(cong), Some((a, b))) = (&self.cong, dest_binary("==>", t)) {
            let left = self.conv(&a)?;
            let new = rhs(&left)?;
            let mut inner = self.child();
            if !is_const(&new, "F") && !is_const(&new, "T") {
                for th in conjuncts(&Thm::assume(&new)?)? {
                    inner.add(&th)?;
                }
            }
            let right = disch(&new, &inner.conv(&b)?)?;
            let (_, out) = dest_binary("==>", right.concl()).ok_or("cong")?;
            let out = out.dest_eq().ok_or("cong")?.1.clone();
            let map = [
                (bvar("p")?, a),
                (bvar("p'")?, new),
                (bvar("q")?, b),
                (bvar("q'")?, out),
            ];
            let th = mp(&mp(&Thm::inst(&map, cong)?, &left)?, &right)?;
            return Ok((rhs(&th)? != *t).then_some(th));
        }
        Ok(match t.kind() {
            Kind::App(f, x) => match (self.norm(f)?, self.argument(f, x)?) {
                (None, None) => None,
                (Some(a), None) => Some(ap_thm(&a, x)?),
                (None, Some(b)) => Some(ap_term(f, &b)?),
                (Some(a), Some(b)) => Some(Thm::comb(&a, &b)?),
            },
            Kind::Abs(hint, _) => {
                let x = fresh(hint, t.ty().dest_fun().ok_or("bad abstraction")?.0)?;
                match self.norm(&t.open(&x)?)? {
                    Some(th) => Some(Thm::abs(&x, &th)?),
                    None => None,
                }
            }
            _ => None,
        })
    }

    fn argument(&self, f: &Term, x: &Term) -> Res<Option<Thm>> {
        let binder = ["!", "?", "@"].iter().any(|q| is_const(f, q));
        match (binder, x.kind()) {
            (true, Kind::Abs(..)) => self.inside(x),
            _ => self.norm(x),
        }
    }

    fn top(&self, t: &Term) -> Res<Option<Thm>> {
        if let Kind::App(f, _) = t.kind() {
            if let Kind::Abs(..) = f.kind() {
                return Ok(Some(Thm::beta(t)?));
            }
        }
        if let Some(th) = crate::arith::eval(t)? {
            return Ok(Some(th));
        }
        if let Kind::Abs(_, body) = t.kind() {
            if let Kind::App(f, x) = body.kind() {
                if f.is_closed() && matches!(x.kind(), Kind::Bound(0)) {
                    return Ok(Some(eta(f)?));
                }
            }
        }
        let (head, arity) = shape(t);
        let name = if let Kind::Const(n) = head.kind() { Some(n) } else { None };
        for index in std::iter::once(self.base.as_ref()).chain(self.base.suffix.as_deref()) {
            if index.all.is_empty() {
                continue;
            }
            let (keyed, rest): (&[usize], &[usize]) = match name.and_then(|n| index.by.get(&(n.clone(), arity))) {
                Some(bucket) => bucket.select(&index.all, t),
                None => (&[], &[]),
            };
            let exact: &[usize] = match index.ground.is_empty() {
                true => &[],
                false => index.ground.get(t).map_or(&[], |v| v.as_slice()),
            };
            let paired: &[usize] = if index.pairs.is_empty() {
                &[]
            } else {
                t.dest_eq().and_then(|(x, y)| index.pairs.get(&(self::head(x)?, self::head(y)?))).map_or(&[], Vec::as_slice)
            };
            let mut lists = [keyed, rest, &index.free, exact, paired];
            while let Some(l) = lists.iter_mut().filter(|l| !l.is_empty()).min_by_key(|l| l[0]) {
                let k = l[0];
                *l = &l[1..];
                match index.all[k].as_ref() {
                    Rule::Ready(rule) => {
                        if let Some(th) = self.rewrite(rule, t)? {
                            return Ok(Some(th));
                        }
                    }
                    Rule::Delayed(law) => {
                        if !law.fits(t) {
                            continue;
                        }
                        let rules = law.compiled.get_or_init(|| law.compile()).as_ref().map_err(Clone::clone)?;
                        for rule in rules {
                            if let Some(th) = self.rewrite(rule, t)? {
                                return Ok(Some(th));
                            }
                        }
                    }
                }
            }
        }
        for rule in &self.rules {
            if rule.head.as_ref().is_some_and(|(n, k)| name != Some(n) || *k != arity) {
                continue;
            }
            if let Some(th) = self.rewrite(rule, t)? {
                return Ok(Some(th));
            }
        }
        Ok(None)
    }

    fn rewrite(&self, rule: &Compiled, t: &Term) -> Res<Option<Thm>> {
        if rule.ground && rule.lhs != *t || !rule.fits(t) {
            return Ok(None);
        }
        let mut m = Match::default();
        let was = MONO.with(|c| c.replace(rule.mono));
        let hit = match_term(&rule.lhs, t, &rule.vars, &mut vec![], &mut m);
        MONO.with(|c| c.set(was));
        if !hit {
            return Ok(None);
        }
        let poly = m.types.iter().any(|(n, t)| !matches!(t, Type::Var(x) if x == n));
        if !rule.conds.is_empty() && self.depth == 0 {
            return Ok(None);
        }
        let proof = rule.proof.get_or_init(|| rule.equation.prove(&rule.conds)).as_ref().map_err(Clone::clone)?;
        if poly && !proof.thm.hyps().is_empty() {
            return Ok(None);
        }
        let mut th = rule.made(&m, &proof.open)?;
        match th.concl().dest_eq() {
            Some((l, r)) if l == t && l != r && (!rule.ordered || smaller(r, l)) => {}
            _ => return Ok(None),
        }
        for w in &proof.wants {
            let c = m.instantiate(w)?.concl().clone();
            let inner = Simp { depth: self.depth - 1, ..self.child() };
            let solved = aside(|| inner.conv(&c))?;
            if !is_const(&rhs(&solved)?, "T") {
                return Ok(None);
            }
            th = prove_hyp(&eqt_elim(&solved)?, &th)?;
        }
        Ok(Some(th))
    }
}

fn iff(a: Thm, b: Thm) -> Res<Thm> {
    Thm::deduct(&a, &b)
}

pub fn basic_rules() -> Res<Vec<Thm>> {
    let p = bvar("p")?;
    let (t, f) = (term("T")?, term("F")?);
    let prop = |s: &str| crate::syntax::term_in(s, &[], Some(&Type::bool()));
    let asm = |s: &str| Thm::assume(&prop(s)?);
    let hp = Thm::assume(&p)?;
    let false_gives = |s: &str| contr(&prop(s)?, &asm("F")?);
    let mut out = vec![
        iff(conj(&truth()?, &hp)?, conjunct2(&asm("T /\\ p")?)?)?,
        iff(false_gives("F /\\ p")?, conjunct1(&asm("F /\\ p")?)?)?,
        iff(conj(&hp, &truth()?)?, conjunct1(&asm("p /\\ T")?)?)?,
        iff(false_gives("p /\\ F")?, conjunct2(&asm("p /\\ F")?)?)?,
        eqt_intro(&disj1(&truth()?, &p)?)?,
        eqt_intro(&disj2(&p, &truth()?)?)?,
        iff(disj2(&f, &hp)?, disj_cases(&asm("F \\/ p")?, &false_gives("p")?, &hp)?)?,
        iff(disj1(&hp, &f)?, disj_cases(&asm("p \\/ F")?, &hp, &false_gives("p")?)?)?,
        iff(disch(&t, &hp)?, mp(&asm("T ==> p")?, &truth()?)?)?,
        eqt_intro(&disch(&f, &false_gives("p")?)?)?,
        eqt_intro(&disch(&p, &truth()?)?)?,
        iff(
            false_gives("~T")?,
            mp(&not_elim(&asm("~T")?)?, &truth()?)?,
        )?,
        eqt_intro(&not_intro(&disch(&f, &asm("F")?)?)?)?,
        iff(sym(&eqt_intro(&hp)?)?, eqt_elim(&sym(&asm("T <=> p")?)?)?)?,
        iff(eqt_intro(&hp)?, eqt_elim(&asm("p <=> T")?)?)?,
    ];
    let no = asm("~p")?;
    let from_f = Thm::eq_mp(&sym(&asm("F <=> p")?)?, &hp)?;
    out.push(iff(sym(&eqf_intro(&no)?)?, not_intro(&disch(&p, &from_f)?)?)?);
    let from_f = Thm::eq_mp(&asm("p <=> F")?, &hp)?;
    out.push(iff(eqf_intro(&no)?, not_intro(&disch(&p, &from_f)?)?)?);
    out.push(eqt_intro(&Thm::refl(&term("(x:'a)")?)?)?);
    out.iter().map(gen_free).collect()
}

pub fn taut(t: &Term) -> Res<Thm> {
    let s = Simp::new(&basic_rules()?)?;
    taut_with(&s, t)
}

fn taut_with(s: &Simp, t: &Term) -> Res<Thm> {
    s.fuel.set(4_000_000);
    let mut free = vec![];
    t.free_vars(&mut free);
    let Some(p) = free.into_iter().find(|v| *v.ty() == Type::bool()) else {
        let th = s.conv(t)?;
        return match is_const(&rhs(&th)?, "T") {
            true => eqt_elim(&th),
            false => Err(format!("not a tautology: {}", crate::syntax::show(t))),
        };
    };
    let f = Term::abs(&p, t)?;
    let side = |value: &str| -> Res<Thm> {
        let value = term(value)?;
        let proved = taut_with(s, &f.open(&value)?)?;
        let eq = Thm::assume(&Term::eq(&p, &value)?)?;
        let moved = ap_term(&f, &eq)?;
        let (l, r) = moved.concl().dest_eq().ok_or("taut")?;
        let (l, r) = (Thm::beta(l)?, Thm::beta(r)?);
        let whole = Thm::trans(&Thm::trans(&sym(&l)?, &moved)?, &r)?;
        Thm::eq_mp(&sym(&whole)?, &proved)
    };
    disj_cases(&bool_cases(&p)?, &side("T")?, &side("F")?)
}

fn aside<T>(f: impl FnOnce() -> T) -> T {
    let saved = CHAIN.with(|c| std::mem::take(&mut *c.borrow_mut()));
    let out = f();
    CHAIN.with(|c| *c.borrow_mut() = saved);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assumed(text: &str) -> Thm {
        Thm::assume(&term(text).unwrap()).unwrap()
    }

    #[test]
    fn inequalities_open_only_for_the_selected_heads_in_both_orders() -> Res<()> {
        let source = gen_free(&taut(&term("~((p /\\ ~p) = (q \\/ ~q))")?)?)?;
        let before = counter();
        let rules = Simp::rules(std::slice::from_ref(&source))?;
        assert_eq!(counter(), before + 2);
        let [rule] = rules.as_slice() else { panic!() };
        let Rule::Delayed(pair) = rule.as_ref() else { panic!() };
        let s = Simp::over(&[], &rules)?;
        let other = term("(T /\\ ~T) = (T /\\ ~F)")?;
        assert_eq!(rhs(&s.conv(&other)?)?, other);
        assert!(pair.compiled.get().is_none());
        for text in ["(T /\\ ~T) = (F \\/ ~F)", "(F \\/ ~F) = (T /\\ ~T)"] {
            let input = term(text)?;
            let result = s.conv(&input)?;
            assert_eq!(rhs(&result)?, term("F")?);
            assert!(result.hyps().is_empty());
            let mut eager = Simp::new(&[])?;
            eager.add(&source)?;
            assert_eq!(eager.conv(&input)?.statement(), result.statement());
        }
        let opened = pair.compiled.get().unwrap().as_ref().unwrap();
        assert_eq!(opened.len(), 2);
        assert!(opened.iter().all(|r| r.proof.get().is_some()));
        let local = Thm::assume(&term("((T /\\ ~T) = (F \\/ ~F)) = T")?)?;
        let prior = Simp::over(&[local.clone()], &rules)?.conv(&term("(T /\\ ~T) = (F \\/ ~F)")?)?;
        assert_eq!(prior.hyps(), &[local.concl().clone()]);
        assert_eq!(rhs(&prior)?, term("T")?);
        assert!(Delayed::apart(&assumed("!p. ~(p = F)")).is_none());
        assert!(Delayed::apart(&assumed("!p. p = T")).is_none());
        Ok(())
    }

    #[test]
    fn quantified_equations_open_only_at_their_heads_and_keep_rule_order() -> Res<()> {
        let left = gen_free(&taut(&term("(p /\\ T) = p")?)?)?;
        let right = gen_free(&taut(&term("(q \\/ F) = q")?)?)?;
        let both = conj(&left, &right)?;
        let before = counter();
        let rules = Simp::compile(std::slice::from_ref(&both), true)?;
        assert_eq!(counter(), before + 2);
        let opened = || rules.iter().map(|r| match r.as_ref() {
            Rule::Delayed(law) => law.compiled.get().is_some(),
            Rule::Ready(_) => panic!(),
        }).collect::<Vec<_>>();
        let s = Simp::over(&[], &rules)?;
        assert_eq!(opened(), [false, false]);
        let a = term("F /\\ T")?;
        let b = term("T \\/ F")?;
        let unmatched = term("F /\\ F")?;
        assert_eq!(rhs(&s.conv(&unmatched)?)?, unmatched);
        assert_eq!(opened(), [false, false]);
        let prior = assumed("(F /\\ T) = T");
        let first = Simp::over(std::slice::from_ref(&prior), &rules)?.conv(&a)?;
        assert_eq!(first.hyps(), &[prior.concl().clone()]);
        assert_eq!(opened(), [false, false]);
        let second = s.conv(&b)?;
        assert_eq!(opened(), [false, true]);
        let first = s.conv(&a)?;
        assert_eq!(opened(), [true, true]);
        let mut eager = Simp::new(&[])?;
        eager.add(&both)?;
        assert_eq!(eager.conv(&a)?.statement(), first.statement());
        assert_eq!(eager.conv(&b)?.statement(), second.statement());
        Ok(())
    }

    #[test]
    fn equations_that_might_reverse_or_repeat_their_head_stay_eager() -> Res<()> {
        for text in [
            "!p q. (p /\\ T) = q",
            "!p q. (p /\\ q) = (q /\\ p)",
            "!p. p = (p \\/ F)",
            "!q. (!p. p ==> q) = q",
        ] {
            assert!(Delayed::application(&term(text)?).is_none(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn deferred_inequalities_guard_both_orders_and_keep_rule_priority() -> Res<()> {
        let source = gen_free(&taut(&term("~((p /\\ ~p) = (q \\/ ~q))")?)?)?;
        let law = std::sync::Arc::new(Deferred::describe(&source).unwrap());
        let prior = assumed("((T /\\ ~T) = (F \\/ ~F)) = T");
        let input = term("(T /\\ ~T) = (F \\/ ~F)")?;
        let other = term("(T /\\ ~T) = (T /\\ ~F)")?;
        let missed = Rc::new(Cell::new(false));
        let first = Simp::defaults(std::slice::from_ref(&prior), &[(0, law.clone())], &missed, true)?;
        let fast = Simp::based(&[], &first)?;
        assert_eq!(rhs(&fast.conv(&other)?)?, other);
        assert_eq!(rhs(&fast.conv(&input)?)?, term("T")?);
        assert!(!missed.get());
        for input in [input, term("(F \\/ ~F) = (T /\\ ~T)")?] {
            let missed = Rc::new(Cell::new(false));
            let guarded =
                Simp::defaults(std::slice::from_ref(&prior), &[(1, law.clone())], &missed, true)?;
            let fast = Simp::based(&[], &guarded)?;
            assert!(fast.conv(&input).is_err());
            assert!(missed.get());
        }
        Ok(())
    }

    #[test]
    fn restarted_runs_share_only_the_initial_memo_and_immutable_rules() -> Res<()> {
        let mut saved = Simp::new(&[assumed("!p. (p /\\ T) = p")])?;
        let mut first = saved.restart();
        let second = saved.restart();
        assert!(Rc::ptr_eq(&first.base, &second.base));
        assert!(Rc::ptr_eq(&first.memo, &second.memo));
        assert!(!Rc::ptr_eq(&first.fuel, &second.fuel));
        first.fuel.set(0);
        let input = term("F /\\ T")?;
        assert!(first.conv(&input).is_err());
        assert_eq!(rhs(&second.conv(&input)?)?, term("F")?);
        first.add(&assumed("F = T"))?;
        assert!(!Rc::ptr_eq(&first.memo, &second.memo));
        assert_eq!(rhs(&saved.restart().conv(&input)?)?, term("F")?);
        Ok(())
    }

    #[test]
    fn derives_only_selected_equations() {
        let rules = Simp::rules(&[assumed("!p. ((p /\\ T) = p) /\\ ((p \\/ F) = p)")]).unwrap();
        assert_eq!(rules.len(), 2);
        let simp = Simp::over(&[], &rules).unwrap();
        let rules = rules.iter().map(|r| match r.as_ref() {
            Rule::Ready(rule) => rule,
            Rule::Delayed(_) => panic!(),
        }).collect::<Vec<_>>();
        assert!(rules.iter().all(|r| r.proof.get().is_none()));
        let eq = simp.conv(&term("F /\\ T").unwrap()).unwrap();
        assert_eq!(rhs(&eq).unwrap(), term("F").unwrap());
        assert!(matches!(rules[0].proof.get(), Some(Ok(_))));
        assert!(rules[1].proof.get().is_none());
        let eq = simp.conv(&term("T \\/ F").unwrap()).unwrap();
        assert_eq!(rhs(&eq).unwrap(), term("T").unwrap());
        assert!(matches!(rules[1].proof.get(), Some(Ok(_))));
    }

    #[test]
    fn prepared_inputs_match_the_whole_ordered_prefix_and_base() {
        clear_prepared();
        let source = ["!p. (p /\\ T) = p", "!p. (p \\/ F) = p", "!p. (T /\\ p) = p", "!p. (F \\/ p) = p"];
        let facts = source.map(assumed);
        let rest = Simp::rules(&facts[2..]).unwrap();
        let simp = Simp::over(&facts[..2], &rest).unwrap();
        let equal = source.map(assumed);
        assert!(Rc::ptr_eq(&reuse(&equal[..2], &rest).unwrap().1, &simp.memo));
        let mut reordered = equal;
        reordered.swap(0, 1);
        assert!(reuse(&reordered[..2], &rest).is_none());
        let mut moved = rest.clone();
        moved.swap(0, 1);
        assert!(reuse(&facts[..2], &moved).is_none());
        assert!(reuse(&facts[..1], &rest).is_none());
        assert!(reuse(&facts[..2], &rest[..1]).is_none());
        assert!(reuse(&facts[..2], &[]).is_none());
        clear_prepared();
        assert!(reuse(&facts[..2], &rest).is_none());
    }

    #[test]
    fn sharing_tracks_assumptions_rule_order_and_local_extensions() {
        let facts = [
            assumed("!p. (p /\\ T) = p"),
            assumed("!p. (p \\/ F) = p"),
            assumed("!p. (T /\\ p) = p"),
            assumed("!p. (F \\/ p) = p"),
        ];
        let t = term("F /\\ T").unwrap();
        let mut a = Simp::new(&facts).unwrap();
        let expected = a.conv(&t).unwrap();
        let b = Simp::new(&facts).unwrap();
        let got = b.conv(&t).unwrap();
        assert_eq!(got.statement(), expected.statement());
        assert_eq!(got.hyps(), &[facts[0].concl().clone()]);
        assert!(Rc::ptr_eq(&a.memo, &b.memo));
        let mut reordered = facts.clone();
        reordered.swap(0, 1);
        let c = Simp::new(&reordered).unwrap();
        assert!(!Rc::ptr_eq(&c.memo, &a.memo));
        let mut changed = facts.clone();
        changed[0] = assumed("!p. (p /\\ T) = T");
        let other = Simp::new(&changed).unwrap();
        assert_eq!(rhs(&other.conv(&t).unwrap()).unwrap(), term("T").unwrap());
        let conj = assumed("!p q. p = q ==> p = q");
        let d = Simp::new(&facts).unwrap().with_cong(conj);
        assert!(!Rc::ptr_eq(&a.memo, &d.memo));
        a.add(&assumed("F = T")).unwrap();
        assert!(!Rc::ptr_eq(&a.memo, &b.memo));
        assert_eq!(b.conv(&t).unwrap().statement(), expected.statement());
        let e = Simp::new(&facts).unwrap().for_image();
        assert!(!Rc::ptr_eq(&b.memo, &e.memo));
        forget();
        let f = Simp::new(&facts).unwrap();
        assert!(!Rc::ptr_eq(&b.base, &f.base));
        assert!(!Rc::ptr_eq(&b.memo, &f.memo));
        assert_eq!(f.conv(&t).unwrap().statement(), expected.statement());
    }

    #[test]
    fn indexed_rules_interleave_heads_wildcards_and_exact_matches() {
        let different = assumed("!p. (p /\\ F) = F");
        let wildcard = assumed("!p. (F /\\ p) = p");
        let exact = assumed("(F /\\ T) = F");
        let same = assumed("!p. (p /\\ T) = p");
        let t = term("F /\\ T").unwrap();
        for first in [&wildcard, &same, &exact] {
            let mut rules = vec![different.clone(); 72];
            rules.insert(5, first.clone());
            rules.extend([wildcard.clone(), exact.clone(), same.clone()]);
            let simp = Simp::new(&rules).unwrap();
            let got = simp.conv(&t).unwrap();
            let expected = Simp::new(&[first.clone()]).unwrap().conv(&t).unwrap();
            assert_eq!(got.statement(), expected.statement());
            let set = &simp.base;
            let bucket = &set.by[&head(&t).unwrap()];
            assert!(bucket.branch.get().is_some());
            for input in ["F /\\ T", "T /\\ F", "T /\\ (T \\/ F)", "F /\\ z"] {
                let expr = term(input).unwrap();
                let (matches, rest) = bucket.select(&set.all, &expr);
                let mut indices = matches.iter().chain(rest).copied().collect::<Vec<_>>();
                indices.sort_unstable();
                let filtering = |i: &usize| matches!(set.all[*i].as_ref(), Rule::Ready(rule) if rule.fits(&expr));
                assert_eq!(
                    indices.into_iter().filter(filtering).collect::<Vec<_>>(),
                    bucket.indices.iter().copied().filter(filtering).collect::<Vec<_>>(),
                );
            }
        }
    }

    #[test]
    fn every_projection_has_a_proof() {
        for text in [
            "!p. p = (p /\\ p)",
            "!p. p ==> (p \\/ F) = p",
            "~(T = F)",
            "!p. p /\\ T ==> (p \\/ F)",
            "!p. ~(p /\\ F)",
            "!p. ((T /\\ p) = p) /\\ ((F \\/ p) = p)",
        ] {
            let rules = Simp::rules(&[assumed(text)]).unwrap();
            assert!(!rules.is_empty(), "{text}");
            for r in rules {
                let Rule::Ready(r) = r.as_ref() else { panic!() };
                let proof = r.equation.prove(&r.conds).unwrap();
                assert_eq!(proof.open.concl(), &r.equation.conclusion);
                assert_eq!(proof.wants.len(), r.conds.len());
            }
        }
    }
}
