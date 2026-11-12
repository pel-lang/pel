use crate::simplex::{Answer, Rat, Simplex};
use pel_kernel::check::{axiom, check, disjuncts, initial, Axiom, Proof, Sequent};
use pel_kernel::logic::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Hyp = usize;

#[derive(Clone, Debug)]
enum Node {
    Absurd(Hyp),
    Linear(Vec<(Hyp, i128)>),
    And(Hyp, Hyp, Hyp, Box<Node>),
    Or(Hyp, Hyp, Box<Node>, Hyp, Box<Node>),
    Inst(Hyp, Term, Hyp, Box<Node>),
    Witness(Hyp, u32, Hyp, Box<Node>),
    Axiom(Axiom, Hyp, Box<Node>),
}

enum Step {
    And(Hyp, Hyp, Hyp),
    Inst(Hyp, Term, Hyp),
    Witness(Hyp, u32, Hyp),
    Axiom(Axiom, Hyp),
    Left(Hyp, Hyp, Node, Hyp),
    Right(Hyp, Hyp, Hyp, Node),
}

fn wrap(steps: Vec<Step>, end: Node) -> Node {
    steps.into_iter().rev().fold(end, |next, step| {
        let next = Box::new(next);
        match step {
            Step::And(h, a, b) => Node::And(h, a, b, next),
            Step::Inst(h, t, a) => Node::Inst(h, t, a, next),
            Step::Witness(h, v, a) => Node::Witness(h, v, a, next),
            Step::Axiom(ax, a) => Node::Axiom(ax, a, next),
            Step::Left(h, a, closed, b) => Node::Or(h, a, Box::new(closed), b, next),
            Step::Right(h, a, b, closed) => Node::Or(h, a, next, b, Box::new(closed)),
        }
    })
}

fn prune(node: Node) -> (Node, HashSet<Hyp>) {
    match node {
        Node::Absurd(h) => (Node::Absurd(h), HashSet::from([h])),
        Node::Linear(parts) => {
            let used = parts.iter().map(|p| p.0).collect();
            (Node::Linear(parts), used)
        }
        Node::And(h, a, b, next) => {
            let (next, mut used) = prune(*next);
            if !used.contains(&a) && !used.contains(&b) {
                return (next, used);
            }
            used.insert(h);
            (Node::And(h, a, b, Box::new(next)), used)
        }
        Node::Or(h, a, left, b, right) => {
            let (left, mut used) = prune(*left);
            if !used.contains(&a) {
                return (left, used);
            }
            let (right, more) = prune(*right);
            if !more.contains(&b) {
                return (right, more);
            }
            used.extend(more);
            used.insert(h);
            (Node::Or(h, a, Box::new(left), b, Box::new(right)), used)
        }
        Node::Inst(h, t, a, next) => {
            let (next, mut used) = prune(*next);
            if !used.contains(&a) {
                return (next, used);
            }
            used.insert(h);
            (Node::Inst(h, t, a, Box::new(next)), used)
        }
        Node::Witness(h, v, a, next) => {
            let (next, mut used) = prune(*next);
            used.insert(h);
            (Node::Witness(h, v, a, Box::new(next)), used)
        }
        Node::Axiom(ax, a, next) => {
            let (next, used) = prune(*next);
            if !used.contains(&a) {
                return (next, used);
            }
            (Node::Axiom(ax, a, Box::new(next)), used)
        }
    }
}

fn compile(node: &Node, at: &mut HashMap<Hyp, usize>, len: usize) -> Proof {
    match node {
        Node::Absurd(h) => Proof::Absurd(at[h]),
        Node::Linear(parts) => Proof::Linear(parts.iter().map(|(h, k)| (at[h], *k)).collect()),
        Node::And(h, a, b, next) => {
            at.insert(*a, len);
            at.insert(*b, len + 1);
            Proof::And(at[h], Box::new(compile(next, at, len + 2)))
        }
        Node::Or(h, a, left, b, right) => {
            let h = at[h];
            at.insert(*a, len);
            let left = compile(left, at, len + 1);
            at.insert(*b, len);
            Proof::Or(h, Box::new(left), Box::new(compile(right, at, len + 1)))
        }
        Node::Inst(h, t, a, next) => {
            at.insert(*a, len);
            Proof::Inst(at[h], t.clone(), Box::new(compile(next, at, len + 1)))
        }
        Node::Witness(h, v, a, next) => {
            at.insert(*a, len);
            Proof::Witness(at[h], *v, Box::new(compile(next, at, len + 1)))
        }
        Node::Axiom(ax, a, next) => {
            at.insert(*a, len);
            Proof::Axiom(ax.clone(), Box::new(compile(next, at, len + 1)))
        }
    }
}

#[derive(Clone)]
struct Split {
    hyp: Hyp,
    left: Formula,
    right: Formula,
    rank: u32,
}

#[derive(Clone)]
struct Branch {
    queue: Vec<(Hyp, Formula, u32)>,
    lp: Simplex,
    alls: Vec<(Hyp, Formula, u32)>,
    splits: Vec<Split>,
    terms: BTreeMap<Term, u32>,
    arrs: BTreeSet<u32>,
    axioms: HashSet<Axiom>,
    insts: HashSet<(Hyp, Term)>,
    known: HashMap<Formula, (Hyp, Formula)>,
    vars: u32,
}

#[derive(Debug)]
pub struct Failure {
    pub model: Vec<(String, String)>,
    pub exhausted: bool,
}

struct Prover<'a> {
    seq: &'a Sequent,
    specs: &'a [SpecFn],
    next: Hyp,
    fuel: u32,
    only: Option<Term>,
    budget: u64,
    model: Vec<(String, String)>,
}

pub fn prove(seq: &Sequent, specs: &[SpecFn]) -> Result<Proof, Failure> {
    let mut calls = BTreeSet::new();
    for f in initial(seq) {
        visit_formula(&f, 0, &mut |t, _| {
            if let (Term::App(..), true, Ok(t)) = (t, closed(t), t.normal()) {
                calls.insert(t);
            }
        });
    }
    let mut plans: Vec<(u32, Option<Term>, u64)> = vec![];
    if calls.len() > 1 {
        plans.extend(calls.into_iter().map(|t| (1, Some(t), 2_000)));
    }
    plans.extend([(1, None, 8_000), (2, None, 1_000), (3, None, 1_000)]);
    let mut failure = Failure { model: vec![], exhausted: false };
    for (fuel, only, budget) in plans {
        match attempt(seq, specs, fuel, only, budget) {
            Ok(proof) => return Ok(proof),
            Err(f) => failure = f,
        }
    }
    Err(failure)
}

fn attempt(
    seq: &Sequent,
    specs: &[SpecFn],
    fuel: u32,
    only: Option<Term>,
    budget: u64,
) -> Result<Proof, Failure> {
    let start = initial(seq);
    let count = start.len();
    let mut p = Prover { seq, specs, next: count, fuel, only, budget, model: vec![] };
    let branch = Branch {
        queue: start.into_iter().enumerate().map(|(i, f)| (i, f, 0)).collect(),
        lp: Simplex::default(),
        alls: vec![],
        splits: vec![],
        terms: BTreeMap::new(),
        arrs: BTreeSet::new(),
        axioms: HashSet::new(),
        insts: HashSet::new(),
        known: HashMap::new(),
        vars: seq.vars,
    };
    if let Some(node) = p.search(branch) {
        let (node, _) = prune(node);
        let mut at = (0..count).map(|i| (i, i)).collect();
        let proof = compile(&node, &mut at, count);
        if check(seq, specs, &proof).is_ok() {
            return Ok(proof);
        }
    }
    Err(Failure { model: p.model, exhausted: p.budget == 0 })
}

fn canon(f: &Formula) -> Option<Formula> {
    let pair = |a: &Formula, b: &Formula| Some((canon(a)?, canon(b)?));
    Some(match f {
        Formula::Le(a, b) => le(lit(0), Poly::at_least_zero(a, b).ok()?.to_term()),
        Formula::Eq(a, b) => {
            let mut p = Poly::of(&sub(b.clone(), a.clone())).ok()?;
            if p.0.values().next_back().is_some_and(|c| *c < 0) {
                p = Poly::of(&sub(a.clone(), b.clone())).ok()?;
            }
            eq(lit(0), p.to_term())
        }
        Formula::Not(a) => not(canon(a)?),
        Formula::And(a, b) => pair(a, b).map(|(a, b)| and(a, b))?,
        Formula::Or(a, b) => pair(a, b).map(|(a, b)| or(a, b))?,
        Formula::All(a) => Formula::All(Box::new(canon(a)?)),
        Formula::Ex(a) => Formula::Ex(Box::new(canon(a)?)),
        _ => f.clone(),
    })
}

fn visit(t: &Term, f: &mut dyn FnMut(&Term)) {
    match t {
        Term::Lit(_) | Term::Var(_) | Term::Bound(_) | Term::Len(_) => {}
        Term::Add(a, b) | Term::Mul(a, b) => {
            visit(a, f);
            visit(b, f);
        }
        Term::Div(a, _) | Term::Mod(a, _) | Term::Sel(_, a) => visit(a, f),
        Term::App(_, args) => {
            for a in args {
                if let Arg::Int(t) = a {
                    visit(t, f);
                }
            }
        }
    }
    f(t);
}

fn visit_formula(g: &Formula, depth: u32, f: &mut dyn FnMut(&Term, u32)) {
    match g {
        Formula::True | Formula::False | Formula::Pred(..) => {}
        Formula::Le(a, b) | Formula::Eq(a, b) => {
            visit(a, &mut |t| f(t, depth));
            visit(b, &mut |t| f(t, depth));
        }
        Formula::Not(a) => visit_formula(a, depth, f),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imp(a, b) => {
            visit_formula(a, depth, f);
            visit_formula(b, depth, f);
        }
        Formula::All(a) | Formula::Ex(a) => visit_formula(a, depth + 1, f),
    }
}

fn closed(t: &Term) -> bool {
    let mut ok = true;
    visit(t, &mut |t| ok &= !matches!(t, Term::Bound(_)));
    ok
}

fn pattern(t: &Term, depth: u32) -> Option<(i128, Poly)> {
    let mut p = Poly::of(t).ok()?;
    let c = p.0.remove(&vec![Term::Bound(depth)])?;
    (c.abs() == 1 && closed(&p.to_term())).then_some((c, p))
}

fn key(t: &Term) -> Option<(u8, u32)> {
    match t {
        Term::Sel(a, _) => Some((0, *a)),
        Term::App(f, _) => Some((1, *f)),
        _ => None,
    }
}

fn args(t: &Term) -> Vec<&Term> {
    match t {
        Term::Sel(_, i) => vec![i],
        Term::App(_, args) => args
            .iter()
            .filter_map(|a| match a {
                Arg::Int(t) => Some(t),
                Arg::Arr(_) => None,
            })
            .collect(),
        _ => vec![],
    }
}

fn leaf(h: Hyp, f: &Formula, k: Hyp, g: &Formula) -> Option<Node> {
    let mut lp = Simplex::default();
    for (h, f) in [(h, f), (k, g)] {
        let answer = match f {
            Formula::Le(a, b) => lp.assert(&Poly::at_least_zero(a, b).ok()?, false, h),
            Formula::Eq(a, b) => lp.assert(&Poly::of(&sub(b.clone(), a.clone())).ok()?, true, h),
            _ => return None,
        };
        if let Answer::Conflict(c) = answer {
            return Some(Node::Linear(c));
        }
    }
    match lp.solve() {
        Answer::Conflict(c) => Some(Node::Linear(c)),
        _ => None,
    }
}

impl Prover<'_> {
    fn id(&mut self) -> Hyp {
        self.next += 1;
        self.next - 1
    }

    fn learn(&self, br: &mut Branch, f: &Formula, gen: u32) {
        let mut found = vec![];
        let mut arrs = vec![];
        visit_formula(f, 0, &mut |t, _| match t {
            Term::Len(a) => arrs.push(*a),
            Term::Sel(..) | Term::App(..) | Term::Div(..) | Term::Mod(..) if closed(t) => {
                if let Ok(t) = t.normal() {
                    found.push(t);
                }
            }
            _ => {}
        });
        br.arrs.extend(arrs);
        for t in found {
            let g = br.terms.entry(t).or_insert(gen);
            *g = (*g).min(gen);
        }
    }

    fn opposite(&self, br: &Branch, f: &Formula) -> Option<(Hyp, Formula)> {
        br.known.get(&canon(&f.nnf(false))?).cloned()
    }

    fn clash(&mut self, h: Hyp, f: &Formula, k: Hyp, g: &Formula, vars: u32) -> Option<Node> {
        match (f, g) {
            (Formula::False, _) => Some(Node::Absurd(h)),
            (_, Formula::False) => Some(Node::Absurd(k)),
            (Formula::And(..), Formula::Or(..)) | (Formula::Ex(_), Formula::All(_)) => {
                self.clash(k, g, h, f, vars)
            }
            (Formula::Or(a, b), Formula::And(c, d)) => {
                let (x, y, l, r) = (self.id(), self.id(), self.id(), self.id());
                let left = self.clash(l, a, x, c, vars)?;
                let right = self.clash(r, b, y, d, vars)?;
                let split = Node::Or(h, l, Box::new(left), r, Box::new(right));
                Some(Node::And(k, x, y, Box::new(split)))
            }
            (Formula::All(a), Formula::Ex(b)) => {
                let (x, y, t) = (self.id(), self.id(), Term::Var(vars));
                let end = self.clash(x, &a.open(&t).ok()?, y, &b.open(&t).ok()?, vars + 1)?;
                let inst = Node::Inst(h, t, x, Box::new(end));
                Some(Node::Witness(k, vars, y, Box::new(inst)))
            }
            (Formula::Not(_), _) => {
                let (a, b) = disjuncts(f)?;
                let (x, y) = (self.id(), self.id());
                let left = Box::new(leaf(x, &a, k, g)?);
                Some(Node::Or(h, x, left, y, Box::new(leaf(y, &b, k, g)?)))
            }
            (_, Formula::Not(_)) => self.clash(k, g, h, f, vars),
            _ => leaf(h, f, k, g),
        }
    }

    fn drain(&mut self, br: &mut Branch, steps: &mut Vec<Step>) -> Option<Node> {
        self.budget = self.budget.saturating_sub(1);
        while let Some((h, f, gen)) = br.queue.pop() {
            self.learn(br, &f, gen);
            if let Formula::And(..) | Formula::Or(..) | Formula::All(_) | Formula::Ex(_) = &f {
                if let Some((k, g)) = self.opposite(br, &f) {
                    if let Some(end) = self.clash(h, &f, k, &g, br.vars) {
                        return Some(end);
                    }
                }
                if let Some(c) = canon(&f) {
                    br.known.entry(c).or_insert_with(|| (h, f.clone()));
                }
            }
            let answer = match &f {
                Formula::True => Answer::Open,
                Formula::False => return Some(Node::Absurd(h)),
                Formula::Le(a, b) => match Poly::at_least_zero(a, b) {
                    Ok(p) => br.lp.assert(&p, false, h),
                    Err(_) => Answer::Unknown,
                },
                Formula::Eq(a, b) => match Poly::of(&sub(b.clone(), a.clone())) {
                    Ok(p) => br.lp.assert(&p, true, h),
                    Err(_) => Answer::Unknown,
                },
                Formula::And(a, b) => {
                    let (x, y) = (self.id(), self.id());
                    steps.push(Step::And(h, x, y));
                    br.queue.push((x, (**a).clone(), gen));
                    br.queue.push((y, (**b).clone(), gen));
                    Answer::Open
                }
                Formula::Ex(body) => {
                    let v = br.vars;
                    br.vars += 1;
                    let x = self.id();
                    steps.push(Step::Witness(h, v, x));
                    if let Ok(g) = body.open(&Term::Var(v)) {
                        br.queue.push((x, g, gen));
                    }
                    Answer::Open
                }
                Formula::All(body) => {
                    br.alls.push((h, (**body).clone(), gen));
                    Answer::Open
                }
                _ => {
                    if let Some((left, right)) = disjuncts(&f) {
                        let rank = gen * 2 + matches!(f, Formula::Not(_)) as u32;
                        br.splits.push(Split { hyp: h, left, right, rank });
                    }
                    Answer::Open
                }
            };
            if let Answer::Conflict(c) = answer {
                return Some(Node::Linear(c));
            }
        }
        match br.lp.solve() {
            Answer::Conflict(c) => Some(Node::Linear(c)),
            _ => None,
        }
    }

    fn refute(&mut self, br: &Branch, f: &Formula, depth: u32) -> Option<(Hyp, Node)> {
        if self.budget == 0 {
            return None;
        }
        let h = self.id();
        if let Some((k, g)) = self.opposite(br, f) {
            if let Some(end) = self.clash(h, f, k, &g, br.vars) {
                return Some((h, end));
            }
        }
        if matches!(f, Formula::All(_) | Formula::Ex(_) | Formula::True) {
            return None;
        }
        if let Some((a, b)) = disjuncts(f) {
            if depth == 0 {
                return None;
            }
            let (x, left) = self.refute(br, &a, depth - 1)?;
            let (y, right) = self.refute(br, &b, depth - 1)?;
            return Some((h, Node::Or(h, x, Box::new(left), y, Box::new(right))));
        }
        let mut probe = br.clone();
        probe.splits.clear();
        probe.queue = vec![(h, f.clone(), 0)];
        let mut steps = vec![];
        if let Some(end) = self.drain(&mut probe, &mut steps) {
            return Some((h, wrap(steps, end)));
        }
        if depth > 0 {
            for s in probe.splits.clone() {
                let Some((x, left)) = self.refute(&probe, &s.left, depth - 1) else { continue };
                let Some((y, right)) = self.refute(&probe, &s.right, depth - 1) else { continue };
                let end = Node::Or(s.hyp, x, Box::new(left), y, Box::new(right));
                return Some((h, wrap(steps, end)));
            }
        }
        None
    }

    fn holds(&self, br: &Branch, f: &Formula) -> bool {
        let value = |t: &Term| br.lp.eval(t);
        match f {
            Formula::True => true,
            Formula::Le(a, b) => match (value(a), value(b)) {
                (Some(a), Some(b)) => b.less(a) == Some(false),
                _ => false,
            },
            Formula::Eq(a, b) => value(a).is_some() && value(a) == value(b),
            Formula::Not(a) => match &**a {
                Formula::Eq(a, b) => match (value(a), value(b)) {
                    (Some(a), Some(b)) => a.sub(b).is_some_and(|d| d.n.abs() >= d.d),
                    _ => false,
                },
                _ => false,
            },
            Formula::And(a, b) => self.holds(br, a) && self.holds(br, b),
            Formula::Or(a, b) => self.holds(br, a) || self.holds(br, b),
            _ => false,
        }
    }

    fn add_axiom(&mut self, br: &mut Branch, steps: &mut Vec<Step>, ax: Axiom, gen: u32) -> bool {
        if !br.axioms.insert(ax.clone()) {
            return false;
        }
        let scope = Scope {
            vars: br.vars,
            arrs: &self.seq.arrs,
            specs: self.specs,
            unfold: self.seq.unfold,
        };
        let Ok(f) = axiom(&ax, scope) else { return false };
        let h = self.id();
        steps.push(Step::Axiom(ax, h));
        br.queue.push((h, f.nnf(true), gen));
        true
    }

    fn basics(&mut self, br: &mut Branch, steps: &mut Vec<Step>) -> bool {
        let mut grew = false;
        for a in br.arrs.clone() {
            grew |= self.add_axiom(br, steps, Axiom::Length(a), 0);
        }
        for (t, gen) in br.terms.clone() {
            grew |= match &t {
                Term::Sel(..) => self.add_axiom(br, steps, Axiom::Elem(t), gen),
                Term::Div(a, k) | Term::Mod(a, k) => {
                    let t = Term::Div(a.clone(), *k);
                    self.add_axiom(br, steps, Axiom::Divide(t), gen)
                }
                _ => false,
            };
        }
        grew
    }

    fn expand(&mut self, br: &mut Branch, steps: &mut Vec<Step>) -> bool {
        let mut grew = false;
        for (h, body, gen) in br.alls.clone() {
            if gen >= self.fuel {
                continue;
            }
            let mut triggers = vec![];
            visit_formula(&body, 0, &mut |t, depth| {
                if let Some(k) = key(t) {
                    for (i, a) in args(t).into_iter().enumerate() {
                        if let Some((c, rest)) = pattern(a, depth) {
                            triggers.push((k, i, c, rest));
                        }
                    }
                }
            });
            let mut picks = BTreeSet::new();
            for (k, i, c, rest) in &triggers {
                for (t, g) in &br.terms {
                    if key(t) != Some(*k) || *g >= self.fuel {
                        continue;
                    }
                    let Some(a) = args(t).get(*i).copied() else { continue };
                    let diff = mul(lit(*c), sub(a.clone(), rest.to_term()));
                    if let Ok(t) = diff.normal() {
                        picks.insert((t, *g));
                    }
                }
            }
            if triggers.is_empty() {
                picks.insert((lit(0), 0));
                picks.extend((0..br.vars).map(|v| (Term::Var(v), 0)));
            }
            for (t, g) in picks {
                if !br.insts.insert((h, t.clone())) {
                    continue;
                }
                let Ok(f) = body.open(&t) else { continue };
                let x = self.id();
                steps.push(Step::Inst(h, t, x));
                br.queue.push((x, f, gen.max(g) + 1));
                grew = true;
            }
        }
        for (t, gen) in br.terms.clone() {
            if let Term::App(f, _) = &t {
                let chosen = self.only.as_ref().map_or(true, |only| *only == t);
                if chosen && gen < self.fuel && (*f as usize) < self.seq.unfold {
                    grew |= self.add_axiom(br, steps, Axiom::Unfold(t), gen + 1);
                }
            }
        }
        grew
    }

    fn congruence(&mut self, br: &mut Branch, steps: &mut Vec<Step>) -> bool {
        let terms: Vec<Term> = br.terms.keys().filter(|t| key(t).is_some()).cloned().collect();
        let mut grew = false;
        for (n, t) in terms.iter().enumerate() {
            for u in &terms[n + 1..] {
                if key(t) != key(u) || br.lp.eval(t) == br.lp.eval(u) {
                    continue;
                }
                let same = args(t).iter().zip(args(u)).all(|(a, b)| br.lp.eval(a) == br.lp.eval(b));
                if same {
                    let ax = Axiom::Cong(t.clone(), u.clone());
                    grew |= self.add_axiom(br, steps, ax, self.fuel + 1);
                }
            }
        }
        grew
    }

    fn propagate(&mut self, br: &mut Branch, steps: &mut Vec<Step>) -> bool {
        let mut grew = false;
        let mut i = 0;
        while i < br.splits.len() {
            let s = br.splits[i].clone();
            if self.holds(br, &s.left) && self.holds(br, &s.right) {
                i += 1;
                continue;
            }
            let gen = s.rank / 2;
            if !self.holds(br, &s.left) {
                if let Some((a, closed)) = self.refute(br, &s.left, 1) {
                    let b = self.id();
                    steps.push(Step::Left(s.hyp, a, closed, b));
                    br.queue.push((b, s.right, gen));
                    br.splits.swap_remove(i);
                    grew = true;
                    continue;
                }
            }
            if !self.holds(br, &s.right) {
                if let Some((b, closed)) = self.refute(br, &s.right, 1) {
                    let a = self.id();
                    steps.push(Step::Right(s.hyp, a, b, closed));
                    br.queue.push((a, s.left, gen));
                    br.splits.swap_remove(i);
                    grew = true;
                    continue;
                }
            }
            i += 1;
        }
        grew
    }

    fn search(&mut self, mut br: Branch) -> Option<Node> {
        let mut steps = vec![];
        loop {
            if self.budget == 0 {
                return None;
            }
            if let Some(end) = self.drain(&mut br, &mut steps) {
                return Some(wrap(steps, end));
            }
            if self.basics(&mut br, &mut steps)
                || self.propagate(&mut br, &mut steps)
                || self.expand(&mut br, &mut steps)
                || self.congruence(&mut br, &mut steps)
            {
                continue;
            }
            let open = (0..br.splits.len())
                .filter(|i| {
                    let s = &br.splits[*i];
                    !self.holds(&br, &s.left) && !self.holds(&br, &s.right)
                })
                .min_by_key(|i| (br.splits[*i].rank, br.splits[*i].hyp));
            let Some(i) = open else {
                self.record(&br);
                return None;
            };
            let s = br.splits.swap_remove(i);
            let gen = s.rank / 2;
            let (a, b) = (self.id(), self.id());
            let mut left = br.clone();
            left.queue.push((a, s.left, gen));
            let left = self.search(left)?;
            br.queue.push((b, s.right, gen));
            let right = self.search(br)?;
            return Some(wrap(steps, Node::Or(s.hyp, a, Box::new(left), b, Box::new(right))));
        }
    }

    fn record(&mut self, br: &Branch) {
        self.model.clear();
        for (name, t) in &self.seq.view {
            if let Some(Rat { n, d }) = br.lp.eval(t) {
                let text = if d == 1 { n.to_string() } else { format!("{n}/{d}") };
                self.model.push((name.clone(), text));
            }
        }
    }
}
