use crate::derive::*;
use crate::simp::Simp;
use crate::syntax::is_const;
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use std::collections::HashMap;

mod ground;
pub(crate) use ground::equation;

struct Clause {
    thm: Thm,
    lits: Vec<Term>,
    vars: Vec<Term>,
}

struct Problem {
    clauses: Vec<Clause>,
    skolems: Vec<(Term, Thm)>,
}

#[derive(Clone)]
enum Proof {
    Ancestor(Term),
    Rule { goal: Term, clause: usize, at: usize, map: Vec<(Term, Term)>, subs: Vec<Proof> },
}

type Subst = HashMap<Term, Term>;

struct Search<'a> {
    clauses: &'a [Clause],
    subst: Subst,
    trail: Vec<Term>,
    metas: std::collections::HashSet<Term>,
    budget: u64,
}

fn negate(t: &Term) -> Res<Term> {
    match dest_unary("~", t) {
        Some(a) => Ok(a),
        None => unary("~", t),
    }
}

impl Problem {
    fn add(&mut self, nnf: &Simp, th: &Thm, vars: &[Term]) -> Res<()> {
        let th = Thm::eq_mp(&nnf.conv(th.concl())?, th)?;
        self.split(nnf, &th, vars)
    }

    fn split(&mut self, nnf: &Simp, th: &Thm, vars: &[Term]) -> Res<()> {
        let c = th.concl().clone();
        if let Some((x, _)) = open_quant("!", &c) {
            let mut vars = vars.to_vec();
            vars.push(x.clone());
            return self.split(nnf, &spec(&x, th)?, &vars);
        }
        if dest_binary("/\\", &c).is_some() {
            self.split(nnf, &conjunct1(th)?, vars)?;
            return self.split(nnf, &conjunct2(th)?, vars);
        }
        if let Some((x, body)) = open_quant("?", &c) {
            let used: Vec<Term> = vars.iter().filter(|v| c.has_free(v)).cloned().collect();
            let ty = used.iter().rev().fold(x.ty().clone(), |t, v| Type::fun(v.ty().clone(), t));
            let f = fresh("sk", &ty)?;
            let call = used.iter().try_fold(f.clone(), |f, v| Term::app(&f, v))?;
            let mut inner = Term::abs(&x, &body)?.open(&call)?;
            for v in used.iter().rev() {
                inner = quant("!", v, &inner)?;
            }
            let goal = quant("?", &f, &inner)?;
            let picked = select(&x, &body)?;
            let witness = used.iter().rev().try_fold(picked, |b, v| Term::abs(v, &b))?;
            let got = gen_all(&used, &select_rule(th)?)?;
            let target = Term::abs(&f, &inner)?.open(&witness)?;
            let got = Thm::trans(&beta_norm(&target)?, &sym(&beta_norm(got.concl())?)?)
                .and_then(|e| Thm::eq_mp(&sym(&e)?, &got))?;
            self.skolems.push((f, exists(&goal, &witness, &got)?));
            return self.add(nnf, &Thm::assume(&inner)?, &[]);
        }
        let mut lits = vec![];
        literals(&c, &mut lits);
        if lits.iter().any(|l| is_const(l, "T")) {
            return Ok(());
        }
        let vars = vars.iter().filter(|v| c.has_free(v)).cloned().collect();
        self.clauses.push(Clause { thm: th.clone(), lits, vars });
        Ok(())
    }
}

fn literals(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("\\/", t) {
        Some((a, b)) => {
            literals(&a, out);
            literals(&b, out);
        }
        None => out.push(t.clone()),
    }
}

impl Search<'_> {
    fn walk(&self, t: &Term) -> Term {
        let mut t = t.clone();
        while let Some(next) = self.subst.get(&t) {
            t = next.clone();
        }
        t
    }

    fn occurs(&self, v: &Term, t: &Term) -> bool {
        let t = self.walk(t);
        match t.kind() {
            Kind::Var(_) => t == *v,
            Kind::App(f, x) => self.occurs(v, f) || self.occurs(v, x),
            Kind::Abs(_, b) => self.occurs(v, b),
            _ => false,
        }
    }

    fn unify(&mut self, a: &Term, b: &Term) -> bool {
        let (a, b) = (self.walk(a), self.walk(b));
        if a == b {
            return true;
        }
        if a.ty() != b.ty() {
            return false;
        }
        for (v, t) in [(&a, &b), (&b, &a)] {
            if self.metas.contains(v) {
                if !t.is_closed() || self.occurs(v, t) {
                    return false;
                }
                self.subst.insert(v.clone(), t.clone());
                self.trail.push(v.clone());
                return true;
            }
        }
        match (a.kind(), b.kind()) {
            (Kind::App(f, x), Kind::App(g, y)) => self.unify(f, g) && self.unify(x, y),
            (Kind::Abs(_, x), Kind::Abs(_, y)) => self.unify(x, y),
            _ => false,
        }
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            if let Some(v) = self.trail.pop() {
                self.subst.remove(&v);
            }
        }
    }

    fn resolve(&self, t: &Term) -> Res<Term> {
        let t = self.walk(t);
        let mut free = vec![];
        t.free_vars(&mut free);
        free.retain(|v| self.subst.contains_key(v));
        if free.is_empty() {
            return Ok(t);
        }
        let mut out = t;
        for v in &free {
            let value = self.resolve(v)?;
            out = Term::abs(v, &out)?.open(&value)?;
        }
        Ok(out)
    }

    fn solve(
        &mut self,
        goal: &Term,
        ancestors: &[Term],
        size: usize,
        k: &mut dyn FnMut(&mut Self, Proof, usize) -> Res<bool>,
    ) -> Res<bool> {
        if self.budget == 0 {
            return Err("meson ran out of budget".into());
        }
        self.budget -= 1;
        crate::auto::tick(10);
        if crate::auto::late() {
            return Err("out of time".into());
        }
        let no = negate(goal)?;
        for a in ancestors {
            if self.same(a, goal) {
                return Ok(false);
            }
        }
        for a in ancestors {
            let mark = self.trail.len();
            if self.unify(a, &no) && k(self, Proof::Ancestor(goal.clone()), size)? {
                return Ok(true);
            }
            self.undo(mark);
        }
        for c in 0..self.clauses.len() {
            let n = self.clauses[c].lits.len();
            if n - 1 > size {
                continue;
            }
            for at in 0..n {
                let lit = &self.clauses[c].lits[at];
                if dest_unary("~", lit).is_some() != dest_unary("~", goal).is_some() {
                    continue;
                }
                let (map, lits) = self.rename(c)?;
                let mark = self.trail.len();
                if self.unify(&lits[at], goal) {
                    let mut goals = vec![];
                    for (i, l) in lits.iter().enumerate() {
                        if i != at {
                            goals.push(negate(l)?);
                        }
                    }
                    let mut chain = ancestors.to_vec();
                    chain.push(goal.clone());
                    let build = |subs: Vec<Proof>| Proof::Rule {
                        goal: goal.clone(),
                        clause: c,
                        at,
                        map: map.clone(),
                        subs,
                    };
                    let left = size - (n - 1);
                    if self.all(&goals, &chain, left, vec![], &mut |s, subs, left| k(s, build(subs), left))? {
                        return Ok(true);
                    }
                }
                self.undo(mark);
            }
        }
        Ok(false)
    }

    fn same(&self, a: &Term, b: &Term) -> bool {
        let (a, b) = (self.walk(a), self.walk(b));
        a == b
            || match (a.kind(), b.kind()) {
                (Kind::App(f, x), Kind::App(g, y)) => self.same(f, g) && self.same(x, y),
                _ => false,
            }
    }

    fn all(
        &mut self,
        goals: &[Term],
        ancestors: &[Term],
        size: usize,
        done: Vec<Proof>,
        k: &mut dyn FnMut(&mut Self, Vec<Proof>, usize) -> Res<bool>,
    ) -> Res<bool> {
        let Some((first, rest)) = goals.split_first() else { return k(self, done, size) };
        self.solve(first, ancestors, size, &mut |s, p, left| {
            let mut done = done.clone();
            done.push(p);
            s.all(rest, ancestors, left, done, k)
        })
    }

    fn rename(&mut self, c: usize) -> Res<(Vec<(Term, Term)>, Vec<Term>)> {
        let clause = &self.clauses[c];
        let mut map = vec![];
        for v in &clause.vars {
            let Kind::Var(n) = v.kind() else { return Err("bad clause".into()) };
            map.push((v.clone(), fresh(n, v.ty())?));
        }
        let mut lits = vec![];
        for l in &clause.lits {
            let mut l = l.clone();
            for (v, m) in &map {
                if l.has_free(v) {
                    l = Term::abs(v, &l)?.open(m)?;
                }
            }
            lits.push(l);
        }
        self.metas.extend(map.iter().map(|p| p.1.clone()));
        Ok((map, lits))
    }

    fn rebuild(&self, p: &Proof) -> Res<Thm> {
        match p {
            Proof::Ancestor(goal) => Thm::assume(&self.resolve(goal)?),
            Proof::Rule { goal, clause, at, map, subs } => {
                let c = &self.clauses[*clause];
                let mut inst = vec![];
                for (v, m) in map {
                    inst.push((v.clone(), self.resolve(m)?));
                }
                let th = Thm::inst(&inst, &c.thm)?;
                let goal = self.resolve(goal)?;
                let mut proofs = subs.iter();
                let mut cases = vec![];
                for i in 0..c.lits.len() {
                    cases.push(match i == *at {
                        true => None,
                        false => Some(self.rebuild(proofs.next().ok_or("bad proof")?)?),
                    });
                }
                let got = eliminate(&th, &goal, &mut cases.iter())?;
                self.close(&goal, &got)
            }
        }
    }

    fn close(&self, goal: &Term, th: &Thm) -> Res<Thm> {
        let no = negate(goal)?;
        if !th.hyps().contains(&no) {
            return Ok(th.clone());
        }
        match dest_unary("~", goal) {
            Some(a) => {
                let f = mp(&not_elim(th)?, &Thm::assume(&a)?)?;
                not_intro(&disch(&a, &f)?)
            }
            None => disj_cases(&em(goal)?, &Thm::assume(goal)?, th),
        }
    }
}

fn eliminate(
    th: &Thm,
    goal: &Term,
    cases: &mut dyn Iterator<Item = &Option<Thm>>,
) -> Res<Thm> {
    if let Some((a, b)) = dest_binary("\\/", th.concl()) {
        let left = eliminate(&Thm::assume(&a)?, goal, cases)?;
        let right = eliminate(&Thm::assume(&b)?, goal, cases)?;
        return disj_cases(th, &left, &right);
    }
    match cases.next().ok_or("bad clause shape")? {
        None => Ok(th.clone()),
        Some(no) => {
            let f = match dest_unary("~", th.concl()) {
                Some(_) => mp(&not_elim(th)?, no)?,
                None => mp(&not_elim(no)?, th)?,
            };
            contr(goal, &f)
        }
    }
}

pub fn refute(nnf: &Simp, facts: &[Thm], limit: usize, mut budget: u64) -> Res<Thm> {
    let mut p = Problem { clauses: vec![], skolems: vec![] };
    for th in facts {
        p.add(nnf, th, &[])?;
    }
    if ground::consistent(&p.clauses) == Some(true) {
        return Err("meson found no proof".into());
    }
    equality(&mut p)?;
    let finish = |mut th: Thm| -> Res<Thm> {
        for (f, ex) in p.skolems.iter().rev() {
            th = choose(f, ex, &th)?;
        }
        Ok(th)
    };
    if let Some(c) = p.clauses.iter().find(|c| c.lits.len() == 1 && is_const(&c.lits[0], "F")) {
        return finish(c.thm.clone());
    }
    let starts: Vec<usize> = (0..p.clauses.len()).rev().filter(|i| {
        p.clauses[*i].lits.iter().all(|l| dest_unary("~", l).is_some())
    }).collect();
    for size in 0..=limit {
        for start in &starts {
            let mut s = Search {
                clauses: &p.clauses,
                subst: HashMap::new(),
                trail: vec![],
                metas: Default::default(),
                budget,
            };
            let (map, lits) = s.rename(*start)?;
            let goals = lits.iter().map(negate).collect::<Res<Vec<_>>>()?;
            let mut found = None;
            let hit = s.all(&goals, &[], size, vec![], &mut |s, subs, _| {
                let mut inst = vec![];
                for (v, m) in &map {
                    inst.push((v.clone(), s.resolve(m)?));
                }
                let th = Thm::inst(&inst, &p.clauses[*start].thm)?;
                let cases = subs.iter().map(|q| s.rebuild(q).map(Some)).collect::<Res<Vec<_>>>()?;
                found = Some(eliminate(&th, &crate::syntax::term("F")?, &mut cases.iter())?);
                Ok(true)
            })?;
            budget = s.budget;
            if let (true, Some(th)) = (hit, found) {
                return finish(th);
            }
        }
    }
    Err("meson found no proof".into())
}

fn equality(p: &mut Problem) -> Res<()> {
    let mut types: Vec<Type> = vec![];
    let mut heads: Vec<(Term, usize)> = vec![];
    for c in &p.clauses {
        for l in &c.lits {
            let atom = dest_unary("~", l).unwrap_or_else(|| l.clone());
            if let Some((a, _)) = atom.dest_eq() {
                if !types.contains(a.ty()) {
                    types.push(a.ty().clone());
                }
            }
        }
    }
    if types.is_empty() {
        return Ok(());
    }
    for c in &p.clauses {
        for l in &c.lits {
            let atom = dest_unary("~", l).unwrap_or_else(|| l.clone());
            collect_heads(&atom, &c.vars, &mut heads);
        }
    }
    for ty in &types {
        let (x, y, z) = (fresh("x", ty)?, fresh("y", ty)?, fresh("z", ty)?);
        let push = |p: &mut Problem, th: Thm, vars: &[&Term]| {
            let mut lits = vec![];
            literals(th.concl(), &mut lits);
            p.clauses.push(Clause { thm: th, lits, vars: vars.iter().map(|v| (*v).clone()).collect() });
        };
        push(p, Thm::refl(&x)?, &[&x]);
        let (xy, yz) = (Term::eq(&x, &y)?, Term::eq(&y, &z)?);
        let flip = clause_of(&[xy.clone()], &sym(&Thm::assume(&xy)?)?)?;
        push(p, flip, &[&x, &y]);
        let joined = Thm::trans(&Thm::assume(&xy)?, &Thm::assume(&yz)?)?;
        push(p, clause_of(&[xy, yz], &joined)?, &[&x, &y, &z]);
    }
    for (f, n) in heads {
        let mut th = Thm::refl(&f)?;
        let (mut hyps, mut vars) = (vec![], vec![]);
        let mut ty = f.ty().clone();
        for _ in 0..n {
            let Some((a, r)) = ty.dest_fun().map(|(a, r)| (a.clone(), r.clone())) else { break };
            if types.contains(&a) {
                let (x, y) = (fresh("x", &a)?, fresh("y", &a)?);
                let h = Term::eq(&x, &y)?;
                th = Thm::comb(&th, &Thm::assume(&h)?)?;
                hyps.push(h);
                vars.extend([x, y]);
            } else {
                let x = fresh("x", &a)?;
                th = ap_thm(&th, &x)?;
                vars.push(x);
            }
            ty = r;
        }
        if hyps.is_empty() {
            continue;
        }
        let th = match ty == Type::bool() {
            true => {
                let (l, _) = th.concl().dest_eq().ok_or("equality")?;
                let l = l.clone();
                hyps.push(l.clone());
                Thm::eq_mp(&th, &Thm::assume(&l)?)?
            }
            false if types.contains(&ty) => th,
            false => continue,
        };
        let th = clause_of(&hyps, &th)?;
        let mut lits = vec![];
        literals(th.concl(), &mut lits);
        p.clauses.push(Clause { thm: th, lits, vars });
    }
    Ok(())
}

fn clause_of(hyps: &[Term], th: &Thm) -> Res<Thm> {
    let mut th = th.clone();
    for h in hyps.iter().rev() {
        let no = unary("~", h)?;
        let yes = disj2(&no, &th)?;
        let other = disj1(&Thm::assume(&no)?, th.concl())?;
        th = disj_cases(&em(h)?, &yes, &other)?;
    }
    Ok(th)
}

fn collect_heads(t: &Term, vars: &[Term], out: &mut Vec<(Term, usize)>) {
    let (head, args) = crate::syntax::strip_app(t);
    let fixed = matches!(head.kind(), Kind::Const(_) | Kind::Var(_)) && !vars.contains(&head);
    if fixed && !args.is_empty() && !is_const(&head, "=") && !out.contains(&(head.clone(), args.len())) {
        out.push((head, args.len()));
    }
    for a in &args {
        if a.is_closed() {
            collect_heads(a, vars, out);
        }
    }
}
