use super::Clause;
use crate::derive::{dest_binary, dest_unary, mp, sym};
use crate::syntax::is_const;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
struct Closure {
    ids: HashMap<Term, usize>,
    apps: Vec<(usize, usize, usize)>,
    parent: Vec<usize>,
}

impl Closure {
    fn intern(&mut self, t: &Term, depth: usize) -> Option<usize> {
        if let Some(id) = self.ids.get(t) {
            return Some(*id);
        }
        if depth >= 96 || self.ids.len() >= 2048 {
            return None;
        }
        let id = self.parent.len();
        self.parent.push(id);
        self.ids.insert(t.clone(), id);
        match t.kind() {
            Kind::App(f, x) => {
                let f = self.intern(f, depth + 1)?;
                let x = self.intern(x, depth + 1)?;
                self.apps.push((id, f, x));
            }
            Kind::Abs(..) | Kind::Bound(_) => return None,
            _ => {}
        }
        Some(id)
    }

    fn root(&self, mut id: usize) -> usize {
        while self.parent[id] != id {
            id = self.parent[id];
        }
        id
    }

    fn join(&mut self, a: usize, b: usize) -> bool {
        let (x, y) = (self.root(a), self.root(b));
        if x == y {
            return false;
        }
        self.parent[x.max(y)] = x.min(y);
        true
    }

    fn close(&mut self, mut record: impl FnMut(usize, usize)) -> bool {
        let mut pairs = HashMap::with_capacity(self.apps.len());
        for _ in 0..32 {
            if crate::auto::late() {
                return false;
            }
            let mut changed = false;
            pairs.clear();
            for i in 0..self.apps.len() {
                let (id, f, x) = self.apps[i];
                if let Some(other) = pairs.insert((self.root(f), self.root(x)), id) {
                    if self.join(id, other) {
                        record(id, other);
                        changed = true;
                    }
                }
            }
            if !changed {
                return true;
            }
            for i in 0..self.parent.len() {
                self.parent[i] = self.root(i);
            }
        }
        false
    }
}

pub(super) fn consistent(clauses: &[Clause]) -> Option<bool> {
    if clauses.len() > 256 || clauses.iter().any(|c| !c.vars.is_empty() || c.lits.len() != 1) {
        return None;
    }
    let mut closure = Closure::default();
    let mut apart = vec![];
    let mut predicates = vec![];
    let mut equality = false;
    for clause in clauses {
        let lit = &clause.lits[0];
        let negative = dest_unary("~", lit);
        let atom = negative.as_ref().unwrap_or(lit);
        if let Some((a, b)) = atom.dest_eq() {
            if a.ty() == &Type::bool() {
                return None;
            }
            equality = true;
            let a = closure.intern(a, 0)?;
            let b = closure.intern(b, 0)?;
            if negative.is_some() {
                apart.push((a, b));
            } else {
                closure.join(a, b);
            }
        } else if is_const(atom, "F") || is_const(atom, "T") || dest_unary("~", atom).is_some() {
            return None;
        } else {
            predicates.push((closure.intern(atom, 0)?, negative.is_some()));
        }
    }
    if !equality || !closure.close(|_, _| {}) {
        return None;
    }
    if apart.iter().any(|&(x, y)| closure.root(x) == closure.root(y)) {
        return Some(false);
    }
    let mut signs = HashSet::with_capacity(predicates.len());
    for (id, negative) in predicates {
        let id = closure.root(id);
        if signs.contains(&(id, !negative)) {
            return Some(false);
        }
        signs.insert((id, negative));
    }
    Some(true)
}

struct Derivation<'a> {
    terms: Vec<&'a Term>,
    links: Vec<Option<(usize, Thm)>>,
}

impl Derivation<'_> {
    fn path(&self, mut id: usize) -> Option<(usize, Thm)> {
        let mut eq = Thm::refl(self.terms[id]).ok()?;
        while let Some((parent, step)) = &self.links[id] {
            eq = Thm::trans(&eq, step).ok()?;
            id = *parent;
        }
        Some((id, eq))
    }

    fn explain(&self, a: usize, b: usize) -> Option<Thm> {
        if a == b {
            return Thm::refl(self.terms[a]).ok();
        }
        let (x, left) = self.path(a)?;
        let (y, right) = self.path(b)?;
        if x != y {
            return None;
        }
        Thm::trans(&left, &sym(&right).ok()?).ok()
    }

    fn merge(&mut self, a: usize, b: usize, step: &Thm) -> Option<()> {
        let (x, left) = self.path(a)?;
        let (y, right) = self.path(b)?;
        let eq = Thm::trans(&Thm::trans(&sym(&left).ok()?, step).ok()?, &right).ok()?;
        if x > y {
            self.links[x] = Some((y, eq));
        } else if y > x {
            self.links[y] = Some((x, sym(&eq).ok()?));
        }
        Some(())
    }
}

pub(crate) fn equation(goal: &Term, facts: &[Thm]) -> Option<Thm> {
    let (a, b) = goal.dest_eq()?;
    if a.ty() == &Type::bool() || facts.len() > 512 {
        return None;
    }
    if a == b {
        return Thm::refl(a).ok();
    }
    let mut closure = Closure::default();
    let left = closure.intern(a, 0)?;
    let right = closure.intern(b, 0)?;
    let mut steps = Vec::new();
    for fact in facts {
        let derived;
        let fact = if let Some((guard, body)) = dest_binary("==>", fact.concl()) {
            if body.dest_eq().is_none() {
                continue;
            }
            let Some(premise) = facts.iter().rev().find(|f| f.concl() == &guard) else { continue };
            derived = mp(fact, premise).ok()?;
            &derived
        } else {
            fact
        };
        let Some((x, y)) = fact.dest_eq() else { continue };
        if x == y || x.ty() == &Type::bool() {
            continue;
        }
        let i = closure.intern(x, 0)?;
        let j = closure.intern(y, 0)?;
        if closure.join(i, j) {
            steps.push((i, j, Some(fact.clone())));
        }
    }
    if steps.is_empty() || !closure.close(|i, j| steps.push((i, j, None))) || closure.root(left) != closure.root(right) {
        return None;
    }
    let mut terms = vec![a; closure.ids.len()];
    for (term, &id) in &closure.ids {
        terms[id] = term;
    }
    let mut proof = Derivation { links: vec![None; terms.len()], terms };
    for (i, j, fact) in steps {
        if let Some(fact) = fact {
            proof.merge(i, j, &fact)?;
        } else {
            let Kind::App(f, x) = proof.terms[i].kind() else { return None };
            let Kind::App(g, y) = proof.terms[j].kind() else { return None };
            let fun = proof.explain(closure.ids[f], closure.ids[g])?;
            let arg = proof.explain(closure.ids[x], closure.ids[y])?;
            proof.merge(i, j, &Thm::comb(&fun, &arg).ok()?)?;
        }
    }
    proof.explain(left, right)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::unary;
    use crate::meson::refute;
    use crate::simp::Simp;
    use crate::syntax::term;

    fn unit(lit: Term) -> Clause {
        Clause { thm: Thm::assume(&lit).unwrap(), lits: vec![lit], vars: vec![] }
    }

    fn classify(facts: &[&str]) -> Option<bool> {
        let clauses: Vec<_> = facts.iter().map(|t| unit(term(t).unwrap())).collect();
        consistent(&clauses)
    }

    #[test]
    fn rejects_only_consistent_unit_sets() {
        let a = "(a:ind) = b";
        let b = "(b:ind) = c";
        let neq = "~((c:ind) = a)";
        assert_eq!(classify(&[a, b, neq]), Some(false));
        assert_eq!(classify(&[a, neq]), Some(true));
        assert_eq!(classify(&[a, b, "~((f:ind->ind) (f a) = f (f c))"]), Some(false));
        assert_eq!(classify(&[a, b, "(p:ind->bool) a", "~((p:ind->bool) c)"]), Some(false));
        assert_eq!(classify(&[a, b, "(p:ind->bool) a", "~((q:ind->bool) c)"]), Some(true));
        assert_eq!(classify(&[a, "F"]), None);
        assert_eq!(classify(&["(p:bool) = q"]), None);
        assert_eq!(classify(&[a, "!x:ind. x = x"]), None);
        let mut clause = unit(term(a).unwrap());
        clause.vars.push(term("(a:ind)").unwrap());
        assert_eq!(consistent(&[clause]), None);
        let mut clause = unit(term(a).unwrap());
        clause.lits.push(term(neq).unwrap());
        assert_eq!(consistent(&[clause]), None);
    }

    #[test]
    fn ground_truth_agrees_with_connectivity() {
        let nodes = ["(a:ind)", "(b:ind)", "(c:ind)", "(d:ind)"].map(|s| term(s).unwrap());
        let f = term("(f:ind->ind)").unwrap();
        let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        for mask in 0..64 {
            let mut clauses = vec![];
            let mut reach = [1u32, 2, 4, 8];
            for (i, (x, y)) in edges.iter().copied().enumerate() {
                if mask & (1 << i) != 0 {
                    reach[x] |= 1 << y;
                    reach[y] |= 1 << x;
                    clauses.push(unit(Term::eq(&nodes[x], &nodes[y]).unwrap()));
                }
            }
            for k in 0..4 {
                for j in 0..4 {
                    if reach[j] & (1 << k) != 0 {
                        reach[j] |= reach[k];
                    }
                }
            }
            for (i, a) in nodes.iter().enumerate() {
                for (j, b) in nodes.iter().enumerate() {
                    let eq = Term::eq(&Term::app(&f, a).unwrap(), &Term::app(&f, b).unwrap()).unwrap();
                    if i != j {
                        let facts: Vec<_> = clauses.iter().map(|c| c.thm.clone()).collect();
                        let proof = equation(&eq, &facts);
                        assert_eq!(proof.is_some(), reach[i] & (1 << j) != 0);
                        if let Some(proof) = proof {
                            assert_eq!(proof.concl(), &eq);
                            assert!(proof.hyps().iter().all(|t| facts.iter().any(|f| t == f.concl())));
                        }
                    }
                    clauses.push(unit(unary("~", &eq).unwrap()));
                    assert_eq!(consistent(&clauses), Some(reach[i] & (1 << j) == 0));
                    clauses.pop();
                }
            }
        }
    }

    #[test]
    fn nested_applications_require_every_link() {
        let goal = term("(h:ind->ind->ind) ((f:ind->ind) a) b = (c:ind)").unwrap();
        let facts = ["(h:ind->ind->ind) = k", "(a:ind) = u", "(g:ind->ind) = f", "(b:ind) = d",
            "(c:ind) = (k:ind->ind->ind) ((g:ind->ind) u) d"];
        let mut facts: Vec<_> = facts.iter().map(|s| Thm::assume(&term(s).unwrap()).unwrap()).collect();
        for _ in 0..facts.len() {
            let proof = equation(&goal, &facts).unwrap();
            assert_eq!(proof.concl(), &goal);
            assert!(proof.hyps().iter().all(|t| facts.iter().any(|f| t == f.concl())));
            assert!(equation(&goal, &facts[1..]).is_none());
            facts.rotate_left(1);
        }
    }

    #[test]
    fn a_guarded_equality_requires_its_premise() {
        let goal = term("(f:ind->ind) x = f y").unwrap();
        let rule = Thm::assume(&term("~(p:bool) ==> (x:ind) = y").unwrap()).unwrap();
        for test in ["(p:bool)", "~(q:bool)"] {
            let guard = Thm::assume(&term(test).unwrap()).unwrap();
            assert!(equation(&goal, &[rule.clone(), guard]).is_none());
        }
        let guard = Thm::assume(&term("~(p:bool)").unwrap()).unwrap();
        let proof = equation(&goal, &[rule.clone(), guard.clone()]).unwrap();
        assert_eq!(proof.concl(), &goal);
        assert_eq!(proof.hyps().len(), 2);
        assert!(proof.hyps().contains(rule.concl()));
        assert!(proof.hyps().contains(guard.concl()));
    }

    #[test]
    fn contradictory_inputs_still_need_a_kernel_proof() {
        let nnf = Simp::new(&[]).unwrap();
        for facts in [
            vec!["(a:ind) = b", "~((b:ind) = a)"],
            vec!["(a:ind) = b", "(b:ind) = c", "~((a:ind) = c)"],
            vec!["(a:ind) = b", "~((f:ind->ind) a = f b)"],
            vec!["(a:ind) = b", "(p:ind->bool) a", "~((p:ind->bool) b)"],
        ] {
            let assumptions: Vec<_> = facts.iter().map(|s| Thm::assume(&term(s).unwrap()).unwrap()).collect();
            let proof = refute(&nnf, &assumptions, 8, 20_000).unwrap();
            assert!(is_const(proof.concl(), "F"));
            assert!(proof.hyps().iter().all(|t| assumptions.iter().any(|a| t == a.concl())));
        }
    }
}
