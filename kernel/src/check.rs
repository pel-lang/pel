use crate::core::Ty;
use crate::logic::*;
use crate::Res;

#[derive(Clone, Debug)]
pub struct Sequent {
    pub name: String,
    pub line: u32,
    pub vars: u32,
    pub arrs: Vec<Ty>,
    pub unfold: usize,
    pub hyps: Vec<Formula>,
    pub goal: Formula,
    pub view: Vec<(String, Term)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Axiom {
    Unfold(Term),
    Divide(Term),
    Elem(Term),
    Length(u32),
    Cong(Term, Term),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Proof {
    Absurd(usize),
    Linear(Vec<(usize, i128)>),
    And(usize, Box<Proof>),
    Or(usize, Box<Proof>, Box<Proof>),
    Inst(usize, Term, Box<Proof>),
    Witness(usize, u32, Box<Proof>),
    Axiom(Axiom, Box<Proof>),
}

struct Args<'a>(&'a [Arg]);

impl Subst for Args<'_> {
    fn var(&self, v: u32) -> Res<Term> {
        match self.0.get(v as usize) {
            Some(Arg::Int(t)) => Ok(t.clone()),
            _ => Err("bad parameter in spec fn".into()),
        }
    }
    fn arr(&self, a: u32) -> Res<u32> {
        match self.0.get(a as usize) {
            Some(Arg::Arr(a)) => Ok(*a),
            _ => Err("bad array parameter in spec fn".into()),
        }
    }
}

fn unfold(tree: &Tree, call: &Term, args: &Args) -> Res<Formula> {
    Ok(match tree {
        Tree::Leaf(t) => eq(call.clone(), t.subst(args, 0)?),
        Tree::If(c, a, b) => {
            let c = c.subst(args, 0)?;
            or(and(c.clone(), unfold(a, call, args)?), and(not(c), unfold(b, call, args)?))
        }
    })
}

pub fn axiom(a: &Axiom, scope: Scope) -> Res<Formula> {
    match a {
        Axiom::Unfold(t) => {
            scope.term(t, 0)?;
            let Term::App(f, args) = t else { return Err("unfold needs a spec call".into()) };
            if *f as usize >= scope.unfold {
                return Err("spec fn cannot be unfolded here".into());
            }
            unfold(&scope.specs[*f as usize].body, t, &Args(args))
        }
        Axiom::Divide(t) => {
            scope.term(t, 0)?;
            let (Term::Div(a, k) | Term::Mod(a, k)) = t else {
                return Err("divide needs a quotient or remainder".into());
            };
            let q = Term::Div(a.clone(), *k);
            let r = Term::Mod(a.clone(), *k);
            let split = eq((**a).clone(), add(mul(lit(*k), q), r.clone()));
            Ok(and(split, and(le(lit(0), r.clone()), lt(r, lit(*k)))))
        }
        Axiom::Elem(t) => {
            scope.term(t, 0)?;
            let Term::Sel(a, _) = t else { return Err("elem needs an array read".into()) };
            match scope.arr(*a)?.range() {
                Some((lo, hi)) => Ok(and(le(lit(lo), t.clone()), le(t.clone(), lit(hi)))),
                None => Ok(Formula::True),
            }
        }
        Axiom::Length(a) => {
            scope.arr(*a)?;
            Ok(and(le(lit(0), Term::Len(*a)), le(Term::Len(*a), lit(crate::core::MAX_LEN))))
        }
        Axiom::Cong(t, u) => {
            scope.term(t, 0)?;
            scope.term(u, 0)?;
            let same = eq(t.clone(), u.clone());
            let differ = |a: &Term, b: &Term| not(eq(a.clone(), b.clone()));
            match (t, u) {
                (Term::Sel(a, i), Term::Sel(b, j)) if a == b => Ok(or(differ(i, j), same)),
                (Term::App(f, xs), Term::App(g, ys)) if f == g => {
                    let mut out = same;
                    for (x, y) in xs.iter().zip(ys) {
                        match (x, y) {
                            (Arg::Int(x), Arg::Int(y)) => out = or(differ(x, y), out),
                            (Arg::Arr(x), Arg::Arr(y)) if x == y => {}
                            _ => return Err("congruence over different arrays".into()),
                        }
                    }
                    Ok(out)
                }
                _ => Err("congruence needs matching heads".into()),
            }
        }
    }
}

struct Checker<'a> {
    arrs: &'a [Ty],
    specs: &'a [SpecFn],
    unfold: usize,
    hyps: Vec<Formula>,
}

pub fn initial(seq: &Sequent) -> Vec<Formula> {
    let mut hyps: Vec<Formula> = seq.hyps.iter().map(|h| h.nnf(true)).collect();
    hyps.push(seq.goal.nnf(false));
    hyps
}

pub fn disjuncts(f: &Formula) -> Option<(Formula, Formula)> {
    match f {
        Formula::Or(a, b) => Some(((**a).clone(), (**b).clone())),
        Formula::Not(e) => match &**e {
            Formula::Eq(a, b) => Some((lt(a.clone(), b.clone()), lt(b.clone(), a.clone()))),
            _ => None,
        },
        _ => None,
    }
}

pub fn check(seq: &Sequent, specs: &[SpecFn], proof: &Proof) -> Res<()> {
    let scope = Scope { vars: seq.vars, arrs: &seq.arrs, specs, unfold: seq.unfold };
    for f in seq.hyps.iter().chain([&seq.goal]) {
        scope.formula(f, 0)?;
    }
    let hyps = initial(seq);
    Checker { arrs: &seq.arrs, specs, unfold: seq.unfold, hyps }.run(proof, seq.vars)
}

impl Checker<'_> {
    fn scope(&self, vars: u32) -> Scope<'_> {
        Scope { vars, arrs: self.arrs, specs: self.specs, unfold: self.unfold }
    }

    fn hyp(&self, h: usize) -> Res<&Formula> {
        self.hyps.get(h).ok_or_else(|| format!("unknown hypothesis {h}"))
    }

    fn with(&mut self, new: Vec<Formula>, proof: &Proof, vars: u32) -> Res<()> {
        let mark = self.hyps.len();
        self.hyps.extend(new);
        let result = self.run(proof, vars);
        self.hyps.truncate(mark);
        result
    }

    fn run(&mut self, proof: &Proof, vars: u32) -> Res<()> {
        match proof {
            Proof::Absurd(h) => match self.hyp(*h)? {
                Formula::False => Ok(()),
                _ => Err("hypothesis is not false".into()),
            },
            Proof::Linear(parts) => {
                let mut sum = Poly::constant(0);
                for (h, k) in parts {
                    match self.hyp(*h)? {
                        Formula::Le(a, b) if *k >= 0 => sum.add_scaled(&Poly::at_least_zero(a, b)?, *k)?,
                        Formula::Eq(a, b) => {
                            let mut p = Poly::of(b)?;
                            p.add_scaled(&Poly::of(a)?, -1)?;
                            sum.add_scaled(&p, *k)?
                        }
                        _ => return Err("bad linear combination".into()),
                    }
                }
                let constant = sum.0.keys().all(|m| m.is_empty());
                if constant && sum.offset() < 0 {
                    Ok(())
                } else {
                    Err("linear combination is not a contradiction".into())
                }
            }
            Proof::And(h, next) => {
                let Formula::And(a, b) = self.hyp(*h)? else { return Err("expected and".into()) };
                let new = vec![(**a).clone(), (**b).clone()];
                self.with(new, next, vars)
            }
            Proof::Or(h, left, right) => {
                let (a, b) = disjuncts(self.hyp(*h)?).ok_or("expected or")?;
                self.with(vec![a], left, vars)?;
                self.with(vec![b], right, vars)
            }
            Proof::Inst(h, t, next) => {
                self.scope(vars).term(t, 0)?;
                let Formula::All(body) = self.hyp(*h)? else { return Err("expected forall".into()) };
                let new = body.open(t)?;
                self.with(vec![new], next, vars)
            }
            Proof::Witness(h, v, next) => {
                if *v < vars || *v == u32::MAX {
                    return Err("witness is not fresh".into());
                }
                let Formula::Ex(body) = self.hyp(*h)? else { return Err("expected exists".into()) };
                let new = body.open(&Term::Var(*v))?;
                self.with(vec![new], next, *v + 1)
            }
            Proof::Axiom(a, next) => {
                let new = axiom(a, self.scope(vars))?.nnf(true);
                self.with(vec![new], next, vars)
            }
        }
    }
}
