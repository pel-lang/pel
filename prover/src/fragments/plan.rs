use super::*;
use pel_hol::compute::Code;
use pel_hol::term::{table::Table, Kind, Type};
use pel_hol::thm::{eta_axiom, logic, select_axiom};
use std::rc::Rc;

type Id = u32;

enum Ty {
    Var(Box<str>),
    App(Box<str>, Box<[Id]>),
}

enum Node {
    Var(Box<str>, Id),
    Const(Box<str>, Id),
    Bound(u32),
    App(Id, Id),
    Abs(Box<str>, Id, Id),
}

enum Proof {
    Ref(u64),
    Seal(Id),
    Named(Box<str>),
    Def(Box<str>),
    Eta,
    Select,
    Refl(Id),
    Trans(Id, Id),
    Comb(Id, Id),
    Abs(Id, Id),
    Beta(Id),
    Assume(Id),
    EqMp(Id, Id),
    Deduct(Id, Id),
    InstTy(Id, Box<[(Box<str>, Id)]>),
    Inst(Id, Box<[(Id, Id)]>),
    Compute(Id, Id),
}

struct Program {
    rules: Vec<Id>,
    eqs: Vec<Id>,
    ctors: Vec<Id>,
}

#[derive(Default)]
pub(super) struct Plan {
    types: Vec<Ty>,
    nodes: Vec<Node>,
    programs: Vec<Program>,
    proofs: Vec<Proof>,
    outputs: Vec<Id>,
    refs: Vec<u64>,
    extra: usize,
}

#[derive(Default)]
struct Store {
    entries: usize,
    types: FxMap<Type, Id>,
    terms: FxMap<*const Kind, Id>,
    proofs: FxMap<*const Step, Id>,
    programs: FxMap<*const Code, Id>,
    plan: Plan,
}

impl Store {
    fn reserve(&mut self) -> Option<()> {
        if self.entries == 96_000 {
            return None;
        }
        self.entries += 1;
        Some(())
    }

    fn ty(&mut self, t: &Type) -> Option<Id> {
        if let Some(&old) = self.types.get(t) {
            return Some(old);
        }
        self.reserve()?;
        let row = match t {
            Type::Var(n) => {
                self.plan.extra += n.len();
                Ty::Var(n.as_ref().into())
            }
            Type::App(n, args) => {
                self.plan.extra += n.len() + 4 * args.len();
                Ty::App(n.as_ref().into(), args.iter().map(|x| self.ty(x)).collect::<Option<_>>()?)
            }
        };
        let id = self.plan.types.len() as Id;
        self.plan.types.push(row);
        self.types.insert(t.clone(), id);
        Some(id)
    }

    fn term(&mut self, t: &Term) -> Option<Id> {
        let key = t.kind() as *const Kind;
        if let Some(&old) = self.terms.get(&key) {
            return Some(old);
        }
        self.reserve()?;
        let row = match t.kind() {
            Kind::Var(n) => {
                self.plan.extra += n.len();
                Node::Var(n.as_ref().into(), self.ty(t.ty())?)
            }
            Kind::Const(n) => {
                self.plan.extra += n.len();
                Node::Const(n.as_ref().into(), self.ty(t.ty())?)
            }
            Kind::Bound(n) => Node::Bound(*n),
            Kind::App(f, x) => Node::App(self.term(f)?, self.term(x)?),
            Kind::Abs(n, b) => {
                self.plan.extra += n.len();
                Node::Abs(n.as_ref().into(), self.ty(t.ty())?, self.term(b)?)
            }
        };
        let id = self.plan.nodes.len() as Id;
        self.plan.nodes.push(row);
        self.terms.insert(key, id);
        Some(id)
    }

    fn code(&mut self, code: &Code, local: &Local) -> Option<Id> {
        let key = code as *const Code;
        if let Some(&old) = self.programs.get(&key) {
            return Some(old);
        }
        self.reserve()?;
        let program = Program {
            rules: code.rules().iter().map(|t| self.prove(t, local)).collect::<Option<_>>()?,
            eqs: code.eqs().iter().map(|t| self.prove(t, local)).collect::<Option<_>>()?,
            ctors: code.ctors().iter().map(|t| self.term(t)).collect::<Option<_>>()?,
        };
        self.plan.extra += 4 * (program.rules.capacity() + program.eqs.capacity() + program.ctors.capacity());
        let id = self.plan.programs.len() as Id;
        self.plan.programs.push(program);
        self.programs.insert(key, id);
        Some(id)
    }

    fn prove(&mut self, t: &Thm, local: &Local) -> Option<Id> {
        let key = t.step() as *const Step;
        if let Some(&old) = self.proofs.get(&key) {
            return Some(old);
        }
        self.reserve()?;
        let row = match t.step() {
            Step::Sealed(i) => match local.get(i) {
                Some(src) => Proof::Seal(self.prove(src, local)?),
                None => {
                    let key = signature(t);
                    self.plan.refs.push(key);
                    Proof::Ref(key)
                }
            },
            Step::Named(n) => {
                self.plan.extra += n.len();
                Proof::Named(n.as_ref().into())
            }
            Step::Define(n) => {
                self.plan.extra += n.len();
                Proof::Def(n.as_ref().into())
            }
            Step::Axiom("eta") => Proof::Eta,
            Step::Axiom("select") => Proof::Select,
            Step::Refl(x) => Proof::Refl(self.term(x)?),
            Step::Beta(x) => Proof::Beta(self.term(x)?),
            Step::Assume(x) => Proof::Assume(self.term(x)?),
            Step::Trans(a, b) => Proof::Trans(self.prove(a, local)?, self.prove(b, local)?),
            Step::Comb(a, b) => Proof::Comb(self.prove(a, local)?, self.prove(b, local)?),
            Step::EqMp(a, b) => Proof::EqMp(self.prove(a, local)?, self.prove(b, local)?),
            Step::Deduct(a, b) => Proof::Deduct(self.prove(a, local)?, self.prove(b, local)?),
            Step::Abs(x, a) => Proof::Abs(self.term(x)?, self.prove(a, local)?),
            Step::InstType(map, a) => {
                self.plan.extra += map.iter().map(|(s, _)| s.len() + 24).sum::<usize>();
                Proof::InstTy(
                    self.prove(a, local)?,
                    map.iter()
                        .map(|(s, ty)| Some((s.as_ref().into(), self.ty(ty)?)))
                        .collect::<Option<_>>()?,
                )
            }
            Step::Inst(map, a) => {
                self.plan.extra += 8 * map.len();
                Proof::Inst(
                    self.prove(a, local)?,
                    map.iter()
                        .map(|(x, y)| Some((self.term(x)?, self.term(y)?)))
                        .collect::<Option<_>>()?,
                )
            }
            Step::Compute(c, a) => Proof::Compute(self.code(c, local)?, self.term(a)?),
            _ => return None,
        };
        let id = self.plan.proofs.len() as Id;
        self.plan.proofs.push(row);
        self.proofs.insert(key, id);
        Some(id)
    }
}

impl Plan {
    pub(super) fn of(t: &Thm, local: &Local) -> Option<Self> {
        Self::of_many(std::slice::from_ref(t), local)
    }

    pub(super) fn of_many(ts: &[Thm], local: &Local) -> Option<Self> {
        let mut s = Store::default();
        for t in ts {
            let id = s.prove(t, local)?;
            s.plan.outputs.push(id);
        }
        let mut plan = s.plan;
        plan.refs.sort_unstable();
        plan.refs.dedup();
        plan.proofs.shrink_to_fit();
        plan.nodes.shrink_to_fit();
        Some(plan)
    }

    pub(super) fn size(&self) -> usize {
        fn bytes<T>(v: &Vec<T>) -> usize {
            v.capacity() * std::mem::size_of::<T>()
        }
        bytes(&self.types)
            + bytes(&self.nodes)
            + bytes(&self.programs)
            + bytes(&self.proofs)
            + bytes(&self.refs)
            + bytes(&self.outputs)
            + self.extra
    }

    pub(super) fn run(&self, thms: &BTreeMap<String, Thm>, refs: &FxMap<u64, Thm>) -> Res<Thm> {
        self.run_many(thms, refs)?.pop().ok_or_else(|| "empty proof".into())
    }

    pub(super) fn run_many(&self, thms: &BTreeMap<String, Thm>, refs: &FxMap<u64, Thm>) -> Res<Vec<Thm>> {
        let mut types = Vec::<Type>::with_capacity(self.types.len());
        for row in &self.types {
            let ty = match row {
                Ty::Var(n) => Type::Var(n.as_ref().into()),
                Ty::App(n, args) => Type::App(n.as_ref().into(), args.iter().map(|&i| types[i as usize].clone()).collect()),
            };
            types.push(ty);
        }
        let ty = |i: Id| types[i as usize].clone();
        let mut nodes = Table::with_capacity(self.nodes.len(), 0);
        for row in &self.nodes {
            match row {
                Node::Var(n, i) => nodes.leaf(Term::var(n, ty(*i))?)?,
                Node::Const(n, i) => nodes.leaf(Term::constant(n, ty(*i))?)?,
                Node::Bound(i) => nodes.bound(*i as usize)?,
                Node::App(a, b) => nodes.app(*a as usize, *b as usize)?,
                Node::Abs(n, i, b) => nodes.abs(n, ty(*i), *b as usize)?,
            }
        }
        let mut term = |i: Id| nodes.root(i as usize, |n| n.into());
        let mut codes = vec![None; self.programs.len()];
        let mut steps = Vec::<Thm>::with_capacity(self.proofs.len());
        for step in &self.proofs {
            let th = |i: Id| &steps[i as usize];
            let result = match step {
                Proof::Ref(k) => refs.get(k).ok_or("unknown seal")?.clone(),
                Proof::Seal(i) => trace::seal(th(*i))?,
                Proof::Named(n) => thms.get(n.as_ref()).ok_or("unknown fact")?.clone(),
                Proof::Def(n) => logic(n)?,
                Proof::Eta => eta_axiom()?,
                Proof::Select => select_axiom()?,
                Proof::Refl(a) => Thm::refl(&term(*a)?)?,
                Proof::Beta(a) => Thm::beta(&term(*a)?)?,
                Proof::Assume(a) => Thm::assume(&term(*a)?)?,
                Proof::Abs(a, b) => Thm::abs(&term(*a)?, th(*b))?,
                Proof::Trans(a, b) => Thm::trans(th(*a), th(*b))?,
                Proof::Comb(a, b) => Thm::comb(th(*a), th(*b))?,
                Proof::EqMp(a, b) => Thm::eq_mp(th(*a), th(*b))?,
                Proof::Deduct(a, b) => Thm::deduct(th(*a), th(*b))?,
                Proof::InstTy(i, map) => {
                    let pairs: Vec<_> = map.iter().map(|(n, t)| (n.as_ref().into(), ty(*t))).collect();
                    Thm::inst_type(&pairs, th(*i))?
                }
                Proof::Inst(i, map) => {
                    let pairs = map.iter().map(|(a, b)| Ok((term(*a)?, term(*b)?))).collect::<Res<Vec<_>>>()?;
                    Thm::inst(&pairs, th(*i))?
                }
                Proof::Compute(c, t) => {
                    let id = *c as usize;
                    if codes[id].is_none() {
                        let prog = &self.programs[id];
                        let collect = |ids: &[Id]| ids.iter().map(|i| th(*i).clone()).collect::<Vec<_>>();
                        let ctors = prog.ctors.iter().map(|&i| term(i)).collect::<Res<Vec<_>>>()?;
                        codes[id] = Some(Rc::new(Code::new(&collect(&prog.rules), &collect(&prog.eqs), &ctors)?));
                    }
                    Thm::compute(codes[id].as_ref().unwrap(), &term(*t)?)?
                }
            };
            steps.push(result);
        }
        Ok(self.outputs.iter().map(|&id| steps[id as usize].clone()).collect())
    }

    pub(super) fn inputs(&self, saved: &FxMap<u64, Thm>) -> Option<FxMap<u64, Thm>> {
        self.refs.iter().map(|&k| Some((k, saved.get(&k)?.clone()))).collect()
    }
}

#[test]
fn growth_is_bounded_while_visiting_a_single_proof() -> Res<()> {
    let t = Term::var("a", Type::bool())?;
    let mut store = Store {
        entries: 95_997,
        ..Store::default()
    };
    let th = Thm::refl(&t)?;
    let id = store.prove(&th, &Local::default()).unwrap();
    assert_eq!(store.entries, 96_000);
    assert_eq!(Some(id), store.prove(&th, &Local::default()));
    assert_eq!(store.term(&Term::var("b", Type::bool())?), None);
    assert_eq!(store.prove(&Thm::assume(&t)?, &Local::default()), None);
    Ok(())
}
