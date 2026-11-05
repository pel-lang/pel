use pel_kernel::check::{check, Axiom, Proof, Sequent};
use pel_kernel::core::*;
use pel_kernel::logic::*;
use pel_kernel::package::{Package, FORMAT};
use pel_kernel::semantics::obligations;

fn seq(vars: u32, hyps: Vec<Formula>, goal: Formula) -> Sequent {
    Sequent {
        name: "t".into(),
        line: 0,
        vars,
        arrs: vec![],
        unfold: 0,
        hyps,
        goal,
        view: vec![],
    }
}

fn v(n: u32) -> Term {
    Term::Var(n)
}

#[test]
fn accepts_a_valid_linear_proof() {
    let s = seq(1, vec![le(lit(1), v(0))], le(lit(0), v(0)));
    assert!(check(&s, &[], &Proof::Linear(vec![(0, 1), (1, 1)])).is_ok());
}

#[test]
fn rejects_negative_coefficients_on_inequalities() {
    let s = seq(1, vec![le(lit(0), v(0))], le(lit(1), v(0)));
    assert!(check(&s, &[], &Proof::Linear(vec![(0, -1), (1, -1)])).is_err());
    assert!(check(&s, &[], &Proof::Linear(vec![(0, 1), (1, 1)])).is_err());
}

#[test]
fn rejects_coefficient_overflow() {
    let s = seq(1, vec![le(lit(2), v(0))], le(lit(0), v(0)));
    assert!(check(&s, &[], &Proof::Linear(vec![(0, i128::MAX), (1, i128::MAX)])).is_err());
}

#[test]
fn rejects_stale_witness() {
    let bigger = Formula::All(Box::new(Formula::Ex(Box::new(lt(Term::Bound(1), Term::Bound(0))))));
    let s = seq(1, vec![bigger], Formula::False);
    let end = |h| Box::new(Proof::Linear(vec![(h, 1)]));
    let reuse = Proof::Inst(0, v(0), Box::new(Proof::Witness(2, 0, end(3))));
    assert!(check(&s, &[], &reuse).unwrap_err().contains("fresh"));
    let future = Proof::Inst(0, v(1), Box::new(Proof::Witness(2, 1, end(3))));
    assert!(check(&s, &[], &future).unwrap_err().contains("unknown variable"));
    let loose = Proof::Inst(0, Term::Bound(0), Box::new(Proof::Witness(2, 1, end(3))));
    assert!(check(&s, &[], &loose).unwrap_err().contains("loose"));
}

#[test]
fn rejects_congruence_across_arrays() {
    let sel = |a| Term::Sel(a, Box::new(lit(0)));
    let mut s = seq(0, vec![], eq(sel(0), sel(1)));
    s.arrs = vec![Ty::U8, Ty::U8];
    let p = Proof::Axiom(Axiom::Cong(sel(0), sel(1)), Box::new(Proof::Absurd(0)));
    assert!(check(&s, &[], &p).unwrap_err().contains("matching heads"));
}

fn looping() -> SpecFn {
    let call = Term::App(0, vec![Arg::Int(v(0))]);
    SpecFn {
        name: "bad".into(),
        params: vec![Kind::Int],
        measure: Some(v(0)),
        body: Tree::Leaf(add(call, lit(1))),
    }
}

#[test]
fn rejects_unfolding_a_spec_inside_its_own_termination_proof() {
    let module = Module { specs: vec![looping()], ..Module::default() };
    let (_, goals) = obligations(&module).unwrap();
    assert_eq!(goals.len(), 1);
    let call = Term::App(0, vec![Arg::Int(v(0))]);
    let p = Proof::Axiom(Axiom::Unfold(call), Box::new(Proof::Linear(vec![(1, 1)])));
    assert!(check(&goals[0], &module.specs, &p).unwrap_err().contains("cannot be unfolded"));
}

#[test]
fn rejects_recursion_without_measure_and_forward_references() {
    let mut f = looping();
    f.measure = None;
    assert!(obligations(&Module { specs: vec![f.clone()], ..Module::default() }).is_err());
    f.body = Tree::Leaf(Term::App(1, vec![Arg::Int(v(0))]));
    assert!(obligations(&Module { specs: vec![f, looping()], ..Module::default() }).is_err());
}

fn func(slots: Vec<Slot>, params: u32, results: u32, body: Vec<StmtKind>) -> Func {
    Func {
        name: "f".into(),
        line: 1,
        public: true,
        ghost: false,
        slots: slots.into_iter().map(|s| ("x".to_string(), s)).collect(),
        params,
        results,
        returns: None,
        regions: vec![0; (params + results) as usize],
        requires: vec![],
        ensures: vec![],
        measure: None,
        body: Body::Code(body.into_iter().map(|kind| Stmt { line: 1, kind }).collect()),
    }
}

fn reject(funcs: Vec<Func>, want: &str) {
    let e = obligations(&Module { funcs, ..Module::default() }).unwrap_err();
    assert!(e.contains(want), "{e}");
}

#[test]
fn rejects_aliased_mutable_slices() {
    let m = Slot::MutSlice(Ty::U8);
    let two = func(vec![m, Slot::Slice(Ty::U8)], 2, 0, vec![]);
    let call = StmtKind::Call(vec![], 0, vec![CallArg::Arr(0), CallArg::Arr(0)]);
    let mut caller = func(vec![m], 1, 0, vec![call]);
    caller.name = "g".into();
    reject(vec![two, caller], "aliased");
}

#[test]
fn rejects_ill_formed_programs() {
    let int = Slot::Int(Ty::U8);
    let shared = Slot::Slice(Ty::U8);
    let store = StmtKind::Store(0, Expr::Lit(0), Expr::Lit(0));
    reject(vec![func(vec![shared], 1, 0, vec![store])], "not mutable");
    let set = |e| StmtKind::Set(1, e);
    reject(vec![func(vec![int, int], 1, 0, vec![set(Expr::Var(1))])], "before it is set");
    reject(vec![func(vec![int], 1, 0, vec![StmtKind::Set(0, Expr::Lit(1))])], "reassigned");
    reject(vec![func(vec![int], 0, 1, vec![])], "without return");
    reject(vec![func(vec![Slot::Int(Ty::Int)], 1, 0, vec![])], "not allowed");
    let old = StmtKind::Return(vec![CallArg::Val(Expr::Get(OLD, Box::new(Expr::Lit(0))))]);
    reject(vec![func(vec![shared, int], 1, 1, vec![old])], "old values");
    let this = StmtKind::Call(vec![], 0, vec![]);
    reject(vec![func(vec![], 0, 0, vec![this])], "decreases");
}

#[test]
fn rejects_missing_and_extra_proofs() {
    let set = StmtKind::Set(1, Expr::Bin(Ty::U8, Op::Add, Box::new(Expr::Var(0)), Box::new(Expr::Lit(1))));
    let int = Slot::Int(Ty::U8);
    let module = Module { funcs: vec![func(vec![int, int], 1, 0, vec![set])], ..Module::default() };
    let pack = |proofs| Package { format: FORMAT.into(), module: module.clone(), proofs };
    assert!(pack(vec![]).verify().is_err());
    assert!(pack(vec![Proof::Absurd(0)]).verify().is_err());
    assert!(pack(vec![Proof::Absurd(0), Proof::Absurd(0)]).verify().is_err());
}
