use pel_hol::compute::Code;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::{define, logic, Step, Thm};
use std::rc::Rc;

fn bool() -> Type {
    Type::bool()
}

fn ind() -> Type {
    Type::App("ind".into(), Rc::new([]))
}

fn p() -> Term {
    Term::var("p", bool()).unwrap()
}

fn c(name: &str) -> Term {
    Term::constant(name, pel_hol::term::const_type(name).unwrap()).unwrap()
}

fn ap(f: &Term, args: &[&Term]) -> Term {
    args.iter().fold(f.clone(), |f, a| Term::app(&f, a).unwrap())
}

fn sym(th: &Thm) -> Thm {
    let (l, _) = th.concl().dest_eq().unwrap();
    let Kind::App(f, _) = th.concl().kind() else { panic!() };
    let Kind::App(eq, _) = f.kind() else { panic!() };
    let same = Thm::refl(l).unwrap();
    let swap = Thm::comb(&Thm::comb(&Thm::refl(eq).unwrap(), th).unwrap(), &same).unwrap();
    Thm::eq_mp(&swap, &same).unwrap()
}

fn equation(def: &Thm, vars: &[&Term]) -> Thm {
    let mut th = def.clone();
    for x in vars {
        th = Thm::comb(&th, &Thm::refl(x).unwrap()).unwrap();
        let (_, r) = th.concl().dest_eq().unwrap();
        th = Thm::trans(&th, &Thm::beta(r).unwrap()).unwrap();
    }
    th
}

fn lam(vars: &[&Term], body: &Term) -> Term {
    vars.iter().rev().fold(body.clone(), |b, x| Term::abs(x, &b).unwrap())
}

struct World {
    lf: Term,
    node: Term,
    eqs: Vec<Thm>,
    id1: Thm,
}

fn world(levels: usize) -> World {
    logic("T").unwrap();
    let x = Term::var("x", ind()).unwrap();
    let pick = Term::constant("@", Type::fun(Type::fun(ind(), bool()), ind())).unwrap();
    let some = Term::app(&pick, &Term::abs(&x, &c("T")).unwrap()).unwrap();
    define("lf", &some).unwrap();
    let (a, b) = (Term::var("a", ind()).unwrap(), Term::var("b", ind()).unwrap());
    define("node", &lam(&[&a, &b], &c("lf"))).unwrap();
    let mut eqs = vec![equation(&define("g0", &lam(&[&p()], &c("lf"))).unwrap(), &[&p()])];
    for k in 1..=levels {
        let prev = ap(&c(&format!("g{}", k - 1)), &[&p()]);
        let body = ap(&c("node"), &[&prev, &prev]);
        eqs.push(equation(&define(&format!("g{k}"), &lam(&[&p()], &body)).unwrap(), &[&p()]));
    }
    let id1 = equation(&define("id1", &lam(&[&p()], &p())).unwrap(), &[&p()]);
    World { lf: c("lf"), node: c("node"), eqs, id1 }
}

fn slow(t: &Term, eqs: &[Thm]) -> Thm {
    let mut head = t.clone();
    let mut args = vec![];
    while let Kind::App(f, x) = head.kind() {
        args.insert(0, x.clone());
        let f = f.clone();
        head = f;
    }
    let mut th = Thm::refl(&head).unwrap();
    for a in &args {
        th = Thm::comb(&th, &slow(a, eqs)).unwrap();
    }
    let (_, now) = th.concl().dest_eq().unwrap();
    let now = now.clone();
    for eq in eqs {
        let (l, _) = eq.concl().dest_eq().unwrap();
        let mut lhead = l.clone();
        let mut params = vec![];
        while let Kind::App(f, x) = lhead.kind() {
            params.insert(0, x.clone());
            let f = f.clone();
            lhead = f;
        }
        if lhead != head {
            continue;
        }
        let mut vals = vec![];
        let mut cur = now.clone();
        while let Kind::App(f, x) = cur.kind() {
            vals.insert(0, x.clone());
            let f = f.clone();
            cur = f;
        }
        let map: Vec<(Term, Term)> = params.into_iter().zip(vals).collect();
        let step = Thm::inst(&map, eq).unwrap();
        let (_, r) = step.concl().dest_eq().unwrap();
        let rest = slow(r, eqs);
        return Thm::trans(&th, &Thm::trans(&step, &rest).unwrap()).unwrap();
    }
    th
}

fn code(w: &World) -> Rc<Code> {
    Rc::new(Code::new(&[], &w.eqs, &[w.lf.clone(), w.node.clone()]).unwrap())
}

#[test]
fn computes_what_rewriting_proves() {
    let w = world(6);
    let code = code(&w);
    for k in 0..=6 {
        let t = ap(&c(&format!("g{k}")), &[&c("T")]);
        let fast = Thm::compute(&code, &t).unwrap();
        let by_hand = slow(&t, &w.eqs);
        assert!(fast.hyps().is_empty());
        assert_eq!(fast.concl(), by_hand.concl());
        assert!(matches!(fast.step(), Step::Compute(..)));
    }
}

#[test]
fn computes_truth_values_and_constructors_as_themselves() {
    let w = world(0);
    let code = Rc::new(Code::new(&[], &[w.id1.clone()], &[w.lf.clone(), w.node.clone()]).unwrap());
    let th = Thm::compute(&code, &ap(&c("id1"), &[&c("F")])).unwrap();
    assert_eq!(th.concl().dest_eq().unwrap().1, &c("F"));
    let leaf = ap(&w.node, &[&w.lf, &w.lf]);
    let th = Thm::compute(&code, &leaf).unwrap();
    assert_eq!(th.concl(), Thm::refl(&leaf).unwrap().concl());
}

fn refused(rules: &[Thm], eqs: &[Thm], ctors: &[Term], why: &str) {
    match Code::new(rules, eqs, ctors) {
        Ok(_) => panic!("accepted, expected: {why}"),
        Err(e) => assert!(e.contains(why), "{e} does not say {why}"),
    }
}

fn truth() -> Thm {
    let def = logic("T").unwrap();
    let (_, r) = def.concl().dest_eq().unwrap();
    let (id, _) = r.dest_eq().unwrap();
    Thm::eq_mp(&sym(&def), &Thm::refl(id).unwrap()).unwrap()
}

#[test]
fn refuses_ill_shaped_equations() {
    let w = world(0);
    refused(&[], &[truth()], &[], "must be an equation");
    refused(&[], &[Thm::refl(&p()).unwrap()], &[], "must define a constant");
    refused(&[], &[Thm::refl(&c("T")).unwrap()], &[], "built in");
    let at_t = Thm::inst(&[(p(), c("T"))], &w.id1).unwrap();
    refused(&[], &[at_t], &[], "not a variable");
    let q = Term::var("q", bool()).unwrap();
    let k2 = equation(&define("k2", &lam(&[&p(), &q], &p())).unwrap(), &[&p(), &q]);
    let twice = Thm::inst(&[(q.clone(), p())], &k2).unwrap();
    refused(&[], &[twice], &[], "repeats a variable");
    let a = Term::var("x", Type::Var("'a".into())).unwrap();
    let pid = equation(&define("pid", &lam(&[&a], &a)).unwrap(), &[&a]);
    refused(&[], &[pid], &[], "type variables");
    let f = Term::var("f", Type::fun(bool(), bool())).unwrap();
    let hi = equation(&define("hi", &lam(&[&f], &ap(&f, &[&c("T")]))).unwrap(), &[&f]);
    refused(&[], &[hi], &[], "function argument");
    refused(&[], &[w.id1.clone(), w.id1.clone()], &[], "given twice");
    refused(&[], &[w.eqs[0].clone()], &[c("g0")], "given twice");
    refused(&[], &[], &[c("T")], "cannot be a constructor");
    refused(&[], &[], &[c("id1")], "truth value");
    refused(&[], &[], &[p()], "must be a constant");
}

#[test]
fn refuses_equations_with_hypotheses() {
    let w = world(0);
    let assumed = Thm::assume(w.id1.concl()).unwrap();
    refused(&[], &[assumed], &[], "hypotheses");
}

#[test]
fn refuses_wrong_characteristic_theorems() {
    let w = world(0);
    refused(&[Thm::refl(&c("T")).unwrap()], &[], &[], "not a characteristic theorem");
    refused(&[w.id1.clone()], &[], &[], "not a characteristic theorem");
    refused(&[truth()], &[], &[], "not a characteristic theorem");
    let fake = Term::eq(&c("lf"), &c("lf")).unwrap();
    refused(&[Thm::assume(&Term::eq(&fake, &fake).unwrap()).unwrap()], &[], &[], "hypotheses");
}

#[test]
fn refuses_terms_it_cannot_compute() {
    let w = world(1);
    let code = code(&w);
    let q = Term::var("q", bool()).unwrap();
    let no = |t: &Term, why: &str| match Thm::compute(&code, t) {
        Ok(th) => panic!("computed {:?}", th.concl()),
        Err(e) => assert!(e.contains(why), "{e} does not say {why}"),
    };
    no(&ap(&c("g1"), &[&q]), "free variable");
    no(&ap(&c("id1"), &[&c("T")]), "neither built in nor given");
    no(&ap(&lam(&[&p()], &p()), &[&c("T")]), "abstractions");
    no(&ap(&w.node, &[&w.lf]), "not fully applied");
    no(&ap(&c("~"), &[&c("T")]), "needs the characteristic theorem");
    let rx = Term::var("x", ind()).unwrap();
    no(&Term::eq(&rx, &rx).unwrap(), "only on numbers");
}

fn some_of(ty: Type) -> Term {
    let x = Term::var("x", ty.clone()).unwrap();
    let same = Thm::refl(&x).unwrap().concl().clone();
    let pick = Term::constant("@", Type::fun(Type::fun(ty.clone(), bool()), ty)).unwrap();
    Term::app(&pick, &Term::abs(&x, &same).unwrap()).unwrap()
}

#[test]
fn refuses_builtin_constants_of_another_type() {
    let names = ["0", "SUC", "BIT0", "BIT1", "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "T", "F", "/\\", "\\/", "~", "COND"];
    for name in names {
        std::thread::spawn(move || {
            define("lf", &some_of(ind())).unwrap();
            let code = Rc::new(Code::new(&[], &[], &[c("lf")]).unwrap());
            Thm::compute(&code, &c("lf")).unwrap();
            define(name, &some_of(Type::Var("'a".into()))).unwrap();
            let e = Thm::compute(&code, &c("lf")).unwrap_err();
            assert!(e.contains(&format!("{name} has another type than its laws")), "{name}: {e}");
        })
        .join()
        .unwrap();
    }
}

#[test]
fn a_loop_runs_out_of_its_budget() {
    let w = world(40);
    logic("T").unwrap();
    define("lp", &lam(&[&p()], &p())).unwrap();
    let lp = ap(&c("lp"), &[&p()]);
    let looping = Thm::refl(&lp).unwrap();
    let small = Rc::new(Code::new(&[], &[looping], &[]).unwrap());
    let err = Thm::compute(&small, &ap(&c("lp"), &[&c("T")])).unwrap_err();
    assert!(err.contains("too deep") || err.contains("fuel"), "{err}");
    let big = code(&w);
    let err = Thm::compute(&big, &ap(&c("g40"), &[&c("T")])).unwrap_err();
    assert!(err.contains("memory") || err.contains("fuel"), "{err}");
}

#[test]
fn the_trace_records_a_compute_step() {
    let w = world(2);
    let dir = std::env::temp_dir().join(format!("pel-compute-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (part, out) = (dir.join("t.part"), dir.join("t.holproof"));
    pel_hol::trace::record(&part, Default::default()).unwrap();
    let code = code(&w);
    let th = Thm::compute(&code, &ap(&c("g2"), &[&c("T")])).unwrap();
    pel_hol::trace::finish(&out, &[("g2_T".into(), th, true)]).unwrap();
    let text = std::fs::read_to_string(&out).unwrap();
    let line = text.lines().find(|l| l.starts_with("COMPUTE ")).expect("no compute step");
    let words: Vec<&str> = line.split(' ').collect();
    assert_eq!(words[2], "0");
    assert_eq!(words[3], "3");
    assert_eq!(words[7], "2");
    assert!(text.contains("theorem g2_T"));
    std::fs::remove_dir_all(&dir).unwrap();
}
