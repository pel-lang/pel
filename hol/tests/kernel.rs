use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::{define, define_type, infinity_axiom, logic, select_axiom, Thm};

fn b(name: &str) -> Term {
    Term::var(name, Type::bool()).unwrap()
}

fn a() -> Type {
    Type::Var("'a".into())
}

fn body(t: &Term) -> Term {
    match t.kind() {
        Kind::Abs(_, body) => body.clone(),
        _ => panic!("expected an abstraction"),
    }
}

#[test]
fn loose_bound_variables_cannot_enter_theorems() {
    let loose = body(&Term::abs(&b("p"), &b("p")).unwrap());
    let id = Term::abs(&b("p"), &b("p")).unwrap();
    assert!(!loose.is_closed());
    assert!(Thm::assume(&loose).is_err());
    assert!(Thm::refl(&loose).is_err());
    assert!(Term::app(&id, &loose).is_err());
    assert!(Term::abs(&b("q"), &loose).is_err());
    assert!(id.open(&loose).is_err());
    assert!(Thm::inst(&[(b("p"), loose.clone())], &Thm::refl(&b("p")).unwrap()).is_err());
    assert!(Thm::beta(&loose).is_err());
    assert!(define("loose", &loose).is_err());
}

#[test]
fn abstraction_respects_hypotheses() {
    let (p, q) = (b("p"), b("q"));
    let eq = Thm::assume(&Term::eq(&p, &q).unwrap()).unwrap();
    assert!(Thm::abs(&p, &eq).is_err());
    assert!(Thm::abs(&b("r"), &eq).is_ok());
    assert!(Thm::abs(&Term::constant("=", Type::fun(a(), Type::fun(a(), Type::bool()))).unwrap(), &eq).is_err());
}

#[test]
fn substitution_does_not_capture() {
    let (p, q) = (b("p"), b("q"));
    let th = Thm::refl(&Term::abs(&q, &p).unwrap()).unwrap();
    let th = Thm::inst(&[(p.clone(), q.clone())], &th).unwrap();
    let (l, _) = th.concl().dest_eq().unwrap();
    assert_eq!(*l, Term::abs(&b("z"), &q).unwrap());
    assert_ne!(*l, Term::abs(&q, &q).unwrap());
    let k = Term::abs(&p, &Term::abs(&q, &p).unwrap()).unwrap();
    let th = Thm::beta(&Term::app(&k, &q).unwrap()).unwrap();
    assert_eq!(*th.concl().dest_eq().unwrap().1, Term::abs(&b("z"), &q).unwrap());
}

#[test]
fn types_are_checked() {
    let x = Term::var("x", a()).unwrap();
    assert!(Term::app(&x, &x).is_err());
    assert!(Term::eq(&x, &b("p")).is_err());
    assert!(Thm::assume(&x).is_err());
    assert!(Thm::inst(&[(x.clone(), b("p"))], &Thm::refl(&x).unwrap()).is_err());
    assert!(Thm::inst(&[(Term::abs(&x, &x).unwrap(), Term::abs(&x, &x).unwrap())], &Thm::refl(&x).unwrap()).is_err());
    assert!(Term::var("x", Type::App("nothing".into(), [].into())).is_err());
    assert!(Term::var("x", Type::App("bool".into(), [a()].into())).is_err());
    assert!(Term::constant("=", Type::bool()).is_err());
    let bad = [("'a".into(), Type::App("nothing".into(), [].into()))];
    assert!(Thm::inst_type(&bad, &Thm::refl(&x).unwrap()).is_err());
}

#[test]
fn rules_reject_mismatches() {
    let (p, q) = (Thm::assume(&b("p")).unwrap(), Thm::assume(&b("q")).unwrap());
    let (pp, qq) = (Thm::refl(&b("p")).unwrap(), Thm::refl(&b("q")).unwrap());
    assert!(Thm::trans(&pp, &qq).is_err());
    assert!(Thm::trans(&p, &q).is_err());
    assert!(Thm::eq_mp(&pp, &q).is_err());
    assert!(Thm::comb(&pp, &qq).is_err());
    let both = Thm::deduct(&p, &q).unwrap();
    assert_eq!(both.hyps().len(), 2);
    assert_eq!(Thm::deduct(&p, &p).unwrap().hyps().len(), 0);
}

#[test]
fn definitions_are_conservative() {
    assert!(define("free", &b("p")).is_err());
    assert!(define("=", &Term::abs(&b("p"), &b("p")).unwrap()).is_err());
    let x = Term::var("x", a()).unwrap();
    let id = Term::abs(&x, &x).unwrap();
    assert!(define("hidden", &Term::eq(&id, &id).unwrap()).is_err());
    assert!(define("once", &id).is_ok());
    assert!(define("once", &id).is_err());
}

#[test]
fn type_definitions_need_a_closed_theorem() {
    let id = Term::abs(&b("p"), &b("p")).unwrap();
    let assumed = Thm::assume(&Term::app(&id, &b("p")).unwrap()).unwrap();
    assert!(define_type("empty", "mk", "dest", &assumed).is_err());
    let pred = Term::app(&Term::constant("=", Type::fun(Type::bool(), Type::fun(Type::bool(), Type::bool()))).unwrap(), &b("p")).unwrap();
    let open = Thm::refl(&b("p")).unwrap();
    assert_eq!(*open.concl(), Term::app(&pred, &b("p")).unwrap());
    assert!(define_type("open", "mk", "dest", &open).is_err());
    let good = Thm::refl(&id).unwrap();
    assert!(define_type("bool", "mk", "dest", &good).is_err());
    assert!(define_type("unit", "same", "same", &good).is_err());
    assert!(define_type("unit", "mk", "dest", &good).is_ok());
    assert!(define_type("unit", "mk2", "dest2", &good).is_err());
    assert!(define_type("unit2", "mk", "dest2", &good).is_err());
}

#[test]
fn logic_cannot_be_redefined_before_the_axioms() {
    let id = Term::abs(&b("p"), &b("p")).unwrap();
    assert!(define("ONTO", &id).is_ok());
    assert!(logic("T").is_err());
    assert!(select_axiom().is_err());
    assert!(infinity_axiom().is_err());
}

#[test]
fn free_variables_survive_binding_opening_and_instantiation() {
    let (p, q, r) = (b("p"), b("q"), b("r"));
    let vars = |t: &Term| {
        let mut out = vec![];
        t.free_vars(&mut out);
        out
    };
    let test = Term::eq(&Term::eq(&p, &q).unwrap(), &p).unwrap();
    let f = Term::abs(&p, &test).unwrap();
    assert_eq!(vars(&test), [p.clone(), q.clone()]);
    assert_eq!(vars(&f), [q.clone()]);
    assert!(!f.has_free(&p) && f.has_free(&q));
    let g = Term::abs(&q, &f).unwrap();
    assert!(vars(&g).is_empty());
    let opened = g.open(&p).unwrap();
    assert_eq!(vars(&opened), [p.clone()]);
    assert_eq!(vars(&opened.open(&r).unwrap()), [r.clone(), p.clone()]);
    let proof = Thm::refl(&f).unwrap();
    let closed = Term::eq(&g, &g).unwrap();
    let after = Thm::inst(&[(q, closed)], &proof).unwrap();
    assert!(vars(after.concl()).is_empty());
    let applied = Term::app(&f, &p).unwrap();
    assert_eq!(vars(&applied), [b("q"), p]);
    assert!(define("contains_free_input", &applied).is_err());
}

#[test]
fn only_the_exported_proof_contributes_library_reads() {
    use pel_hol::trace;
    let root = std::env::temp_dir().join(format!("pel-reads-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let out = root.join("kept.holproof");
    trace::record(&root.join("kept.part"), Default::default()).unwrap();
    let id = Term::abs(&b("x"), &b("x")).unwrap();
    let claim = Term::eq(&id, &id).unwrap();
    let imported = |name: &str| trace::seal(&trace::external(name, &claim).unwrap()).unwrap();
    let kept = imported("retained");
    let _ = imported("unused");
    let again = trace::seal(&kept).unwrap();
    let result = trace::export(&out, &[("result".into(), again, true)]).unwrap();
    let bytes = std::fs::read_to_string(&out).unwrap();
    assert_eq!(bytes.len() as u64, result.bytes);
    assert_eq!(result.reads, [('f', "retained".into())].into());
    assert!(bytes.contains("NAMED retained\n"));
    assert!(!bytes.contains("unused"));
    std::fs::remove_dir_all(root).unwrap();
}
