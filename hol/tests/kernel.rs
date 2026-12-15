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

#[test]
fn identity_steps_keep_local_assumptions_and_reject_wrong_terms() {
    let (p, q) = (b("p"), b("q"));
    let (rp, rq) = (Thm::refl(&p).unwrap(), Thm::refl(&q).unwrap());
    let pq = Term::eq(&p, &q).unwrap();
    let premise = Thm::assume(&pq).unwrap();
    let proof = Thm::assume(&p).unwrap();
    assert!(Thm::trans(&rq, &premise).is_err());
    assert!(Thm::trans(&premise, &rp).is_err());
    assert!(Thm::eq_mp(&rq, &proof).is_err());
    assert!(Thm::abs(&p, &premise).is_err());
    for th in [Thm::trans(&rp, &premise), Thm::trans(&premise, &rq)] {
        assert_eq!(th.unwrap().statement(), premise.statement());
    }
    assert_eq!(Thm::eq_mp(&rp, &proof).unwrap().statement(), proof.statement());
    let same = Thm::assume(rp.concl()).unwrap();
    let conditional = Thm::eq_mp(&same, &proof).unwrap();
    assert_eq!(conditional.hyps().len(), 2);
    assert!(conditional.hyps().contains(rp.concl()));
    assert!(conditional.hyps().contains(&p));
    assert_eq!(Thm::trans(&same, &rp).unwrap().statement(), same.statement());
}

#[test]
fn reflexivity_propagates_only_after_types_and_substitutions_are_checked() {
    use pel_hol::thm::Step;
    let (p, q) = (b("p"), b("q"));
    let rp = Thm::refl(&p).unwrap();
    let id = Term::abs(&p, &p).unwrap();
    let rid = Thm::refl(&id).unwrap();
    assert!(Thm::comb(&rp, &rp).is_err());
    assert!(Thm::comb(&rid, &rid).is_err());
    assert!(Thm::abs(&id, &rp).is_err());
    assert!(Thm::inst(&[(p.clone(), id.clone())], &rp).is_err());
    assert!(Thm::inst(&[(id.clone(), id.clone())], &rp).is_err());
    let invalid = Type::App("fun".into(), std::rc::Rc::from([a()]));
    assert!(Thm::inst_type(&[("'a".into(), invalid)], &rp).is_err());
    let x = Term::var("x", a()).unwrap();
    for (got, expected) in [
        (Thm::comb(&rid, &rp), Term::app(&id, &p).unwrap()),
        (Thm::abs(&p, &rp), id),
        (Thm::inst(&[(p, q.clone())], &rp), q),
        (Thm::inst_type(&[("'a".into(), Type::bool())], &Thm::refl(&x).unwrap()), b("x")),
    ] {
        let proof = got.unwrap();
        assert_eq!(proof.statement(), Thm::refl(&expected).unwrap().statement());
        assert!(matches!(proof.step(), Step::Refl(t) if *t == expected));
        assert!(proof.hyps().is_empty());
    }
}

#[test]
fn identity_steps_preserve_the_requested_binder_names() {
    fn identity(name: &str) -> Term {
        let v = b(name);
        let t = Term::abs(&v, &v).unwrap();
        Term::eq(&t, &t).unwrap()
    }
    fn binder(t: &Term) -> &str {
        let (id, _) = t.dest_eq().unwrap();
        let Kind::Abs(n, _) = id.kind() else { panic!() };
        n
    }
    let (left, right) = (identity("first"), identity("second"));
    assert_eq!(left, right);
    let first = Thm::refl(&left).unwrap();
    let second = Thm::refl(&right).unwrap();
    let chain = Thm::trans(&first, &second).unwrap();
    let (a, z) = chain.concl().dest_eq().unwrap();
    assert_eq!(binder(a), "first");
    assert_eq!(binder(z), "second");
    let given = Thm::assume(&left).unwrap();
    let conclusion = Thm::eq_mp(&second, &given).unwrap();
    assert_eq!(binder(conclusion.concl()), "second");
    assert_eq!(binder(&conclusion.hyps()[0]), "first");
}
