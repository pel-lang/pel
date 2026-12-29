use pel_prover::{
    script::Script,
    syntax::{show, term},
};

fn setup() -> Script {
    let mut s = Script::new().unwrap();
    for text in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
    ] {
        s.load(text).unwrap();
    }
    s
}

#[test]
fn rules_preserve_the_inductive_definition_and_all_introductions() {
    let mut s = setup();
    for (name, options) in [("route", ""), ("travel", "[rules]")] {
        s.load(&format!(
            "inductive {name} {options}:
                {name} 0 /\\ (!n. {name} n ==> n < 8 ==> {name} (SUC n));"
        ))
        .unwrap();
    }
    for suffix in ["def", "induct", "rule1", "rule2"] {
        let statement = |name| show(s.ctx.thms[&format!("{name}_{suffix}")].concl());
        assert_eq!(
            statement("route"),
            statement("travel").replace("travel", "route")
        );
    }
    assert!(s.ctx.thms.contains_key("route_cases"));
    assert!(!s.ctx.thms.contains_key("travel_cases"));
    s.load(
        "theorem first: 0 < 8 ==> travel (SUC 0)
        proof intro; apply travel_rule2 \"0\" >> assumption | apply travel_rule1 qed",
    )
    .unwrap();
    assert!(s
        .load(
            "theorem unchecked: !n. travel n ==> travel (SUC n)
        proof intro; apply travel_rule2 \"n\" >> assumption qed"
        )
        .is_err());
    assert!(s.load("inductive wrong [typo]: wrong 0;").is_err());
    assert!(s.load("inductive leak [rules]: leak n;").is_err());
}

#[test]
fn induction_and_rules_retain_closed_arithmetic_in_their_premises() {
    let mut s = setup();
    let forms = |p: &str| {
        [
            format!("{p} (1 + 1)"),
            format!("(!n. {p} n ==> 0 * 8 <= 0 ==> n < 2 + 3 ==> {p} (SUC n))"),
            format!("(!n. {p} n ==> 6 < 4 ==> {p} 0)"),
        ]
    };
    for (name, attr) in [("route", ""), ("travel", "[rules]")] {
        let clauses = forms(name);
        s.load(&format!(
            "inductive {name} {attr}: {};",
            clauses.join(" /\\ ")
        ))
        .unwrap();
        let expected = |suffix: &str, text: &str| {
            let th = &s.ctx.thms[&format!("{name}_{suffix}")];
            assert!(th.hyps().is_empty());
            assert_eq!(th.concl(), &term(text).unwrap());
        };
        let closure = forms("p").join(" /\\ ");
        expected(
            "def",
            &format!("!x. {name} x <=> (!p. ({closure}) ==> p x)"),
        );
        expected(
            "induct",
            &format!("!p. ({closure}) ==> (!x. {name} x ==> p x)"),
        );
        for (i, text) in clauses.iter().enumerate() {
            expected(&format!("rule{}", i + 1), text);
        }
        let wrong = format!(
            "theorem wrong: {name} 0
            proof apply {name}_rule3 \"1 + 1\" {{ apply {name}_rule1 }} {{ assumption }} qed"
        );
        assert!(s.load(&wrong).is_err());
    }
}

#[test]
fn repeated_and_alpha_equivalent_hypotheses_preserve_the_stated_rule() {
    let mut s = setup();
    let step = r"!n. road n ==> n < 6 ==> (!i. i < n ==> i < 9) ==> n < 6 ==>
        (!k. k < n ==> k < 9) ==> road (SUC n)";
    s.load(&format!("inductive road [rules]: road 0 /\\ ({step});"))
        .unwrap();
    assert_eq!(s.ctx.thms["road_rule2"].concl(), &term(step).unwrap());
    assert!(s.ctx.thms["road_rule2"].hyps().is_empty());
    assert!(s
        .load(
            r#"theorem wrong: !n. road n ==> road (SUC n)
            proof intro; apply road_rule2 "n" >> assumption qed"#
        )
        .is_err());
}

#[test]
fn conjunctions_and_separate_predecessors_keep_their_order() {
    let mut s = setup();
    let clauses = [
        "accepted 0",
        "(!i. accepted i ==> i < 4 ==> accepted (SUC i))",
        "(!i j. (accepted i /\\ accepted j) ==> accepted (i + j))",
        "(!a b. accepted a ==> accepted b ==> a < b ==> accepted (a * b))",
    ];
    s.load(&format!(
        "inductive accepted [rules]: {};",
        clauses.join(" /\\ ")
    ))
    .unwrap();
    for (i, text) in clauses.iter().enumerate() {
        let th = &s.ctx.thms[&format!("accepted_rule{}", i + 1)];
        assert!(th.hyps().is_empty());
        assert_eq!(th.concl(), &term(text).unwrap());
    }
    s.load(
        r#"theorem pair: accepted (0 + 0)
        proof apply accepted_rule3 "0" "0" >> apply accepted_rule1 qed"#,
    )
    .unwrap();
    assert!(s
        .load(
            r#"theorem unchecked: !n. accepted n ==> accepted (0 * n)
            proof intro; apply accepted_rule4 "0" "n" >> { assumption | apply accepted_rule1 } qed"#
        )
        .is_err());
}

#[test]
fn introduction_variables_are_fresh_even_for_shadowed_hints() {
    let mut s = setup();
    let clauses = [
        "reached 0",
        r"(!(premises__:(num -> bool) -> bool). premises__ (\i. i < 9) ==> reached 1)",
        "(!(closed__:num -> bool). closed__ 1 ==> reached 2)",
        "(!(n:num) (n:num). reached n ==> reached (SUC n))",
    ];
    s.load(&format!(
        "inductive reached [rules]: {};",
        clauses.join(" /\\ ")
    ))
    .unwrap();
    for (i, text) in clauses.iter().enumerate() {
        let th = &s.ctx.thms[&format!("reached_rule{}", i + 1)];
        assert!(th.hyps().is_empty());
        assert_eq!(th.concl(), &term(text).unwrap());
    }
}

#[test]
fn a_large_rule_family_leaves_no_extra_premise_or_theorem() {
    let mut s = setup();
    let clauses = std::iter::once("state 0".to_owned())
        .chain((0..127).map(|i| format!("(state {i} ==> state {})", i + 1)))
        .collect::<Vec<_>>();
    s.load(&format!(
        "inductive state [rules]: {};",
        clauses.join(" /\\ ")
    ))
    .unwrap();
    assert!(!s.ctx.thms.contains_key("state_cases"));
    for (i, text) in clauses.iter().enumerate() {
        let th = &s.ctx.thms[&format!("state_rule{}", i + 1)];
        assert!(th.hyps().is_empty());
        assert_eq!(th.concl(), &term(text).unwrap());
    }
    assert!(!s.ctx.thms.contains_key("state_rule129"));
}
