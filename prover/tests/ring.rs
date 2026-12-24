use pel_prover::script::Script;

fn script() -> Script {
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

fn close(s: &mut Script, name: &str, facts: &str, goal: &str) -> Result<(), String> {
    s.load(&format!("theorem {name}: !(a:num) b c d. {facts} ==> {goal}\nproof intro; close qed"))
        .map(|_| ())
        .map_err(|e| e.to_string())
}

#[test]
fn nested_products_have_one_form() {
    let s = &mut script();
    for (name, facts, right, wrong) in [
        ("group", "a <= a", "(a * b) * c = a * (b * c)", "(a * b) * c = a * (b * b)"),
        ("turn", "a <= a", "c * (3 * a * b) = a * (c * b) * 3", "c * (3 * a * b) = a * (c * b) * 2"),
        ("sum", "a <= a", "(a + 2 * b + 1) * (c + d) = a * c + a * d + 2 * (c * b) + 2 * b * d + c + d", "(a + 2 * b + 1) * (c + d) = a * c + a * d + 2 * (c * b) + 2 * b * d + c"),
        ("square", "a <= a", "(a + b) * (a + b) = a * a + 2 * (a * b) + b * b", "(a + b) * (a + b) = a * a + a * b + b * b"),
        ("order", "a * b < c * d", "(a * 2) * b < (d * 2) * c", "(a * 2) * b < d * c"),
        ("next", "a * b * c = d", "a * (b * (c + 1)) = d + b * a", "a * (b * (c + 1)) = d + b * c"),
        ("named", "a = b * c /\\ d = c * a", "a * d = b * c * c * a", "a * d = b * c * a"),
        ("part", "a = b + 1", "a * d = b * d + d", "a * d = b * d + b"),
    ] {
        close(s, name, facts, right).unwrap();
        assert!(close(s, &format!("{name}_wrong"), facts, wrong).is_err(), "{name}");
    }
}
