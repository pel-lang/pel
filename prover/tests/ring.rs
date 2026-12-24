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

#[test]
fn large_coefficients_do_not_stop_the_search() {
    let s = &mut script();
    let facts = [
        "a * b <= MOST", "HALF <= a * b", "1 <= b", "b <= HALF", "MOD (a * b) BIG <= MOST", "MOD (a * b) BIG = a * b",
        "d * 2 <= MOST", "d * 2 < 1302", "c <= MOST", "HIGH < MOST", "HIGH <= MOD (a * b) BIG", "HIGH <= c",
        "TOP <= HIGH", "TOP * HALF <= HIGH", "HIGH < TOP * HALF + HALF", "TOP + 9 <= MOST", "TOP + 9 <= 63",
        "1 <= p (TOP + 9)", "p (TOP + 9) <= HALF", "DIV (HIGH) (p (TOP + 9)) <= HIGH",
        "p (TOP + 9) * DIV (HIGH) (p (TOP + 9)) <= HIGH", "HIGH < p (TOP + 9) * DIV (HIGH) (p (TOP + 9)) + p (TOP + 9)",
        "d * 217706 <= MOST", "d * 217706 + 58980 <= MOST", "DIV (d * 217706 + 58980) 65536 <= d * 217706 + 58980",
        "DIV (d * 217706 + 58980) 65536 + TOP <= MOST", "l + 52 <= MOST", "w = BIG", "z < w",
    ];
    for (name, right, goal) in [
        ("below", true, "DIV (d * 217706 + 58980) 65536 + TOP < w"),
        ("beyond", false, "DIV (d * 217706 + 58980) 65536 + TOP + 9 < z"),
    ] {
        let text = facts.map(|f| format!("({f})")).join(" ==> ");
        let text = format!("{text} ==> {goal}")
            .replace("TOP", "DIV (HIGH) HALF")
            .replace("HIGH", "DIV (DIV (MOD (a * b) BIG * c) 4294967296) 4294967296")
            .replace("BIG", "18446744073709551616")
            .replace("MOST", "18446744073709551615")
            .replace("HALF", "9223372036854775808");
        let text = format!("theorem {name}: !(p:num -> num) a b c d l w z. {text}\nproof intro; arith qed");
        assert_eq!(s.load(&text).is_ok(), right, "{name}");
    }
}
