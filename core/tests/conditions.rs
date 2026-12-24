use pel_core::{route, Goal, Route};

fn image(src: &str) -> Result<Vec<u8>, String> {
    match route(src, Goal::Image)? {
        Route::Tree(model) => Ok(pel_core::arm::bytes(&pel_core::arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image.clone()),
    }
}

const GHOST: &str = "spec fn g(x: usize) -> bool { x == 1 }";

const FORMS: [&str; 28] = [
    "(a != 0 || g(b) == true)",
    "(a != 0 && g(b) == true)",
    "(a != 0 || g(b))",
    "((a != 0 || b == 1) && g(b) == true)",
    "(a != 0 || g(b) == true) && (b == 1 || a == 2)",
    "a == 0 || (g(b) == true && (b == 1 || g(a)))",
    "((a != 0) || b == 1)",
    "(((a == 1 || b == 2)))",
    "((a == 0) == (b == 0) || g(a) == true)",
    "(a + 1) * 2 == b || (g(a) == true || b == 1)",
    "!(a == 1 || g(b) == true)",
    "!g(a)",
    "(!g(a))",
    "((!g(a)))",
    "!(!g(a) || b == 1)",
    "((!a) == b || !g(b))",
    "(!a) == b || (!g(b) && (!a) > 3)",
    "(!a) == b",
    "(!a & 7) == 3 ==> !g(b)",
    "g(a) ==> (!g(b) ==> a != b)",
    "(g(a) == g(b) && a == b)",
    "(g(a) == true ==> b == 1)",
    "(a == 0 || (g(a) ==> b == 1 ==> g(b)))",
    "(a == 1 ==> b == 1) && (b == 2 || a == 0)",
    "a == 1 ==> (b == 1 || g(b) == true)",
    "b == 1 && if b == 0 { (g(a) || a == 2) } else { g(b) }",
    "(a == 0 || if b == 0 { g(a) } else if b == 1 { a == 1 } else { !g(b) })",
    "a == 1 ==> if b == 0 { g(a) ==> b == 1 } else { b == 1 }",
];

#[test]
fn conditions_stand_in_parentheses() {
    for form in FORMS {
        let spec = format!("spec fn f(a: usize, b: usize) -> bool {{ {form} }}");
        let calls = "requires f(a, b) == true || a == a { return a; }";
        let named = format!("{GHOST}{spec} fn h(a: usize, b: usize) -> usize {calls}");
        assert!(image(&named).is_ok(), "{form}: {:?}", image(&named));
        for part in [
            format!("requires a == a || {form} {{"),
            format!("ensures b == b || {form} {{"),
            format!("ensures a == a ==> b == b || ({form}) {{"),
            format!("{{ assert b == b || ({form});"),
        ] {
            let source = format!("{GHOST} fn h(a: usize, b: usize) -> usize {part} return a; }}");
            assert!(image(&source).is_ok(), "{source}: {:?}", image(&source));
        }
    }
}

#[test]
fn values_and_code_keep_their_rules() {
    let spec = |body| format!("spec fn f(a: usize, b: usize) -> bool {{ {body} }}");
    let code = |body| format!("fn h(a: usize, b: usize) -> bool {{ return {body}; }}");
    for (source, message) in [
        (spec("(a == 1 || b == 1) == (a == b)"), "is one comparison"),
        (spec("(a == 1 || )"), "expected"),
        (spec("(a == 1 || b == 1"), "expected"),
        (spec("a == 1 && if b == 1 { a == b }"), "expected 'else'"),
        (spec("(!a == b || a == 1)"), "'(!a) == b'"),
        (code("(a == 1 ==> b == 1)"), "expected ')'"),
        (
            code("a == 1 && if b == 1 { a == b } else { a == 2 }"),
            "'if'",
        ),
    ] {
        let source = match source.starts_with("spec") {
            true => {
                format!("{source} fn h(a: usize) -> usize requires f(a, 1) == true {{ return a; }}")
            }
            false => source,
        };
        let found = image(&source).unwrap_err();
        assert!(found.contains(message), "{source}: {found}");
    }
}

#[test]
fn a_value_in_parentheses_begins_a_condition() {
    for form in [
        "(a + 1) as i64 < 5",
        "(a ^ b).leading_zeros() == 64",
        "(a ^ b).wrapping_add(1) == b || (a ^ b) as u8 == 3",
        "!((a ^ b) as i64 < 0)",
    ] {
        let source = format!(
            "fn h(a: usize, b: usize) -> usize requires a < 9 {{ if {form} {{ return 1; }} return 0; }}"
        );
        assert!(image(&source).is_ok(), "{form}: {:?}", image(&source));
    }
}
