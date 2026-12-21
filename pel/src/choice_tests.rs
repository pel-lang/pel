use super::{parse, Item, StmtKind};
use crate::Res;

fn body(src: &str) -> Res<Vec<String>> {
    let items = parse(src)?;
    let Item::Fn(f) = &items[0] else { panic!() };
    Ok(f.body.as_ref().unwrap().iter().map(|s| match &s.kind {
        StmtKind::Let(m, x, ty, _) => format!("let {}{x}: {}", if *m { "mut " } else { "" }, ty.clone().unwrap_or_default()),
        StmtKind::If(_, a, b) => format!("if {} {}", a.len(), b.len()),
        StmtKind::Assign(x, _) => format!("set {x}"),
        StmtKind::Return(_) => "return".into(),
        _ => "other".into(),
    }).collect())
}

fn main(text: &str) -> String {
    format!("fn pick(s: &[u8], a: usize, on: bool) -> (r: usize) {{ {text} }}")
}

#[test]
fn a_conditional_let_becomes_a_variable_set_on_both_sides() -> Res<()> {
    assert_eq!(body(&main("let n = if a < s.len() { s.len() - a } else { 1 }; return n;"))?, ["let mut n: usize", "if 1 1", "return"]);
    assert_eq!(body(&main("let n: u8 = if on { 1 } else { 2 }; return 0;"))?, ["let mut n: u8", "if 1 1", "return"]);
    assert_eq!(body(&main("let b = if on { s[0] } else { 7 }; return 0;"))?, ["let mut b: u8", "if 1 1", "return"]);
    assert_eq!(body(&main("let k = a; let n = if on { k } else { 2 }; return n;"))?, ["let k: ", "let mut n: usize", "if 1 1", "return"]);
    assert_eq!(body(&main("let t = if on { a == 1 } else { false }; return 0;"))?, ["let mut t: bool", "if 1 1", "return"]);
    Ok(())
}

#[test]
fn a_conditional_let_needs_a_type_and_stays_fixed() {
    let err = body(&main("let n = if on { 1 } else { 2 }; return n;")).unwrap_err();
    assert!(err.contains("write the type of n"), "{err}");
    let err = body(&main("let n: usize = if on { 1 } else { 2 }; n = 3; return n;")).unwrap_err();
    assert!(err.contains("n is not a mutable variable"), "{err}");
    let err = body(&main("let n: usize = if on { 1 } else { 2 }; if on { n = 3; } return n;")).unwrap_err();
    assert!(err.contains("n is not a mutable variable"), "{err}");
    assert!(body(&main("let mut n: usize = if on { 1 } else { 2 }; n = 3; return n;")).is_ok());
    assert!(body(&main("let n: usize = if on { 1 } else { 2 }; let mut n: usize = 0; n = 3; return n;")).is_ok());
}
