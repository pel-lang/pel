use super::{parse, Check, FnDef, Item};
use crate::Res;

fn table(body: &str) -> Res<FnDef> {
    let mut items = parse(&format!(
        "struct Table {{ keys: own [u64], data: own [u8] }}
        view fn top(s: &'a [u8], n: usize) -> (p: &'a [u8])
            requires n <= s.len() ensures p.len() == n {{ return &s[0..n]; }}
        pub fn sample(x: &mut Table, n: usize) -> (r: usize) {{ {body} }}"
    ))?;
    let Item::Fn(f) = items.pop().unwrap() else { panic!() };
    Ok(f)
}

#[test]
fn lifetime_ends_at_last_field_use() -> Res<()> {
    for steps in [
        "let p = &x.data[0..n]; let b = move x.keys; x.keys = move b; return p.len();",
        "let p = &x.data[0..n]; let a = p.len(); let b = move x.data; x.data = move b; return a;",
        "let p = &mut x.data[0..x.data.len()]; let q = top(p, n); let v = q[0]; p[0] = 0; return v as usize;",
        "let p = &mut x.data[0..n]; let q = &mut x.keys[0..n]; p[0] = 7; q[0] = 42; return 0;",
        "let p = &x.data[0..n]; if n == 0 { let b = move x.data; x.data = move b; return 0; } else { return p.len(); }",
    ] {
        let f = table(steps)?;
        assert!(!format!("{:?}", f.body).contains("#take_field"));
    }
    Ok(())
}

#[test]
fn live_field_loans_follow_the_storage() {
    for (steps, why) in [
        ("let p = &x.data[0..0]; let b = move x.data; x.data = move b; return p.len();", "part p is live"),
        ("let p = &x.data[0..n]; let q = top(p, n); let b = move x.data; x.data = move b; return q.len();", "part q is live"),
        ("let b = move x.data; let p = &x.data[0..n]; x.data = move b; return p.len();", "empty after move"),
        ("let p = &x.data[0..n]; let q = &mut p[0..n]; return 0;", "read-only"),
        ("let p = &mut x.data[0..n]; let b = move x.data; x.data = move b; p[0] = 1; return 0;", "is live"),
        ("let p = &x.data[0..n]; if n == 1 { let b = move x.data; x.data = move b; } return p.len();", "is live"),
        ("let p = &x.data[0..n]; if n == 0 { let b = move x.data; x.data = move b; return p.len(); } return 0;", "is live"),
    ] {
        let err = table(steps).unwrap_err();
        assert!(err.contains(why), "{steps}: {err}");
    }
}

#[test]
fn only_the_selected_storage_needs_separation() -> Res<()> {
    let overlap = table("let a = &mut x.data[0..n]; let b = &x.data[0..n]; a[0] = 1; return b.len();")?;
    let distinct = table("let a = &mut x.data[0..n]; let b = &x.keys[0..n]; a[0] = 1; return b.len();")?;
    let checked = |f: &FnDef| f.checks.iter().any(|(_, c)| matches!(c, Check::Separate(_, _)));
    assert!(checked(&overlap));
    assert!(!checked(&distinct));
    Ok(())
}
