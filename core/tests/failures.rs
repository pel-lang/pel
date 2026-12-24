use pel_core::{route, Goal, Route};

fn image(src: &str) -> Result<Vec<u8>, String> {
    match route(src, Goal::Image)? {
        Route::Tree(model) => Ok(pel_core::arm::bytes(&pel_core::arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image.clone()),
    }
}

const HEAD: &str = "struct Pair { a: usize, b: bool }
fn put(t: &mut [u64], x: usize) -> error { if t.len() == 0 { return x; } t[0] = x; return 0; }
fn load(t: &mut [u64], x: usize) -> (Pair, usize, error) {
    if t.len() < 2 { return (Pair { a: 0, b: false }, 0, 7); }
    t[1] = x;
    return (Pair { a: t[0], b: true }, x, 0);
}
fn first(t: &mut [u64]) -> (usize, error) { if t.len() == 0 { return (0, 9); } return (t[0], 0); }
fn count(t: &mut [u64]) -> (usize, usize) { return (t.len(), t.len()); }
";

#[test]
fn an_error_leaves_as_if_written_out() {
    let short = "fn run(t: &mut [u64], n: usize) -> (usize, bool, error) {
        put(t, n)?;
        let mut i = 0;
        let mut sum = 0;
        while i < 4 {
            let (pair, x) = load(t, i)?;
            if pair.b { sum = pair.a.wrapping_add(x); }
            let mut y = first(t)?;
            y = y.wrapping_add(sum);
            sum = y;
            i = i + 1;
        }
        return (sum, true, 0);
    }";
    let long = "fn run(t: &mut [u64], n: usize) -> (usize, bool, usize) {
        let e = put(t, n);
        if e != 0 { return (0, false, e); }
        let mut i = 0;
        let mut sum = 0;
        while i < 4 {
            let (pair, x, f) = load(t, i);
            if f != 0 { return (0, false, f); }
            if pair.b { sum = pair.a.wrapping_add(x); }
            let (z, g) = first(t);
            if g != 0 { return (0, false, g); }
            let mut y = z;
            y = y.wrapping_add(sum);
            sum = y;
            i = i + 1;
        }
        return (sum, true, 0);
    }";
    let last = "fn main(t: &mut [u64]) -> usize { let (n, b, e) = run(t, 3); if b { return n; } return e; }";
    assert_eq!(
        image(&format!("{HEAD}{short}{last}")).unwrap(),
        image(&format!("{HEAD}{long}{last}")).unwrap()
    );
}

#[test]
fn only_a_declared_error_is_passed_on() {
    for (result, body, message) in [
        (
            "(usize, error)",
            "let n = count(t)?; return (n, 0);",
            "'count' has no 'error' as its last result",
        ),
        (
            "(usize, usize)",
            "let n = first(t)?; return (n, 0);",
            "'first(..)?' passes its error on",
        ),
        (
            "error",
            "let (n, e) = first(t)?; return n;",
            "name only the other results",
        ),
        (
            "error",
            "let n = load(t, 1)?; return 0;",
            "name each result",
        ),
        ("error", "let n = put(t, 1)?; return n;", "name each result"),
        (
            "error",
            "let n = first(t)? + 1; return n;",
            "expected ';', found '+'",
        ),
        (
            "error",
            "let n = 1 + first(t)?; return n;",
            "unpack the results of 'first'",
        ),
        (
            "error",
            "return put(t, 1)?;",
            "'?' ends a call that is a whole statement",
        ),
        (
            "(error, usize)",
            "return (0, 0);",
            "'error' is only the type of the last result",
        ),
    ] {
        let src = format!("{HEAD}fn run(t: &mut [u64]) -> {result} {{ {body} }}");
        let found = image(&src).unwrap_err();
        assert!(found.contains(message), "{body}: {found}");
    }
}

#[test]
fn an_inner_value_may_repeat_a_name() {
    let short = "fn run(t: &mut [u64], n: usize) -> (usize, error) {
        let x = first(t)?;
        if x == 5 {
            let x = first(t)?;
            put(t, x)?;
        }
        return (x, 0);
    }";
    let long = "fn run(t: &mut [u64], n: usize) -> (usize, error) {
        let (x, e) = first(t);
        if e != 0 { return (0, e); }
        if x == 5 {
            let (y, g) = first(t);
            if g != 0 { return (0, g); }
            let h = put(t, y);
            if h != 0 { return (0, h); }
        }
        return (x, 0);
    }";
    let [short, long] = [short, long].map(|s| image(&format!("{HEAD}{s}")).unwrap());
    assert_eq!(short, long);
}
