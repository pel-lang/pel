use pel_core::{route, Goal, Route};

fn built(body: &str) -> Result<(), String> {
    let source = format!(
        "fn put(to: &mut [u8], from: &[u8], n: usize) -> usize {{
            let mut i = 0;
            while i < to.len() {{ if i < from.len() {{ to[i] = from[i]; }} i = i + 1; }}
            return n;
        }}
        fn see(a: &[u8], b: &[u8]) -> usize {{ return a.len() + b.len(); }}
        fn f(p: &mut [u8], a: usize, n: usize) -> usize
            requires a <= 1000, n <= 1000, p.len() >= 5000
        {{ {body} }}"
    );
    match route(&source, Goal::Image)? {
        Route::Tree(_) | Route::Graph(_) => Ok(()),
    }
}

#[test]
fn slices_that_surely_overlap_are_refused() {
    for body in [
        "return put(p, p[a..a + 8], n);",
        "return put(p[0..100], p[50..60], n);",
        "return put(p[a..a + 8], p[a + 7..a + 9], n);",
        "return put(p[a..a + 8], p[a + 3..a + 3], n);",
        "if n > 0 { return put(p[a..a + n], p[a..a + n], n); } return 0;",
    ] {
        let found = built(body).unwrap_err();
        assert!(found.contains("two slices of this call overlap"), "{found}");
        assert!(found.starts_with("line "), "{found}");
    }
}

#[test]
fn other_slices_are_left_to_the_proof() {
    for body in [
        "return put(p[a..a + 8], p[a + 8..a + 16], n);",
        "return put(p[a..a + 8], p[n..n + 8], n);",
        "return put(p[0..n], p[a..a + n], n);",
        "return put(p[a..a], p[a..a + 8], n);",
        "return see(p, p[a..a + 8]);",
        "if a > 1000 { return put(p, p, n); } return 0;",
    ] {
        assert_eq!(built(body), Ok(()), "{body}");
    }
}
