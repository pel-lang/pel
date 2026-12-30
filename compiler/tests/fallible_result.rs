use pel_compiler::{build, contracts};

fn exact(body: &str) -> String {
    let module = build(body).unwrap();
    contracts::exact_result(&module.graphs[module.find("f").unwrap()], 0).unwrap()
}

#[test]
fn error_results_preserve_both_words_and_explicit_partial_values() {
    let identity = exact("pub fn f(a:usize,b:usize)->(usize,error) {return (a,b);}");
    assert!(
        identity.ends_with("ensures result.0 == a && result.1 == b;\n"),
        "{identity}"
    );
    let page = exact(
        "pub fn f(n:usize)->(usize,error) ensures error==0 ==> result==n {
        if n>8 {return (8,45);}
        if n==0 {fail 34;}
        return (n,0);
    }",
    );
    for term in [
        "result.1 == 0 ==> result.0 == n",
        "n > 8 ==> result.0 == 8 && result.1 == 45",
        "n <= 8 && n == 0 ==> result.0 == 0 && result.1 == 34",
        "n <= 8 && n != 0 ==> result.0 == n && result.1 == 0",
    ] {
        assert!(page.contains(term), "{page}");
    }
}

#[test]
fn status_keeps_the_nonzero_check_of_fail() {
    let page = exact("pub fn f(n:usize)->error {if n>7 {fail n;} return 0;}");
    for term in [
        "-> error",
        "n > 7 ==> n != 0",
        "n > 7 ==> result == n",
        "n <= 7 ==> result == 0",
    ] {
        assert!(page.contains(term), "{page}");
    }
    let zero = exact("pub fn f(n:usize)->error {fail 0;}");
    assert!(zero.contains("0 != 0"), "{zero}");
}

#[test]
fn arithmetic_failures_have_their_own_first_error() {
    let page = exact("pub fn f(n:usize,d:usize)->(usize,error) {return ((n+1)/d,0);}");
    for term in [
        "n.add_high(1) != 0 ==> result.0 == 0 && result.1 == 75",
        "n.add_high(1) == 0 && d <= 0 ==> result.0 == 0 && result.1 == 33",
        "n.add_high(1) == 0 && d > 0 ==> result.0 == (n + 1) / d && result.1 == 0",
    ] {
        assert!(page.contains(term), "{page}");
    }
}

fn window(width: u64, read: &str) -> String {
    exact(&format!(
        "pub fn f(a:&[u8],b:&[u8],i:usize,j:usize)->(usize,error) {{
            if i>a.len() || a.len()-i<{width} {{fail 42;}}
            return ({read},0);
        }}"
    ))
}

#[test]
fn a_checked_window_covers_only_its_own_offsets_and_slice() {
    let sum = "a[i: be u32]+a[i+4: le u32]";
    let full = window(8, sum);
    assert!(
        full.contains("result.0 == a[i: be u32] + a[i + 4: le u32] && result.1 == 0"),
        "{full}"
    );
    assert_eq!(full.matches("result.1 == 42").count(), 2);
    assert!(
        !full.contains("result.1 == 34") && !full.contains("add_high"),
        "{full}"
    );
    for page in [
        window(7, sum),
        window(8, "b[i: le u64]"),
        window(8, "a[j: be u16]"),
        window(8, "a[i+1: le u64]"),
    ] {
        assert!(page.contains("result.1 == 34"), "{page}");
    }
    for read in ["a[i: le u64]+1", "a[i+18446744073709551615: le u32]", "j+1"] {
        let page = window(8, read);
        assert!(page.contains("result.1 == 75"), "{page}");
    }
}

#[test]
fn different_reads_remain_distinct_on_a_common_path() {
    for second in ["a[i: be u16]", "a[i: le u32]", "b[i: le u16]"] {
        let page = exact(&format!(
            "pub fn f(a:&[u8],b:&[u8],i:usize)->(usize,error) {{
            if a[i: le u16]==1 {{fail 10;}}
            if {second}==1 {{fail 11;}}
            return (0,0);
        }}"
        ));
        assert!(page.contains("result.1 == 11"), "{page}");
        assert!(page.contains(&format!("{second} == 1")), "{page}");
    }
}
