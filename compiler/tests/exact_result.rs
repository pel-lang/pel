use pel_compiler::{arm64, build, contracts};

fn project(source: &str) -> Result<String, String> {
    let module = build(source).unwrap();
    let g = &module.graphs[module.find("f").unwrap()];
    contracts::exact_result(g, 0)
}

#[test]
fn a_result_resolves_an_underspecified_contract() {
    let source = "pub fn f(x:usize, y:usize)->usize
        requires x<=y
        ensures x<=result, result<=y
        {return y;}";
    let other = source.replace("return y;", "return x;");
    let declared = |text: &str| contracts::page(&build(text).unwrap().graphs[0], 0).unwrap();
    assert_eq!(declared(source), declared(&other));
    let right = project(source).unwrap();
    let left = project(&other).unwrap();
    assert!(right.contains("result == y;"));
    assert!(left.contains("result == x;"));
    assert_ne!(left, right);
    for page in [left, right] {
        assert!(page.contains("x <= result, result <= y"));
    }
}

#[test]
fn case_conditions_follow_assignments_and_early_returns() {
    let page = project(
        "pub fn f(data:&[u8], at:usize)->usize {
        let mut n = data.len();
        if at>=n {return 0;}
        if at!=0 { n = n-at; }
        return n;
    }",
    )
    .unwrap();
    assert!(page.contains("at >= data.len() ==> result == 0"));
    assert!(page.contains("at < data.len() && at != 0 ==> result == data.len() - at"));
    assert!(page.contains("at < data.len() && at == 0 ==> result == data.len()"));
}

#[test]
fn discarded_checked_values_remain_obligations() {
    let page = project(
        "pub fn f(n:usize, d:usize)->usize {
        if n==0 {return n;}
        let a = n * n;
        let b = n/d;
        let c = n%d;
        let e = d-n;
        let h = n+1;
        return d;
    }",
    )
    .unwrap();
    for goal in [
        "n * n <= 18446744073709551615",
        "d > 0",
        "n <= d",
        "n + 1 <= 18446744073709551615",
        "result == d",
    ] {
        assert!(page.contains(&format!("n != 0 ==> {goal}")), "{page}");
    }
    assert!(page.contains("n == 0 ==> result == n"));
    assert!(!page.contains("requires"));
}

#[test]
fn word_operations_keep_the_original_grouping_and_checks() {
    let page = project(
        "pub fn f(a:usize,b:usize,c:usize)->usize {
            if b<=a {return (a-b).wrapping_add(c);}
            return a.wrapping_sub(b+c);
        }",
    )
    .unwrap();
    for goal in [
        "b <= a ==> result == (a - b).wrapping_add(c)",
        "b > a ==> b + c <= 18446744073709551615",
        "b > a ==> result == a.wrapping_sub(b + c)",
    ] {
        assert!(page.contains(goal), "{page}");
    }
    assert_eq!(page.matches("18446744073709551615").count(), 1);
    let source = "pub fn f(n:usize, a:usize, b:usize)->usize {
        return n.wrapping_add(a).wrapping_add(b).wrapping_sub(a);
    }";
    let goal = "result == n.wrapping_add(a).wrapping_add(b).wrapping_sub(a)";
    assert!(project(source).unwrap().contains(goal));
}

#[test]
fn unsupported_results_can_still_be_emitted() {
    for source in [
        "pub fn f(s:&[u8])->usize requires s.len()>0 {let part = s[0..]; return part[0];}",
        "pub fn f(x:usize)->(usize,error) {for i in 0..x {if i==5 {fail 34;}} return (x,0);}",
        "pub fn f(n:usize)->usize {let mut s=0;for i in 0..n {s=s+i;}return s;}",
        "fn other(x:usize)->usize {return x;} pub fn f(x:usize)->usize {return other(x);}",
        "pub fn f(x:usize)->usize {let mut n=x; n=n+n; n=n+n; n=n+n; n=n+n; n=n+n; n=n+n; n=n+n; n=n+n; return n;}",
    ] {
        assert!(project(source).is_err(), "{source}");
        let module = build(source).unwrap();
        let image = arm64::emit(&module, &arm64::Options {ranges:true,..Default::default()}).unwrap();
        assert!(!image.is_empty());
    }
}

#[test]
fn first_matches_are_unique_even_with_a_weak_or_missing_postcondition() {
    for (hit, miss) in [
        ("==", "!="),
        ("!=", "=="),
        ("<", ">="),
        ("<=", ">"),
        (">", "<="),
        (">=", "<"),
    ] {
        let source = format!(
            "pub fn f(a:&[usize], j:usize)->usize
                requires forall p in 1..a.len(): a[p-1]<=a[p]
                ensures result<=a.len()
            {{
                for i in 0..a.len() {{ if a[i] {hit} j {{return i;}} }}
                return a.len();
            }}"
        );
        let page = project(&source).unwrap();
        assert_eq!(page.matches("result <= a.len()").count(), 1);
        assert!(
            page.contains(&format!("result < a.len() ==> a[result] {hit} j")),
            "{page}"
        );
        assert!(
            page.contains(&format!("forall jj in 0..result: a[jj] {miss} j")),
            "{page}"
        );
        assert_eq!(
            project(&source.replace("ensures result<=a.len()", "")).unwrap(),
            page
        );
    }
}

#[test]
fn range_start_and_continue_determine_the_checked_prefix() {
    let page = project(
        "pub fn f(a:&[u8], lo:usize)->usize {
            for k in lo..a.len() {
                let b=a[k];
                if b==10 {continue;}
                return k;
            }
            return a.len();
        }",
    )
    .unwrap();
    for clause in [
        "result <= a.len()",
        "result < a.len() ==> a[result] != 10",
        "lo <= a.len() ==> lo <= result",
        "a.len() <= lo ==> result == a.len()",
        "forall j in lo..result: a[j] == 10",
    ] {
        assert!(page.contains(clause), "{page}");
    }
}

#[test]
fn a_prefix_claim_must_account_for_each_access_and_both_exits() {
    let source = "pub fn f(a:&[usize], b:&[usize], x:usize)->usize {
        for i in 0..a.len() {if a[i]==x {return i;}}
        return a.len();
    }";
    for (lhs, rhs) in [
        ("a[i]", "b[i]"),
        ("a[i]", "a[x]"),
        ("a[i]", "a[i+1]"),
        ("return i;", "return x;"),
        ("return i;", "break;"),
        ("return a.len();", "return b.len();"),
        ("if a[i]", "let v=b[i]; if a[i]"),
        ("if a[i]", "let v=x+1; if a[i]"),
        ("if a[i]", "if i==x {break;} if a[i]"),
        ("return i;", "let extra=1/x;return i;"),
        ("for i", "let mut n=0;for i in 0..a.len(){n=n+1;}for i"),
        ("0..a.len()", "0..b.len()"),
    ] {
        let changed = source.replace(lhs, rhs);
        assert!(project(&changed).is_err(), "{changed}");
    }
    assert!(project(
        "pub fn f(a:&[usize])->usize {
        let mut x=0;
        for i in 0..a.len() {x=x.wrapping_add(1);if a[i]==x {return i;}}
        return a.len();
    }"
    )
    .is_err());
}
