use pel_core::flow::{behavior, compile, Goal};

fn increments(n: usize) -> String {
    let body = "s[0] = (s[0] + 1) as u8;\n".repeat(n);
    format!("fn step(s: &mut [u8]) -> usize requires 0 < s.len() {{ {body} return s[0]; }}")
}

fn check(src: &str) -> String {
    let chosen = behavior(src).unwrap();
    let unit = compile(src, Goal::Execution).unwrap();
    assert_eq!(unit.reference, chosen.reference);
    assert_eq!(unit.demands, chosen.demands);
    assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
    assert!(!chosen.reference.contains("source_read"));
    chosen.reference
}

#[test]
fn sharing_keeps_every_checked_update_and_the_last_read() {
    let src = increments(6);
    let rules = check(&src);
    let mut expanded = rules
        .split_once("inductive follow [rules]:")
        .unwrap()
        .1
        .to_owned();
    for line in rules
        .lines()
        .rev()
        .filter(|s| s.starts_with("define source_term"))
    {
        let (name, value) = line
            .strip_prefix("define ")
            .unwrap()
            .strip_suffix(';')
            .unwrap()
            .split_once(" (r:num -> num) (h:num -> num) = ")
            .unwrap();
        let term = format!("({name} r h)");
        assert!(expanded.contains(&term));
        expanded = expanded.replace(&term, value);
    }
    let mut heap = String::from("h");
    for _ in 0..6 {
        let add = format!("(({heap} (r 0)) + 1)");
        assert!(expanded.contains(&format!("{add} <= 18446744073709551615")));
        let value = format!("(MOD {add} 256)");
        assert!(expanded.contains(&format!("{value} <= 255")));
        heap = format!("(put {heap} (r 0) {value})");
    }
    assert!(expanded.contains(&format!("follow r h 1 ({heap} (r 0)) {heap}")));
    let changed = src.replacen("+ 1", "+ 2", 1);
    assert_ne!(rules, behavior(&changed).unwrap().reference);
    let hinted = src.replacen("s[0] =", "assert 0 < s.len(); s[0] =", 1);
    assert_eq!(rules, behavior(&hinted).unwrap().reference);
}

#[test]
fn repeated_subterms_use_linear_space_in_source_statements() {
    for n in [8, 16, 32, 64, 128] {
        let text = behavior(&increments(n)).unwrap().reference;
        assert!(text.len() <= 500 * n + 1000);
        assert_eq!(text.matches(" <= 255").count(), n);
        let sums = "v = v.wrapping_add(v); ".repeat(n);
        let src = format!("fn twice(x: usize) -> usize {{ let mut v = x; {sums} return v; }}");
        let text = behavior(&src).unwrap().reference;
        assert!(text.len() <= 300 * n + 1000);
    }
}

#[test]
fn the_source_does_not_assume_distinct_indices_or_elide_an_unused_check() {
    let src = "fn overlap(s: &mut [u8], i: usize, j: usize) -> usize
        requires i < s.len(), j < s.len() {
            let old = s[i];
            s[j] = (s[j] + 1) as u8;
            return old + s[i];
        }";
    let rules = check(src);
    let separate = check(&src.replace("j < s.len()", "j < s.len(), i != j"));
    assert_eq!(
        rules.split_once("define admitted").unwrap().0,
        separate.split_once("define admitted").unwrap().0
    );
    assert!(rules.contains("((put h ((r 0) + (r 3))"));
    assert!(rules.contains("256)) ((r 0) + (r 2)))"));
    let eager = src.replace("let old", "assert 0 < j; let extra = 9 / j; let old");
    let guarded = behavior(&eager).unwrap().reference;
    assert!(guarded.contains("(0 < (r 3))"));
    assert_ne!(rules, guarded);
}

#[test]
fn shared_terms_close_over_loop_memory_and_index() {
    let rules = check(
        "fn repeat(s: &mut [u8]) -> usize {
        let mut n = 0;
        for i in 0..s.len() {
            s[i] = (s[i] + 1) as u8;
            s[i] = (s[i] + 1) as u8;
            n = n.wrapping_add(s[i]);
        }
        return n;
    }",
    );
    assert!(rules.contains("(v0:num -> num) (v1:num) = (put"));
    assert!(rules.contains("(source_term0 r h v0 v1)"));
}

#[test]
fn read_after_writes_is_checked_on_the_edge_and_both_returns() {
    let src = "fn partial(s: &mut [u8], v: usize) -> usize requires 0 < s.len() {
        s[0] = (s[0] + 1) as u8;
        s[0] = (s[0] + 1) as u8;
        if s[0] < v { s[0] = 99; }
        return s[0];
    }";
    let rules = check(src);
    assert!(rules.contains("((source_term0 r h) (r 0)) < (r 2)"));
    assert!(rules.contains("((put (source_term0 r h) (r 0) 99) (r 0))"));
}
