use pel_core::parse::{define, definition_example, suggest_requires, Suggested};
use pel_core::{flow, Goal};

fn proved(src: &str) -> bool {
    flow::compile(&define(src).unwrap().source, Goal::Proof).is_ok_and(|unit| unit.whole())
}

fn review(src: &str) -> Suggested {
    let suggestion = suggest_requires(src).unwrap();
    let mut copy = src.to_string();
    for edit in suggestion.edits.iter().rev() {
        copy.insert_str(edit.at, &edit.text);
    }
    assert_eq!(copy, suggestion.source);
    assert!(suggestion.example.contains("defined, value"));
    let image = |s| flow::compile(s, Goal::Image).unwrap().image;
    assert_eq!(image(src), image(&copy));
    assert_eq!(image(src), image(&define(&copy).unwrap().source));
    assert!(!proved(src), "{src}");
    assert!(proved(&copy), "{copy}");
    suggestion
}

fn sample(src: &str, args: &str, expected: &str) {
    let report = definition_example(src, &format!("example\n{args}")).unwrap();
    assert!(report.contains(expected), "expected {expected} in {report}");
}

fn declines(src: &str, reason: &str) {
    let Err(error) = suggest_requires(src) else {
        panic!("unexpected suggestion for {src}")
    };
    assert!(error.contains(reason), "{error}");
}

#[test]
fn only_the_branch_that_loads_needs_a_slice() {
    let src = "fn item(d: &[u8], skip: bool) -> usize {
        if skip || d[0] == 0 { return 0; }
        return 1;
    }";
    let proposal = review(src);
    assert!(proposal.source.contains("==> 1 <= d.len()"));
    sample(&proposal.source, "d=[]\nskip=true", "defined, value 0");
    sample(&proposal.source, "d=[]\nskip=false", "outside requires");
    sample(src, "d=[]\nskip=false", "undefined at");
    let eager = src.replace("if skip || d[0]", "let before = d[0]; if skip || before");
    let strict = review(&eager);
    assert!(strict.source.contains("requires 1 <= d.len()"));
    sample(&strict.source, "d=[]\nskip=true", "outside requires");
    sample(&eager, "d=[]\nskip=true", "undefined at");
}

#[test]
fn conditional_wide_reads_use_the_actual_offset_and_width() {
    let src = "fn walk(t: &[u64], m: &[u8], p: usize) -> usize {
        if m.read_u32_le(p + 20) != 8 { return 0; }
        return t[27];
    }";
    let proposal = review(src);
    assert_eq!(
        proposal.edits[0].text,
        " requires p + 24 <= m.len(), m.read_u32_le(p + 20) == 8 ==> 28 <= t.len()"
    );
    sample(&proposal.source, "t=[]\nm=[0;24]\np=0", "defined, value 0");
    sample(
        &proposal.source,
        "t=[]\nm=[0;24;20=8]\np=0",
        "outside requires",
    );
    sample(&proposal.source, "t=[]\nm=[0;23]\np=0", "outside requires");
    sample(
        &proposal.source,
        "t=[]\nm=[]\np=18446744073709551615",
        "outside requires",
    );
    declines(&proposal.source, "no additional");
}

#[test]
fn preserve_written_assumptions_examples_and_claims() {
    let src = "fn scale(i: usize, n: usize) -> usize
        requires i < 100
        example i == 2, n == 1
        ensures result <= 99
        { return i / n; }";
    let proposal = review(src);
    assert_eq!(proposal.edits[0].text, ", n != 0");
    assert_eq!(proposal.edits[0].line, 2);
    assert!(proposal.example.contains("i=2 n=1"));
    sample(&proposal.source, "i=100\nn=1", "outside requires");
    sample(&proposal.source, "i=1\nn=0", "outside requires");
    let wrong = src.replace("result <= 99", "result == 99");
    assert!(!proved(&suggest_requires(&wrong).unwrap().source));
    declines(&src.replace("n == 1", "n == 0"), "written example");
}

#[test]
fn keep_the_caller_and_helper_in_their_own_coordinates() {
    let src = "//= 15 cells
fn at(d: &[u8], i: usize) -> usize
    requires i < 32
    { return d[i]; }
//= 70 .
fn caller(data: &[u8], j: usize) -> usize {
    if j == 42 { return 0; }
    return at(data, j);
}";
    let proposal = review(src);
    assert_eq!(proposal.edits.len(), 2);
    let helper = &proposal.edits[0];
    assert_eq!(
        (&*helper.module, helper.line, &*helper.text),
        ("cells", 16, ", i < d.len()")
    );
    assert_eq!(proposal.edits[1].line, 70);
    assert!(proposal.source.contains("j != 42 ==> j < 32"));
    assert!(proposal.source.contains("j != 42 ==> j < data.len()"));
    sample(&proposal.source, "data=[]\nj=42", "defined, value 0");
    sample(&proposal.source, "data=[1;64]\nj=32", "outside requires");
    sample(&proposal.source, "data=[]\nj=0", "outside requires");
    sample(&proposal.source, "data=[9]\nj=0", "defined, value 9");
}

#[test]
fn use_mutable_helper_outputs_in_later_read_checks() {
    let src = "fn mark(d: &mut [u8]) -> usize { d[1] = 255; return 3; }
    fn use_mark(a: &mut [u8], b: &[u8]) -> usize {
        let index = mark(a);
        return b[index];
    }";
    let proposal = review(src);
    assert!(proposal.source.contains("requires 2 <= d.len()"));
    sample(&proposal.source, "a=[]\nb=[0;4]", "outside requires");
    sample(
        &proposal.source,
        "a=[4,2]\nb=[1,2,3,4]",
        "defined, value 4, a[1]=255",
    );
    let changed = src.replace("b[index]", "b[a[1]]");
    let other = suggest_requires(&changed).unwrap();
    assert!(other.source.contains("256 <= b.len()"));
    sample(&other.source, "a=[2,0]\nb=[0;4]", "outside requires");
    sample(
        &other.source,
        "a=[2,0]\nb=[0;256;255=9]",
        "defined, value 9, a[1]=255",
    );
    let unknown = src
        .replace("b: &[u8]", "b: &[u8], i: usize")
        .replace("b[index]", "b[a[i]]");
    declines(&unknown, "cannot be expressed");
}

#[test]
fn arithmetic_guards_include_unused_work_and_narrowing() {
    let src = "fn take(i: usize, d: usize) -> u8 {
        let ignored = i + 1;
        return i / d;
    }";
    let proposal = review(src);
    sample(&proposal.source, "i=255\nd=1", "defined, value 255");
    sample(&proposal.source, "i=256\nd=1", "outside requires");
    sample(&proposal.source, "i=255\nd=0", "outside requires");
    sample(
        &proposal.source,
        "i=18446744073709551615\nd=18446744073709551615",
        "outside requires",
    );
}

#[test]
fn impossible_or_unchanged_domains_are_never_presented_as_fixes() {
    declines(
        "fn f(n: usize) -> usize requires n == 0 { return 10 / n; }",
        "defined example",
    );
    declines("fn f(n: usize) -> usize { return n / 0; }", "no input");
    declines(
        "fn f(d: &[u8]) -> usize requires d.len() == 0 { return d[0]; }",
        "defined example",
    );
    declines(
        "fn f(d: &[u8], i: usize) -> usize requires i < d.len() { return d[i]; }",
        "no additional",
    );
    declines(
        "fn f(n: usize) -> usize { return n.wrapping_add(1); }",
        "no additional",
    );
}

#[test]
fn each_changed_helper_must_have_a_feasible_domain() {
    let src = "fn bad(n: usize) -> usize requires n == 0 { return 1 / n; }
    fn caller(i: usize) -> usize { if i == 0 { return 0; } return bad(i); }";
    declines(src, "defined example of 'bad'");
}

#[test]
fn an_explicit_witness_can_supply_a_large_slice_length() {
    let source = "fn spot(i: usize) -> usize requires i < 65536 { return 65536 + i * 512; }
        fn field(a: &[u8], i: usize, f: usize) -> usize {
            return a.read_u64_le(spot(i) + f);
        }";
    let proposal = review(source);
    assert!(proposal.example.contains("a=[0;65544]"));
    assert_eq!(proposal.edits.len(), 1);
    sample(
        &proposal.source,
        "a=[0;65543]\ni=0\nf=0",
        "outside requires",
    );
}

#[test]
fn an_inevitable_failure_excludes_only_the_reached_branch() {
    let src = "fn pick(i: usize) -> usize {
        if i == 4 { return 1 / 0; }
        return i;
    }";
    let suggestion = suggest_requires(src).unwrap();
    assert_eq!(suggestion.edits[0].text, " requires i != 4");
    sample(&suggestion.source, "i=4", "outside requires");
    sample(&suggestion.source, "i=5", "defined, value 5");
}

#[test]
fn merge_equal_bounds_after_a_branch_without_constraining_its_condition() {
    let src = "fn save(a: &mut [u8], flag: bool) -> usize {
        let mut i = 0;
        if flag { i = 1; }
        a[4] = i;
        return i;
    }";
    let suggestion = review(src);
    assert_eq!(suggestion.edits[0].text, " requires 5 <= a.len()");
    sample(
        &suggestion.source,
        "a=[0;5]\nflag=true",
        "defined, value 1, a[4]=1",
    );
    sample(
        &suggestion.source,
        "a=[0;5]\nflag=false",
        "defined, value 0",
    );
}
