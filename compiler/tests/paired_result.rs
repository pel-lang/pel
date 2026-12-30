mod support;

use pel_compiler::{arm64, build, build_with, contracts};

const PAIR: &str = "pub fn locate(a:&[u8],b:&[u8])->usize
    requires a.len()==b.len()
{
    for i in 0..a.len() { if a[i]!=b[i] { return i; } }
    return a.len();
}";

fn project(source: &str) -> Result<String, String> {
    let m = build(source).unwrap();
    let text = contracts::exact_result(&m.graphs[m.find("locate").unwrap()], 0)?;
    build_with("", &[&text]).unwrap();
    Ok(text)
}

#[test]
fn a_match_and_the_complete_preceding_prefix_use_both_original_inputs() {
    for width in [8, 16, 32, 64] {
        for premise in [
            "a.len()==b.len()",
            "b.len()==a.len()",
            "a.len()<=b.len()",
            "b.len()>=a.len()",
            "a.len()<b.len()",
            "b.len()>a.len()",
        ] {
            let source = PAIR
                .replace("a.len()==b.len()", premise)
                .replace("u8", &format!("u{width}"));
            let page = project(&source).unwrap();
            let (before, after) = page.split_once("ensures").unwrap();
            let requires = before.split_once("requires").unwrap().1;
            assert_eq!(requires.split_whitespace().collect::<String>(), premise);
            let expected = "result <= a.len(), result < a.len() ==> a[result] != b[result],
                forall j in 0..result: a[j] == b[j];";
            assert!(
                after.split_whitespace().eq(expected.split_whitespace()),
                "{page}"
            );
        }
    }
}

#[test]
fn bounded_mixed_width_reads_preserve_continue_start_and_sentinel() {
    let source = "pub fn locate(left:&[u16],right:&[u32],j:usize,n:usize)->usize
        requires n <= left.len() && right.len() >= n
    {
        for p in j..n {
            let x = right[p];
            if x >= left[p] {continue;}
            return p;
        }
        return n;
    }";
    let page = project(source).unwrap();
    for clause in [
        "result <= n",
        "result < n ==> right[result] < left[result]",
        "j <= n ==> j <= result",
        "n <= j ==> result == n",
        "forall jj in j..result: right[jj] >= left[jj]",
    ] {
        assert!(page.contains(clause), "{page}");
    }
    for missing in ["n <= left.len()", "right.len() >= n"] {
        assert!(project(&source.replace(missing, "n >= 0")).is_err());
    }
}

#[test]
fn wrong_bounds_discarded_failures_and_changed_exits_are_refused() {
    for (from, to) in [
        ("requires a.len()==b.len()", ""),
        ("requires", "ensures"),
        ("a.len()==b.len()", "a.len()>=b.len()"),
        ("a.len()==b.len()", "b.len()<=a.len()"),
        ("a.len()==b.len()", "a.len()<=b.len() || b.len()==0"),
        ("a.len()==b.len()", "b.len()>0 ==> a.len()<=b.len()"),
        ("b[i]", "b[0]"),
        ("b[i]", "b[i.wrapping_add(1)]"),
        ("b[i]", "b[i+1]"),
        ("if a[i]", "let ignored=b[a.len()]; if a[i]"),
        ("if a[i]", "let ignored=1 / i; if a[i]"),
        ("return i;", "return i.wrapping_add(1);"),
        ("return i;", "break;"),
        ("return a.len();", "return 0;"),
        ("return a.len();", "return b.len();"),
    ] {
        let changed = PAIR.replace(from, to);
        assert!(project(&changed).is_err(), "{changed}");
    }
}

#[test]
fn an_early_hit_precedes_a_later_out_of_bounds_read() {
    let unchecked = PAIR
        .replace("requires a.len()==b.len()", "")
        .replace("locate", "shorter");
    let module = build(&format!("{PAIR}\n{unchecked}")).unwrap();
    let opts = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    for image in [
        arm64::compile_without_search(&module, &opts).unwrap(),
        arm64::compile(&module, &opts).unwrap(),
    ] {
        support::function(&image, "shorter", true, &[]);
        support::run(
            &image,
            r#"
extern W locate(const unsigned char *, W, const unsigned char *, W);
extern W shorter(const unsigned char *, W, const unsigned char *, W);
int main(void) {
    unsigned char a[64] = {0}, b[64] = {0};
    for (W n = 0; n <= 64; n++) {
        for (W mismatch = 0; mismatch <= n; mismatch++) {
            for (W j = 0; j < n; j++) b[j] = j >= mismatch ? 255 : 0;
            if (locate(a, n, b, n) != mismatch) return 1;
        }
    }
    b[0] = 1;
    if (shorter(a, 64, b, 1) != 0) return 2;
    b[0] = 0;
    signal(SIGTRAP, trapped);
    shorter(a, 64, b, 1);
    return 3;
}
"#,
        );
    }
}
