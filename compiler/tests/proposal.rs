mod support;

use pel_compiler::{arm64, build, proposal};

const POLICY: &str = "
fn remap(i: &[u64], j: usize, out: &mut [u64]) -> usize
    requires j <= i.len(), j <= out.len()
    changes out[0..j]
    ensures forall k in 0..j: (i[j - (k + 1)] & 255) == out[k],
        j == result;";

const BODY: &str = "
pub fn remap(i: &[u64], j: usize, out: &mut [u64]) -> usize
    requires j <= i.len(), j <= out.len()
    ensures forall x in j..out.len(): old(out[x]) == out[x],
        result == j,
        forall u in 0..j: out[u] == (i[j - (u + 1)] & 255)
{
    return 0;
}";

fn propose(source: &str) -> Result<String, String> {
    let m = build(source)?;
    proposal::synthesize(&m.graphs[0])
}

#[test]
fn graph_and_declaration_choose_the_same_proposal_without_trusting_the_body() {
    let chosen = proposal::from_policy(POLICY).unwrap();
    assert_eq!(propose(BODY).unwrap(), chosen);
    assert!(chosen.contains("out[i_] = i[j - (i_ + 1)] & 255;"));
    assert!(chosen.contains("out[j_] == i[j - (j_ + 1)] & 255"));
    assert!(!chosen.contains("return 0;"));
    let changed = BODY.replace("return 0;", "out[1]=7;return 1;");
    assert_eq!(propose(&changed).unwrap(), chosen);
    let options = arm64::Options {
        ranges: true,
        assume_inputs: true,
        ..Default::default()
    };
    let direct = arm64::emit(&build(BODY).unwrap(), &options).unwrap();
    let other = arm64::emit(&build(&changed).unwrap(), &options).unwrap();
    assert_ne!(direct, other);
    let wrong = BODY.replace("& 255", "& 256");
    assert_eq!(
        arm64::emit(&build(&wrong).unwrap(), &options).unwrap(),
        direct
    );
    assert_ne!(propose(&wrong).unwrap(), chosen);
}

#[test]
fn frame_must_cover_the_same_output_and_extent() {
    for (from, to) in [
        ("changes out[0..j]", ""),
        ("changes out[0..j]", "changes i[0..j]"),
        ("[0..j]", "[1..j]"),
        ("[0..j]", "[0..j+1]"),
        ("[0..j]", "[0..out.len()]"),
        ("[0..j]", "[..j]"),
        ("[0..j]", "[0..result]"),
        ("out[k]", "out[j]"),
        ("out[k]", "out[k+1]"),
        ("j == result", "j >= result"),
        ("j == result", "j == result, result > 0"),
        ("j == result", "old(j) == result"),
        ("j == result", "out[0] == result"),
        ("i[j - (k + 1)]", "out[k]"),
        ("i[j - (k + 1)]", "old(out[k])"),
        ("i[j - (k + 1)]", "result"),
        ("&[u64]", "&mut [u64]"),
        ("-> usize", "-> usize with io"),
        ("-> usize", "-> u32"),
        ("j: usize", "j: usize, j: usize"),
        ("fn remap", "pub fn remap"),
        ("fn remap", "fn remap[T]"),
        (";", "{return j;}"),
    ] {
        let changed = POLICY.replace(from, to);
        assert_ne!(changed, POLICY);
        assert!(proposal::from_policy(&changed).is_err(), "{changed}");
    }
    assert!(proposal::from_policy(&POLICY.repeat(2)).is_err());
    for (from, to) in [
        ("j..out.len()", "j+1..out.len()"),
        ("j..out.len()", "j..i.len()"),
        ("old(out[x])", "old(out[0])"),
        ("old(out[x])", "i[x]"),
        ("forall x in j..out.len(): old(out[x]) == out[x],", ""),
        ("i[j - (u + 1)]", "out[u]"),
        ("result == j", "result == j, result == 1"),
        ("pub fn remap", "fn remap"),
    ] {
        let changed = BODY.replace(from, to);
        assert_ne!(changed, BODY);
        assert!(propose(&changed).is_err(), "{changed}");
    }
}

#[test]
fn reverse_addresses_respect_the_guard_and_output_extent() {
    let graph = build(include_str!("../programs/reverse_positions.pel")).unwrap();
    for ranges in [false, true] {
        let mut options = arm64::Options {
            ranges,
            ..Default::default()
        };
        let image = arm64::compile(&graph, &options).unwrap();
        support::function(&image, "reverse_positions", true, &[]);
        options.assume_inputs = true;
        let assumed = arm64::compile(&graph, &options).unwrap();
        support::function(&assumed, "reverse_positions", !ranges, &[]);
        support::run(
            &image,
            r#"
W reverse_positions(const W *, W, W *, W);
static W value(W i) { return (i + 1) << 48 | i; }
int main(void) {
    W input[17], out[20];
    for (W i = 0; i < 17; ++i) input[i] = value(i);
    for (W n = 0; n <= 17; ++n) {
        for (W i = 0; i < 20; ++i) out[i] = 73;
        if (reverse_positions(input, n, out + 1, 19) != n) return 1;
        for (W i = 0; i < 20; ++i) {
            W expected = i && i <= n ? value(n - i) : 73;
            if (out[i] != expected || (i < 17 && input[i] != value(i))) return 2;
        }
    }
    signal(SIGTRAP, trapped);
    reverse_positions(input, 17, out, 16);
    return 3;
}
"#,
        );
    }
}

#[test]
fn output_cases_preserve_the_condition_on_each_expression() {
    let cases = ["<", "<=", "==", "!=", ">=", ">"];
    let compare = |op, x: usize, y: usize| match op {
        "<" => x < y,
        "<=" => x <= y,
        "==" => x == y,
        "!=" => x != y,
        ">=" => x >= y,
        ">" => x > y,
        _ => unreachable!(),
    };
    let page = |post: &str| {
        let module = build(&format!(
            "pub fn pick(x:usize,y:usize,z:usize)->usize ensures {post} {{return z;}}"
        ))
        .unwrap();
        pel_compiler::contracts::page(&module.graphs[0], 0).unwrap()
    };
    for a in cases {
        for b in cases {
            for reverse in [false, true] {
                let (p, q) = if reverse { ("y", "x") } else { ("x", "y") };
                let first = format!("x {a} y");
                let second = format!("{p} {b} {q}");
                let expected = [(0, 1), (1, 0), (0, 0)].into_iter().all(|(x, y)| {
                    compare(a, x, y)
                        != if reverse {
                            compare(b, y, x)
                        } else {
                            compare(b, x, y)
                        }
                });
                let policy = page(&format!(
                    "{first} && result == x || {second} && result == z"
                ));
                assert_eq!(
                    policy.matches("==>").count(),
                    if expected { 2 } else { 0 },
                    "{policy}"
                );
                if expected {
                    assert_eq!(
                        policy,
                        page(&format!(
                            "{first} ==> result == x, {second} ==> result == z"
                        ))
                    );
                }
            }
        }
    }
    assert!(page("x < y && result == x || x >= z && result == z").contains("||"));
    assert!(page("x < y && result == x || !(x < y) && result == z").contains("==>"));
}
