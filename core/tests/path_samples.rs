use pel_core::parse::definition_example;

fn witness(src: &str, count: usize) -> String {
    let request = format!("sample\n{count}");
    let report = definition_example(src, &request).unwrap();
    assert_eq!(report, definition_example(src, &request).unwrap());
    let mut lines = report.lines();
    let title = lines.next().unwrap();
    assert!(lines.next().unwrap().starts_with("sample "), "{report}");
    let case = lines.next().unwrap();
    let args = case
        .split_whitespace()
        .skip(1)
        .collect::<Vec<_>>()
        .join("\n");
    let replay = definition_example(src, &format!("example\n{args}")).unwrap();
    assert_eq!(
        replay,
        format!(
            "{title}\n{case}\n{}\n",
            lines.collect::<Vec<_>>().join("\n")
        )
    );
    assert!(replay.contains("undefined at"), "{replay}");
    replay
}

#[test]
fn a_guard_and_a_checked_operation_can_need_different_cells() {
    let src = "fn adjacent(t: &[u64]) -> usize requires t.len() == 300 {
        if t[267] < t[270] { return t[144] * 73; }
        return 0;
    }";
    let found = witness(src, 8);
    assert!(found.contains("t=[0;300;144="));
    assert!(found.contains("270=1"));
    assert!(found.contains("* 73"));
    let safe = src.replace(
        "t.len() == 300",
        "t.len() == 300, t[144] <= 252695124297391118",
    );
    let sampled = definition_example(&safe, "sample\n32").unwrap();
    assert!(!sampled.contains("undefined at"), "{sampled}");
    assert!(sampled.contains("outside requires"));
}

#[test]
fn a_failed_requirement_can_be_repaired_before_the_path_is_explored() {
    let src = "fn repair(t: &[u16], i: usize) -> usize
        requires t.len() >= i + 2, t[i] + 713 == 891
    {
        if t[i + 1] == 52341 { return i - 8; }
        return 1;
    }";
    let result = witness(src, 8);
    assert!(result.contains("t=[178,52341] i=0"));
    assert!(result.contains("required 0 >= 8"));
}

#[test]
fn a_little_endian_read_changes_only_its_bytes() {
    let src = "fn wide(b: &[u8]) -> usize requires b.len() >= 72 {
        if b.read_u32_le(15) == 1234567 && b[2] == 21 { return b.read_u64_le(58) + 311; }
        return 0;
    }";
    let found = witness(src, 16);
    assert!(found.contains("2=21,15=135,16=214,17=18"));
    assert!(found.contains("+ 311"));
}

#[test]
fn a_helper_uses_the_arguments_passed_by_the_caller() {
    let src = "fn inner(a: &[u64], j: usize) -> usize { return a[j] ^ 965; }
    fn outer(t: &[u64]) -> usize requires t.len() >= 9 {
        if inner(t, 4) == 1337 { return t[7] * 3; }
        return 1;
    }";
    assert!(witness(src, 8).contains("outer t=[0;9;4=1788,7="));
}

#[test]
fn sparse_input_checks_the_same_extent_and_element_limits_as_dense_input() {
    let src = "fn f(xs: &[u8]) -> usize { return xs[16]; }";
    for literal in [
        "[0;15;15=1]",
        "[0;22;16=256]",
        "[0;22;16=13,16=14]",
        "[1;22;1]",
        "[0;22;]",
        "[0;9223372036854775808;16=1]",
    ] {
        assert!(
            definition_example(src, &format!("example\nxs={literal}")).is_err(),
            "{literal}"
        );
    }
    let valid = definition_example(src, "example\nxs=[3;9223372036854775807;16=197]").unwrap();
    assert!(valid.contains("defined, value 197"));
}

#[test]
fn unknown_entry_conditions_never_become_witnesses() {
    let src = "fn uncertain(xs: &[u64]) -> usize
        requires forall i in 0..xs.len(): xs[i] == 0
    {
        return xs[0];
    }";
    let text = definition_example(src, "sample\n16").unwrap();
    assert!(text.contains("inconclusive"));
    assert!(!text.contains("undefined at"));
}

#[test]
fn an_upper_half_comparison_can_preserve_an_earlier_lower_half() {
    let source = "fn mask(a: &[u32]) -> usize requires a.len() >= 5 {
        if a[1] & 65535 == 231 && a[1] >> 16 == 987 { return a[2] - 17; }
        return 1;
    }";
    let found = witness(source, 8);
    assert!(found.contains(&(987u64 * 65536 + 231).to_string()));
    assert!(found.contains("required 0 >= 17"));
}

#[test]
fn two_read_operands_can_leave_the_zero_seed() {
    let source = "fn product(t: &[u64]) -> usize requires t.len() == 3 {
        if t[0] == 51 { return t[1] * t[2]; }
        return 0;
    }";
    assert!(witness(source, 8).contains(" * "));
}

#[test]
fn a_projected_boolean_and_numeric_result_can_steer_the_caller() {
    let src = "fn split(flag: bool, x: u16) -> (bool, usize) {
        return (flag, x + 12);
    }
    fn attempt(flag: bool, x: u16, d: usize) -> usize {
        let (live, k) = split(flag, x);
        if live && k == 278 { return 17 / d; }
        return 0;
    }";
    assert!(witness(src, 16).contains("flag=true x=266 d=0"));
}

#[test]
fn a_record_witness_keeps_the_source_field_names_and_types() {
    let src = "struct Packet { ready: bool, code: u8 }
    fn lookup(p: Packet, data: &[u8]) -> usize {
        if p.ready && p.code == 173 { return data[p.code]; }
        return 0;
    }";
    assert!(witness(src, 16).contains("p.ready=true p.code=173"));
}

#[test]
fn an_empty_scan_can_expose_a_short_circuited_read_on_the_next_trial() {
    let src = "fn locate(tags: &[u8], marks: &[u8]) -> usize {
        for i in 0..tags.len() {
            if tags[i] == 169 && marks[i] == 13 { return i; }
        }
        return tags.len();
    }";
    assert!(witness(src, 8).contains("tags=[169] marks=[]"));
}

#[test]
fn an_expensive_candidate_cannot_exhaust_the_other_stream() {
    let mut helpers = String::from("fn f0(n: usize) -> usize { return n; }\n");
    for i in 1..22 {
        let prev = i - 1;
        helpers.push_str(&format!(
            "fn f{i}(n: usize) -> usize {{ let x = f{prev}(n); return f{prev}(x); }}\n"
        ));
    }
    let seed = format!(
        "{helpers}fn seed(x: usize) -> usize {{
        if x == 1 {{ return x - 2; }}
        if x == 93 {{ return f21(x); }}
        return 0;
    }}"
    );
    let two = definition_example(&seed, "sample\n2").unwrap();
    assert!(two.contains("1 inconclusive"), "{two}");
    assert!(witness(&seed, 3).contains("seed x=1"));
    let path = format!(
        "{helpers}fn probe(x: usize, y: usize, d: usize) -> usize {{
        if x == 1 {{ return f21(x); }}
        if x == 93 && y == 74 {{ return 7 / d; }}
        return 0;
    }}"
    );
    let three = definition_example(&path, "sample\n3").unwrap();
    assert!(three.contains("1 inconclusive"), "{three}");
    assert!(witness(&path, 4).contains("probe x=93 y=74 d=0"));
}

#[test]
fn a_later_turn_can_constrain_an_earlier_input() {
    let src = "fn total(a: &[u64]) -> usize requires a.len() == 2 {
        let mut value = 0;
        for i in 0..a.len() {
            if value == 571 { value = value - 572; }
            value = value.wrapping_add(a[i]);
        }
        return value;
    }";
    let sample = witness(src, 32);
    assert!(sample.contains("571"), "{sample}");
}
