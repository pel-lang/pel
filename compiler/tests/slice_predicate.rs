use pel_compiler::{arm64::Abi, build, contracts};

fn proposal(source: &str) -> Result<String, String> {
    let m = build(source).unwrap_or_else(|e| panic!("{source}: {e}"));
    let id = m.find("accept").unwrap();
    let page = contracts::program_page(&m, id, 0)?;
    assert_eq!(page, contracts::entry(&m, id, "accept", true)?);
    Ok(page)
}

#[test]
fn a_length_mismatch_returns_before_any_read() {
    let page = proposal(
        "
        fn limit(zone: usize) -> usize {
            if zone < 10 { return 5; }
            return 2;
        }
        pub fn accept(order: &[u32]) -> bool {
            if order.len() != 2 { return false; }
            let capacity = limit(order[0]);
            return order[1] <= capacity;
        }",
    )
    .unwrap();
    assert_eq!(
        page,
        "spec fn accepts(v_order: &[u32]) -> bool {
    if v_order.len() != 2 {
        false
    } else {
        if v_order[0] < 10 {
            v_order[1] <= 5
        } else {
            v_order[1] <= 2
        }
    }
}

fn accept(order: &[u32]) -> bool
    stack 0
    ensures result == accepts(order);
"
    );
}

#[test]
fn short_circuit_reads_keep_their_width_and_position() {
    for bits in [8, 16, 32, 64] {
        let source = format!(
            "pub fn accept(a: &[u{bits}], i: usize) -> bool {{
            return a.len() == 0 || i < a.len() && a[i] > 1;
        }}"
        );
        let page = proposal(&source).unwrap();
        assert!(page.contains(&format!("accepts(v_a: &[u{bits}], v_i: usize)")));
        assert!(page.contains("v_a.len() == 0 || v_i < v_a.len() && v_a[v_i] > 1"));
        assert!(page.contains("ensures result == accepts(a, i)"));
        assert!(!page.contains("requires"));
        let reversed = source.replace("i < a.len()", "a.len() > i");
        assert!(proposal(&reversed).is_ok());
        let off_by_one = source.replace("i < a.len()", "i <= a.len()");
        assert!(proposal(&off_by_one).unwrap_err().contains("slice bounds"));
    }
}

#[test]
fn helper_reads_use_the_actual_slice_and_the_callers_guard() {
    let source = "
        fn high(a: &[u16]) -> usize requires a.len() >= 2 {
            if a[0] < a[1] { return a[1]; }
            return a[0];
        }
        pub fn accept(left: &[u16], right: &[u8]) -> bool {
            if left.len() < 2 || right.len() == 0 { return true; }
            return high(left) <= right[0];
        }";
    let page = proposal(source).unwrap();
    assert!(page.contains("if v_left.len() < 2 || v_right.len() == 0 {\n        true"));
    assert!(page.contains("if v_left[0] < v_left[1]"));
    assert!(page.contains("v_left[1] <= v_right[0]"));
    assert!(page.contains("v_left[0] <= v_right[0]"));
    assert!(!page.contains("requires"));
    let weak = source.replace("left.len() < 2", "left.len() < 1");
    assert!(proposal(&weak).unwrap_err().contains("helper precondition"));
    let wrong = source.replace("right.len() == 0", "left.len() == 0");
    assert!(proposal(&wrong).unwrap_err().contains("slice bounds"));
}

#[test]
fn written_bounds_and_goals_keep_their_roles() {
    let source = "pub fn accept(a: &[u64]) -> bool
        requires a.len() >= 1 ensures result == true {
        return a[0] < 42;
    }";
    let page = proposal(source).unwrap();
    assert!(
        page.contains("requires a.len() >= 1\n    ensures result == true, result == accepts(a)")
    );
    let claim = source.replace("requires a.len() >= 1 ensures", "ensures a.len() >= 1,");
    assert!(proposal(&claim).unwrap_err().contains("slice bounds"));
    let m = build("pub fn accept(a: &[u64], x: usize) -> bool { return a.len() == x; }").unwrap();
    let id = m.find("accept").unwrap();
    for fixed in ["x=1", "a=2"] {
        let err = contracts::entry_proposal(&m, id, "accept", true, Abi::Mixed, &[fixed.into()])
            .unwrap_err();
        assert!(err.contains("--specialize"));
    }
}

#[test]
fn byte_fields_need_the_complete_guarded_range() {
    let source = "pub fn accept(data: &[u8]) -> bool {
        return data.len() >= 5 && data[1: be u32] == 5;
    }";
    let page = proposal(source).unwrap();
    assert!(page.contains("v_data.len() >= 5 && v_data[1: be u32] == 5"));
    assert!(proposal(&source.replace(">= 5", ">= 4"))
        .unwrap_err()
        .contains("slice bounds"));
    let dynamic = "pub fn accept(data: &[u8], i: usize) -> bool {
        return i <= data.len() && data.len() - i >= 4 && data[i: le u32] == 5;
    }";
    assert!(proposal(dynamic).unwrap().contains("v_data[v_i: le u32]"));
    assert!(proposal(&dynamic.replace(">= 4", ">= 3"))
        .unwrap_err()
        .contains("slice bounds"));
    assert!(proposal(&dynamic.replace("i <= data.len() && ", ""))
        .unwrap_err()
        .contains("underflow"));
}

#[test]
fn only_the_guarded_read_has_a_known_value_range() {
    let source = "pub fn accept(a: &[u64]) -> bool {
        if a.len() != 2 || a[0] == 0 { return false; }
        return a[1] / a[0] < 3;
    }";
    assert!(proposal(source).unwrap().contains("v_a[1] / v_a[0] < 3"));
    let other = source.replace("a[0] == 0", "a[1] == 0");
    assert!(proposal(&other).unwrap_err().contains("divisor"));
    let reversed = source.replace("a.len() != 2 || a[0] == 0", "2 != a.len() || 0 == a[0]");
    assert!(proposal(&reversed)
        .unwrap()
        .contains("2 != v_a.len() || 0 == v_a[0]"));
    let weak = reversed.replace("2 != a.len()", "1 != a.len()");
    assert!(proposal(&weak).unwrap_err().contains("slice bounds"));
    let zero = reversed.replace("0 == a[0]", "0 != a[0]");
    assert!(proposal(&zero).unwrap_err().contains("divisor"));
}

#[test]
fn reads_are_checked_even_when_the_value_is_unused() {
    for body in [
        "return a[0] > 0;",
        "let x = a[0]; return a.len() > 0;",
        "return a[0] > 0 && a.len() > 0;",
        "return a.len() > 0 || a[0] > 0;",
        "if a.len() == 1 { return false; } return a[0] > 0;",
        "if a.len() != 1 { return false; } return a[1] > 0;",
    ] {
        let source = format!("pub fn accept(a: &[u64]) -> bool {{ {body} }}");
        assert!(
            proposal(&source).unwrap_err().contains("slice bounds"),
            "{body}"
        );
    }
    for ty in ["&mut [u8]", "&[i16]"] {
        let source =
            format!("pub fn accept(a: {ty}) -> bool {{ return a.len() > 0 && a[0] == 0; }}");
        assert!(proposal(&source).is_err(), "{ty}");
    }
}
