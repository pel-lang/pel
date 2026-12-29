use pel_core::flow::{behavior, compile, Goal, Unit};

fn selected(source: &str) -> Unit {
    let local = behavior(source).unwrap();
    let proposed = compile(source, Goal::Execution).unwrap();
    assert_eq!(proposed.reference, local.reference);
    assert_eq!(proposed.demands, local.demands);
    assert_eq!(proposed.image, compile(source, Goal::Image).unwrap().image);
    proposed
}

#[test]
fn source_tables_bind_the_execution_without_extra_public_arguments() {
    let source = r#"const TEXT: [u8; 3] = b"TAG";
const NUMBERS: [u16; 3] = [for i in 0..3: i * 300 + 12];
fn at(i: usize) -> usize requires i < 3 { return TEXT[i] + NUMBERS[i]; }"#;
    let unit = selected(source);
    let entry = unit
        .reference
        .lines()
        .find(|s| s.starts_with("define admitted "))
        .unwrap();
    assert!(!entry.contains("table"));
    assert!(unit.reference.contains("h (table0 + i) = spec_TEXT i"));
    assert!(unit
        .reference
        .contains("load 2 h (table1 + i * 2) = spec_NUMBERS i"));
    assert!(unit.reference.contains("follow r h table0 table1"));
    assert!(unit
        .reference
        .contains("conforms_data admitted expected image"));
    assert!(unit.demands.contains("certified_data 16 admitted"));
    assert!(!unit.candidate.contains("define spec_NUMBERS "));
    assert!(unit
        .candidate
        .contains("every data1 (stored spec_NUMBERS 2) 0"));
    let other = selected(&source.replace("i * 300 + 12", "if i < 3 { i * 300 + 12 } else { 7 }"));
    assert_eq!(other.image, unit.image);
    assert_ne!(other.reference, unit.reference);
}

#[test]
fn table_addresses_are_separate_from_writes() {
    let source = "const A: [u32; 2] = [5, 17];
fn assign(d: &mut [u32], i: usize) -> usize requires i < d.len(), i < 2 {
    d[i] = A[i];
    return d[i];
}";
    let unit = selected(source);
    assert!(unit.reference.contains("separate (r 0)"));
    assert!(unit.reference.contains("table0 8 ==>"));
    assert!(unit.reference.contains("store 4 h"));
    let unsafe_access = selected(&source.replace("i < 2", "i < 3"));
    assert!(!unsafe_access.whole());
    assert_eq!(unsafe_access.image, unit.image);
    let bad_value = source.replace("[5, 17]", "[5, 4294967296]");
    assert!(compile(&bad_value, Goal::Execution).is_err());
}

#[test]
fn local_storage_and_constants_have_independent_addresses() {
    let source = "const A: [u8; 4] = [8, 9, 2, 5];
fn stage(i: usize) -> usize stack 32 requires i < 4 {
    let mut s: [u8; 4];
    s[i] = A[i];
    return s[i];
}";
    let unit = selected(source);
    assert!(unit.reference.contains("separate table0 4 (r 1) 4"));
    assert!(unit.reference.contains("literal_exit q e"));
    assert!(unit.reference.contains("local_exit r h"));
}
