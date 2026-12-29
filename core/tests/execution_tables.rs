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

#[test]
fn nested_calls_bind_only_the_tables_each_body_reads() {
    let source = r#"const NAMES: [u8; 5] = b"cells";
const LEVELS: [u16; 5] = [for i in 0..5: i * 17 + 11];
fn ranked(i: usize) -> usize {
    if i < 5 { return LEVELS[i]; }
    return 0;
}
fn marked(i: usize) -> usize {
    let v = ranked(i);
    if i < 5 { return v ^ NAMES[i]; }
    return v;
}
fn route(i: usize) -> usize {
    let low = marked(i);
    let high = ranked(i);
    return low | high << 16;
}"#;
    let unit = selected(source);
    assert!(unit.whole());
    assert!(unit
        .reference
        .contains("? (table1:num). follow_1 r h table1 "));
    assert!(unit.reference.contains("follow_2 r h table0 table1 "));
    assert_eq!(unit.reference.matches("literal_exit_1 sent ").count(), 2);
    assert_eq!(unit.reference.matches("literal_exit_2 sent ").count(), 1);
    assert!(unit.candidate.contains("meets1 table1 f"));
    assert!(unit.candidate.contains("meets2 table0 table1 f"));
    assert!(!unit.candidate.contains("define spec_LEVELS "));
    let other = selected(&source.replace("i * 17 + 11", "if i < 5 { i * 17 + 11 } else { 3 }"));
    assert_eq!(other.image, unit.image);
    assert_ne!(other.reference, unit.reference);
}

#[test]
fn private_writes_still_need_bounds_and_separation_from_table_data() {
    let source = "const TILES: [u32; 3] = [343, 65542, 17001];
fn install(out: &mut [u32], index: usize, tile: usize) -> usize
    requires index < out.len(), tile < 3
{
    out[index] = TILES[tile];
    return out[index];
}
fn paint(out: &mut [u32], index: usize, tile: usize) -> usize {
    if index < out.len() && tile < 3 {
        return install(out, index, tile);
    }
    return 0;
}";
    let unit = selected(source);
    assert!(unit.whole());
    assert!(unit
        .reference
        .contains("separate (r 0) (r 1 * 4) table0 12"));
    assert!(unit.reference.contains("store 4 h"));
    let unsafe_access = selected(&source.replace("tile < 3", "tile < 4"));
    assert!(!unsafe_access.whole());
}

#[test]
fn opening_a_call_preserves_the_hidden_table_witness() {
    let source = r#"const LABEL: [u8; 6] = b"labels";
inline fn indexed(i: usize) -> usize requires i < 6 { return LABEL[i]; }
fn called(i: usize) -> usize requires i < 6 { return indexed(i); }"#;
    let unit = selected(source);
    assert!(unit
        .candidate
        .contains("unfold [literal_exit_1_def]; exists \"table0\""));
    assert!(unit
        .candidate
        .contains("unfold [literal_exit_def]; exists \"table0\""));
}

#[test]
fn a_private_literal_supplies_the_slice_of_an_earlier_call() {
    let source = r#"fn read(s: &[u8], i: usize) -> usize {
    if i < s.len() { return s[i]; }
    return 0;
}
fn local(i: usize) -> usize { return read(b"settings", i); }
fn constant(i: usize) -> usize { return local(i); }"#;
    let unit = selected(source);
    assert!(unit.whole());
    assert!(unit.reference.contains("sent 0 = (table0)"));
    assert!(unit.reference.contains("sent 1 = 8"));
    assert!(unit.reference.contains("literal_exit_2 sent "));
    assert!(!unit.reference.contains("literal_exit_1 "));
    assert!(unit.image.windows(8).any(|bytes| bytes == b"settings"));
}
