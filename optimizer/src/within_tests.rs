use super::{bulk, read, render, sep_within, Hints, Leaf};

const WITHIN: &str = "Cmp 2 3; Bhs 44; Mov 7 4; Movz 10 0; Cmp 10 7; Bhs 64; Subi 7 7 1; Add 10 3 7; Add 11 2 7; Ldrb 11 0 11; Strb 11 0 10; Branch 18446744073709551584; Movz 8 0; Cmp 8 4; Bhs 28; Add 10 3 8; Add 11 2 8; Ldrb 11 0 11; Strb 11 0 10; Addi 8 8 1; Branch 18446744073709551588; Mov 0 4; Ret";

const EXPANDED: &str = "Cmp 2 3; Bhs 80; Mov 7 4; Movz 10 0; Cmp 10 7; Bhs 132; Movz 12 8; Cmp 7 12; Blo 28; Subi 7 7 8; Add 10 3 7; Add 11 2 7; Ext (Ldsr 3 1 11 0 11 3 0); Ext (Ldsr 3 0 11 0 10 3 0); Branch 18446744073709551572; Subi 7 7 1; Add 10 3 7; Add 11 2 7; Ldrb 11 0 11; Strb 11 0 10; Branch 18446744073709551548; Movz 8 0; Cmp 8 4; Bhs 60; Add 10 3 8; Add 11 2 8; Movz 12 8; Sub 13 4 8; Cmp 13 12; Blo 20; Ext (Ldsr 3 1 11 0 11 3 0); Ext (Ldsr 3 0 11 0 10 3 0); Addi 8 8 8; Branch 18446744073709551572; Ldrb 11 0 11; Strb 11 0 10; Addi 8 8 1; Branch 18446744073709551556; Mov 0 4; Ret";

fn hints() -> Hints {
    Hints { leaf: Some(Leaf { keep: 0b11111, exits: 0 }), writable_bytes: 1, ..Hints::default() }
}

fn list(text: &str) -> Vec<String> {
    text.split("; ").map(str::to_owned).collect()
}

#[test]
fn separation_copies_expand_only_the_overlapping_copy_and_only_when_asked() {
    let source = read(&list(WITHIN)).unwrap();
    let mut code = source.clone();
    sep_within(false);
    assert!(!bulk::copies(&mut code, &hints()));
    assert_eq!(render(&code, false), list(WITHIN));
    sep_within(true);
    let expanded = bulk::copies(&mut code, &hints());
    sep_within(false);
    assert!(expanded);
    assert_eq!(render(&code, false).join("; "), EXPANDED);
    let mut direct = source;
    assert!(bulk::lower(&mut direct, &hints()));
    assert_eq!(render(&direct, false), render(&code, false));
    let changed = WITHIN.replace("Subi 7 7 1; Add 10 3 7", "Subi 7 7 2; Add 10 3 7");
    let mut code = read(&list(&changed)).unwrap();
    sep_within(true);
    let expanded = bulk::copies(&mut code, &hints());
    sep_within(false);
    assert!(!expanded);
    assert_eq!(render(&code, false), list(&changed));
}
