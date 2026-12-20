use super::routed;

fn input(text: &str) -> Vec<String> {
    text.split("; ").map(str::to_owned).collect()
}

#[test]
fn dispatch_preserves_the_eighth_argument_and_retargets_branches() {
    let source = input("Adr 29 24; Cbz 0 12; Mov 7 6; Blr 29; Blr 29; Ret");
    let output = routed(&source, &[1, 0]).unwrap();
    let expected = input("Adr 29 32; Cbz 0 16; Mov 7 6; Movz 8 1; Blr 29; Movz 8 0; Blr 29; Ret");
    assert_eq!(output.plain, expected);
    assert_eq!(output.marked, expected);
}

#[test]
fn dispatch_checks_the_entire_site_list() {
    let calls = input("Blr 29; Blr 29; Ret");
    assert!(routed(&calls, &[0]).is_none());
    assert!(routed(&calls, &[0, 1, 2]).is_none());
    assert!(routed(&input("Blr 28; Ret"), &[0]).is_none());
    assert!(routed(&input("Ret"), &[1]).is_none());
    assert_eq!(routed(&calls, &[]).unwrap().plain, calls);
}
