use pel_compiler::build;

const ARRAY: &str = include_str!("../programs/array.pel");

#[test]
fn both_clients_lower() {
    for (name, text) in [
        ("starts", include_str!("../programs/starts.pel")),
        ("reverse", include_str!("../programs/reverse.pel")),
    ] {
        let m = build(&format!("{ARRAY}\n{text}")).unwrap();
        let f = &m.graphs[m.find(name).unwrap()];
        assert!(f.blocks.len() > 4);
    }
}
