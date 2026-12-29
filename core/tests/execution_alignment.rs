use pel_core::flow::{behavior, compile, Goal};
use pel_core::parse::module::select;

const SOURCE: &str = include_str!("execution_alignment.pel");

fn checked(src: &str, name: &str) -> String {
    let chosen = select(src, name, &[]).unwrap();
    let selected = behavior(&chosen).unwrap();
    let proof = compile(&chosen, Goal::Execution).unwrap();
    assert_eq!(proof.image, compile(&chosen, Goal::Image).unwrap().image);
    assert_eq!(proof.reference, selected.reference);
    assert_eq!(proof.demands, selected.demands);
    selected.reference
}

#[test]
fn shifted_loop_parameters_preserve_the_original_helper_relations() {
    let source = include_str!("../examples/store.pel");
    let selected = checked(source, "store_get");
    assert!(selected.contains("inductive follow_1"));
    let altered = select(&source.replace("h ^ s[i]", "h ^ 9"), "store_get", &[]).unwrap();
    assert_ne!(selected, behavior(&altered).unwrap().reference);
}

#[test]
fn both_arms_are_required_after_splitting_a_two_word_update() {
    for (name, from, to) in [
        ("seek", "mid < x", "mid <= x"),
        ("flip", "x ^ 3", "x ^ 4"),
        ("flip", "y ^ 7", "y ^ 8"),
    ] {
        assert_ne!(
            checked(SOURCE, name),
            checked(&SOURCE.replace(from, to), name)
        );
    }
}

#[test]
fn nested_helper_paths_preserve_every_guard_and_leaf() {
    let chosen = checked(SOURCE, "classify");
    for (from, to) in [
        ("x == 17", "x == 18"),
        ("x > 17", "x > 18"),
        ("return 9", "return 8"),
        ("x - 8", "x - 9"),
        ("x ^ 4", "x ^ 5"),
    ] {
        let input = select(&SOURCE.replace(from, to), "classify", &[]).unwrap();
        assert_ne!(chosen, behavior(&input).unwrap().reference);
    }
}

#[test]
fn the_same_search_image_keeps_obligations_from_the_source() {
    let changed = SOURCE.replace("let mut lo = 0;", "let lost = 9 / n; let mut lo = 0;");
    let plain = select(SOURCE, "seek", &[]).unwrap();
    let unsafe_input = select(&changed, "seek", &[]).unwrap();
    assert_eq!(
        compile(&plain, Goal::Image).unwrap().image,
        compile(&unsafe_input, Goal::Image).unwrap().image
    );
    assert_ne!(
        behavior(&plain).unwrap().reference,
        behavior(&unsafe_input).unwrap().reference
    );
}
