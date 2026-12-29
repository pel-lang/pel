use pel_core::flow::{behavior, compile, Goal};

fn execution(source: &str) -> String {
    let selected = behavior(source).unwrap();
    let proof = compile(source, Goal::Execution).unwrap();
    assert_eq!(proof.image, compile(source, Goal::Image).unwrap().image);
    assert_eq!(proof.reference, selected.reference);
    assert_eq!(proof.demands, selected.demands);
    assert!(proof
        .demands
        .contains("certified 16 admitted expected laws image"));
    selected.reference
}

#[test]
fn every_return_register_has_the_same_witness_as_the_source_exit() {
    for n in 2..=8 {
        let types = vec!["usize"; n].join(", ");
        let mut values = (0..n).map(|k| k.to_string()).collect::<Vec<_>>();
        let source = |v: &[String]| {
            format!(
                "fn read() -> ({types}) ensures result.0 == 0 {{ return ({}); }}",
                v.join(", ")
            )
        };
        let reference = execution(&source(&values));
        let mut names = Vec::new();
        let mut words = Vec::new();
        for k in 1..n {
            assert!(reference.contains(&format!("r {k} = also{k}")));
            names.push(format!("also{k}"));
            words.push(format!("answer{k}"));
            values[k] = "99".into();
            assert_ne!(reference, behavior(&source(&values)).unwrap().reference);
            values[k] = k.to_string();
        }
        let names = names.join(" ");
        assert!(reference.contains(&format!(
            "observed t 16 r v m /\\ second t {names} /\\ agreed r h v {names} m"
        )));
        assert!(reference.contains(&format!("follow r h 1 {} h", values.join(" "))));
        assert!(reference.contains(&format!("follow r h 1 answer {} after", words.join(" "))));
    }
}

#[test]
fn only_the_second_word_carries_the_loop_result() {
    let src = "fn sum(s: &[u8]) -> (usize, usize) {
        let mut n = 0;
        for i in 0..s.len() { n = n.wrapping_add(s[i]); }
        return (s.len(), n);
    }";
    let reference = execution(src);
    assert!(reference.contains("follow r h 4 (r 1) v1 h"));
    assert!(reference.contains("follow r h 4 answer answer1 after"));
    let changed = src.replace("s.len(), n", "s.len(), 0");
    assert_ne!(reference, behavior(&changed).unwrap().reference);
}

#[test]
fn record_fields_and_final_memory_come_from_the_same_return() {
    let src = "struct Result { seen: u8, size: usize, last: u8 }
    fn replace(s: &mut [u8], x: usize) -> Result
        requires s.len() >= 2, x < 256
    {
        let seen = s[0];
        s[0] = x;
        return Result { seen, size: s.len(), last: s[1] };
    }";
    let reference = execution(src);
    assert!(reference.contains("follow r h 1 (h (r 0)) (r 1)"));
    assert!(reference.contains(" (put h (r 0) (r 2))"));
    assert!(reference.contains("follow r h 1 answer answer1 answer2 after"));
    for changed in [src.replace("s[1]", "s[0]"), src.replace("s[0] = x;", "")] {
        assert_ne!(reference, behavior(&changed).unwrap().reference);
    }
}

#[test]
fn paired_error_and_register_limit() {
    let src = "fn pack(x: usize) -> (usize, error) { return (x, 0); }";
    assert!(execution(src).contains("follow r h 1 (r 0) 0 h"));
    let types = ["usize"; 9].join(", ");
    let wide = format!("fn wide() -> ({types}) {{ return (1,2,3,4,5,6,7,8,9); }}");
    assert!(behavior(&wide).is_err());
    assert!(behavior(&src.replace("error)", "error) stack 16 cleared")).is_err());
}
