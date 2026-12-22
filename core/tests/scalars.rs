use pel_core::{arm, reference};

const APPEND: &str = include_str!("../examples/append.pel");

#[test]
fn operation_and_outcome_are_different_types() {
    for text in [
        APPEND.replace("event != Event::Begin", "event != Action::Start"),
        APPEND.replace("return Action::Write;", "return Event::Success;"),
        APPEND.replace("sent != 0", "sent != Event::Begin"),
        APPEND.replace("sent != 0", "action > Action::Start"),
        APPEND.replace("tail != 0", "action + 1 != 0"),
        APPEND.replace("return Action::Write;", "return 3;"),
        APPEND.replace("Action::Start", "Action::Other"),
        APPEND.replace("enum Event { Begin,", "enum Event { Begin, Begin,"),
    ] {
        assert!(reference(&text).is_err(), "{text}");
    }
}

#[test]
fn scalar_inputs_use_argument_registers() {
    let m = reference(include_str!("../examples/advance.pel")).unwrap();
    assert!(m.signature.buffers.is_empty());
    assert_eq!(
        m.evaluate(&mut [], &[u64::MAX - 1, u64::MAX, 1]).unwrap(),
        u64::MAX
    );
    assert!(m.evaluate(&mut [], &[u64::MAX, u64::MAX, 1]).is_err());
    assert!(m.evaluate(&mut [], &[2, 1, 0]).is_err());
    assert_eq!(
        arm::compile(&m).unwrap(),
        [arm::Insn::Add(0, 0, 2), arm::Insn::Ret]
    );
}

#[test]
fn all_append_actions() {
    let m = reference(APPEND).unwrap();
    for action in 0..7 {
        for event in 0..4 {
            for tail in [0, 1, 1024, u64::MAX] {
                for sent in 0..=4 {
                    let expected = match (action, event) {
                        (0, 0) if sent == 0 => {
                            if tail == 0 {
                                3
                            } else {
                                1
                            }
                        }
                        (1, 1) => 2,
                        (1, 2) => 1,
                        (2, 1) if sent == 0 => 3,
                        (2, 2) if sent == 0 => 2,
                        (3, 1 | 2) if sent < 4 => 3,
                        (3, 1) => 4,
                        (4, 1) if sent == 4 => 5,
                        (4, 2) if sent == 4 => 4,
                        _ => 6,
                    };
                    assert_eq!(
                        m.evaluate(&mut [], &[action, event, tail, sent, 4])
                            .unwrap(),
                        expected
                    );
                }
            }
        }
    }
    for args in [
        [7, 0, 0, 0, 1],
        [0, 4, 0, 0, 1],
        [0, 0, 0, 2, 1],
        [0, 0, 0, 0, 0],
    ] {
        assert!(m.evaluate(&mut [], &args).is_err());
    }
}
