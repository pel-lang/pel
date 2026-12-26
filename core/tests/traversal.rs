use pel_core::{reference, route, Goal};

#[test]
fn first_matching_byte_from_any_start() {
    let model = reference(include_str!("../examples/find_from.pel")).unwrap();
    for input in [b"" as &[u8], b"aa", b"aab\xffabc", b"\0\0\0"] {
        for target in [0, 97, 98, 255, 256, u64::MAX] {
            for start in [0, 1, 2, 4, 8, u64::MAX] {
                let mut m = input.to_vec();
                let first = (start as usize..m.len())
                    .find(|&i| u64::from(m[i]) == target)
                    .unwrap_or(m.len());
                assert_eq!(
                    model.evaluate(&mut m, &[target, start]).unwrap(),
                    first as u64
                );
                assert_eq!(m, input);
            }
        }
    }
}

#[test]
fn previous_bytes_are_part_of_the_contract() {
    let src =
        include_str!("../examples/find_byte.pel").replace("xs[j] != target", "xs[j] == target");
    let model = reference(&src).unwrap();
    assert!(model
        .evaluate(&mut [1, 2, 3], &[3])
        .unwrap_err()
        .contains("Postcondition"));
}

#[test]
fn different_predicates_reuse_the_traversal() {
    let src = include_str!("../examples/line_end.pel");
    let model = reference(src).unwrap();
    assert_eq!(model.evaluate(&mut b"a\rb\n".to_vec(), &[0]).unwrap(), 1);
    assert_eq!(model.evaluate(&mut b"a\rb\n".to_vec(), &[2]).unwrap(), 3);
    assert_eq!(model.evaluate(&mut b"a\rb\n".to_vec(), &[4]).unwrap(), 4);
}

#[test]
fn break_exits_the_loop_with_the_current_bindings() {
    let f = reference(
        "fn search(s:&[u8], x:usize)->usize
        ensures result == s.find(x) {
        let mut cursor = 0;
        while cursor < s.len() {
            let byte = s[cursor];
            if byte != x { cursor = cursor + 1; continue; }
            break;
        }
        let byte = cursor;
        return byte;
    }",
    )
    .unwrap();
    for n in 0..=20 {
        let mut data: Vec<_> = (0..n).map(|i| (i * 3) % 7).collect();
        for x in 0..=8 {
            let expected = data.iter().position(|&v| v == x).unwrap_or(data.len());
            assert_eq!(
                f.evaluate(&mut data, &[u64::from(x)]).unwrap(),
                expected as u64
            );
        }
    }
}

#[test]
fn invalid_exits_and_scope_leaks_are_rejected() {
    for body in [
        "break;",
        "if s.len() == 1 {break;} return 0;",
        "for i in 0..s.len(){ break; } return i;",
        "for i in 0..s.len(){ let value = i; break; } return value;",
        "for i in 0..s.len(){ break; continue; } return 0;",
        "for i in 0..s.len(){ break; } continue;",
        "return s.find(false);",
    ] {
        assert!(
            reference(&format!("fn f(s:&[u8])->usize {{ {body} }}")).is_err(),
            "{body}"
        );
    }
}

#[test]
fn changing_the_first_match_keeps_the_other_bytes() {
    let model = reference(include_str!("../examples/replace_first.pel")).unwrap();
    for input in [b"" as &[u8], b"\0", b"\xff\0\xff", b"abcabc", b"\0\0\0"] {
        for from in [0u8, 97, 98, 99, 255] {
            for to in [0u8, from, 64, 255] {
                let mut expected = input.to_vec();
                let first = input
                    .iter()
                    .position(|&byte| byte == from)
                    .unwrap_or(input.len());
                if first < input.len() {
                    expected[first] = to;
                }
                let mut bytes = input.to_vec();
                assert_eq!(
                    model
                        .evaluate(&mut bytes, &[from.into(), to.into()])
                        .unwrap(),
                    first as u64
                );
                assert_eq!(bytes, expected);
            }
        }
    }
}

#[test]
fn searches_a_window_from_its_start() {
    let f = reference(
        "fn after(s: &[u8], at: usize, x: usize) -> usize
        requires at <= s.len()
        ensures result == s[at..].find(x) { return s[at..].find(x); }",
    )
    .unwrap();
    let mut data = b"ab ab a".to_vec();
    for at in 0..=data.len() {
        for x in [0, 32, 97, 98, 256, u64::MAX] {
            let tail = &data[at..];
            let expected = tail.iter().position(|&b| u64::from(b) == x);
            let want = expected.unwrap_or(tail.len()) as u64;
            assert_eq!(f.evaluate(&mut data, &[at as u64, x]).unwrap(), want);
        }
    }
    assert!(f.evaluate(&mut data, &[8, 0]).is_err());
}

#[test]
fn runtime_searches_may_have_both_bounds() {
    let source = |at: &str| {
        format!(
            "fn f(s: &[u8], n: usize) -> usize requires n <= s.len() {{ return s[{at}].find(0); }}"
        )
    };
    assert!(reference(&source("n..")).is_ok());
    assert!(reference(&source("n..s.len()")).is_ok());
    for bounds in ["0..n", "n..n", "..n", "n..s.find(42)"] {
        route(&source(bounds), Goal::Image).unwrap();
    }
    for body in [
        "return s.find(1) + s.find(2);",
        "return s[..s.find(1)].find(2);",
        "let x = s.find(0); return s[..x].find(1);",
        "let x = s.find(0); return s[x..].find(1);",
    ] {
        let text = format!("fn f(s: &[u8]) -> usize {{ {body} }}");
        route(&text, Goal::Image).unwrap_or_else(|e| panic!("{body} {e}"));
    }
    assert!(reference("fn f(s: &[u8]) -> usize { return s[0..].len(); }").is_err());
}
