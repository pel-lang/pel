use pel_core::reference;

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
