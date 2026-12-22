use pel_core::prefix::{scanner, Rule};
use pel_core::reference;

const JOURNAL: &str = include_str!("../examples/journal/entry.pel");
const LOG: &str = include_str!("../examples/recover/record.pel");
const BINARY: &str = include_str!("../examples/records/record.pel");

fn spec(body: &str) -> String {
    format!("relation item(s: &[u8], i: usize, k: usize) {{ {body} }}")
}

#[test]
fn every_observed_byte_belongs_to_the_step() {
    let rule = spec("k == i + 1 || s.read_u64_le(i + 3) == 42 && k == i + 11");
    let policy = Rule::parse(&rule).unwrap().policy();
    let (small, big) = policy.split_once("\\/").unwrap();
    assert!(!small.contains("load"));
    assert!(!small.contains("i + 3"));
    assert!(big.contains("i <= (i + 3)"));
    assert!(big.contains("((i + 3) + 8) <= k"));
    assert!(big.contains("load 8 h (r 0 + (i + 3))"));
    let policy = Rule::parse(JOURNAL).unwrap().policy();
    assert!(policy.contains("(i + 4) <= k"));
    assert!(policy.contains("((i + 4) + 4) <= k"));
    assert!(policy.contains("(h (r 0 + (i + 3))) = 65"));
    let wrong = spec(r#"!s.matches_at(i, b"abc") && k == i + 1"#);
    let model = reference(&scanner(&wrong).unwrap()).unwrap();
    assert_eq!(model.evaluate(&mut [0; 9], &[]).unwrap(), 0);
}

#[test]
fn scanner_selection_does_not_restrict_the_relation() {
    for body in [
        "k < i + 2",
        "k == i + 1 && k == i + 2",
        "k == i",
        "k == i + 1 + s[s[i]]",
        "k == i + 18446744073709551615 + 1",
        "k == i + s.read_u16_le(i + 18446744073709551615)",
        "k == 4",
    ] {
        let text = spec(body);
        assert!(Rule::parse(&text).is_ok(), "{text}");
        assert!(scanner(&text).is_err(), "{text}");
    }
    for body in [
        r#"r.matches_at(i, b"x") && k == i + 1"#,
        r#"s.matches_at(i, b"x") > false && k == i + 1"#,
        r#"s.matches_at(i, b"x") == 1 && k == i + 1"#,
        "k == i + 2 + r.read_u16_le(i)",
    ] {
        let text = spec(body);
        assert!(Rule::parse(&text).is_err(), "{text}");
        assert!(scanner(&text).is_err(), "{text}");
    }
}

#[test]
fn overflow_and_partial_headers_end_the_prefix() {
    for (bits, payload) in [(16, 3), (32, 17), (64, 19)] {
        let width = bits / 8;
        let text = spec(&format!("k == i + {width} + s.read_u{bits}_le(i)"));
        let model = reference(&scanner(&text).unwrap()).unwrap();
        let mut data = vec![0; width + payload];
        data[0] = payload as u8;
        let full = data.len();
        data.extend(vec![255; width]);
        for n in 0..=data.len() {
            assert_eq!(
                model.evaluate(&mut data[..n], &[]).unwrap(),
                if n < full { 0 } else { full as u64 }
            );
        }
    }
    let rule = spec("k == i + 16 + s.read_u64_le(i) + s.read_u64_le(i + 8)");
    let m = reference(&scanner(&rule).unwrap()).unwrap();
    for (a, b) in [
        (1, u64::MAX),
        (u64::MAX, 1),
        (u64::MAX, u64::MAX),
        (0, 0),
        (2, 3),
        (3, 3),
    ] {
        let mut bytes = [0; 21];
        bytes[..8].copy_from_slice(&a.to_le_bytes());
        bytes[8..16].copy_from_slice(&b.to_le_bytes());
        let span = 16 + u128::from(a) + u128::from(b);
        assert_eq!(
            m.evaluate(&mut bytes, &[]).unwrap(),
            if span > 21 { 0 } else { span as u64 }
        );
    }
}

#[test]
fn one_rule_admits_distinct_readers() {
    let mut seed = 1u64;
    for (rule, original) in [
        (JOURNAL, include_str!("../examples/journal.pel")),
        (BINARY, include_str!("../examples/records.pel")),
        (LOG, include_str!("../examples/recover.pel")),
        (
            include_str!("../examples/decimal/digit.pel"),
            include_str!("../examples/decimal.pel"),
        ),
        (
            include_str!("../examples/frames/frame.pel"),
            include_str!("../examples/frames.pel"),
        ),
    ] {
        let generated = reference(&scanner(rule).unwrap()).unwrap();
        let source = reference(original).unwrap();
        let mut data = b"DONEDATA\x03\0\0\0abcDONE".to_vec();
        for _ in 0..128 {
            for n in 0..=data.len() {
                assert_eq!(
                    source.evaluate(&mut data[..n], &[]).unwrap(),
                    generated.evaluate(&mut data[..n], &[]).unwrap()
                );
            }
            for b in &mut data {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                *b = (seed >> 56) as u8;
            }
        }
    }
}

#[test]
fn reverse_equalities_and_escaped_bytes() {
    let rule = spec(r#"i + 4 == k && true == s.matches_at(i, b"\x00\x80\\\"")"#);
    let m = reference(&scanner(&rule).unwrap()).unwrap();
    assert_eq!(m.evaluate(&mut [0, 128, b'\\', b'"', 0], &[]).unwrap(), 4);
    let rule = spec("k == i + s.read_u16_le(i)");
    let m = reference(&scanner(&rule).unwrap()).unwrap();
    for (size, expected) in [(0, 0), (1, 0), (2, 2), (3, 3), (4, 0)] {
        assert_eq!(m.evaluate(&mut [size, 0, 0], &[]).unwrap(), expected);
    }
}
