use pel_core::{
    arm::{bytes, compile, inspect, scalar, Insn},
    model::Size,
    reference,
};

const HEADER: &str = include_str!("../examples/header.pel");
const BEGIN: &str = include_str!("../examples/begin.pel");
const RECORD: &str = include_str!("../examples/record_size.pel");

#[test]
fn byte_literals_are_exact() {
    let m = reference(
        r#"fn flag(s: &[u8]) -> bool {
        return s.starts_with(b"\x00 \t\n\r\x7F\x80\xff'\"\\");
    }"#,
    )
    .unwrap();
    let mut raw = b"\0 \t\n\r\x7f\x80\xff'\"\\".to_vec();
    assert_eq!(m.evaluate(&mut raw, &[]).unwrap(), 1);
    raw[0] = 255;
    assert_eq!(m.evaluate(&mut raw, &[]).unwrap(), 0);
    for b in 0..=255 {
        let src = format!("fn x() -> u8 {{ return b'\\x{b:02x}'; }}");
        assert_eq!(reference(&src).unwrap().evaluate(&mut [], &[]).unwrap(), b);
    }
    for invalid in [
        "b''", "b'xy'", "b'\\x1'", "b'\\xgg'", "b'\\a'", "b'z", "b'é'", "b'\\'",
    ] {
        assert!(
            reference(&format!("fn x() -> usize {{ return {invalid}; }}")).is_err(),
            "{invalid}"
        );
    }
    for invalid in [
        r#""ab""#,
        r#"b"\x1""#,
        r#"b"\q""#,
        r#"b"\xzz""#,
        r#"b"é""#,
        r#"b"\""#,
    ] {
        let src = format!("fn x(s: &[u8]) -> bool {{ return s.starts_with({invalid}); }}");
        assert!(reference(&src).is_err(), "{invalid}");
    }
}

#[test]
fn complete_matches_only() {
    let header = reference(HEADER).unwrap();
    let begin = reference(BEGIN).unwrap();
    let mut data = b"pel-hol-3\nbegin\nta bool\n".to_vec();
    for n in 0..=data.len() {
        assert_eq!(
            header.evaluate(&mut data[..n], &[]).unwrap(),
            u64::from(n >= 10)
        );
        for pos in (0..=n as u64 + 1).chain([u64::MAX]) {
            let value = begin.evaluate(&mut data[..n], &[pos]).unwrap();
            assert_eq!(value, if pos == 10 && n >= 16 { 16 } else { 0 });
        }
    }
    for k in 0..16 {
        data[k] ^= 1;
        assert_eq!(header.evaluate(&mut data, &[]).unwrap(), u64::from(k >= 10));
        assert_eq!(
            begin.evaluate(&mut data, &[10]).unwrap(),
            if k < 10 { 16 } else { 0 }
        );
        data[k] ^= 1;
    }
}

#[test]
fn zero_length_and_nonzero_offsets() {
    let empty = reference(
        r#"fn ok(a: &[u8], at: usize) -> bool {
        return a.matches_at(at, b"");
    }"#,
    )
    .unwrap();
    for i in [0, 1, 2, u64::MAX] {
        assert_eq!(empty.evaluate(&mut [0], &[i]).unwrap(), u64::from(i <= 1));
    }
    let m = reference(
        r#"fn ok(a: &[u8], at: usize) -> bool {
        let ok = a.matches_at(at, b"ab");
        if !ok { return false; }
        return true;
    }"#,
    )
    .unwrap();
    for i in [0, 1, 2, u64::MAX] {
        assert_eq!(
            m.evaluate(&mut b"xab".to_vec(), &[i]).unwrap(),
            u64::from(i == 1)
        );
    }
}

#[test]
fn little_endian_slice_access() {
    for width in [2usize, 4, 8] {
        let src = format!(
            "fn read(s: &[u8], i: usize) -> usize {{ return s.read_u{}_le(i); }}",
            width * 8
        );
        let m = reference(&src).unwrap();
        let mut data: Vec<u8> = (200..=235).collect();
        for i in 0..=data.len() - width {
            let mut raw = [0; 8];
            raw[..width].copy_from_slice(&data[i..i + width]);
            assert_eq!(
                m.evaluate(&mut data, &[i as u64]).unwrap(),
                u64::from_le_bytes(raw)
            );
        }
        for i in [data.len() as u64 + 1 - width as u64, u64::MAX] {
            assert!(m.evaluate(&mut data, &[i]).is_err());
        }
        let code = compile(&m).unwrap();
        assert_eq!(code.len(), 2);
        assert_eq!(inspect(&bytes(&code)).unwrap(), code);
    }
    let constant = reference("fn all() -> usize { return 18446744073709551615; }").unwrap();
    let code = compile(&constant).unwrap();
    assert_eq!(inspect(&bytes(&code)).unwrap(), code);
    assert_eq!(
        code.iter().filter(|i| matches!(i, Insn::Movk(..))).count(),
        3
    );
}

#[test]
fn unaligned_records_are_bounded() {
    let m = reference(RECORD).unwrap();
    let mut data = [0u8; 64];
    for i in 0..8 {
        for n in [0, 1, 10, 56, u32::MAX] {
            data[i..i + 4].copy_from_slice(&n.to_le_bytes());
            let span = u64::from(n) + 4;
            for length in 0..=data.len() {
                let got = m.evaluate(&mut data[..length], &[i as u64]).unwrap();
                assert_eq!(
                    got,
                    if span + i as u64 <= length as u64 {
                        span
                    } else {
                        0
                    }
                );
            }
        }
    }
    assert_eq!(m.evaluate(&mut data, &[u64::MAX]).unwrap(), 0);
}

#[test]
fn literal_matching_keeps_a_byte_reference() {
    for len in 0..=32 {
        let pattern = "x".repeat(len);
        let src = format!(
            r#"fn ok(s: &[u8], i: usize) -> bool {{ return s.matches_at(i, b"{pattern}"); }}"#
        );
        let m = reference(&src).unwrap();
        let slow = scalar(&m).unwrap();
        let fast = compile(&m).unwrap();
        let widths = |code: &[Insn]| {
            code.iter()
                .filter_map(|i| match i {
                    Insn::Load(_, _, _, size) => Some(*size),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(widths(&slow), vec![Size::Byte; len]);
        assert_eq!(
            widths(&fast).iter().map(|size| size.bytes()).sum::<u64>(),
            len as u64
        );
        assert_eq!(inspect(&bytes(&fast)).unwrap(), fast);
        if len > 1 {
            assert!(fast.len() < slow.len());
        }
    }
}
