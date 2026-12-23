use pel_core::{
    arm::{bytes, compile, inspect, scalar, Insn},
    model::Size,
    reference,
};

const ENCODE: &str = include_str!("../examples/encode_record.pel");
const PATCH: &str = include_str!("../examples/patch_field.pel");

#[test]
fn unaligned_writes_check_the_whole_field_before_changing_memory() {
    for (bits, width) in [(16, Size::Half), (32, Size::Word), (64, Size::Double)] {
        let src = format!(
            "fn put(a: &mut [u8], i: usize, v: usize) -> usize {{
                a.write_u{bits}_le(i, v);
                return a.read_u{bits}_le(i);
            }}"
        );
        let m = reference(&src).unwrap();
        let n = width.bytes() as usize;
        for len in 0..=17 {
            for at in (0..=18).chain([u64::MAX]) {
                for v in [0, 1, 65535, 65536, u32::MAX as u64, 1 << 32, u64::MAX] {
                    let mut memory = [0x5A; 17];
                    let mut expected = memory;
                    let reply = m.evaluate(&mut memory[..len], &[at, v]);
                    if (at as usize).checked_add(n).is_some_and(|end| end <= len)
                        && u128::from(v) < width.limit()
                    {
                        let start = at as usize;
                        expected[start..start + n].copy_from_slice(&v.to_le_bytes()[..n]);
                        assert_eq!(reply, Ok(v));
                    } else {
                        assert!(reply.is_err());
                    }
                    assert_eq!(memory, expected);
                }
            }
        }
        let code = compile(&m).unwrap();
        assert_eq!(inspect(&bytes(&code)).unwrap(), code);
        assert!(
            matches!(&code[..], [Insn::Store(_,_,_,sz), Insn::Mov(..), Insn::Ret] if *sz == width)
        );
    }
}

#[test]
fn reads_observe_their_own_memory_version() {
    let m = reference(
        "fn edit(buf: &mut [u8], i: usize, value: usize, b: u8) -> usize
        requires i < buf.len(), buf.len() >= 8
        ensures buf[i] == b
    {
        let before = buf.read_u16_le(0);
        buf.write_u64_le(0, value);
        let code = buf.read_u16_le(1);
        buf[i] = b;
        return before + code + buf.read_u16_le(2);
    }",
    )
    .unwrap();
    let word = 0xF120_1020_3040_5060u64;
    for i in 0..10 {
        let mut page = *b"abcdefghij";
        let mut expected = page;
        let mut sum = u16::from_le_bytes([page[0], page[1]]) as u64;
        expected[..8].copy_from_slice(&word.to_le_bytes());
        sum += u16::from_le_bytes([expected[1], expected[2]]) as u64;
        expected[i] = 0xAB;
        sum += u16::from_le_bytes([expected[2], expected[3]]) as u64;
        assert_eq!(m.evaluate(&mut page, &[i as u64, word, 0xAB]), Ok(sum));
        assert_eq!(page, expected);
    }
    let code = compile(&m).unwrap();
    let access = code
        .iter()
        .filter_map(|op| match op {
            Insn::Load(_, _, _, size) => Some((false, *size)),
            Insn::Store(_, _, _, size) => Some((true, *size)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        access,
        [
            (false, Size::Half),
            (true, Size::Double),
            (false, Size::Half),
            (true, Size::Byte),
            (false, Size::Half)
        ]
    );
}

#[test]
fn patch_preserves_neighbors_and_returns_the_updated_word() {
    let m = reference(PATCH).unwrap();
    for at in 0..=12 {
        let mut bytes = *b"0123456789abcdef";
        let mut expected = bytes;
        expected[at + 1..at + 3].copy_from_slice(&[0xcd, 0xab]);
        let word = u32::from_le_bytes(expected[at..at + 4].try_into().unwrap());
        assert_eq!(
            m.evaluate(&mut bytes, &[at as u64, 0xabcd]),
            Ok(word as u64)
        );
        assert_eq!(bytes, expected);
    }
    assert!(reference(&PATCH.replace("&mut ", "&")).is_err());
    assert!(reference(&PATCH.replace("write_u16_le", "write_u24_le")).is_err());
    assert!(reference(&PATCH.replace("at + 1, v", "at + 1, true")).is_err());
}

#[test]
fn records_use_disjoint_ranges_and_copy_the_exact_length() {
    let m = reference(ENCODE).unwrap();
    let fast = compile(&m).unwrap();
    let slow = scalar(&m).unwrap();
    assert!(fast.iter().any(|op| matches!(op, Insn::StorePair(..))));
    assert!(!slow.iter().any(|op| matches!(op, Insn::StorePair(..))));
    for code in [fast, slow] {
        assert_eq!(inspect(&bytes(&code)).unwrap(), code);
    }
    for n in 0..=96 {
        let mut memory: [u8; 211] = std::array::from_fn(|j| (13 * j) as u8);
        let mut expected = memory;
        expected[3..7].copy_from_slice(&(n as u32).to_le_bytes());
        expected.copy_within(110..110 + n, 7);
        assert_eq!(
            m.evaluate_in(&mut memory, &[3..109, 110..110 + n], &[]),
            Ok((n + 4) as u64)
        );
        assert_eq!(memory, expected);
    }
    assert!(m.evaluate_in(&mut [0; 20], &[0..10, 9..12], &[]).is_err());
    assert!(m.evaluate_in(&mut [0; 20], &[0..10, 10..17], &[]).is_err());
}

#[test]
fn store_encodings_match_aarch64_register_offsets() {
    for (size, word) in [
        (Size::Byte, 0x38226801),
        (Size::Half, 0x78226801),
        (Size::Word, 0xb8226801),
        (Size::Double, 0xf8226801),
    ] {
        let inst = Insn::Store(1, 0, 2, size);
        assert_eq!(inst.encode(), word);
        assert_eq!(inspect(&word.to_le_bytes()).unwrap(), [inst]);
    }
}

#[test]
fn a_record_guard_leaves_short_outputs_untouched() {
    let m = reference(include_str!("../examples/try_encode.pel")).unwrap();
    let packed = compile(&m).unwrap();
    let plain = scalar(&m).unwrap();
    assert!(packed.iter().any(|op| matches!(op, Insn::StorePair(..))));
    assert!(!plain.iter().any(|op| matches!(op, Insn::StorePair(..))));
    for n in 0..=65 {
        for capacity in 0..=72 {
            let mut memory: [u8; 160] = std::array::from_fn(|j| (13 * j + 91) as u8);
            let mut expected = memory;
            let size = if capacity >= n + 4 {
                expected[1..5].copy_from_slice(&(n as u32).to_le_bytes());
                expected.copy_within(81..81 + n, 5);
                (n + 4) as u64
            } else {
                0
            };
            assert_eq!(
                m.evaluate_in(&mut memory, &[1..1 + capacity, 81..81 + n], &[]),
                Ok(size)
            );
            assert_eq!(memory, expected);
        }
    }
}

#[test]
fn a_byte_string_is_written_in_order_and_only_where_it_fits() {
    let src = r#"
        const TAG: usize = b"DATA";
        fn put(a: &mut [u8], at: usize) -> usize {
            a.write(at, b"-ERR what\r\n");
            return TAG;
        }"#;
    let m = reference(src).unwrap();
    for len in 0..=17 {
        for at in 0..=18 {
            let mut memory = [0x5A; 17];
            let reply = m.evaluate(&mut memory[..len], &[at as u64]);
            if at + 11 <= len {
                let mut expected = [0x5A; 17];
                expected[at..at + 11].copy_from_slice(b"-ERR what\r\n");
                assert_eq!(reply, Ok(u64::from(u32::from_le_bytes(*b"DATA"))));
                assert_eq!(memory, expected);
            } else {
                assert!(reply.is_err());
            }
        }
    }
    for wrong in [
        "const TAG: usize = b\"123456789\"; fn f(n: usize) -> usize { return n; }",
        "fn f(a: &mut [u8]) -> usize { a.write(0, 7); return 0; }",
    ] {
        assert!(reference(wrong).is_err());
    }
}
