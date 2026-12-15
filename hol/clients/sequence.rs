include!(env!("PEL_BINDINGS"));

fn prefix<T: PartialEq>(values: &[T], item: T) -> usize {
    values.iter().rposition(|x| x != &item).map_or(0, |i| i + 1)
}

fn main() {
    let mut seed = 0x16c4_a339_0c14_a30busize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..16384 {
        let len = draw() % 257;
        let cap = draw() % (len + 1);
        let n = draw() % (cap + 1);
        let offset = draw() % 32;
        let value = draw();
        let m = match draw() % 6 {
            0 => usize::MAX,
            1 => n,
            2 => n + 1,
            3 => cap,
            _ => draw() % (n + 1),
        };
        let count = draw() % 257;
        let start = draw() % 32;
        let source: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        let src = source.map(|x| x as u8);
        let chunk = &source[start..start + count];
        let input = &src[start..start + count];
        let mut original: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        let keep = draw() % (n + 1);
        original[offset + keep..offset + n].fill(value as u64);
        if keep != 0 && draw() % 2 == 1 {
            original[offset + keep - 1] = (value ^ 256) as u64;
        }
        for mode in 0..4 {
            let mut words = original;
            let mut bytes = original.map(|x| x as u8);
            let w = words[offset..offset + len].as_mut_ptr();
            let b = bytes[offset..offset + len].as_mut_ptr();
            let mut desired = Vec::from(&original[offset..offset + n]);
            let (a, c) = unsafe {
                match mode {
                    0 => {
                        desired.extend(chunk.iter().take(cap - n));
                        (
                            sequence_append8(b, len, n, cap, input.as_ptr(), count),
                            sequence_append64(w, len, n, cap, chunk.as_ptr(), count),
                        )
                    }
                    1 => {
                        desired.resize(cap, value as u64);
                        (
                            sequence_fill8(b, len, n, cap, value & 255),
                            sequence_fill64(w, len, n, cap, value),
                        )
                    }
                    2 => {
                        if m <= n {
                            desired.truncate(m);
                            if desired.len() < cap {
                                desired.push(value as u64);
                            }
                        }
                        (
                            sequence_replace8(b, len, n, cap, m, value & 255),
                            sequence_replace64(w, len, n, cap, m, value),
                        )
                    }
                    _ => (
                        sequence_strip8(b, len, n, value & 255),
                        sequence_strip64(w, len, n, value),
                    ),
                }
            };
            let mut expected = original;
            if mode == 3 {
                let slice = &original[offset..offset + n];
                let narrow = original.map(|x| x as u8);
                assert_eq!(a, prefix(&narrow[offset..offset + n], value as u8));
                assert_eq!(c, prefix(slice, value as u64));
            } else {
                assert_eq!((a, c), (desired.len(), desired.len()));
                expected[offset..offset + desired.len()].copy_from_slice(&desired);
            }
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|x| x as u8));
        }
        assert_eq!(src, source.map(|x| x as u8));
    }
}
