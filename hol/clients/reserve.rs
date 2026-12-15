include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0xb83a_4e1f_925a_d3b7usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut kinds = [0; 5];
    for _ in 0..16384 {
        let len = draw() % 257;
        let k = draw() % (len + 1);
        let n = draw() % (k + 1);
        let space = len.saturating_sub(k + 1);
        let m = match draw() % 8 {
            0 => usize::MAX,
            1 => 0,
            2 => k,
            3 => k + 1,
            4 => space,
            5 => space + 1,
            _ => draw() % (len + 2),
        };
        let start = draw() % 32;
        let offset = draw() % 32;
        let count = draw() % 257;
        let value = draw();
        let source: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        let input = source.map(|x| x as u8);
        let original: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        for mode in 0..4 {
            if mode >= 2 && k == len {
                continue;
            }
            let move_prefix = m > k && m <= space;
            if mode == 2 && !move_prefix {
                continue;
            }
            let mut words = original;
            let mut bytes = words.map(|x| x as u8);
            let mut expected = original;
            let region = &mut expected[offset..offset + len];
            let mut target = n;
            if mode == 0 {
                let copied = count.min(len - n);
                target += copied;
                region[n..target].copy_from_slice(&source[start..start + copied]);
            } else if mode == 1 {
                target = m.clamp(k, len);
                region[n..target].fill(value as u64);
            } else if move_prefix {
                region.copy_within(..n, k + 1);
                if mode == 2 {
                    region[k + 1 + n] = value as u64;
                    target = n + 1;
                } else {
                    target = m;
                }
            } else {
                target = k;
            }
            let (r8, r64) = unsafe {
                let b = bytes.as_mut_ptr().add(offset);
                let w = words.as_mut_ptr().add(offset);
                match mode {
                    0 => (
                        reserve_append8(b, len, n, k, input.as_ptr().add(start), count),
                        reserve_append64(w, len, n, k, source.as_ptr().add(start), count),
                    ),
                    1 => (
                        reserve_extend8(b, len, n, k, target, value & 255),
                        reserve_extend64(w, len, n, k, target, value),
                    ),
                    2 => (
                        reserve_insert8(b, len, n, k, m, value & 255),
                        reserve_insert64(w, len, n, k, m, value),
                    ),
                    _ => (
                        reserve_reserve8(b, len, n, k, m),
                        reserve_reserve64(w, len, n, k, m),
                    ),
                }
            };
            assert_eq!((r8, r64), (target, target));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|v| v as u8));
            if mode == 3 {
                kinds[match (move_prefix, m <= k, n == 0, m == usize::MAX) {
                    (true, _, false, _) => 0,
                    (true, _, true, _) => 1,
                    (false, true, _, _) => 2,
                    (false, false, _, false) => 3,
                    (false, false, _, true) => 4,
                }] += 1;
            }
        }
        assert_eq!(input, source.map(|v| v as u8));
    }
    assert!(kinds.into_iter().all(|n| n > 0));
}
