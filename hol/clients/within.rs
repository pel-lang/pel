include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x6ed3_e12c_8f91_458busize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut outcomes = [[0usize; 3]; 5];
    for _ in 0..16384 {
        let cap = draw() % 512;
        let n = draw() % (cap + 1);
        let limit = n + draw() % (cap - n + 1);
        let cut = draw() % (n + 1);
        let start = match draw() % 8 {
            0 => usize::MAX,
            1 => n,
            2 => cut,
            3 => 0,
            _ => draw() % (n + 2),
        };
        let count = match draw() % 10 {
            0 => usize::MAX,
            1 => usize::MAX - 1,
            2 => 0,
            3 => 1,
            4 => cap - n,
            5 => cut.saturating_sub(start),
            6 => n.saturating_sub(start),
            _ => draw() % (cap + 1),
        };
        let base = 1 + draw() % 31;
        let original: [u64; 544] = std::array::from_fn(|_| draw() as u64);
        for (mode, hits) in outcomes.iter_mut().enumerate() {
            let mut words = original;
            let mut bytes = original.map(|x| x as u8);
            let mut expected = original;
            let at = if mode == 3 { cut } else { n };
            let (from, take) = if mode == 4 { (0, n) } else { (start, count) };
            let source = from.checked_add(take)
                .and_then(|end| original[base..base + at].get(from..end));
            let target = if let Some(part) = source.filter(|s| s.len() <= cap - at) {
                hits[usize::from(!part.is_empty())] += 1;
                expected[base + at..base + at + take].copy_from_slice(part);
                at + take
            } else {
                hits[2] += 1;
                n
            };
            let got = unsafe {
                let p = bytes.as_mut_ptr().add(base);
                let q = words.as_mut_ptr().add(base);
                match mode {
                    0 => (
                        within_extend_range8(p, cap, n, start, count),
                        within_extend_range64(q, cap, n, start, count),
                    ),
                    1 => (
                        within_copy_range8(p, cap, n, start, count),
                        within_copy_range64(q, cap, n, start, count),
                    ),
                    2 => (
                        within_grow_range8(p, cap, n, start, count, limit),
                        within_grow_range64(q, cap, n, start, count, limit),
                    ),
                    3 => (
                        within_replace_range8(p, cap, n, start, count, cut),
                        within_replace_range64(q, cap, n, start, count, cut),
                    ),
                    4 => (
                        within_repeat_prefix8(p, cap, n),
                        within_repeat_prefix64(q, cap, n),
                    ),
                    _ => unreachable!(),
                }
            };
            assert_eq!(got, (target, target));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|x| x as u8));
        }
    }
    assert!(outcomes.iter().flatten().all(|&n| n > 0));
}
