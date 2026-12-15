include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x7a64_127e_4ef8_d9c3usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut kinds = [0usize; 6];
    for _ in 0..16384 {
        let cap = draw() % 257;
        let n = draw() % (cap + 1);
        let k = n + draw() % (cap - n + 1);
        let cut = draw() % (n + 1);
        let len = draw() % 257;
        let start = match draw() % 6 {
            0 => usize::MAX,
            1 => len,
            _ => draw() % (len + 2),
        };
        let count = match draw() % 8 {
            0 => usize::MAX,
            1 => 0,
            2 => cap - n,
            3 => len.saturating_sub(start),
            _ => draw() % 257,
        };
        let a = draw() % 32;
        let b = draw() % 32;
        let original: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        let data: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        let words_in = data;
        let bytes_in = data.map(|x| x as u8);
        for mode in 0..6 {
            let mut words = original;
            let mut bytes = original.map(|x| x as u8);
            let mut expected = original;
            let at = if mode == 5 { cut } else { n };
            let src = &data[b..b + len];
            let part = if mode == 2 || mode == 3 {
                start.checked_add(count).and_then(|end| src.get(start..end))
            } else {
                Some(src)
            };
            let mut target = n;
            if let Some(s) = part.filter(|s| s.len() <= cap - at) {
                target = at + s.len();
                expected[a + at..a + target].copy_from_slice(s);
                kinds[if s.is_empty() {
                    0
                } else if target == cap {
                    1
                } else {
                    2
                }] += 1;
            } else {
                kinds[if part.is_none() { 3 } else { 4 }] += 1;
            }
            if mode == 4 && target > k {
                kinds[5] += 1;
            }
            let (r8, r64) = unsafe {
                let p = bytes.as_mut_ptr().add(a);
                let q = words.as_mut_ptr().add(a);
                let x = bytes_in.as_ptr().add(b);
                let y = words_in.as_ptr().add(b);
                match mode {
                    0 => (
                        batch_join8(p, cap, n, x, len),
                        batch_join64(q, cap, n, y, len),
                    ),
                    1 => (
                        batch_push_all8(p, cap, n, x, len),
                        batch_push_all64(q, cap, n, y, len),
                    ),
                    2 => (
                        batch_gather8(p, cap, n, x, len, start, count),
                        batch_gather64(q, cap, n, y, len, start, count),
                    ),
                    3 => (
                        batch_window8(p, cap, n, x, len, start, count),
                        batch_window64(q, cap, n, y, len, start, count),
                    ),
                    4 => (
                        batch_grow_batch8(p, cap, n, x, len, k),
                        batch_grow_batch64(q, cap, n, y, len, k),
                    ),
                    5 => (
                        batch_replace_tail8(p, cap, n, x, len, cut),
                        batch_replace_tail64(q, cap, n, y, len, cut),
                    ),
                    _ => unreachable!(),
                }
            };
            assert_eq!((r8, r64), (target, target));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|x| x as u8));
            assert_eq!(words_in, data);
            assert_eq!(bytes_in, data.map(|x| x as u8));
        }
    }
    assert!(kinds.iter().all(|n| *n > 0));
}
