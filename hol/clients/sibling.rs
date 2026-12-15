include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x02dd_6bf3_e8a4_0209u64;
    let mut draw = || {
        state ^= state << 7;
        state ^= state >> 9;
        state ^= state << 8;
        state as usize
    };
    let mut coverage = [[0usize; 4]; 3];
    for _ in 0..16384 {
        let k = draw() % 258;
        let m = draw() % 258;
        let n = draw() % (k + 1);
        let len = k + m + draw() % 17;
        let a = 1 + draw() % 15;
        let original: Vec<u64> = (0..a + len + 16).map(|_| draw() as u64).collect();
        let src: Vec<u64> = (0..m + 2).map(|_| draw() as u64).collect();
        let input: Vec<u8> = src.iter().map(|&x| x as u8).collect();
        for (mode, seen) in coverage.iter_mut().enumerate() {
            if mode == 2 && n == 0 {
                continue;
            }
            let mut words = original.clone();
            let mut bytes: Vec<u8> = words.iter().map(|&x| x as u8).collect();
            let mut expected = original.clone();
            let mut expected_len = n;
            if let Some(end) = n.checked_add(m).filter(|&v| v <= k) {
                expected_len = end;
                match mode {
                    0 => expected.copy_within(a..a + m, a + m + n),
                    1 => expected.copy_within(a + k..a + k + m, a + n),
                    _ => expected[a + n..a + end].copy_from_slice(&src[1..1 + m]),
                }
                seen[if m == 0 { 0 } else if end == k { 1 } else { 2 }] += 1;
            } else {
                seen[3] += 1;
            }
            let (r8, r64) = unsafe {
                let p = bytes.as_mut_ptr().add(a);
                let q = words.as_mut_ptr().add(a);
                match mode {
                    0 => (sibling_prefix8(p, len, n, k, m), sibling_prefix64(q, len, n, k, m)),
                    1 => (sibling_suffix8(p, len, n, k, m), sibling_suffix64(q, len, n, k, m)),
                    _ => (
                        sibling_on_failure8(p, k, n, input.as_ptr().add(1), m),
                        sibling_on_failure64(q, k, n, src.as_ptr().add(1), m),
                    ),
                }
            };
            if mode == 2 {
                let value = if m > k - n { original[a] } else { 0 };
                assert_eq!((r8, r64), (value as u8 as usize, value as usize));
            } else {
                assert_eq!((r8, r64), (expected_len, expected_len));
            }
            assert_eq!(words, expected);
            assert!(bytes.iter().zip(&expected).all(|(&b, &w)| b == w as u8));
        }
    }
    assert!(coverage.iter().flatten().all(|&n| n > 0));
}
