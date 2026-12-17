include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0xc48dd309473ef537usize;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..32768 {
        let n = next() % 513;
        let start = next() % 32;
        let offset = next() % 32;
        let size = n + next() % 32;
        let cap = next() as u8;
        let data: [u8; 544] = std::array::from_fn(|_| next() as u8);
        let before: [u8; 576] = std::array::from_fn(|_| next() as u8);
        let expected = data;
        for op in 0..4 {
            let mut out = before;
            let src = data[start..].as_ptr();
            let dst = out[offset..].as_mut_ptr();
            let r = unsafe {
                match op {
                    0 => remap_upper(src, n, dst, size),
                    1 => remap_scale(src, n, dst, size),
                    2 => remap_mark(src, n, dst, size),
                    _ => remap_clip(src, n, dst, size, cap as usize),
                }
            };
            assert_eq!(n, r);
            assert_eq!(data, expected);
            assert_eq!(out[..offset], before[..offset]);
            assert_eq!(out[offset + n..], before[offset + n..]);
            for (&a, &b) in expected[start..start + n].iter().zip(&out[offset..]) {
                let value = match op {
                    0 => a.to_ascii_uppercase(),
                    1 if (5..=62).contains(&a) => a + 40,
                    2 if a == 0 => u8::MAX,
                    3 => a.min(cap),
                    _ => a,
                };
                assert_eq!(b, value);
            }
        }
    }
}
