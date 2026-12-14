include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0xbeb4521b67363b84usize;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut bytes = [0u8; 272];
    let mut words = [0u64; 272];
    let mut out = [9u8; 272];
    for step in 0..65536 {
        let lo = next();
        let hi = next();
        let x = next();
        let limit = 1usize << 40;
        let y = if step % 2 == 0 { hi % limit } else { hi };
        let value = if step % 3 == 0 { lo % limit } else { lo };
        let a = lo >> 33;
        let b = hi >> 32;
        let c = x >> 1;
        let n = next() % 257;
        let off = next() % 8;
        for i in 0..272 {
            bytes[i] = next() as u8;
            words[i] = next() as u64;
            out[i] = (i ^ step) as u8;
        }
        let data = &bytes[off..off + n];
        let xs = &words[off..off + n];
        let needle = x % 270;
        let high = y % 270;
        let bound = if step % 7 == 0 { usize::MAX } else { y };
        let mut expected = out;
        for (i, &item) in data.iter().enumerate() {
            expected[i + 2] = u8::from((needle..high).contains(&(item as usize)));
        }
        unsafe {
            assert_eq!(
                branch_clip(x, lo.min(hi), lo.max(hi)),
                x.clamp(lo.min(hi), lo.max(hi))
            );
            assert_eq!(
                branch_band(value, y),
                usize::from(value >= limit) + usize::from(y >= limit)
            );
            assert_eq!(branch_affine(a, b, c), a * b + c);
            assert_eq!(
                branch_before(data.as_ptr(), n, needle),
                data.iter().position(|&v| v as usize == needle).unwrap_or(n)
            );
            assert_eq!(
                branch_first_gap(xs.as_ptr(), n, bound),
                xs.iter().position(|&v| v as usize > bound).unwrap_or(n)
            );
            assert_eq!(
                branch_mask(data.as_ptr(), n, out[2..].as_mut_ptr(), n + 4, needle, high),
                n
            );
        }
        assert_eq!(expected, out);
    }
}
