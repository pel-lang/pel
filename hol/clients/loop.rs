include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x6b61_768b_dd89_9f29usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..16384 {
        let n = draw() % 257;
        let count = n + draw() % 9;
        let start = draw() % (n + 1);
        let limit = draw();
        let value = draw() & 255;
        let mut x: [u64; 272] = std::array::from_fn(|_| draw() as u64);
        let mut y = x;
        let a: [u8; 272] = std::array::from_fn(|_| draw() as u8);
        let b: [u8; 272] = std::array::from_fn(|_| draw() as u8);
        let mut out = x;
        let mut work = a;
        let mut capped = x;
        let mut sums = x;
        let mut bytes = a;
        y[start + 1] ^= 1;
        bytes[3 + start..3 + n].fill(value as u8);
        for i in 0..n {
            capped[i + 4] = capped[i + 4].min(limit as u64);
            sums[i + 2] = a[i + 1] as u64 + b[i + 3] as u64;
        }
        unsafe {
            assert_eq!(loop_width(start, n), n - start);
            assert_eq!(
                loop_mismatch(x[1..].as_ptr(), n, y[1..].as_ptr(), count),
                start
            );
            assert_eq!(
                loop_suffix(work[3..].as_mut_ptr(), n, start, value),
                n - start
            );
            assert_eq!(work, bytes);
            assert_eq!(loop_invert(work[3..].as_mut_ptr(), n), n);
            assert_eq!(loop_cap(x[4..].as_mut_ptr(), n, limit), n);
            assert_eq!(
                loop_zip_add(
                    a[1..].as_ptr(),
                    n,
                    b[3..].as_ptr(),
                    count,
                    out[2..].as_mut_ptr(),
                    count
                ),
                n
            );
        }
        bytes[3..3 + n].iter_mut().for_each(|x| *x = !*x);
        assert_eq!(out, sums);
        assert_eq!(x, capped);
        assert_eq!(work, bytes);
    }
}
