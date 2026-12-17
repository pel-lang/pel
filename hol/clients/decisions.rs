include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x8398_f861_333b_34b9usize;
    for i in 0usize..131072 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let d = seed.rotate_left(23) | 1;
        let x = [seed, d, d - 1, usize::MAX][i & 3];
        let v = seed & 511;
        let b = i & 255;
        let limit = i % 257;
        let pivot = seed % 250;
        let y = seed % 4096;
        let low = 1099511627520;
        unsafe {
            assert_eq!(decisions_index(v, limit), if v < limit { v } else { 0 });
            assert_eq!(
                decisions_index_edge(v, 257),
                if v <= 256 { v & 255 } else { 0 }
            );
            assert_eq!(decisions_within(x, d), usize::from(x >= d));
            assert_eq!(decisions_within_edge(x, d), usize::from(x >= d));
            assert_eq!(decisions_sorted(x, d - 1, d), usize::from(x >= d));
            assert_eq!(decisions_clamped(v, b), v.min(b));
            assert_eq!(decisions_equal(v, b), if v == b { b } else { 0 });
            assert_eq!(decisions_lower(v, 256 + b), v.saturating_sub(256 + b));
            assert_eq!(
                decisions_after(y, pivot),
                if y <= pivot { y + 6 } else { y >> 8 }
            );
            assert_eq!(decisions_nonzero(x, d), x / d);
            assert_eq!(decisions_bucket(b, 256 + b), b);
            assert_eq!(decisions_bump(v, limit), v + usize::from(v < limit));
            assert_eq!(decisions_different(v, b), usize::from(v != b));
            assert_eq!(decisions_region(low + b), u32::MAX as usize);
            assert_eq!(
                decisions_region_edge(low + limit),
                u32::MAX as usize + usize::from(limit == 256)
            );
            assert_eq!(decisions_fixed(18446744073634512888), !(1145 << 16));
        }
    }
    unsafe {
        assert_eq!(decisions_index_edge(256, 257), 0);
        assert_eq!(decisions_within_edge(usize::MAX, usize::MAX), 1);
    }
}
