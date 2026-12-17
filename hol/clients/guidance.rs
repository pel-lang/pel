include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 7956549267545280451usize;
    for i in 0usize..131072 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let x = seed;
        let y = seed.rotate_left(23);
        let d = (y & !1023) | 1024;
        let flag = if i % 2 == 0 { 0 } else { x | 1 };
        let mid = (x % d).max(i % d);
        let lower = (x % d).min(i % d);
        unsafe {
            assert_eq!(guidance_split(i % 256), i % 256);
            assert_eq!(guidance_quotient(x % 1024, d), x % 1024 / d);
            assert_eq!(guidance_bucket(512 + i % 256), 2);
            assert_eq!(guidance_ordered(lower, mid, d), lower / d);
            assert_eq!(guidance_stride(x % 204, y % 32), (x % 204 * 5 + 7) % 1024 + y % 32);
            assert_eq!(guidance_offset(4 + i % 64, x % 4096), x % 4096 + i % 64);
            assert_eq!(guidance_select(x % 32, y % 32, flag), (if flag == 0 { y } else { x }) % 32);
            assert_eq!(guidance_edge(y % 257), y % 257 % 256);
            assert_eq!(guidance_narrow(x), x % 256);
        }
    }
}
