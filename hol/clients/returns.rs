include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 7956549267545280451usize;
    for i in 0usize..131072 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let y = seed.rotate_left(23) ^ i;
        unsafe {
            assert_eq!(returns_reduce(seed), seed % 256);
            assert_eq!(returns_narrow(seed), seed % 256);
            assert_eq!(returns_bucket(y), 0);
            assert_eq!(returns_pair(seed, y), seed % 256 + y % 256);
        }
    }
}
