include!(env!("PEL_BINDINGS"));

fn main() {
    let mut data = [0u8; 259];
    let mut words = [0u64; 259];
    let mut seed = 88172645463325252usize;
    for i in 0..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let len = i % 257;
        let at = seed % (len + 1);
        let n = seed.rotate_right(21) % (len - at + 1);
        let a = unsafe { data.as_mut_ptr().add(1) };
        let b = unsafe { words.as_mut_ptr().add(1) };
        unsafe {
            assert_eq!(views_length(a, len, at, n), n);
            if n == 0 { continue; }
            assert_eq!(views_extract(a, len, at, n), data[at + n] as usize);
            assert_eq!(views_limit(a, len, a.add(at), n), data[n] as usize);
            let mut expected = data;
            assert_eq!(views_patch(a, len, at, n, seed), expected[at + 1] as usize);
            expected[at + 1] = seed as u8;
            assert_eq!(data, expected);
            let mut wanted = words;
            assert_eq!(views_replace(b, len, at, seed), wanted[at + 1] as usize);
            wanted[at + 1] = seed as u64;
            assert_eq!(words, wanted);
            if n >= 2 {
                let v = seed.rotate_left(9);
                assert_eq!(views_put16(a, len, at, v), at + 2);
                expected[at + 1..at + 3].copy_from_slice(&(v as u16).to_le_bytes());
                assert_eq!(data, expected);
            }
        }
    }
}
