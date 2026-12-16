include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x5224c7827e9b0f3au64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize
    };
    for _ in 0..16384 {
        let n = 1 + next() % 257;
        let off = 1 + next() % 16;
        let bytes: Vec<u8> = (0..n + off + 1).map(|_| next() as u8).collect();
        let words: Vec<u64> = (0..n + off + 1).map(|_| next() as u64).collect();
        let a = &bytes[off..off + n];
        let b = &words[off..off + n];
        let cut = next() % n;
        let i = next() % (n - cut);
        let stack: Vec<_> = a[cut..].iter().copied().zip(b[cut..].iter().copied()).collect();
        let (x, y) = stack.into_iter().rev().nth(i).unwrap();
        unsafe {
            assert_eq!(stackread_top8(a.as_ptr(), n, cut, i), x as usize);
            assert_eq!(stackread_top64(b.as_ptr(), n, cut, i), y as usize);
        }
    }
}
