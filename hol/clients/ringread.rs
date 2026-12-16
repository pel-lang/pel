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
        let cut = next() % (n + 1);
        let i = next() % n;
        let mut queue: std::collections::VecDeque<_> = a.iter().copied().zip(b.iter().copied()).collect();
        queue.rotate_left(cut);
        let (x, y) = queue[i];
        unsafe {
            assert_eq!(ringread_slot8(a.as_ptr(), n, cut, i), x as usize);
            assert_eq!(ringread_slot64(b.as_ptr(), n, cut, i), y as usize);
        }
    }
}
