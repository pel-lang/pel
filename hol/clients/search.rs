include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x452821e638d01377usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for trial in 0..65536 {
        let n = next() % 257;
        let off = 1 + next() % 16;
        let bytes: [u8; 288] = std::array::from_fn(|_| next() as u8);
        let mut words: [u64; 288] = std::array::from_fn(|_| next() as u64);
        words[off] = if trial % 11 == 0 {
            65535
        } else {
            words[off] & 65535
        };
        let saved = (bytes, words);
        let w = &words[off..off + n];
        let b = &bytes[off..off + n];
        let i = match trial % 8 {
            0 => usize::MAX,
            1 => n,
            2 => 0,
            _ => next() % (n + 2),
        };
        let missing = next();
        let value = w.get(i).map(|v| *v as usize).unwrap_or(missing);
        let byte = b.get(i).map(|v| *v as usize).unwrap_or(missing);
        unsafe {
            assert_eq!(search_read_word(w.as_ptr(), n, i, missing), value);
            assert_eq!(search_read_byte(b.as_ptr(), n, i, missing), byte);
            assert_eq!(
                search_find_word(w.as_ptr(), n, value),
                w.iter().position(|v| *v as usize == value).unwrap_or(n)
            );
            assert_eq!(
                search_find_byte(b.as_ptr(), n, byte),
                b.iter().position(|v| *v as usize == byte).unwrap_or(n)
            );
            if n > 0 {
                assert_eq!(
                    search_head_sum(b.as_ptr(), n, w.as_ptr(), n),
                    b[0] as usize + w[0] as usize
                );
            }
        }
        assert_eq!((bytes, words), saved);
    }
}
