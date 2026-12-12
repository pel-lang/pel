include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x243f6a8885a308d3usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for i in 0..65536 {
        let cap = next() % 257;
        let start = 1 + next() % 16;
        let n = match i % 8 {
            0 => usize::MAX,
            1 => cap,
            2 => 0,
            3 => next(),
            _ => next() % 257,
        };
        let m = match (i / 8) % 8 {
            0 => usize::MAX,
            1 => cap.saturating_sub(n),
            2 => 0,
            3 => usize::MAX - n,
            _ => next() % 257,
        };
        let take = next() % 257;
        let value = next();
        let input: [u8; 256] = std::array::from_fn(|_| next() as u8);
        let saved = input;
        let mut bytes: [u8; 288] = std::array::from_fn(|_| next() as u8);
        let mut words: [u64; 288] = std::array::from_fn(|_| next() as u64);
        let mut fresh = bytes;
        let mut expected = words;
        let filled = if n <= cap { n } else { 0 };
        let copied = if take <= cap { take } else { 0 };
        let fits = n.checked_add(m).is_some_and(|size| size <= cap);
        unsafe {
            fresh[start..start + copied].copy_from_slice(&input[..copied]);
            assert_eq!(
                scratch_copy_into(input.as_ptr(), take, bytes[start..].as_mut_ptr(), cap),
                copied
            );
            assert_eq!(input, saved);
            assert_eq!(bytes, fresh);
            expected[start..start + filled].fill(value as u64);
            assert_eq!(
                scratch_fill(words[start..].as_mut_ptr(), cap, n, value),
                filled
            );
            assert_eq!(words, expected);
            if fits && n > 0 {
                expected[start] = 5;
            }
            if fits && m > 0 {
                expected[start + n] = 6;
            }
            assert_eq!(
                scratch_mark_pair(words[start..].as_mut_ptr(), cap, n, m),
                usize::from(fits)
            );
            assert_eq!(words, expected);
            if filled > 0 {
                fresh[start] = 4;
            }
            assert_eq!(
                scratch_reuse(bytes[start..].as_mut_ptr(), cap, n),
                if filled > 0 { 4 } else { 0 }
            );
            assert_eq!(bytes, fresh);
        }
    }
}
