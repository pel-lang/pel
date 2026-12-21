include!(env!("PEL_BINDINGS"));

fn main() {
    let mut bytes = [121u8; 259];
    let mut words = [19u64; 259];
    let mut seed = 99848717823657usize;
    for i in 0..32768 {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        let cap = i % 257;
        let n = if i % 5 == 0 { cap } else { seed % (cap + 1) };
        let at = if i % 7 == 0 { usize::MAX } else { seed.rotate_left(30) % (cap + 1) };
        let reason = [0, usize::MAX, n, seed][i % 4];
        let x = seed & 255;
        let mut expected = bytes;
        let mut model = words;
        let a = bytes[1..].as_mut_ptr();
        let b = words[1..].as_mut_ptr();
        unsafe {
            assert_eq!(outcomes_change8(a, n, at, x), if at < n { n } else { at });
            if at < n { expected[at + 1] = x as u8; }
            assert_eq!(bytes, expected);
            let position = at.min(n);
            let value = x ^ 255;
            if position < cap { expected[position + 1] = value as u8; }
            let result = if at < n { n } else if n < cap { n + 1 } else { at };
            assert_eq!(outcomes_save8(a, cap, n, at, value), result);
            assert_eq!(bytes, expected);
            if n < cap { model[n + 1] = seed as u64; }
            assert_eq!(outcomes_offer64(b, cap, n, seed, reason), if n < cap { n + 1 } else { reason });
            assert_eq!(words, model);
        }
    }
}
