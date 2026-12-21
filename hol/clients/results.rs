include!(env!("PEL_BINDINGS"));

fn main() {
    let mut bytes = [121u8; 131];
    let mut words = [13u64; 131];
    let mut seed = 0x090a0b0c0d0e0f10usize;
    let mut out = [21u64, 0, 23];
    let slot = out[1..].as_mut_ptr();
    for i in 0usize..65536 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let n = seed % 130;
        let index = i % 129 + 1;
        bytes[index] = (seed >> 7) as u8;
        words[index] = (seed.rotate_left(7)) as u64;
        let src = [usize::MAX, n, seed.rotate_left(31) % (n + 1), 0][i % 4];
        let dst = [
            usize::MAX,
            n,
            seed.rotate_left(19) % (n + 1),
            n.saturating_sub(1),
        ][i / 4 % 4];
        let from = [0, usize::MAX, seed, 1][i / 16 % 4];
        let to = [1, 0, seed.rotate_right(7), usize::MAX][i / 64 % 4];
        let mut a = bytes;
        let mut b = words;
        let x = a[1..1 + n].get(src).map_or(from as u64, |&v| v as u64);
        let y = b[1..1 + n].get(src).copied().unwrap_or(to as u64);
        unsafe {
            assert_eq!(
                results_fetch8(bytes[1..].as_ptr(), n, src, from, slot, 1),
                usize::from(src < n)
            );
            assert_eq!(out, [21, x, 23]);
            assert_eq!(
                results_fetch64(words[1..].as_ptr(), n, src, to, slot, 1),
                usize::from(src < n)
            );
            assert_eq!(out, [21, y, 23]);
        }
        let count = i / 256 % 17;
        let mut tags = [21u64; 19];
        tags[1] = [128, u64::MAX - 1, u64::MAX, 1][i / 4096 % 4];
        for (j, tag) in tags[2..2 + count].iter_mut().enumerate() {
            *tag = ((seed >> j) & 1) as u64;
        }
        let mut expected = tags;
        for (word, v) in [(false, x), (true, y)] {
            let valid = expected[1] != u64::MAX && expected[2..2 + count].contains(&0);
            expected[1] += u64::from(valid);
            let got = unsafe {
                if word {
                    results_lease64(
                        tags[1..].as_mut_ptr(),
                        count + 1,
                        words[1..].as_ptr(),
                        n,
                        src,
                        to,
                        slot,
                        1,
                    )
                } else {
                    results_lease8(
                        tags[1..].as_mut_ptr(),
                        count + 1,
                        bytes[1..].as_ptr(),
                        n,
                        src,
                        from,
                        slot,
                        1,
                    )
                }
            };
            assert_eq!(got, usize::from(valid && src < n));
            assert_eq!(out, [21, if valid { v } else { u64::MAX }, 23]);
            assert_eq!(tags, expected);
        }
        let ok = usize::from(src < n && dst < n);
        let (old8, old64) = if src >= n {
            (from as u64, from as u64)
        } else if dst >= n {
            (to as u64, to as u64)
        } else {
            let old = (a[dst + 1] as u64, b[dst + 1]);
            a[dst + 1] = a[src + 1];
            b[dst + 1] = b[src + 1];
            old
        };
        unsafe {
            assert_eq!(
                results_replace8(bytes[1..].as_mut_ptr(), n, src, dst, from, to, slot, 1),
                ok
            );
            assert_eq!(out, [21, old8, 23]);
            assert_eq!(
                results_replace64(words[1..].as_mut_ptr(), n, src, dst, from, to, slot, 1),
                ok
            );
            assert_eq!(out, [21, old64, 23]);
        }
        assert_eq!(a, bytes);
        assert_eq!(b, words);
    }
}
