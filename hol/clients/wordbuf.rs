include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x7abbcfb8b98620c3usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for trial in 0..65536 {
        let n = next() % 513;
        let m = next() % 513;
        let lo = 1 + next() % 16;
        let base = 1 + next() % 16;
        let take = n.min(m);
        let input: [u64; 544] = std::array::from_fn(|_| next() as u64);
        let bytes: [u8; 544] = std::array::from_fn(|_| next() as u8);
        let unchanged = (input, bytes);
        let src = &input[base..base + m];
        let mut actual: [u64; 544] = std::array::from_fn(|_| next() as u64);
        let mut expected = actual;
        let i = match trial % 8 {
            0 => usize::MAX,
            1 => n,
            2 => 0,
            3 => 1,
            4 => n.saturating_sub(1),
            _ => next() % (n + 1),
        };
        let j = match trial % 5 {
            0 => usize::MAX,
            1 => i,
            2 => n,
            _ => next() % (n + 1),
        };
        let value = match trial % 7 {
            0 => 0,
            1 => usize::MAX,
            2 => 1 << 63,
            _ => next(),
        };
        let stop = if take > 0 && trial % 2 == 0 {
            src[next() % take] as usize
        } else {
            next()
        };
        unsafe {
            let previous = expected[lo..lo + n]
                .get_mut(i)
                .map(|e| std::mem::replace(e, value as u64) as usize)
                .unwrap_or(value);
            assert_eq!(
                wordbuf_exchange(actual[lo..].as_mut_ptr(), n, i, value),
                previous
            );
            assert_eq!(actual, expected);
            let swap = i < n && j < n;
            if swap {
                expected[lo..lo + n].swap(i, j);
            }
            assert_eq!(
                wordbuf_swap(actual[lo..].as_mut_ptr(), n, i, j),
                swap as usize
            );
            assert_eq!(actual, expected);
            expected[lo..lo + n].reverse();
            assert_eq!(wordbuf_reverse(actual[lo..].as_mut_ptr(), n), n);
            assert_eq!(actual, expected);
            expected[lo..lo + n].copy_within(i.min(n).., 0);
            assert_eq!(
                wordbuf_drop_prefix(actual[lo..].as_mut_ptr(), n, i),
                n.saturating_sub(i)
            );
            assert_eq!(actual, expected);
            expected[lo..lo + n].fill(value as u64);
            assert_eq!(wordbuf_fill(actual[lo..].as_mut_ptr(), n, value), n);
            assert_eq!(actual, expected);
            let pos = src[..take]
                .iter()
                .position(|&v| v as usize == stop)
                .unwrap_or(take);
            expected[lo..lo + pos].copy_from_slice(&src[..pos]);
            assert_eq!(
                wordbuf_copy_until(src.as_ptr(), take, actual[lo..].as_mut_ptr(), n, stop),
                pos
            );
            assert_eq!(actual, expected);
            for k in 0..take {
                expected[lo + k] = u64::from(bytes[base + k]);
            }
            assert_eq!(
                wordbuf_widen(bytes[base..].as_ptr(), take, actual[lo..].as_mut_ptr(), n),
                take
            );
            assert_eq!(actual, expected);
            expected[lo..lo + take].copy_from_slice(&src[..take]);
            assert_eq!(
                wordbuf_copy_prefix(src.as_ptr(), m, actual[lo..].as_mut_ptr(), n),
                take
            );
            assert_eq!(actual, expected);
            assert_eq!((input, bytes), unchanged);
        }
    }
}
