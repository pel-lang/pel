include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x82f49ac518e3087busize;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed
    };
    let mut data = [0u8; 83];
    let mut words = [0u64; 59];
    let mut changes = 0;
    for trial in 0..65536 {
        data.fill_with(|| (next() >> 59) as u8);
        words.fill_with(|| next() as u64);
        let mut expected = data;
        let mut large = words;
        let n = next() % (data.len() + 1);
        let m = next() % (words.len() + 1);
        let start = next() % (n + 1);
        let from = next() % (m + 1);
        let key = if trial % 5 == 0 { next() } else { next() >> 59 };
        let item = if m == 0 || trial % 3 == 0 {
            next()
        } else {
            words[next() % m] as usize
        };
        let index = if trial % 4 == 0 {
            usize::MAX
        } else {
            next() % data.len()
        };
        let count = match trial % 4 {
            0 => 0,
            1 => usize::MAX,
            _ => next() % 64,
        };
        let reason = match trial % 3 {
            0 => 0,
            1 => usize::MAX,
            _ => next(),
        };
        let b = next() as u8;
        let w = next();
        unsafe {
            assert_eq!(
                rangelib_find8(data.as_ptr(), n, key),
                expected[..n]
                    .iter()
                    .position(|&v| v as usize == key)
                    .unwrap_or(n)
            );
            assert_eq!(
                rangelib_find64(words.as_ptr(), m, item),
                large[..m]
                    .iter()
                    .position(|&v| v as usize == item)
                    .unwrap_or(m)
            );
            let result = rangelib_lookup(data.as_ptr(), n, index, reason);
            assert_eq!(result.tag, usize::from(index >= n));
            assert_eq!(
                result.payload,
                expected[..n].get(index).map_or(reason, |&v| v as usize)
            );
            let sample = &large[from..from + n.min(m - from)];
            assert_eq!(
                rangelib_first(data.as_ptr(), n, words.as_ptr(), m, from, reason),
                sample.first().map_or(reason, |&v| v as usize)
            );
            let selected = &mut expected[start..start + count.min(n - start)];
            let old = selected
                .first_mut()
                .map_or(0, |v| std::mem::replace(v, b) as usize);
            assert_eq!(
                rangelib_change8(data.as_mut_ptr(), n, start, count, b as usize),
                old
            );
            let selected = &mut large[from..from + count.min(m - from)];
            let old = selected
                .first_mut()
                .map_or(0, |v| std::mem::replace(v, w as u64) as usize);
            assert_eq!(
                rangelib_change64(words.as_mut_ptr(), m, from, count, w),
                old
            );
            assert_eq!(words, large);
            assert_eq!(data, expected);
            let pos = match trial % 4 {
                0 => m,
                1 => usize::MAX,
                2 => m.saturating_sub(1),
                _ => index,
            };
            let peek = rangelib_peek(words.as_ptr(), m, pos);
            assert_eq!(peek.tag, usize::from(pos >= m));
            let error = if pos == m { 2 } else { 1 };
            assert_eq!(
                peek.payload,
                large[..m].get(pos).map_or(error, |&v| v as usize)
            );
            assert_eq!(words, large);
            assert_eq!(
                rangelib_store(words.as_mut_ptr(), m, pos, !w),
                usize::from(pos >= m)
            );
            if let Some(slot) = large[..m].get_mut(pos) {
                *slot = !w as u64;
            }
            assert_eq!(words, large);
            let boundary = expected[start..n]
                .iter()
                .position(|&v| v as usize == key)
                .unwrap_or(n - start);
            if boundary < n - start {
                expected[start + boundary] = b;
                changes += 1;
            }
            assert_eq!(
                rangelib_replace(data.as_mut_ptr(), n, start, key, b as usize),
                boundary
            );
            assert_eq!(data, expected);
        }
    }
    assert!(changes > 10000);
}
