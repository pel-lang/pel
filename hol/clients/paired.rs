include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x49212d6fbcdc87d5usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for trial in 0..32768 {
        let n = next() % 129;
        let m = next() % 129;
        let k = n.min(m);
        let lo = 1 + next() % 16;
        let hi = 160 + next() % 16;
        let len = next() % (k + 1);
        let data: [u8; 288] = std::array::from_fn(|_| next() as u8);
        let original = data;
        let mut out: [u8; 320] = std::array::from_fn(|_| next() as u8);
        let mut values: [u64; 320] = std::array::from_fn(|_| next() as u64);
        let mut bytes = out;
        let mut words = values;
        let index = match trial % 7 {
            0 => usize::MAX,
            1 => n,
            2 => m,
            3 => k.saturating_sub(1),
            _ => next() % 129,
        };
        let value = match trial % 4 {
            0 => 0,
            1 => usize::MAX,
            _ => next(),
        };
        let ok = usize::from(index < k);
        unsafe {
            let words_ptr = values.as_mut_ptr();
            let bytes_ptr = out.as_mut_ptr();
            let x = words_ptr.add(lo);
            let y = words_ptr.add(hi);
            let a = bytes_ptr.add(lo);
            let b = bytes_ptr.add(hi);
            let s = data.as_ptr().add(lo);
            if index < k {
                words[lo + index] = value as u64;
                bytes[hi + index] = 1;
            }
            assert_eq!(paired_put(x, n, b, m, index, value), ok);
            assert_eq!((&values, &out), (&words, &bytes));
            if index < k {
                words[lo + index] = 0;
                bytes[hi + index] = 0;
            }
            assert_eq!(paired_erase(x, n, b, m, index), ok);
            assert_eq!((&values, &out), (&words, &bytes));
            if k > 0 {
                let i = next() % n;
                let j = next() % m;
                words.swap(lo + i, hi + j);
                assert_eq!(paired_swap_at(x, n, y, m, i, j), 1);
                assert_eq!(values, words);
            }
            let (left, right) = words.split_at_mut(hi);
            left[lo..lo + len].swap_with_slice(&mut right[..len]);
            assert_eq!(paired_swap_all(x, len, y, len), len);
            assert_eq!(values, words);
            bytes[lo..lo + len].copy_from_slice(&data[lo..lo + len]);
            bytes[hi..hi + len].copy_from_slice(&data[lo..lo + len]);
            assert_eq!(paired_mirror(s, len, a, n, b, m), len);
            assert_eq!(out, bytes);
            let (l, r) = data[lo..lo + n + m].split_at(n);
            bytes[lo..lo + n].copy_from_slice(l);
            bytes[hi..hi + m].copy_from_slice(r);
            assert_eq!(paired_split(s, n + m, a, n, b, m), n + m);
            assert_eq!(out, bytes);
            for (j, pair) in data[lo..lo + 2 * k].chunks_exact(2).enumerate() {
                bytes[hi + j] = pair[0];
                bytes[lo + j] = pair[1];
            }
            assert_eq!(paired_unzip(s, 2 * k, b, k, a, k), k);
            assert_eq!(out, bytes);
            for (j, value) in words[hi..hi + m].iter().enumerate() {
                let plane = value.to_le_bytes();
                bytes[lo + j] = plane[0];
                bytes[hi + j] = plane[1];
            }
            assert_eq!(paired_byte_planes(y, m, a, m, b, m), m);
            assert_eq!((&values, &out, &data), (&words, &bytes, &original));
        }
    }
}
