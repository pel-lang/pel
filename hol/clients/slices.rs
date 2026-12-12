include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0xac62d47bd80e5cc1usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for trial in 0..32768 {
        let n = next() % 129;
        let m = next() % 129;
        let lo = 1 + next() % 16;
        let width = n + 1 + next() % 129;
        let cap = n + m + next() % 9;
        let tag = if trial % 7 == 0 { usize::MAX } else { next() };
        let block = match trial % 5 {
            0 => 1,
            1 => usize::MAX,
            2 => 16,
            _ => next() % 257 + 1,
        };
        let data: [u8; 288] = std::array::from_fn(|_| next() as u8);
        let key = next() % 144;
        let pos = if trial % 3 == 0 { key } else { next() % 144 };
        let a = &data[key..key + n];
        let b = &data[pos..pos + m];
        let mut keys: [u64; 288] = std::array::from_fn(|_| next() as u64);
        if trial % 4 == 0 && n > 1 {
            keys[lo + 1 + next() % (n - 1)] = keys[lo];
        } else if trial % 4 == 1 {
            for v in &mut keys[lo..lo + n] {
                *v &= 255;
            }
        }
        let untouched = (data, keys);
        let words = &keys[lo..lo + n];
        let repeat = (0..n)
            .find(|&i| words[..i].contains(&words[i]))
            .unwrap_or(n);
        let first = a.iter().position(|x| b.contains(x)).unwrap_or(n);
        let mut buf: [u8; 288] = std::array::from_fn(|_| next() as u8);
        let mut record = keys;
        let mut expected = buf;
        let mut header = keys;
        unsafe {
            assert_eq!(slices_first_repeat(words.as_ptr(), n), repeat);
            assert_eq!(slices_first_of(a.as_ptr(), n, b.as_ptr(), m), first);
            if n != 0 {
                header[lo] = tag as u64;
                header[lo + 1..lo + n].fill(0);
            }
            assert_eq!(slices_init_record(record[lo..].as_mut_ptr(), n, tag), n);
            assert_eq!(record, header);
            expected[lo..lo + n].copy_from_slice(a);
            expected[lo + n..lo + n + m].copy_from_slice(b);
            assert_eq!(
                slices_concat(a.as_ptr(), n, b.as_ptr(), m, buf[lo..].as_mut_ptr(), cap),
                n + m
            );
            assert_eq!(buf, expected);
            expected[lo..lo + cap].fill(0);
            assert_eq!(slices_clear_blocks(buf[lo..].as_mut_ptr(), cap, block), cap);
            assert_eq!(buf, expected);
            expected[lo] = tag as u8;
            expected[lo + 1..lo + 1 + n].copy_from_slice(a);
            expected[lo + n + 1..lo + width].fill(0);
            assert_eq!(
                slices_write_field(a.as_ptr(), n, buf[lo..].as_mut_ptr(), width, tag),
                n + 1
            );
            assert_eq!(buf, expected);
            expected[lo..lo + n].copy_from_slice(a);
            expected[lo + n..lo + width].fill(0);
            assert_eq!(
                slices_copy_pad(a.as_ptr(), n, buf[lo..].as_mut_ptr(), width),
                n
            );
            assert_eq!(buf, expected);
            assert_eq!((data, keys), untouched);
        }
    }
}
