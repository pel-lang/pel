include!(env!("PEL_BINDINGS"));

fn main() {
    assert_eq!(unsafe { words_width() }, size_of::<usize>());
    let edges = [0, 1, 2, 9, 1 << 32, 1 << 63, usize::MAX - 1, usize::MAX];
    for size in edges {
        for offset in edges {
            for request in edges {
                assert_eq!(
                    unsafe { words_room(size, offset, request) },
                    request.min(size.saturating_sub(offset))
                );
            }
        }
    }

    let mut state = 0xf75b2a1311d83bdb_u64;
    let mut random = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut values = vec![0; 1027];
    let mut present = vec![0; 1003];
    let base: Vec<_> = (0..1019).map(|_| random()).collect();
    let mut expected = values.clone();
    let mut mask = present.clone();
    for turn in 0..65536 {
        let i = if turn % 16 == 0 {
            edges[(turn / 16) % edges.len()]
        } else {
            random() as usize % 1050
        };
        let value = random() as usize;
        let fallback = random() as usize;
        let n = random() as usize % 1025;
        let m = random() as usize % 1001;
        let b = random() as usize % 1020;
        let val = &mut values[1..1 + n];
        let valid = &mut present[1..1 + m];
        let old = if i < n {
            expected[i + 1] as usize
        } else {
            fallback
        };
        assert_eq!(unsafe { words_get(val.as_ptr(), n, i, fallback) }, old);
        if turn % 3 != 0 {
            let ok = i < n && i < m;
            let result = unsafe { words_put(val.as_mut_ptr(), n, valid.as_mut_ptr(), m, i, value) };
            assert_eq!(result, usize::from(ok));
            if ok {
                expected[i + 1] = value as u64;
                mask[i + 1] = 1;
            }
        } else {
            let result = unsafe { words_exchange(val.as_mut_ptr(), n, i, value) };
            assert_eq!(result, if i < n { old } else { value });
            if i < n {
                expected[i + 1] = value as u64;
            }
        }
        let result = unsafe {
            words_lookup(
                i,
                valid.as_ptr(),
                m,
                val.as_ptr(),
                n,
                base.as_ptr(),
                b,
                fallback,
            )
        };
        let want = if i < n && i < m && mask[i + 1] != 0 {
            expected[i + 1] as usize
        } else if i < b {
            base[i] as usize
        } else {
            fallback
        };
        assert_eq!(result, want);
        assert_eq!(expected, values);
        assert_eq!(mask, present);
    }
}
