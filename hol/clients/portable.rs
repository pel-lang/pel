include!(env!("PEL_BINDINGS"));

fn store<const N: usize>(start: usize, len: usize, i: usize, x: usize) {
    let mut actual = [0xa5; 536];
    let mut expected = actual;
    let mut end = 0;
    if let Some(dest) = expected[start..start + len]
        .get_mut(i..)
        .and_then(|s| s.get_mut(..N))
        .filter(|_| x < 1usize << (N * 8))
    {
        dest.copy_from_slice(&x.to_be_bytes()[8 - N..]);
        end = i + N;
    }
    let buf = &mut actual[start..start + len];
    let put = if N == 2 {
        portable_put16
    } else {
        portable_put32
    };
    let r = unsafe { put(buf.as_mut_ptr(), len, i, x) };
    assert_eq!(r, end);
    if r != 0 {
        let read = if N == 2 {
            portable_read16
        } else {
            portable_read32
        };
        assert_eq!(unsafe { read(buf.as_ptr(), len, i, usize::MAX) }, x);
    }
    assert_eq!(actual, expected);
}

fn main() {
    assert_eq!(unsafe { portable_width() }, size_of::<usize>());
    let mut state = 0x9a733751d12f1185_usize;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        state
    };
    let bytes: Vec<_> = (0..520).map(|i| i as u8).collect();
    let words: Vec<_> = (0..520).map(|_| next() as u64).collect();
    let edges = [0, 1, 255, 256, 511, 512, 513, usize::MAX, 1 << 63];
    for turn in 0..131072 {
        let a = if turn % 3 == 0 {
            edges[turn % 9]
        } else {
            next()
        };
        let b = if turn % 4 == 0 { a } else { next() };
        let x = next();
        let y = next();
        let fallback = next();
        let n = next() % 514;
        let start = next() % 8;
        let i = if turn % 2 == 0 {
            next() % 515
        } else {
            edges[turn % 9]
        };
        let buf = &bytes[start..start + n];
        let data = &words[start..start + n];
        let mut actual = [0x5a; 264];
        let mut expected = actual;
        let count = b % 257;
        let index = if turn % 11 == 0 { a } else { x % 257 };
        let old = match (buf.get(i), expected[3..3 + count].get_mut(index)) {
            (Some(&v), Some(dest)) => std::mem::replace(dest, v) as usize,
            _ => 256,
        };
        let dest = &mut actual[3..3 + count];
        assert_eq!(
            unsafe { portable_replace(buf.as_ptr(), n, i, dest.as_mut_ptr(), count, index) },
            old
        );
        assert_eq!(actual, expected);
        store::<2>(start + 1, n, i, if turn % 3 == 1 { a } else { a & 65535 });
        store::<4>(
            start + 1,
            n,
            i,
            if turn % 3 == 1 { b } else { b & 0xffffffff },
        );
        unsafe {
            assert_eq!(
                portable_byte(i, buf.as_ptr(), n, fallback),
                buf.get(i).map_or(fallback, |v| *v as usize)
            );
            assert_eq!(
                portable_get(data.as_ptr(), n, i, fallback),
                data.get(i).map_or(fallback, |v| *v as usize)
            );
            let tail = buf.get(i..).unwrap_or_default();
            let first = tail.get(..2).map_or(fallback, |v| {
                u16::from_be_bytes(v.try_into().unwrap()) as usize
            });
            let second = tail.get(..4).map_or(fallback, |v| {
                u32::from_be_bytes(v.try_into().unwrap()) as usize
            });
            assert_eq!(portable_read16(buf.as_ptr(), n, i, fallback), first);
            assert_eq!(portable_read32(buf.as_ptr(), n, i, fallback), second);
            assert_eq!(portable_merge(x, y, a), (x & !y) | (a & y));
            assert_eq!(portable_first(b), b.to_be_bytes()[0] as usize);
            assert_eq!(portable_pack16(a, b), (a & 0xffff) << 16 | (b & 0xffff));
            assert_eq!(portable_patch32(a, b), a & !0xffffffff | b & 0xffffffff);
            assert_eq!(portable_max(a, b), a.max(b));
            assert_eq!(portable_room(a, b, x), a.saturating_sub(b).min(x));
            if let Some(v) = a.checked_add(b) {
                assert_eq!(portable_add(a, b), v);
            }
            assert_eq!(portable_select(a, b, x, y), if a == b { x } else { y });
            assert_eq!(
                portable_window(a, b, x, y, n, fallback),
                if a < b && x < y { n } else { fallback }
            );
        }
    }
}
