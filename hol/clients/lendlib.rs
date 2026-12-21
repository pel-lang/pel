include!(env!("PEL_BINDINGS"));

fn bytes<'a>(source: &'a [u8], r: PelSliceU8) -> &'a [u8] {
    let start = r.data as usize - source.as_ptr() as usize;
    &source[start..start + r.len]
}

fn words<'a>(source: &'a [u64], r: PelSliceU64) -> &'a [u64] {
    let start = r.data as usize - source.as_ptr() as usize;
    assert_eq!(start % 8, 0);
    &source[start / 8..start / 8 + r.len]
}

fn span(source: &mut [u8], start: usize, count: usize) -> &mut [u8] {
    assert!(start <= source.len());
    let base = source.as_mut_ptr();
    let r = unsafe { lendlib_span(start, base, source.len(), count) };
    let at = r.data as usize - base as usize;
    &mut source[at..at + r.len]
}

fn room(source: &mut [u64], used: usize) -> &mut [u64] {
    let base = source.as_mut_ptr();
    let r = unsafe { lendlib_room(base, source.len(), used) };
    let at = r.data as usize - base as usize;
    assert_eq!(at % 8, 0);
    &mut source[at / 8..at / 8 + r.len]
}

fn field(source: &[u8], start: usize, delimiter: usize) -> &[u8] {
    assert!(start <= source.len());
    bytes(source, unsafe { lendlib_field(start, source.as_ptr(), source.len(), delimiter) })
}

fn same<T>(a: &[T], b: &[T]) -> bool {
    a.as_ptr() == b.as_ptr() && a.len() == b.len()
}

fn main() {
    assert_eq!(std::mem::size_of::<PelSliceU8>(), 16);
    assert_eq!(std::mem::size_of::<PelSliceU64>(), 16);
    assert_eq!(std::mem::offset_of!(PelSliceU8, len), 8);
    assert_eq!(std::mem::offset_of!(PelSliceU64, len), 8);
    let mut state = 0x9d7c51b6e20f4a83usize;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state >> 17
    };
    let mut small = [0u8; 61];
    let mut large = [0u64; 47];
    let mut fields = 0;
    for round in 0..65536 {
        small.fill_with(|| (next() % 7) as u8);
        large.fill_with(|| (next() % 7) as u64);
        let before = (small, large);
        let b = &small[..next() % (small.len() + 1)];
        let w = &large[..next() % (large.len() + 1)];
        let key = if round % 9 == 0 { 256 + next() % 7 } else { next() % 7 };
        let i = if round % 11 == 0 { usize::MAX - next() % 3 } else { next() % 64 };
        let start = i.min(b.len());
        let find = |s: &[u8]| s.iter().position(|&x| x as usize == key).unwrap_or(s.len());
        let r = unsafe { lendlib_split(b.as_ptr(), b.len(), key) };
        assert!(same(bytes(b, r), &b[..find(b)]));
        let r = unsafe { lendlib_prefix(w.as_ptr(), w.len(), key) };
        let end = w.iter().position(|&x| x as usize == key).unwrap_or(w.len());
        assert!(same(words(w, r), &w[..end]));
        let r = unsafe { lendlib_tail(b.as_ptr(), b.len(), i) };
        assert!(same(bytes(b, r), &b[start..]));
        let r = unsafe { lendlib_words(w.as_ptr(), w.len(), i) };
        assert!(same(words(w, r), &w[i.min(w.len())..]));
        assert!(same(field(b, start, key), &b[start..start + find(&b[start..])]));
        let r = unsafe { lendlib_clip(w.as_ptr(), w.len(), b.as_ptr(), b.len(), start) };
        assert!(same(bytes(b, r), &b[start..start + w.len().min(b.len() - start)]));
        let skip = i.min(w.len());
        let r = unsafe { lendlib_seek(w.as_ptr(), w.len(), skip, key) };
        let end = w[skip..].iter().position(|&x| x as usize == key).map_or(w.len(), |p| skip + p);
        assert!(same(words(w, r), &w[end..]));
        let expected: Vec<&[u8]> = b.split(|&x| x as usize == key).collect();
        let mut at = 0;
        for part in expected {
            let found = field(b, at, key);
            assert!(same(found, part));
            at += found.len() + 1;
            fields += 1;
        }
        assert_eq!(at, b.len() + 1);
        assert_eq!((small, large), before);
        let n = next() % (small.len() + 1);
        let count = if round % 13 == 0 { usize::MAX } else { next() % 70 };
        let len = count.min(n - start.min(n));
        let from = start.min(n);
        let mut expected = small;
        let part = span(&mut small[..n], from, count);
        assert_eq!(part.len(), len);
        part.fill(9);
        expected[from..from + len].fill(9);
        assert_eq!(small, expected);
        let m = w.len();
        let keys = &before.1[..m];
        let r = unsafe { lendlib_stamp(keys.as_ptr(), m, small.as_mut_ptr(), n, from, 77) };
        let len = m.min(n - from);
        assert_eq!((r.data as usize - small.as_ptr() as usize, r.len), (from, len));
        expected[from..from + len].fill(77);
        assert_eq!(small, expected);
        let mut wide = large;
        let used = if round % 7 == 0 { usize::MAX } else { next() % 50 };
        let rest = room(&mut wide, used);
        assert_eq!(rest.len(), 47usize.saturating_sub(used));
        rest.fill(1);
        let kept = used.min(47);
        assert_eq!(wide[..kept], large[..kept]);
        assert!(wide[kept..].iter().all(|&x| x == 1));
    }
    assert!(fields > 65536);
}
