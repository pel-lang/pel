include!(env!("PEL_BINDINGS"));

fn result(r: PelResult) -> Result<usize, usize> {
    match r.tag {
        0 => Ok(r.payload),
        1 => Err(r.payload),
        _ => panic!("invalid tag"),
    }
}

fn main() {
    assert_eq!(std::mem::size_of::<PelResult>(), 16);
    assert_eq!(std::mem::offset_of!(PelResult, tag), 8);
    let mut state = 0xe4b67918c30d6215usize;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state
    };
    let mut words = [0; 29];
    let mut bytes = [0; 37];
    let mut tags = [0; 4];
    for r in 0..65536 {
        let reason = match r % 4 {
            0 => 0,
            1 => usize::MAX,
            _ => next(),
        };
        let (x, y) = (next(), next());
        assert_eq!(
            result(unsafe { pairlib_checked_add(x, y, reason) }),
            x.checked_add(y).ok_or(reason)
        );
        let a = if r % 8 == 0 { x } else { x as u32 as usize };
        let b = if r % 8 == 1 { y } else { y as u32 as usize };
        let expected = u32::try_from(a).map_err(|_| 1usize).and_then(|lo| {
            u32::try_from(b)
                .map_err(|_| 2usize)
                .and_then(|size| lo.checked_add(size).map(|v| v as usize).ok_or(3usize))
        });
        tags[expected.err().unwrap_or(0)] += 1;
        assert_eq!(result(unsafe { pairlib_extent(a, b) }), expected);
        words.fill_with(|| next() as u64);
        bytes.fill_with(|| (next() >> 58) as u8);
        let table = &words[..next() % (words.len() + 1)];
        let src = &bytes[..next() % (bytes.len() + 1)];
        let i = if r % 7 == 0 { usize::MAX } else { next() % 40 };
        let w = unsafe { pairlib_word_at(i, table.as_ptr(), table.len(), reason) };
        assert_eq!(result(w), table.get(i).map(|&n| n as usize).ok_or(reason));
        let v = unsafe {
            pairlib_lookup(
                src.as_ptr(),
                src.len(),
                table.as_ptr(),
                table.len(),
                i,
                reason,
            )
        };
        assert_eq!(
            result(v),
            src.get(i)
                .and_then(|&k| table.get(k as usize))
                .map(|&n| n as usize)
                .ok_or(reason)
        );
        let fallback = unsafe { pairlib_read_or(src.as_ptr(), src.len(), i, reason) };
        let read = unsafe { pairlib_read_be32(src.as_ptr(), src.len(), i, reason) };
        assert_eq!(fallback, read.payload);
        assert_eq!(
            result(read),
            src.get(i..)
                .and_then(|s| s.get(..4))
                .map(|s| u32::from_be_bytes(s.try_into().unwrap()) as usize)
                .ok_or(reason)
        );
    }
    assert!(tags.into_iter().all(|n| n > 4096));
}
