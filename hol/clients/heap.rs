include!(env!("PEL_BINDINGS"));

fn free_run(map: &[u64], count: usize) -> usize {
    if count == 0 { return 0; }
    let mut length = 0;
    for step in 1..map.len() {
        let i = if cfg!(pel_high) { map.len() - step } else { step };
        let v = map[i];
        length = if v == 0 { length + 1 } else { 0 };
        if length == count { return if cfg!(pel_high) { i } else { i + 1 - length }; }
    }
    0
}

fn exercise(len: usize, steps: usize) {
    let mut tags = vec![0u64; len];
    let mut bytes = vec![13u8; len];
    let mut words = vec![83u64; len];
    let mut expected = tags.clone();
    let mut payload = words.clone();
    let mut live = Vec::<(usize, usize, usize)>::new();
    let mut lost = Vec::<(usize, usize, usize)>::new();
    let mut seed = 0x432cd109e3475bd7usize;
    let mut counts = [0; 6];
    for step in 0..steps {
        seed ^= seed.wrapping_shl(13);
        seed ^= seed >> 7;
        seed ^= seed.wrapping_shl(17);
        let requested = if step % 37 == 0 { usize::MAX } else { seed.rotate_left(17) % 97 };
        let map = tags.as_mut_ptr();
        let data = words.as_mut_ptr();
        let raw = bytes.as_mut_ptr();
        let op = seed % 10;
        unsafe {
            if live.is_empty() || op < 4 {
                let at = free_run(&expected, requested);
                assert_eq!(heap_locate(map, len, requested), at);
                assert_eq!(heap_allocate(map, len, requested), at);
                if at > 0 {
                    counts[0] += 1;
                    expected[0] += 1;
                    let newest = expected[0];
                    expected[at..at + requested].fill(newest);
                    live.push((at, requested, newest as usize));
                } else {
                    counts[1] += 1;
                }
            } else {
                let key = seed.rotate_left(23) % live.len();
                let (p, n, id) = live[key];
                assert_eq!(heap_check(map, len, p, n, id), 1);
                assert_eq!(heap_check(map, len, p, n - 1, id), 0);
                if op < 6 {
                    assert_eq!(heap_release(map, len, p, n, id), 1);
                    lost.push(live.swap_remove(key));
                    expected[p..p + n].fill(0);
                    counts[2] += 1;
                } else if op < 9 {
                    expected[p..p + n].fill(0);
                    let at = free_run(&expected, requested);
                    assert_eq!(heap_resize64(map, len, data, len, p, n, id, requested), at);
                    if at > 0 {
                        expected[0] += 1;
                        let newest = expected[0];
                        expected[at..at + requested].fill(newest);
                        payload.copy_within(p..p + n.min(requested), at);
                        lost.push(live[key]);
                        live[key] = (at, requested, newest as usize);
                        counts[3 + usize::from(at == p)] += 1;
                    } else {
                        expected[p..p + n].fill(id as u64);
                        counts[5] += 1;
                    }
                } else {
                    let at = p + (seed >> 24) % n;
                    assert_eq!(heap_write64(map, len, data, len, id, at, seed), 1);
                    payload[at] = seed as u64;
                    assert_eq!(heap_read64(map, len, data, len, id, at, 0), seed);
                    assert_eq!(heap_write8(map, len, raw, len, id, at, seed & 255), 1);
                    assert_eq!(heap_read8(map, len, raw, len, id, at, 1024), seed & 255);
                    assert_eq!(bytes[at], seed as u8);
                }
            }
            if !lost.is_empty() {
                let index = if step % 2 == 0 { lost.len() - 1 } else { seed % lost.len() };
                let (p, n, id) = lost[index];
                let at = p + seed % n;
                let old = bytes[at];
                assert_eq!(heap_check(map, len, p, n, id), 0);
                assert_eq!(heap_release(map, len, p, n, id), 0);
                assert_eq!(heap_resize64(map, len, data, len, p, n, id, 1), 0);
                assert_eq!(heap_write64(map, len, data, len, id, at, 0), 0);
                assert_eq!(heap_write8(map, len, raw, len, id, at, 0), 0);
                assert_eq!(heap_read64(map, len, data, len, id, at, seed), seed);
                assert_eq!(heap_read8(map, len, raw, len, id, at, 512), 512);
                assert_eq!(bytes[at], old);
            }
            for (id, at) in [(0, 1), (seed, 0), (1, usize::MAX), (usize::MAX, len)] {
                assert_eq!(heap_read64(map, len, data, len, id, at, 37), 37);
                assert_eq!(heap_write64(map, len, data, len, id, at, 0), 0);
            }
        }
        assert_eq!(expected, tags);
        assert_eq!(payload, words);
    }
    for (p, n, id) in live {
        assert_eq!(unsafe { heap_release(tags.as_mut_ptr(), len, p, n, id) }, 1);
    }
    assert!(tags[1..].iter().all(|v| *v == 0));
    assert!(counts.iter().all(|n| *n > 0));
    assert_eq!(unsafe { heap_allocate(tags.as_mut_ptr(), len, len - 1) }, 1);
}

fn main() {
    let mut tags = [0u64; 6];
    let mut bytes = [0u8, 8, 9, 10, 11, 12];
    let map = tags.as_mut_ptr();
    unsafe {
        let (a, b, c) = if cfg!(pel_high) { (5, 4, 3) } else { (1, 1, 1) };
        assert_eq!(heap_allocate(map, 6, 1), a);
        assert_eq!(heap_resize(map, 6, a, 1, 1, 2), b);
        assert_eq!(heap_resize8(map, 6, bytes.as_mut_ptr(), 6, b, 2, 2, 3), c);
        assert_eq!(bytes, if cfg!(pel_high) { [0, 8, 9, 11, 12, 12] } else { [0, 8, 9, 10, 11, 12] });
        assert_eq!(tags, if cfg!(pel_high) { [3, 0, 0, 3, 3, 3] } else { [3, 3, 3, 3, 0, 0] });
    }
    exercise(258, 32768);
    exercise(65537, 4096);
}
