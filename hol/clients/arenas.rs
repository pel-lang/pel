include!(env!("PEL_BINDINGS"));

const SIZE: usize = 96;

fn main() {
    let mut seed = 0x1319_8a2e_0370_7344usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut counts = [0u64; 9];
    for _ in 0..65_536 {
        let offset = 1 + draw() % 11;
        let cap = draw() % (SIZE - offset);
        let mut len = draw() % (cap + 1);
        let mut expected: [u64; SIZE] = std::array::from_fn(|_| draw() as u64);
        let mut words = expected;
        let mut bytes = expected.map(|x| x as u8);
        let bp = bytes[offset..].as_mut_ptr();
        let wp = words[offset..].as_mut_ptr();
        let mut b = PelRecordPelArenaU8 { field_storage: PelBufferU8 { data: bp, len, cap } };
        let mut w = PelRecordPelArenaU64 { field_storage: PelBufferU64 { data: wp, len, cap } };
        for _ in 0..24 {
            let op = draw() % 9;
            counts[op] += 1;
            let room = cap - len;
            let mut request = || match draw() % 10 {
                0 => usize::MAX,
                1 => usize::MAX - 1,
                2 => room,
                3 => room + 1,
                4 => 0,
                _ => draw() % (room.min(16) + 1),
            };
            let (n, k, m) = (request(), request(), request());
            let at = offset + len;
            let (a, z, want) = unsafe {
                match op {
                    0 | 1 => {
                        let valid = n <= k && len.checked_add(k).is_some_and(|sum| sum <= cap);
                        let r = if valid { n + 1 } else { 0 };
                        if op == 0 {
                            if valid { len += k; }
                            (arenas_take(&mut b, n, k), arenas_take_words(&mut w, n, k), r)
                        } else {
                            (arenas_roundtrip(&mut b, n, k), arenas_roundtrip_words(&mut w, n, k), r)
                        }
                    }
                    2 => {
                        let mut r = 0;
                        if n <= k && k <= room {
                            r = if len.checked_add(m).is_some_and(|sum| sum <= cap) { k.max(m) } else { k };
                            len += r;
                        }
                        (arenas_grow(&mut b, n, k, m), arenas_grow_words(&mut w, n, k, m), r)
                    }
                    3 if room != 0 => {
                        let count = n % room;
                        let target = if draw() % 2 == 0 { count + 1 } else { m };
                        len += count + 1;
                        let mut r = count;
                        if count < target && len.checked_add(target).is_some_and(|sum| sum <= cap) {
                            expected.copy_within(at..at + count, offset + len);
                            len += target;
                            r = target;
                        }
                        (arenas_relocate(&mut b, count, target), arenas_relocate_words(&mut w, count, target), r)
                    }
                    4 => {
                        let r = k.checked_add(1).filter(|v| *v <= room).unwrap_or(0);
                        (arenas_release_pair(&mut b, k), r, r)
                    }
                    5 => {
                        let r = len.checked_add(k).filter(|v| *v <= cap).unwrap_or(0);
                        (arenas_rollback(&mut b, k), r, r)
                    }
                    6 => {
                        let x = draw();
                        let r = usize::from(room > 0);
                        let got = arenas_append_word(&mut w, x);
                        if r == 1 {
                            expected[at] = x as u64;
                            bytes[at] = x as u8;
                            len += 1;
                            b.field_storage.len = len;
                        }
                        (got, r, r)
                    }
                    7 => {
                        len = draw() % (len + 1);
                        b.field_storage.len = len;
                        w.field_storage.len = len;
                        (arenas_space(&mut b), cap - len, cap - len)
                    }
                    _ => (arenas_space(&mut b), room, room),
                }
            };
            assert_eq!((a, z), (want, want));
            assert_eq!((b.field_storage.data, b.field_storage.len, b.field_storage.cap), (bp, len, cap));
            assert_eq!((w.field_storage.data, w.field_storage.len, w.field_storage.cap), (wp, len, cap));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|v| v as u8));
        }
    }
    assert!(counts.into_iter().all(|n| n > 0));
}
