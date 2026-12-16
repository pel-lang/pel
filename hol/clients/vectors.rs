include!(env!("PEL_BINDINGS"));

const SIZE: usize = 64;

fn random(seed: &mut u64) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed as usize
}

fn request(seed: &mut u64, n: usize, k: usize) -> usize {
    match random(seed) % 12 {
        0 => usize::MAX,
        1 => usize::MAX - 1,
        2 => 0,
        3 => n,
        4 => k,
        5 => n + 1,
        6 => k + 1,
        _ => random(seed) % (n + 1),
    }
}

fn main() {
    let mut seed = 0x519c_62d3_489f_ed4d;
    let mut counts = [0usize; 10];
    let mut growth = [0usize; 4];
    for _ in 0..65_536 {
        let pad = 1 + random(&mut seed) % 8;
        let room = random(&mut seed) % (SIZE - pad);
        let mut used = random(&mut seed) % (room + 1);
        let mut base = random(&mut seed) % (used + 1);
        let mut k = if random(&mut seed) & 1 == 0 { used - base } else { random(&mut seed) % (used - base + 1) };
        let n = random(&mut seed) % (k + 1);
        let mut expected: [u64; SIZE] = std::array::from_fn(|_| random(&mut seed) as u64);
        let mut model = expected[pad + base..][..n].to_vec();
        let mut words = expected;
        let mut bytes = expected.map(|x| x as u8);
        for _ in 0..24 {
            let n = model.len();
            let op = random(&mut seed) % 10;
            counts[op] += 1;
            let i = request(&mut seed, n, k);
            let x = random(&mut seed) as u64;
            let mut value = !x;
            let mut out8 = [91, value as u8, 37];
            let mut out64 = [91, value, 37];
            if op == 9 {
                let m = match random(&mut seed) % 6 {
                    0 => room - used,
                    1 => room - used + 1,
                    2 => k + random(&mut seed) % 8,
                    _ => i,
                };
                let bp = bytes[pad..].as_mut_ptr();
                let wp = words[pad..].as_mut_ptr();
                let mut a = PelRecordPelArenaU8 { field_storage: PelBufferU8 { data: bp, len: used, cap: room } };
                let mut z = PelRecordPelArenaU64 { field_storage: PelBufferU64 { data: wp, len: used, cap: room } };
                let (b, w) = unsafe {
                    (vectors_reserve8(&mut a, base, n, k, m), vectors_reserve64(&mut z, base, n, k, m))
                };
                let top = base + k == used;
                let dest = if top { base } else { used };
                if m <= k {
                    growth[0] += 1;
                } else if let Some(next) = dest.checked_add(m).filter(|&next| next <= room) {
                    growth[if top { 1 } else { 2 }] += 1;
                    model.reserve_exact(m - n);
                    used = next;
                    k = m;
                    base = dest;
                } else {
                    growth[3] += 1;
                }
                assert_eq!((b, w), (k, k));
                assert_eq!((a.field_storage.data, a.field_storage.len, a.field_storage.cap), (bp, used, room));
                assert_eq!((z.field_storage.data, z.field_storage.len, z.field_storage.cap), (wp, used, room));
            } else {
                let bp = bytes[pad + base..].as_mut_ptr();
                let wp = words[pad + base..].as_mut_ptr();
                let mut a = PelRecordByteVec { field_items: PelBufferU8 { data: bp, len: n, cap: k } };
                let mut z = PelRecordWordVec { field_items: PelBufferU64 { data: wp, len: n, cap: k } };
                let (b, w) = unsafe {
                    match op {
                        0 => {
                            if n < k { model.push(x); }
                            (vectors_push8(&mut a, x as u8 as usize), vectors_push64(&mut z, x as usize))
                        }
                        1 => {
                            if let Some(last) = model.pop() { value = last; }
                            (vectors_pop8(&mut a, &mut out8[1], 1), vectors_pop64(&mut z, &mut out64[1], 1))
                        }
                        2 => {
                            if n < k && i <= n { model.insert(i, x); }
                            (vectors_insert8(&mut a, i, x as u8 as usize), vectors_insert64(&mut z, i, x as usize))
                        }
                        3 => {
                            if i < n { value = model.remove(i); }
                            (vectors_remove8(&mut a, i, &mut out8[1], 1), vectors_remove64(&mut z, i, &mut out64[1], 1))
                        }
                        4 => {
                            if let Some(&y) = model.get(i) { value = y; }
                            (vectors_get8(&mut a, i, &mut out8[1], 1), vectors_get64(&mut z, i, &mut out64[1], 1))
                        }
                        5 => {
                            if let Some(y) = model.get_mut(i) { *y = x; }
                            (vectors_set8(&mut a, i, x as u8 as usize), vectors_set64(&mut z, i, x as usize))
                        }
                        6 => {
                            model.truncate(i);
                            (vectors_truncate8(&mut a, i), vectors_truncate64(&mut z, i))
                        }
                        7 => {
                            model.clear();
                            (vectors_clear8(&mut a), vectors_clear64(&mut z))
                        }
                        8 => {
                            let src: [u64; 8] = std::array::from_fn(|_| random(&mut seed) as u64);
                            let src8 = src.map(|v| v as u8);
                            let count = random(&mut seed) % 9;
                            if count <= k - n { model.extend_from_slice(&src[..count]); }
                            (vectors_extend8(&mut a, src8.as_ptr(), count), vectors_extend64(&mut z, src.as_ptr(), count))
                        }
                        _ => unreachable!(),
                    }
                };
                let len = model.len();
                assert_eq!((b, w), (len, len));
                assert_eq!((a.field_items.data, a.field_items.len, a.field_items.cap), (bp, len, k));
                assert_eq!((z.field_items.data, z.field_items.len, z.field_items.cap), (wp, len, k));
            }
            expected[pad + base..][..model.len()].copy_from_slice(&model);
            assert_eq!(out8, [91, value as u8, 37]);
            assert_eq!(out64, [91, value, 37]);
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|y| y as u8));
        }
    }
    assert!(counts.into_iter().all(|v| v > 100_000));
    assert!(growth.into_iter().all(|v| v > 2_000));
}
