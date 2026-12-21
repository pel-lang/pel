include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x211157afbeef0909usize;
    let mut bytes = [0u8; 131];
    let mut words = [u64::MAX; 131];
    let mut alternate = [0u8; 131];
    let mut other = [0u64; 131];
    let mut dst = [89u8; 131];
    let mut wide = [91u64; 131];
    let mut coverage = [0u32; 5];
    for i in 0usize..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let at = i % 131;
        bytes[at] = seed as u8;
        words[at] = seed as u64;
        alternate[at] = (seed >> 48) as u8;
        other[at] = seed.rotate_left(21) as u64;
        let part = &bytes[seed % 120..];
        let weight = |n| {
            part[..n]
                .iter()
                .enumerate()
                .map(|(j, &v)| (j + 1) * v as usize)
                .sum::<usize>()
        };
        let both = 13 * part[..12].iter().map(|&x| x as usize).sum::<usize>();
        let (low, high) = (seed & 65535, seed >> 32);
        unsafe {
            assert_eq!(stackargs_weigh(part.as_ptr(), part.len()), weight(12));
            assert_eq!(stackargs_roundtrip(part.as_ptr(), part.len()), both);
            assert_eq!(
                stackargs_flags(part.as_ptr(), part.len(), low, high),
                weight(7) + 8 * low + 9 * high
            );
        }
        let n = seed.rotate_left(11) % 128 + 2;
        let (p, q) = (seed.rotate_left(25) % 131, seed.rotate_right(13) % 131);
        let mut a = dst;
        let mut b = wide;
        a[1] = bytes[p];
        a[n] = alternate[q];
        b[1] = words[p];
        b[n] = other[q];
        unsafe {
            assert_eq!(
                stackargs_place8(
                    dst[1..].as_mut_ptr(),
                    n,
                    bytes.as_ptr(),
                    131,
                    alternate.as_ptr(),
                    131,
                    p,
                    q
                ),
                n - 1
            );
            assert_eq!(
                stackargs_place64(
                    wide[1..].as_mut_ptr(),
                    n,
                    words.as_ptr(),
                    131,
                    other.as_ptr(),
                    131,
                    p,
                    q
                ),
                n - 1
            );
        }
        assert_eq!(dst, a);
        assert_eq!(wide, b);
        let cap = [n, n - 1, 0, seed % (n + 1)][i % 4];
        let len = seed.rotate_right(8) % 132;
        let mut expected = cap;
        let mut code = 0;
        for (j, k) in [p, q].into_iter().enumerate() {
            if k >= len {
                code = 2 * j + 1;
                break;
            }
            if expected == n {
                code = 2 * j + 2;
                break;
            }
            expected += 1;
            a[expected] = bytes[k];
            b[expected] = words[k];
        }
        coverage[code] += 1;
        let mut s = cap as u64;
        let mut t = s;
        unsafe {
            assert_eq!(
                stackargs_choose8(
                    dst[1..].as_mut_ptr(),
                    n,
                    &mut s,
                    1,
                    bytes.as_ptr(),
                    len,
                    p,
                    q
                ),
                code
            );
            assert_eq!(
                stackargs_choose64(
                    wide[1..].as_mut_ptr(),
                    n,
                    &mut t,
                    1,
                    words.as_ptr(),
                    len,
                    p,
                    q
                ),
                code
            );
        }
        assert_eq!((s, t), (expected as u64, expected as u64));
        assert_eq!(dst, a);
        assert_eq!(wide, b);
    }
    assert!(coverage.iter().all(|&n| n > 100));
}
