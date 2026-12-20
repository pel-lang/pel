include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0xb98f1e038d7c4a23usize;
    let mut bytes = [0u8; 259];
    let mut words = [u64::MAX; 259];
    let mut bsrc = [255u8; 259];
    let mut wsrc = [0u64; 259];
    let mut coverage = [[0u32; 5]; 2];
    for i in 0usize..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        bsrc[i % 257 + 1] = seed as u8;
        wsrc[i % 257 + 1] = seed as u64;
        let cap = seed % 257;
        let used = [
            cap,
            cap.saturating_sub(1),
            seed.rotate_left(29) % (cap + 1),
            0,
        ][i % 4];
        let len = seed.rotate_right(17) % 257;
        let arg = [
            usize::MAX,
            0,
            len.saturating_sub(1),
            seed.rotate_left(7) % 259,
            len,
            seed.rotate_right(5) % (len + 1),
        ][i / 4 % 6];
        for pair in [true, false] {
            let mut a = bytes;
            let mut b = words;
            let mut expected = used;
            let mut error = 0;
            let (first, count) = if pair { (arg, 2) } else { (0, arg) };
            for j in 0..count {
                let Some(at) = first.checked_add(j).filter(|&x| x < len) else {
                    error = if pair { j * 2 + 1 } else { 1 };
                    break;
                };
                if expected >= cap {
                    error = if pair { j * 2 + 2 } else { 2 };
                    break;
                }
                expected += 1;
                a[expected] = bsrc[at + 1];
                b[expected] = wsrc[at + 1];
            }
            coverage[pair as usize][error] += 1;
            let mut size8 = [57, used as u64, 59];
            let mut size64 = size8;
            let call8 = if pair {
                trycollect_two8
            } else {
                trycollect_extend8
            };
            let call64 = if pair {
                trycollect_two64
            } else {
                trycollect_extend64
            };
            unsafe {
                assert_eq!(
                    call8(
                        bytes[1..].as_mut_ptr(),
                        cap,
                        size8[1..].as_mut_ptr(),
                        1,
                        bsrc[1..].as_ptr(),
                        len,
                        arg
                    ),
                    error
                );
                assert_eq!(
                    call64(
                        words[1..].as_mut_ptr(),
                        cap,
                        size64[1..].as_mut_ptr(),
                        1,
                        wsrc[1..].as_ptr(),
                        len,
                        arg
                    ),
                    error
                );
            }
            assert_eq!(size8, [57, expected as u64, 59]);
            assert_eq!(size64, size8);
            assert_eq!(a, bytes);
            assert_eq!(b, words);
        }
    }
    assert!(coverage[0][..3]
        .iter()
        .chain(&coverage[1])
        .all(|&n| n > 100));
}
