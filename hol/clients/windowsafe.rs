include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x81b98ae45f33d5c1usize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut bytes = [0u8; 259];
    let mut words = [0u64; 259];
    let mut seen = [[0usize; 3]; 2];
    for i in 0..32768 {
        let len = next() % 258;
        let cap = next() % 258;
        let used = next() % (cap + 1);
        let at = if i % 41 == 0 {
            usize::MAX
        } else {
            next() % 262
        };
        let mut lo = next() % 259;
        let mut hi = next() % 259;
        match i % 32 {
            0 => lo = usize::MAX,
            1 => hi = usize::MAX,
            2 => {
                lo = len;
                hi = len;
            }
            3 => {
                lo = 0;
                hi = len;
            }
            4..=15 => {
                lo %= len + 1;
                hi = lo + hi % (len - lo + 1);
            }
            _ => (),
        }
        let src = &words[1..len + 1];
        let span = src.get(lo..hi);
        let code = next();
        let value = next();
        let width = span.map_or(code, |s| s.len());
        let (copy, append) = span.map_or((1, 1), |s| {
            (
                if at <= cap && s.len() <= cap - at {
                    0
                } else {
                    2
                },
                if s.len() <= cap - used { 0 } else { 2 },
            )
        });
        seen[0][copy] += 1;
        seen[1][append] += 1;
        macro_rules! check {
            ($src:expr, $t:ty, $width:ident, $write:ident, $copy:ident, $append:ident) => {{
                let src = &$src[1..len + 1];
                let mut data = [value.wrapping_add(5) as $t; 259];
                let mut oracle = data;
                let val = value as $t;
                let write = if let Some(out) = oracle[1..cap + 1].get_mut(lo..hi) {
                    out.fill(val);
                    1
                } else {
                    0
                };
                let dst = data[1..].as_mut_ptr();
                unsafe {
                    assert_eq!($width(src.as_ptr(), len, lo, hi, code), width);
                    assert_eq!($write(dst, cap, lo, hi, val as usize), write);
                }
                assert_eq!(data, oracle);
                if copy == 0 {
                    let input = &src[lo..hi];
                    oracle[at + 1..at + 1 + input.len()].copy_from_slice(input);
                }
                unsafe {
                    assert_eq!($copy(src.as_ptr(), len, lo, hi, dst, cap, at), copy);
                }
                assert_eq!(data, oracle);
                let mut size = [33u64, used as u64, 35];
                let s = src.get(lo..hi).unwrap_or_default();
                let n = s.len().min(cap - used);
                oracle[used + 1..used + 1 + n].copy_from_slice(&s[..n]);
                unsafe {
                    assert_eq!(
                        $append(
                            dst,
                            cap,
                            size[1..].as_mut_ptr(),
                            1,
                            src.as_ptr(),
                            len,
                            lo,
                            hi
                        ),
                        append
                    );
                }
                assert_eq!(data, oracle);
                assert_eq!(size, [33, (used + n) as u64, 35]);
            }};
        }
        check!(
            bytes,
            u8,
            windowsafe_width8,
            windowsafe_write8,
            windowsafe_copy8,
            windowsafe_append8
        );
        check!(
            words,
            u64,
            windowsafe_width64,
            windowsafe_write64,
            windowsafe_copy64,
            windowsafe_append64
        );
        bytes[(i % 257) + 1] = next() as u8;
        words[(i % 257) + 1] = next() as u64;
    }
    assert!(seen.iter().flatten().all(|&n| n > 500));
}
