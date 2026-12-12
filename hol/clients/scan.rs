include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x9e3779b97f4a7c15usize;
    let mut next = || {
        state ^= state << 7;
        state ^= state >> 9;
        state ^= state << 8;
        state
    };
    let mut a = [0u8; 528];
    let mut b = [0u8; 528];
    let mut words = [0u64; 528];
    for k in 0..65536 {
        let n = next() % 513;
        let m = next() % 513;
        let base = next() % 16;
        let off = next() % 16;
        for i in 0..=n.max(m) {
            a[base + i] = next() as u8;
            words[base + i] = next() as u64;
            b[off + i] = a[base + i];
        }
        b[off + next() % (m + 1)] ^= 1;
        let x = &a[base..base + n];
        let y = &b[off..off + m];
        let w = &words[base..base + n];
        let index = base + next() % (n + 1);
        let target = match k % 8 {
            0 => usize::MAX,
            1 => 256,
            2 => 0,
            3 => next() % 256,
            _ => a[index] as usize,
        };
        let key = if k % 2 == 0 {
            words[index]
        } else {
            next() as u64
        };
        let start = match k % 5 {
            0 => usize::MAX,
            1 => index - base,
            _ => next() % (n + 2),
        };
        let find = |v: u8| v as usize == target;
        let from = start.min(n);
        unsafe {
            assert_eq!(
                scan_find_byte(x.as_ptr(), n, target),
                x.iter().copied().position(find).unwrap_or(n)
            );
            assert_eq!(
                scan_find_word(w.as_ptr(), n, key as usize),
                w.iter().position(|&v| v == key).unwrap_or(n)
            );
            assert_eq!(
                scan_find_from(x.as_ptr(), n, target, start),
                x[from..]
                    .iter()
                    .copied()
                    .position(find)
                    .map_or(n, |i| i + from)
            );
            assert_eq!(
                scan_first_zero(x.as_ptr(), n),
                x.iter().position(|&v| v == 0).unwrap_or(n)
            );
            assert_eq!(
                scan_first_ge(x.as_ptr(), n, target),
                x.iter().position(|&v| v as usize >= target).unwrap_or(n)
            );
            assert_eq!(
                scan_sum_bytes(x.as_ptr(), n),
                x.iter().map(|&v| v as usize).sum::<usize>()
            );
            assert_eq!(
                scan_common_prefix(x.as_ptr(), n, y.as_ptr(), m),
                x.iter().zip(y).take_while(|(u, v)| u == v).count()
            );
        }
    }
}
