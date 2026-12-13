include!(env!("PEL_BINDINGS"));

fn sample(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn request(seed: &mut usize, mode: usize, cap: usize) -> usize {
    match mode % 8 {
        0 => usize::MAX,
        1 => cap,
        2 => 0,
        3 => sample(seed),
        _ => sample(seed) % (cap + 1),
    }
}

fn main() {
    let mut seed = 0x9e3779b97f4a7c15;
    let mut buffer: [u64; 288] = std::array::from_fn(|_| sample(&mut seed) as u64);
    let mut bytes: [u8; 288] = std::array::from_fn(|_| sample(&mut seed) as u8);
    let mut words = buffer;
    let mut stack = bytes;
    for i in 0..65536 {
        let off = 1 + sample(&mut seed) % 16;
        let len = sample(&mut seed) % 257;
        let n = request(&mut seed, i, len);
        let m = request(&mut seed, i / 8, len);
        let k = request(&mut seed, i / 64, len);
        let v = sample(&mut seed);
        let w = buffer[off..off + len].as_mut_ptr();
        let b = bytes[off..off + len].as_mut_ptr();
        let pos = if n.checked_add(m).is_some_and(|size| size <= len) && k <= len {
            (0..=len - k).find(|&lo| (lo..lo + k).all(|j| !(n..n + m).contains(&j)))
        } else {
            None
        };
        if let Some(start) = pos {
            if m > 0 {
                words[off + n] = 6;
            }
            if k > 0 {
                words[off + start] = 9;
            }
        }
        assert_eq!(
            unsafe { owned_recycle(w, len, n, m, k) },
            usize::from(pos.is_some())
        );
        assert_eq!(buffer, words);
        let end = if n <= len && m < n && k < n {
            words[off + (m + k) % n] = v as u64;
            k + 1
        } else {
            0
        };
        assert_eq!(unsafe { owned_enqueue(w, len, n, m, k, v) }, end);
        assert_eq!(buffer, words);
        let depth = if k < len {
            stack[off + k] = v as u8;
            k + 1
        } else {
            0
        };
        assert_eq!(unsafe { owned_push(b, len, k, v & 255) }, depth);
        assert_eq!(bytes, stack);
        stack[off..off + depth].fill(7);
        assert_eq!(unsafe { owned_prefix(b, len, depth) }, depth);
        assert_eq!(bytes, stack);
        let j = request(&mut seed, i / 512, len);
        let full = n.checked_add(m).and_then(|t| t.checked_add(j));
        let slot = if full.is_some_and(|size| size <= len) && k <= len {
            (0..=len - k)
                .find(|&lo| (lo..lo + k).all(|p| p >= n && !(n + m..n + m + j).contains(&p)))
        } else {
            None
        };
        if let Some(at) = slot.filter(|_| k != 0) {
            stack[off + at] = 9;
        }
        assert_eq!(
            unsafe { owned_refill(b, len, n, m, j, k) },
            usize::from(slot.is_some())
        );
        assert_eq!(bytes, stack);
    }
}
