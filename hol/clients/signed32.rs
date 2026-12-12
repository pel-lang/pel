include!(env!("PEL_BINDINGS"));

fn encode(n: Option<i32>) -> usize {
    n.map_or(1 << 32, |i| i as u32 as usize)
}

fn main() {
    let mut state = 0x917cad86123ef855usize;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for i in 0..131072 {
        let x = next();
        let a = x as i32;
        let y = match i % 8 {
            0 => x,
            1 => !x,
            2 => i32::MAX.wrapping_sub(a) as usize,
            3 => i32::MIN.wrapping_sub(a) as usize,
            4 => a.wrapping_sub(i32::MAX) as usize,
            5 => a.wrapping_sub(i32::MIN) as usize,
            _ => next(),
        };
        let b = y as i32;
        let order = match a.cmp(&b) {
            std::cmp::Ordering::Less => 0,
            std::cmp::Ordering::Equal => 1,
            std::cmp::Ordering::Greater => 2,
        };
        unsafe {
            assert_eq!(signed32_signum(x), a.signum() as u32 as usize);
            assert_eq!(signed32_magnitude(x), a.unsigned_abs() as usize);
            assert_eq!(signed32_compare(x, y), order);
            assert_eq!(signed32_checked_add(x, y), encode(a.checked_add(b)));
            assert_eq!(signed32_checked_sub(x, y), encode(a.checked_sub(b)));
            assert_eq!(signed32_sign_i32(a), a.signum());
            assert_eq!(signed32_minimum(a, b), a.min(b));
            assert_eq!(signed32_choose(x, b, y), if b < 0 { x } else { y });
            assert_eq!(signed32_saturating_neg(a), a.saturating_neg());
            assert_eq!(signed32_saturating_inc(a), a.saturating_add(1));
            let words = [x as u64, y as u64];
            let j = if i % 4 == 3 { usize::MAX } else { i % 4 };
            let want = words.get(j).map_or(-19, |&w| w as i32);
            assert_eq!(signed32_get_i32(words.as_ptr(), words.len(), j, -19), want);
            let mut bytes = [3u8, 7, 11, 13];
            let n = i % 4;
            assert_eq!(signed32_store_sign(a, bytes.as_mut_ptr().add(1), n), a);
            assert_eq!(bytes, [3, if n > 0 { u8::from(a < 0) } else { 7 }, 11, 13]);
        }
    }
}
