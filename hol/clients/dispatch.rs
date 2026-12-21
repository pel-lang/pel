include!(env!("PEL_BINDINGS"));

fn main() {
    let mut data = [83u8; 259];
    let mut seed = 0xa5cc73fdbb59ce5busize;
    for i in 0..32768 {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        let tag = [usize::MAX, 0, 1, seed][i % 4];
        let a = if i % 3 == 2 { seed >> 48 } else { i % 3 };
        let [b, c, d, e, f, g] = [0, 8, 16, 24, 32, 40].map(|j| (seed >> j) & 65535);
        let left = a + b + c;
        let right = d + e + f + g;
        let yes = match a { 0 => left < right, 1 => left > right, _ => left == right };
        let cap = i % 257;
        let n = if i % 5 == 0 { cap } else { seed % (cap + 1) };
        let at = if i % 7 == 0 { usize::MAX } else { seed.rotate_left(21) % (cap + 1) };
        let value = seed & 255;
        let pos = at.min(n);
        let mut model = data;
        if pos < cap { model[1 + pos] = value as u8; }
        let len = if at < n { n } else if n < cap { n + 1 } else { tag };
        unsafe {
            assert_eq!(dispatch_classify(a, b, c, d, e, f, g, tag), if yes { tag } else { 0 });
            assert_eq!(dispatch_classify(2, b, c, b, c, 0, 2, tag), tag);
            assert_eq!(dispatch_save8(data[1..].as_mut_ptr(), cap, n, at, value, tag), len);
        }
        assert_eq!(data, model);
    }
}
