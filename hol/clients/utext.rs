include!(env!("PEL_BINDINGS"));

fn check(s: &[u8], start: usize, len: usize) {
    let expected = std::str::from_utf8(&s[start..start + len]).is_ok();
    let width = (1..=4.min(s.len() - start)).find(|&n| {
        std::str::from_utf8(&s[start..start + n]).is_ok()
    }).unwrap_or(0);
    unsafe {
        assert_eq!(utext_step(s.as_ptr(), s.len(), start), width);
        assert_eq!(utext_validated(s.as_ptr(), s.len(), start, len), expected as usize);
    }
}

fn encodings() {
    let mut count = 0;
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
        let mut s = [255u8; 6];
        let n = c.encode_utf8(&mut s[1..]).len();
        check(&s, 1, n);
        check(&s, 1, n - 1);
        check(&s[..n], 1, n - 1);
        count += 1;
    }
    assert_eq!(count, 1_112_064);
    for a in 0..=255 {
        for b in 0..=255 {
            let s = [0, a, b, 128, 128, 0];
            for n in 1..=4 {
                check(&s, 1, n);
            }
        }
    }
    let mut seed = 0x41f79a49u32;
    let mut s = [0u8; 23];
    for _ in 0..8192 {
        for b in &mut s {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            *b = seed as u8;
        }
        for start in 0..=s.len() {
            check(&s, start, (seed as usize) % (s.len() + 1 - start));
        }
    }
}

fn main() {
    encodings();
    let mut v = [1, 1, 1, 0];
    let mut tags = [0u64; 29];
    tags[..4].copy_from_slice(&[2, 1, 2, 2]);
    let mut data = [0xdcu8; 29];
    let mut text = String::new();
    let mut seed = 167u32;
    let mut stale = None;
    for i in 0..8192 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let p = v[0] as usize;
        let before = (v, tags, data);
        unsafe {
            if i % 4 == 3 {
                let n = (seed as usize) % (text.len() + 2);
                let ok = utext_truncate(v.as_mut_ptr(), 4, tags.as_ptr(), tags.len(), data.as_ptr(), data.len(), n);
                assert_eq!(ok, text.is_char_boundary(n) as usize);
                if ok != 0 { text.truncate(n); } else { assert_eq!(before, (v, tags, data)); }
            } else {
                let c = char::from_u32(seed % 0x110000).unwrap_or('0');
                let mut buf = [0; 4];
                let src = c.encode_utf8(&mut buf).as_bytes();
                let src = if i % 7 == 0 { &[0xf0, 0x80, 0x80, 0x80] } else { src };
                let needed = text.len() + src.len();
                let good = std::str::from_utf8(src).is_ok() && needed <= data.len() - 4;
                let q = utext_join(v.as_mut_ptr(), 4, tags.as_mut_ptr(), tags.len(), data.as_mut_ptr(), data.len(),
                                   src.as_ptr(), src.len());
                if good {
                    text.push(c);
                    if needed > before.0[1] as usize {
                        assert_eq!(q, if cfg!(pel_high) { data.len() - needed } else { 4 });
                        assert_eq!(v[1], needed as u64);
                        assert_eq!(v[2], before.1[0] + 1);
                        stale = Some(before.0);
                    } else {
                        assert_eq!(p, q);
                        assert_eq!(tags, before.1);
                    }
                    assert_eq!(v[0] as usize, q);
                } else {
                    assert_eq!(q, 0);
                    assert_eq!(before, (v, tags, data));
                }
            }
            if let Some(mut dead) = stale {
                let live = (tags, data);
                assert_eq!(utext_append8(dead.as_mut_ptr(), 4, tags.as_mut_ptr(), tags.len(),
                                         data.as_mut_ptr(), data.len(), [1u8].as_ptr(), 1), 0);
                assert_eq!(live, (tags, data));
                assert_eq!(Some(dead), stale);
            }
        }
        assert_eq!(text.len(), v[3] as usize);
        let at = v[0] as usize;
        assert_eq!(text.as_bytes(), &data[at..at + text.len()]);
        assert_eq!(&data[2..4], &[0xdc; 2]);
    }
    assert!(stale.is_some());
    let mut words = [0u64; 9];
    let mut tags = [1u64, 1, 0, 0, 0, 0, 0, 0, 0];
    let mut v = [1, 1, 1, 1];
    let src = [0, u64::MAX, 1 << 63, 7, 32, 511, 0];
    unsafe {
        assert_eq!(utext_append64(v.as_mut_ptr(), 4, tags.as_mut_ptr(), tags.len(),
                                  words.as_mut_ptr(), words.len(), src.as_ptr(), src.len()), 1);
        assert_eq!(&words[2..], &src);
        let before = (v, tags, words);
        assert_eq!(utext_append64(v.as_mut_ptr(), 4, tags.as_mut_ptr(), tags.len(),
                                  words.as_mut_ptr(), words.len(), src.as_ptr(), src.len()), 0);
        assert_eq!(before, (v, tags, words));
    }
}
