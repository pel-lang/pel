include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x1319_8a2e_0370_7344usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..16384 {
        let cap = draw() % 129;
        let prefix = draw() % (cap + 1);
        let used = draw() % (cap - prefix + 1);
        let offset = 1 + draw() % 16;
        let old: [u64; 160] = std::array::from_fn(|_| draw() as u64);
        let value = draw();
        let new = match draw() % 9 {
            0 => 0,
            1 => usize::MAX,
            2 => used,
            3 => used + 1,
            4 => cap - prefix,
            5 => (cap - used).saturating_sub(1),
            6 => cap - used,
            _ => draw() % (cap + 1),
        };
        for mode in 0..5 {
            let mut words = old;
            let mut bytes = old.map(|v| v as u8);
            let mut expected = old;
            let data = &mut expected[offset..offset + cap];
            let p = words[offset..offset + cap].as_mut_ptr();
            let q = bytes[offset..offset + cap].as_mut_ptr();
            let (a, b, target) = match mode {
                0 => unsafe {
                    (
                        resize_tail64(p, cap, prefix, used, new),
                        resize_tail8(q, cap, prefix, used, new),
                        if new <= cap - prefix { new } else { used },
                    )
                },
                1 if cap - prefix < prefix => {
                    let k = cap - prefix + 1 + draw() % (prefix - (cap - prefix));
                    data.copy_within(prefix..prefix + used, 0);
                    unsafe {
                        (
                            resize_relocate64(p, cap, prefix, used, k),
                            resize_relocate8(q, cap, prefix, used, k),
                            k,
                        )
                    }
                }
                2..=4 if used < cap => {
                    let request = if mode == 2 { new } else { used + 1 };
                    let mut accepted = used;
                    if request <= used {
                        accepted = request;
                    } else if matches!((used + 1).checked_add(request), Some(end) if end <= cap) {
                        data.copy_within(..used, used + 1);
                        if mode == 3 {
                            data[used + 1 + used] = value as u64;
                        }
                        accepted = request;
                    }
                    unsafe {
                        match mode {
                            2 => (
                                resize_adjust64(p, cap, used, new),
                                resize_adjust8(q, cap, used, new),
                                accepted,
                            ),
                            3 => (
                                resize_append64(p, cap, used, value),
                                resize_append8(q, cap, used, value & 255),
                                accepted,
                            ),
                            4 if used > 0 => (
                                resize_observe64(p, cap, used),
                                resize_observe8(q, cap, used),
                                old[offset] as usize,
                            ),
                            _ => continue,
                        }
                    }
                }
                _ => continue,
            };
            assert_eq!(a, target);
            assert_eq!(b, if mode == 4 { target & 255 } else { target });
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|v| v as u8));
        }
    }
}
