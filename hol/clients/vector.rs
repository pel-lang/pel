include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x5f2b_a941_b869_5cd7usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..16384 {
        let len = draw() % 257;
        let capacity = draw() % (len + 1);
        let used = draw() % (capacity + 1);
        let offset = 1 + draw() % 16;
        let value = draw();
        let m = match draw() % 8 {
            0 => usize::MAX,
            1 => used,
            2 => used + 1,
            3 => capacity,
            4 => len,
            5 => len + 1,
            _ => draw() % (len + 1),
        };
        let original: [u64; 288] = std::array::from_fn(|_| draw() as u64);
        for mode in 0..5 {
            let mut words = original;
            let mut bytes = original.map(|x| x as u8);
            let w = words[offset..offset + len].as_mut_ptr();
            let b = bytes[offset..offset + len].as_mut_ptr();
            let mut expected = original;
            let data = &mut expected[offset..offset + len];
            let mut vector = Vec::from(&data[..used]);
            let (a, c, target) = match mode {
                0 => {
                    if vector.len() < capacity {
                        vector.push(value as u64);
                        data[..vector.len()].copy_from_slice(&vector);
                    }
                    unsafe {
                        (
                            vector_push8(b, len, used, capacity, value & 255),
                            vector_push64(w, len, used, capacity, value),
                            vector.len(),
                        )
                    }
                }
                1 => {
                    vector.truncate(m);
                    unsafe {
                        (
                            vector_truncate8(b, len, used, capacity, m),
                            vector_truncate64(w, len, used, capacity, m),
                            vector.len(),
                        )
                    }
                }
                2 => unsafe {
                    (
                        vector_reserve8(b, len, used, capacity, m),
                        vector_reserve64(w, len, used, capacity, m),
                        if (used..=len).contains(&m) { m } else { capacity },
                    )
                },
                _ if capacity < len => {
                    let mut width = capacity;
                    if 2 * (capacity + 1) <= len {
                        width += 1;
                        if mode == 4 {
                            vector.push(value as u64);
                        }
                        data[width..width + vector.len()].copy_from_slice(&vector);
                    }
                    unsafe {
                        if mode == 3 {
                            (
                                vector_relocate8(b, len, used, capacity),
                                vector_relocate64(w, len, used, capacity),
                                width,
                            )
                        } else {
                            (
                                vector_extend8(b, len, used, capacity, value & 255),
                                vector_extend64(w, len, used, capacity, value),
                                vector.len(),
                            )
                        }
                    }
                }
                _ => continue,
            };
            assert_eq!((a, c), (target, target));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|x| x as u8));
        }
    }
}
