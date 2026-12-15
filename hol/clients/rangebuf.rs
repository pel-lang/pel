include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x243f_6a88_85a3_08d3usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..16384 {
        let original: [u64; 160] = std::array::from_fn(|_| draw() as u64);
        let n = draw() % 129;
        let offset = 1 + draw() % 16;
        let used = draw() % (n + 1);
        let pos = draw() % (used + 1);
        let value = draw();
        for insert in [true, false] {
            let mut words = original;
            let mut bytes = original.map(|v| v as u8);
            let mut expected = original;
            let limit = if insert { n - used } else { used - pos };
            let count = match draw() % 7 {
                0 => 0,
                1 => usize::MAX,
                2 => limit.saturating_add(1),
                3 => limit,
                _ => draw() % (limit + 1),
            };
            let success = count <= limit;
            if success {
                let data = &mut expected[offset..offset + n];
                if insert {
                    data.copy_within(pos..used, pos + count);
                    data[pos..pos + count].fill(value as u64);
                } else {
                    data.copy_within(pos + count..used, pos);
                    data[used - count..used].fill(0);
                }
            }
            let p = words[offset..offset + n].as_mut_ptr();
            let q = bytes[offset..offset + n].as_mut_ptr();
            let (a, b) = unsafe {
                if insert {
                    (
                        rangebuf_insert64(p, n, used, pos, count, value),
                        rangebuf_insert8(q, n, used, pos, count, value & 255),
                    )
                } else {
                    (
                        rangebuf_erase64(p, n, used, pos, count),
                        rangebuf_erase8(q, n, used, pos, count),
                    )
                }
            };
            assert_eq!((a, b), (success as usize, success as usize));
            assert_eq!(words, expected);
            assert_eq!(bytes, expected.map(|v| v as u8));
        }
    }
}
