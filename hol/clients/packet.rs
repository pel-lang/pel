include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x6bc1c90fd81bb38dusize;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for n in 0..=128 {
        for offset in 0..16 {
            let input: [u8; 528] = std::array::from_fn(|_| next() as u8);
            let original = input;
            let data = &input[offset..offset + 4 * n];
            let p = data.as_ptr();
            let mut out: [u64; 258] = std::array::from_fn(|_| next() as u64);
            let mut expected = out;
            let dest = out[1..].as_mut_ptr();
            unsafe {
                for (i, bytes) in data.chunks_exact(2).enumerate() {
                    let w = u16::from_be_bytes(bytes.try_into().unwrap());
                    expected[i + 1] = u64::from(w);
                    assert_eq!(packet_get16(p, data.len(), 2 * i, usize::MAX), w as usize);
                }
                assert_eq!(packet_unpack16(p, data.len(), dest, 2 * n), 2 * n);
                assert_eq!(out, expected);
                for (i, bytes) in data.chunks_exact(4).enumerate() {
                    let w = u32::from_be_bytes(bytes.try_into().unwrap());
                    expected[i + 1] = u64::from(w);
                    assert_eq!(packet_get32(p, data.len(), 4 * i, usize::MAX), w as usize);
                }
                assert_eq!(packet_unpack32(p, data.len(), dest, n), n);
                assert_eq!((&out, &input), (&expected, &original));
                let x = next();
                for i in [data.len(), data.len() + 1, usize::MAX] {
                    assert_eq!(packet_get32(p, data.len(), i, x), x);
                    assert_eq!(packet_get16(p, data.len(), i, x), x);
                }
                assert_eq!(packet_swap(x), (x as u16).swap_bytes() as usize);
                for (i, byte) in (x as u32).to_be_bytes().iter().enumerate() {
                    assert_eq!(packet_octet(x, i), *byte as usize);
                }
                assert_eq!(packet_octet(x, usize::MAX), 256);
            }
        }
    }
}
