include!(env!("PEL_BINDINGS"));

fn main() {
    assert!(PelTableRead::get(usize::MAX).is_none());
    assert!(PelTableWrite::get(2).is_none());
    let mut data = [16u8; 268];
    let mut expected = data;
    let mut seed = 0x5b5e13949146af0dusize;
    for i in 0..32768usize {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let k = seed & 1;
        let n = i % 257;
        let offset = (seed >> 17) % 8;
        let at = if i % 31 == 0 {
            usize::MAX
        } else {
            (seed >> 33) % (n + 2)
        };
        let limit = if i % 23 == 0 {
            usize::MAX
        } else if i % 2 == 0 {
            n
        } else {
            (seed >> 3) % (n + 2)
        };
        let w = PelValueWindow {
            field_start: at,
            field_limit: limit,
        };
        let b = PelValueWindow {
            field_start: (seed >> 21) % (n + 1),
            field_limit: (seed >> 15) % (n + 2),
        };
        let v = match i % 7 {
            0 => usize::MAX,
            1 => 65536,
            2 => 65535,
            _ => seed % 65536,
        };
        let valid = limit <= n && at <= limit && limit - at >= 2;
        let mut value = 0;
        if valid {
            let a = offset + at;
            let raw = [expected[a], expected[a + 1]];
            value = if k == 0 {
                u16::from_be_bytes(raw)
            } else {
                u16::from_le_bytes(raw)
            };
        }
        let read = PelTableRead::get(k).unwrap();
        let write = PelTableWrite::get(k).unwrap();
        let p = data[offset..].as_mut_ptr();
        unsafe {
            assert_eq!(
                wordvalues_fits(p, n, w, b),
                usize::from(
                    at <= limit
                        && limit <= b.field_start
                        && b.field_start <= b.field_limit
                        && b.field_limit <= n
                )
            );
            let x = read(p, n, w);
            assert_eq!(
                (x.field_status, x.field_value),
                (u32::from(!valid), u32::from(value))
            );
            let y = write(p, n, w, v);
            let status = if v > 65535 { 2 } else { u32::from(!valid) };
            assert_eq!(
                (y.field_status, y.field_value),
                (status, if status == 0 { 2 } else { 0 })
            );
            if status == 0 {
                let a = offset + at;
                let raw = if k == 0 {
                    (v as u16).to_be_bytes()
                } else {
                    (v as u16).to_le_bytes()
                };
                expected[a..a + 2].copy_from_slice(&raw);
            }
        }
        assert_eq!(data, expected);
    }
}
