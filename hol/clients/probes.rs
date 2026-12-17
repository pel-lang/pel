include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x61383c9d3d6d8ab9usize;
    let mut next = || {
        state ^= state << 7;
        state ^= state >> 9;
        state ^= state << 8;
        state
    };
    let mut data = [0u8; 1056];
    for round in 0..32768 {
        let start = next() % 32;
        let n = next() % 513;
        let m = next() % 513;
        let offset = if round % 2 == 0 { next() % 32 } else { 512 };
        for v in &mut data[start..start + offset + m.max(n)] {
            *v = next() as u8;
        }
        if round % 2 != 0 {
            let k = next() % (n.min(m).min(offset) + 1);
            data.copy_within(start..start + k, start + offset);
        }
        let a = &data[start..start + n];
        let b = &data[start + offset..start + offset + m];
        unsafe {
            assert_eq!(
                probes_first_zero(a.as_ptr(), n),
                a.iter().position(|&v| v == 0).unwrap_or(n)
            );
            let from = next() % 540;
            let expected = (from..n).find(|&j| a[j] == 0).unwrap_or(n);
            assert_eq!(probes_first_zero_from(a.as_ptr(), n, from), expected);
            assert_eq!(
                probes_common_nonzero(a.as_ptr(), n, b.as_ptr(), m),
                a.iter()
                    .zip(b)
                    .take_while(|(x, y)| **x != 0 && x == y)
                    .count()
            );
            assert_eq!(
                probes_common_prefix(a.as_ptr(), n, b.as_ptr(), m),
                a.iter().zip(b).take_while(|(x, y)| x == y).count()
            );
        }
    }
}
