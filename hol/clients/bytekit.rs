include!(env!("PEL_BINDINGS"));

fn sample(n: usize, shift: usize) {
    let mut input = vec![0; n + shift + 8];
    let src = &mut input[shift..shift + n];
    for (i, b) in src.iter_mut().enumerate() {
        *b = (197 * i + n) as u8;
    }
    let cap = n + if shift == 0 { 0 } else { 29 };
    let begin = shift + 7;
    for upper in [false, true] {
        let mut output = vec![165; begin + cap + 8];
        let dest = &mut output[begin..begin + cap];
        let call = if upper { bytekit_upper } else { bytekit_mirror };
        let count = unsafe { call(src.as_ptr(), n, dest.as_mut_ptr(), cap) };
        assert_eq!(count, n);
        for (i, &x) in src.iter().enumerate() {
            assert_eq!(x, (197 * i + n) as u8);
            assert_eq!(dest[i], if upper { x.to_ascii_uppercase() } else { x });
        }
        assert!(output[..begin]
            .iter()
            .chain(&output[begin + n..])
            .all(|v| *v == 165));
    }
}

fn main() {
    for shift in 0..8 {
        for n in 0..=256 {
            sample(n, shift);
        }
    }
    for size in [512, 4096, 65536, 1048576, 8388608] {
        for shift in 0..=2 {
            sample(size - 1 + shift, shift);
        }
    }
}
