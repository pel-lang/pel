#[repr(C)]
#[derive(Default)]
struct Region {
    data: *mut u8,
    bytes: usize,
}

#[repr(C)]
struct Outcome {
    value: usize,
    cleanup: usize,
}

extern "C" {
    fn pel_scoperead(s: *mut Region, requested: usize, offset: usize) -> Outcome;
    fn pel_scopewrite(s: *mut Region, requested: usize, count: usize) -> Outcome;
}

fn main() {
    let mut s = Region::default();
    let mut seed = 0xDE3C_1691_452F_2ABBusize;
    let mut errors = 0;
    for i in 0..8192 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let n = 1 + seed % 196608;
        let arg = match i % 4 {
            0 => usize::MAX,
            1 => u32::MAX as usize,
            2 => n.saturating_sub(4),
            _ => seed >> 48,
        };
        let result = if i % 3 == 0 {
            let value = if arg.checked_add(4).is_some_and(|end| end <= n) {
                0
            } else {
                1usize << 32
            };
            (unsafe { pel_scoperead(&mut s, n, arg) }, value)
        } else {
            let value = match u32::try_from(arg) {
                Ok(a) => (n as u32).checked_add(a).map_or(4294967299, |v| v as usize),
                Err(_) => 4294967298,
            };
            (unsafe { pel_scopewrite(&mut s, n, arg) }, value)
        };
        assert_eq!((result.0.value, result.0.cleanup), (result.1, 0));
        assert!(s.data.is_null() && s.bytes == 0);
        errors += usize::from(result.1 > u32::MAX as usize);
    }
    println!("8192 {errors}");
}
