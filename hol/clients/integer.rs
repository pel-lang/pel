include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x1bf5_6c13_6257_7057usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for step in 0..65536 {
        let x = draw();
        let y = if step % 3 == 0 { x } else { draw() };
        let left = draw();
        let right = draw();
        let a = x >> 32;
        let b = y >> 32;
        let c = right >> 32;
        let v = left >> 48;
        let n = x >> 48;
        unsafe {
            assert_eq!(
                integer_same(x, y, left, right),
                if x == y { left } else { right }
            );
            assert_eq!(integer_minimum(x, y), x.min(y));
            assert_eq!(
                integer_priority(left, x, y, right),
                if x <= y { left } else { right }
            );
            assert_eq!(
                integer_signed_pick(left, x, right, y),
                if (x as isize) < y as isize {
                    left
                } else {
                    right
                }
            );
            assert_eq!(integer_stride(c, b, a), a * b + c);
            assert_eq!(integer_product(a, b), a * b);
            assert_eq!(integer_accum(v, n), v + v * n);
            assert_eq!(integer_join(a, b), (b << 32) | a);
            assert_eq!(integer_high(), 1usize << 48);
        }
    }
}
