include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x51d7_c4b6_72f5_19e3usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for step in 0..65536 {
        let a = draw();
        let b = if step % 7 == 0 { a } else { draw() };
        let c = draw();
        let d = draw();
        let first = a.min(b);
        let last = a.max(b);
        let used = (last - first).min(c);
        let offset = (usize::MAX - last).min(d);
        let row = a >> 33;
        let col = b >> 33;
        let scale = c >> 32;
        let base = d >> 32;
        unsafe {
            assert_eq!(compose_longest(a, b), last);
            assert_eq!(compose_remaining(first, last, used), last - first - used);
            assert_eq!(
                compose_difference(first, last, offset),
                last - first + offset
            );
            assert_eq!(compose_row_at(base, row, scale), row * scale + base);
            let expected = row * scale + col * scale;
            assert_eq!(compose_pair_scale(row, col, scale), expected);
            assert_eq!(compose_blend(row, col, scale, base), expected + base);
        }
    }
}
