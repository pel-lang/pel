include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x0c81_1cd1_1ee5_40f5usize;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..32768 {
        let mut a = [0u64; 160];
        let mut b = [0u64; 160];
        for v in a.iter_mut().chain(b.iter_mut()) {
            *v = next() as u64;
        }
        let mut bytes = a.map(|v| v as u8);
        let mut changed = a;
        let mut expected = bytes;
        let count = next() % 129;
        let n = count + next() % (129 - count);
        let m = count + next() % (129 - count);
        let offset = 1 + next() % 16;
        let head = 1 + next() % 16;
        let src = next() % (n + 1 - count);
        let dst = next() % (n + 1 - count);
        let other = next() % (m + 1 - count);
        let value = next();
        let p = a[offset..offset + n].as_mut_ptr();
        let q = bytes[offset..offset + n].as_mut_ptr();
        let start = offset + dst;
        let source = offset + src..offset + src + count;
        let target = start..start + count;
        changed.copy_within(source.clone(), start);
        expected.copy_within(source, start);
        unsafe {
            assert_eq!(ranges_within64(p, n, src, dst, count), count);
            assert_eq!(ranges_within8(q, n, src, dst, count), count);
        }
        assert_eq!(a, changed);
        assert_eq!(bytes, expected);
        changed[target.clone()].fill(value as u64);
        expected[target.clone()].fill(value as u8);
        unsafe {
            assert_eq!(ranges_fill64(p, n, dst, count, value), count);
            assert_eq!(ranges_fill8(q, n, dst, count, value & 255), count);
        }
        assert_eq!(a, changed);
        assert_eq!(bytes, expected);
        let original = b;
        let input = b.map(|v| v as u8);
        let region = head + other..head + other + count;
        changed[target.clone()].copy_from_slice(&b[region.clone()]);
        expected[target].copy_from_slice(&input[region]);
        unsafe {
            assert_eq!(
                ranges_from64(b[head..head + m].as_ptr(), m, other, p, n, dst, count),
                count
            );
            assert_eq!(
                ranges_from8(input[head..head + m].as_ptr(), m, other, q, n, dst, count),
                count
            );
        }
        assert_eq!(a, changed);
        assert_eq!(bytes, expected);
        assert_eq!(b, original);
        assert_eq!(input, original.map(|v| v as u8));
    }
}
