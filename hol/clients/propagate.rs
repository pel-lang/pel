include!(env!("PEL_BINDINGS"));

fn main() {
    let mut bytes = [11u8; 259];
    let mut words = [31u64; 259];
    let mut stash = [215u8; 11];
    let mut seed = 0x3c328922c9063a2busize;
    for i in 0usize..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let cap = i % 257;
        let n = match i % 5 {
            0 => cap,
            1 => cap.saturating_sub(1),
            _ => seed % (cap + 1),
        };
        let partial = [0, usize::MAX, n, seed][i % 4];
        let (x, y) = (seed.rotate_left(1), seed.rotate_right(15));
        let (a, b) = (x & 255, y & 255);
        let mut baseline = bytes;
        let mut expected = words;
        let count = (cap - n).min(2);
        baseline[1+n..1+n+count].copy_from_slice(&[a as u8, b as u8][..count]);
        expected[1+n..1+n+count].copy_from_slice(&[x as u64, y as u64][..count]);
        let result = [0, partial, n+2][count];
        unsafe {
            assert_eq!(propagate_pair8(bytes[1..].as_mut_ptr(), cap, n, a, b, partial), result);
            assert_eq!(propagate_pair64(words[1..].as_mut_ptr(), cap, n, x, y, partial), result);
        }
        assert_eq!(baseline, bytes);
        assert_eq!(expected, words);
        let at = [0, n, usize::MAX, x % (cap + 1)][i % 4];
        stash[1] = (seed >> 6) as u8;
        let mut scratch = stash;
        let size = y % 10;
        let expected = if size == 0 {
            usize::MAX
        } else if at >= n {
            at
        } else {
            baseline[1 + at] = scratch[1];
            scratch[1] = 0;
            n
        };
        let got = unsafe { propagate_consume(bytes[1..].as_mut_ptr(), cap, n, stash[1..].as_mut_ptr(), size, at) };
        assert_eq!(got, expected);
        assert_eq!(baseline, bytes);
        assert_eq!(scratch, stash);
    }
}
