include!(env!("PEL_BINDINGS"));

fn main() {
    for n in 0..65536usize {
        let bytes: [u8; 31] = std::array::from_fn(|i| (n * 17 + i * 39) as u8);
        let words: [u64; 17] = std::array::from_fn(|i| u64::MAX - ((n as u64) << 47) - i as u64);
        let (i, j, k) = (n % 31, (n / 31) % 31, n % 16);
        let input = (bytes, words);
        let v = bytes[i] as usize;
        let rest = n + i + j + k + v;
        let head = if n % 2 == 0 {
            usize::MAX - rest
        } else {
            n * 137
        };
        unsafe {
            assert_eq!(
                calls_byte_pair(bytes.as_ptr(), bytes.len(), i, j),
                v + bytes[j] as usize
            );
            assert_eq!(
                calls_read_next(words.as_ptr(), words.len(), k) as u64,
                words[k + 1]
            );
            assert_eq!(calls_flag(i, j), usize::from(i == j));
            assert_eq!(calls_flag(head, head), 1);
            assert_eq!(calls_sum_six(head, j, k, n, i, v), head + rest);
        }
        assert_eq!((bytes, words), input);
    }
}
