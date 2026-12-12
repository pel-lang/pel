include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0xa436092e3fdc4ecbusize;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut input = [0u8; 544];
    let mut prior = [0u8; 544];
    for trial in 0..65536 {
        let n = next() % 513;
        let m = next() % 513;
        let lo = 1 + next() % 16;
        let base = 1 + next() % 16;
        for v in input.iter_mut().chain(prior.iter_mut()) {
            *v = next() as u8;
        }
        let snapshot = input;
        let src = &input[base..base + m];
        let prefix = n.min(m);
        let count = match trial % 6 {
            0 => usize::MAX,
            1 => n,
            2 => 0,
            3 => 1,
            _ => m,
        };
        let stop = match trial % 6 {
            0 => 256,
            1 => usize::MAX,
            2 => prior[lo + next() % (n + 1)] as usize,
            3 => input[base + next() % (m + 1)] as usize,
            _ => next() % 256,
        };
        let value = next();
        let mut actual = prior;
        let mut expected = prior;
        unsafe {
            assert_eq!(
                buffers_copy_prefix(src.as_ptr(), m, actual[lo..].as_mut_ptr(), n),
                prefix
            );
            expected[lo..lo + prefix].copy_from_slice(&src[..prefix]);
            assert_eq!(actual, expected);
            actual.copy_from_slice(&prior);
            assert_eq!(
                buffers_copy(src.as_ptr(), prefix, actual[lo..].as_mut_ptr(), n),
                prefix
            );
            assert_eq!(actual, expected);
            actual.copy_from_slice(&prior);
            expected.copy_from_slice(&prior);
            let pos = src[..prefix]
                .iter()
                .position(|&b| b as usize == stop)
                .unwrap_or(prefix);
            assert_eq!(
                buffers_copy_until(src.as_ptr(), prefix, actual[lo..].as_mut_ptr(), n, stop),
                pos
            );
            expected[lo..lo + pos].copy_from_slice(&src[..pos]);
            assert_eq!(actual, expected);
            assert_eq!(input, snapshot);
            assert_eq!(buffers_clear(actual[lo..].as_mut_ptr(), n), n);
            expected[lo..lo + n].fill(0);
            assert_eq!(actual, expected);
            assert_eq!(buffers_fill(actual[lo..].as_mut_ptr(), n, value), n);
            expected[lo..lo + n].fill(value as u8);
            assert_eq!(actual, expected);
            let len = n.min(count);
            actual.copy_from_slice(&prior);
            expected.copy_from_slice(&prior);
            assert_eq!(
                buffers_fill_prefix(actual[lo..].as_mut_ptr(), n, value, count),
                len
            );
            expected[lo..lo + len].fill(value as u8);
            assert_eq!(actual, expected);
            actual.copy_from_slice(&prior);
            expected.copy_from_slice(&prior);
            let pos = prior[lo..lo + n]
                .iter()
                .position(|&b| b as usize == stop)
                .unwrap_or(n);
            assert_eq!(buffers_clear_until(actual[lo..].as_mut_ptr(), n, stop), pos);
            expected[lo..lo + pos].fill(0);
            assert_eq!(actual, expected);
            actual.copy_from_slice(&prior);
            expected.copy_from_slice(&prior);
            assert_eq!(
                buffers_drop_prefix(actual[lo..].as_mut_ptr(), n, count),
                n - len
            );
            expected[lo..lo + n].copy_within(len.., 0);
            assert_eq!(actual, expected);
        }
    }
}
