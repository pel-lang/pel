include!(env!("PEL_BINDINGS"));

fn weight(digits: [usize; 9]) -> usize {
    digits.iter().enumerate().map(|(i, x)| (i + 1) * x).sum()
}

fn main() {
    let mut seed = 0x4b0c329a8ead1005usize;
    let mut coverage = [0; 3];
    for step in 0..65536 {
        let words: [usize; 20] = std::array::from_fn(|_| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed
        });
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, s, t, u] = words;
        let key = if step % 2 == 0 { g } else { i };
        let cases = if q <= a {
            0
        } else if u < t {
            1
        } else {
            2
        };
        coverage[cases] += 1;
        unsafe {
            assert_eq!(stackgate_adjust(q, s), q.min(s));
            assert_eq!(
                stackgate_border(a, b, c, d, e, f, g, h, key, j),
                if key == g { h } else { j }
            );
            assert_eq!(
                stackgate_offset(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, s, t, u),
                if q <= a { q } else { u.min(t) }
            );
        }
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, ..] = words.map(|x| x >> 56);
        let expected = weight([p, b, n, d, l, f, j, h, i]) + weight([a, o, c, m, e, k, g, i, h]);
        unsafe {
            assert_eq!(
                stackgate_stripe(a, b, c, d, e, f, g, h, i),
                weight([a, b, c, d, e, f, g, h, i])
            );
            assert_eq!(
                stackgate_exchange(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p),
                expected
            );
        }
        assert_eq!(words[19], seed);
    }
    assert!(coverage.iter().all(|&n| n > 12000));
}
