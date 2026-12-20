include!(env!("PEL_BINDINGS"));

fn next(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn live(tags: &[u64], v: [u64; 4]) -> Option<std::ops::Range<usize>> {
    let (p, width, id) = (v[0] as usize, v[1] as usize, v[2]);
    let end = p.checked_add(width)?;
    if p == 0 || width == 0 || end > tags.len() || id == 0 || id > tags[0] ||
        (p > 1 && tags[p - 1] == id) || tags.get(end) == Some(&id) ||
        tags[p..end].iter().any(|&n| n != id) {
        return None;
    }
    Some(p..end)
}

macro_rules! suite {
    ($run:ident, $ty:ty, $index:ident, $position:ident, $overwrite:ident, $drain:ident) => {
        fn $run() {
            let mut seed = 0x7d617e1d3503aef;
            let mut counts = [0; 3];
            for step in 0..32768 {
                let n = 3 + next(&mut seed) % 129;
                let p = 1 + next(&mut seed) % (n - 1);
                let width = 1 + next(&mut seed) % (n - p);
                let len = next(&mut seed) % (width + 1);
                let mut v = [p as u64, width as u64, 7, len as u64];
                let mut tags = vec![3u64; n];
                tags[0] = 9;
                tags[p..p + width].fill(7);
                let mut data: Vec<$ty> = (0..n + 3).map(|_| (next(&mut seed) % 17) as $ty).collect();
                match step % 21 {
                    0 => tags[p + next(&mut seed) % width] = 8,
                    1 => v[2] = 0,
                    2 => v[2] = 11,
                    3 => v[0] = u64::MAX,
                    4 => v[1] = u64::MAX,
                    5 => v[0] = 0,
                    6 => v[2] = 6,
                    7 => tags.clear(),
                    8 if p > 1 => tags[p - 1] = 7,
                    9 if p + width < n => tags[p + width] = 7,
                    10 => v[1..4].copy_from_slice(&[0, 7, 0]),
                    11 => tags[0] = 6,
                    _ => (),
                }
                let size = v[3] as usize;
                let range = live(&tags, v);
                let mut expected = (v, tags.clone(), data.clone());
                let mut fallback = next(&mut seed);
                let tl = tags.len();
                let dl = data.len();
                let actual = range.clone().map(|block| block.start..block.start + size);
                counts[if actual.is_none() { 0 } else if size == 0 { 1 } else { 2 }] += 1;
                for i in [0, next(&mut seed) % (size + 1), size, usize::MAX] {
                    let x = next(&mut seed) % 18;
                    let want = actual.clone().and_then(|a| data[a].get(i).copied()).map(|y| y as usize).unwrap_or(fallback);
                    let pos = actual.clone().and_then(|a| data[a].iter().position(|&y| y as usize == x)).unwrap_or(size);
                    unsafe {
                        assert_eq!($index(v.as_ptr(), 4, tags.as_ptr(), tl, data.as_ptr(), dl, i, fallback), want);
                        assert_eq!($position(v.as_ptr(), 4, tags.as_ptr(), tl, data.as_ptr(), dl, x), pos);
                    }
                    fallback = !fallback;
                }
                let value = next(&mut seed) as $ty;
                let changed = unsafe { $overwrite(v.as_ptr(), 4, tags.as_ptr(), tl, data.as_mut_ptr(), dl, value as usize) };
                assert_eq!(changed, usize::from(actual.is_some()));
                if let Some(a) = actual.clone() { expected.2[a].fill(value); }
                assert_eq!((&v, &tags, &data), (&expected.0, &expected.1, &expected.2));
                let first = actual.and_then(|a| data[a].first().copied()).map(|x| x as usize).unwrap_or(fallback);
                let stale = v;
                assert_eq!(unsafe { $drain(v.as_mut_ptr(), 4, tags.as_mut_ptr(), tl, data.as_ptr(), dl, fallback) }, first);
                if let Some(block) = range {
                    expected.0.fill(0);
                    expected.1[block].fill(0);
                }
                assert_eq!(unsafe { $overwrite(stale.as_ptr(), 4, tags.as_ptr(), tl, data.as_mut_ptr(), dl, 1) }, 0);
                assert_eq!((v, tags, data), expected);
            }
            assert!(counts.into_iter().all(|n| n > 500));
        }
    };
}

suite!(bytes, u8, cursors_index8, cursors_position8, cursors_overwrite8, cursors_drain8);
suite!(words, u64, cursors_index64, cursors_position64, cursors_overwrite64, cursors_drain64);

fn main() {
    bytes();
    words();
}
