include!(env!("PEL_BINDINGS"));

fn next(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn main() {
    const N: usize = 29;
    let mut seed = 0xdeed1248a193bca7;
    for k in 0..65536 {
        let len = next(&mut seed) % (N + 1);
        let used = next(&mut seed) % (len + 1);
        let at = if k % 19 == 0 { usize::MAX } else { next(&mut seed) % (len + 2) };
        let t = next(&mut seed) % N + 1;
        let mut tags: [u64; N] = std::array::from_fn(|_| (next(&mut seed) % 4) as u64);
        tags[0] = match k % 13 { 0 => u64::MAX, 1 => u64::MAX - 1, _ => 8 };
        let mut after = tags;
        let fits = tags[0] < u64::MAX && tags[1..t].contains(&0);
        after[0] += u64::from(fits);
        let expected = if !fits { usize::MAX } else if at < used { used } else { at };
        let width = if k % 43 == 0 { usize::MAX } else { next(&mut seed) % (N + 1) };
        let p = if width > 0 && width < t && tags[0] < u64::MAX {
            tags[1..t].windows(width).position(|part| part.iter().all(|&v| v == 0))
                .map_or(0, |offset| offset + 1)
        } else { 0 };
        let mut allocation = tags;
        assert_eq!(unsafe { guards_reserve_once(allocation.as_mut_ptr(), t, width) }, p);
        let mut retired = tags;
        retired[0] += u64::from(p != 0);
        assert_eq!(allocation, retired);
        let x = next(&mut seed);
        let y = next(&mut seed);
        macro_rules! check {
            ($ty:ty, $nested:ident, $walk:ident, $clear:ident) => {{
                let x = x as $ty as usize;
                let y = y as $ty as usize;
                let mut storage: [$ty; N] = std::array::from_fn(|_| next(&mut seed) as $ty);
                let mut model = storage;
                let mut table = tags;
                let data = storage.as_mut_ptr();
                if at < len {
                    assert_eq!(unsafe { $nested(data, len, at, x, y) }, y);
                    assert_eq!(storage, model);
                }
                assert_eq!(unsafe { $walk(data, len, at, x) }, at.min(len));
                assert_eq!(storage, model);
                assert_eq!(unsafe { $clear(data, len, used, table.as_mut_ptr(), t, at) }, expected);
                if fits && at < used { model[at] = 0; }
                assert_eq!(storage, model);
                assert_eq!(table, after);
            }};
        }
        check!(u8, guards_nested8, guards_walk8, guards_clear8);
        check!(u64, guards_nested64, guards_walk64, guards_clear64);
    }
}
