include!(env!("PEL_BINDINGS"));

fn next(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

#[derive(Clone, Copy)]
struct Handle {
    offset: usize,
    length: usize,
    id: usize,
}

const SLOTS: usize = 127;
const TABLE: usize = SLOTS + 1;

fn choose(tags: &[u64], count: usize, previous: u64) -> usize {
    if count == 0 || count > SLOTS || tags[0] == u64::MAX { return 0; }
    tags[1..].windows(count)
        .position(|window| window.iter().all(|&id| id == 0 || id == previous))
        .map_or(0, |start| start + 1)
}

fn main() {
    macro_rules! exercise {
        ($ty:ty, $span:ident, $allocate:ident, $check:ident, $release:ident, $resize:ident, $read:ident, $write:ident) => {{
            const SCALE: usize = 64 / std::mem::size_of::<$ty>();
            const N: usize = SLOTS * SCALE;
            let mut seed = 0xc32c76b354421212;
            let mut live = [None::<Handle>; 27];
            let mut tags = [0u64; TABLE];
            let mut model = tags;
            let mut data: [$ty; N] = std::array::from_fn(|_| next(&mut seed) as $ty);
            let mut expected = data;
            let mut moved = 0;
            let mut failed = 0;
            let mut reused = 0;
            let mut previous = None::<Handle>;
            for step in 0..65536 {
                let slot = next(&mut seed) % live.len();
                let request = match step % 97 {
                    0 => usize::MAX,
                    1 => 0,
                    2 => N + 1,
                    _ => next(&mut seed) % (12 * SCALE) + 1,
                };
                let units = request.div_ceil(SCALE);
                let p = tags.as_mut_ptr();
                let a = data.as_mut_ptr();
                assert_eq!(unsafe { $span(request) }, units);
                if let Some(h) = live[slot] {
                    let Handle { offset, length, id } = h;
                    let range = offset..offset + length.div_ceil(SCALE);
                    assert_eq!(unsafe { $check(p, TABLE, offset, length, id) }, 1);
                    match next(&mut seed) % 5 {
                        0 => {
                            assert_eq!(unsafe { $release(p, TABLE, offset, length, id) }, 1);
                            model[range].fill(0);
                            live[slot] = None;
                            previous = Some(h);
                        }
                        1 | 2 => {
                            let q = choose(&model, units, id as u64);
                            assert_eq!(unsafe { $resize(p, TABLE, a, N, offset, length, id, request) }, q);
                            if q != 0 {
                                let from = (offset - 1) * SCALE;
                                let dest = (q - 1) * SCALE;
                                expected.copy_within(from..from + request.min(length), dest);
                                model[range].fill(0);
                                model[0] += 1;
                                let issued = model[0];
                                model[q..q + units].fill(issued);
                                live[slot] = Some(Handle { offset: q, length: request, id: issued as usize });
                                previous = Some(h);
                                moved += usize::from(q != offset);
                            } else { failed += 1; }
                        }
                        3 => {
                            let at = (offset - 1) * SCALE + next(&mut seed) % length;
                            let value = next(&mut seed) as $ty;
                            assert_eq!(unsafe { $write(p, TABLE, a, N, id, at, value as usize) }, 1);
                            expected[at] = value;
                            assert_eq!(unsafe { $read(p, TABLE, a, N, id, at, 0) }, value as usize);
                        }
                        _ => {
                            let invalid = range.len().saturating_sub(1) * SCALE;
                            assert_eq!(unsafe { $release(p, TABLE, offset, invalid, id) }, 0);
                            assert_eq!(unsafe { $resize(p, TABLE, a, N, offset, invalid, id, request) }, 0);
                        }
                    }
                } else {
                    let q = choose(&model, units, 0);
                    assert_eq!(unsafe { $allocate(p, TABLE, request) }, q);
                    if q != 0 {
                        model[0] += 1;
                        let id = model[0];
                        model[q..q + units].fill(id);
                        live[slot] = Some(Handle { offset: q, length: request, id: id as usize });
                    } else { failed += 1; }
                }
                if let Some(h) = previous {
                    reused += usize::from(model[h.offset] != 0);
                    let at = (h.offset - 1) * SCALE;
                    assert_eq!(unsafe { $check(p, TABLE, h.offset, h.length, h.id) }, 0);
                    assert_eq!(unsafe { $write(p, TABLE, a, N, h.id, at, 1) }, 0);
                    assert_eq!(unsafe { $read(p, TABLE, a, N, h.id, at, usize::MAX) }, usize::MAX);
                    assert_eq!(unsafe { $release(p, TABLE, h.offset, h.length, h.id) }, 0);
                }
                assert_eq!(tags, model);
                assert_eq!(data, expected);
            }
            assert!(moved > 100 && failed > 100 && reused > 100);
            for h in live.into_iter().flatten() {
                assert_eq!(unsafe { $release(tags.as_mut_ptr(), TABLE, h.offset, h.length, h.id) }, 1);
            }
            assert!(tags[1..].iter().all(|&id| id == 0));
        }};
    }
    exercise!(u8, extents_span8, extents_allocate8, extents_check8, extents_release8,
              extents_resize8, extents_read8, extents_write8);
    exercise!(u64, extents_span64, extents_allocate64, extents_check64, extents_release64,
              extents_resize64, extents_read64, extents_write64);
}
