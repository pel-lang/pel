include!(env!("PEL_BINDINGS"));

fn available(tags: &[u64], old: usize, size: usize, count: usize) -> usize {
    if count == 0 || count >= tags.len() { return 0; }
    (1..=tags.len() - count).map(|p| if cfg!(pel_high) { tags.len() - count + 1 - p } else { p }).find(|&q| {
        (q..q + count).all(|j| tags[j] == 0 || (old..old + size).contains(&j))
    }).unwrap_or(0)
}

macro_rules! exercise {
    ($name:ident, $t:ty, $get:ident, $push:ident, $pop:ident, $insert:ident, $remove:ident, $resize:ident) => {
        fn $name(len: usize, steps: usize) {
            let mut tags = vec![0u64; len];
            let mut bytes = vec![17 as $t; len];
            let mut table = tags.clone();
            let mut model = bytes.clone();
            let mut vectors = vec![[0u64; 4]; 11];
            let mut content = vec![Vec::<$t>::new(); vectors.len()];
            let mut dead = Vec::<[u64; 4]>::new();
            let mut seed = 0x43192a755acddd37usize;
            let mut counts = [0usize; 9];
            for step in 0..steps {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let which = (seed >> 4) % vectors.len();
                let actual = &mut vectors[which];
                let x = &mut content[which];
                let mut expected = *actual;
                let p = expected[0] as usize;
                let size = expected[1] as usize;
                let n = x.len();
                let i = (seed >> 21) % (n + 2);
                let value = (seed >> 1) as $t;
                let map = tags.as_mut_ptr();
                let data = bytes.as_mut_ptr();
                let v = actual.as_mut_ptr();
                let action = seed & 15;
                unsafe {
                    if p == 0 {
                        let count = 1 + (seed >> 27) % 6;
                        let q = available(&table, 0, 0, count);
                        assert_eq!(gvec_start(v, 4, map, len, count), q);
                        if q != 0 {
                            table[0] += 1;
                            let id = table[0];
                            table[q..q + count].fill(id);
                            expected = [q as u64, count as u64, id, 0];
                        }
                    } else if action <= 10 {
                        let grow = action < 5;
                        let insert = (5..=8).contains(&action);
                        let valid = !insert || i <= n;
                        let count = if insert || grow {
                            if n == size { 2 * size } else { size }
                        } else {
                            n + (seed >> 36) % 17
                        };
                        let move_it = !(grow || insert) || count != size;
                        let q = if !valid { 0 } else if move_it { available(&table, p, size, count) } else { p };
                        let got = if grow {
                            $push(v, 4, map, len, data, len, value as usize)
                        } else if insert {
                            $insert(v, 4, map, len, data, len, i, value as usize)
                        } else {
                            $resize(v, 4, map, len, data, len, count)
                        };
                        assert_eq!(got, q, "round {}", step);
                        if q == 0 {
                            counts[0] += 1;
                        } else {
                            if move_it {
                                dead.push(expected);
                                table[p..p + size].fill(0);
                                table[0] += 1;
                                let id = table[0];
                                table[q..q + count].fill(id);
                                expected = [q as u64, count as u64, id, n as u64];
                                model.copy_within(p..p + size.min(count), q);
                                counts[1] += usize::from(p != q);
                                counts[2] += usize::from(p != q && p < q + count && q < p + size);
                            }
                            if grow || insert {
                                x.insert(if grow { n } else { i }, value);
                                expected[3] += 1;
                                model[q..q + n + 1].copy_from_slice(x);
                                counts[3 + usize::from(insert)] += 1;
                            }
                        }
                    } else if action <= 12 {
                        let removed = $remove(v, 4, map, len, data, len, i);
                        assert_eq!(removed, usize::from(i < n));
                        if i < n {
                            x.remove(i);
                            expected[3] -= 1;
                            model[p..p + n - 1].copy_from_slice(x);
                            counts[5] += 1;
                        }
                    } else if action == 13 {
                        let last = $pop(v, 4, map, len, data, len, 97);
                        assert_eq!(last, x.pop().map(|b| b as usize).unwrap_or(97));
                        if n != 0 {
                            expected[3] -= 1;
                            counts[6] += 1;
                        }
                    } else if action == 14 {
                        assert_eq!($get(v, 4, map, len, data, len, i, 517), x.get(i).map(|&b| b as usize).unwrap_or(517));
                        counts[7] += 1;
                    } else {
                        assert_eq!(gvec_drop(v, 4, map, len), 1);
                        dead.push(expected);
                        x.clear();
                        table[p..p + size].fill(0);
                        expected = [0; 4];
                    }
                    if step % 11 == 0 && !dead.is_empty() {
                        let mut stale = dead[(seed >> 32) % dead.len()];
                        let old = stale;
                        let bad = stale.as_mut_ptr();
                        let cap = old[1] as usize;
                        assert_eq!($push(bad, 4, map, len, data, len, 13), 0);
                        assert_eq!($insert(bad, 4, map, len, data, len, 0, 19), 0);
                        assert_eq!($resize(bad, 4, map, len, data, len, cap), 0);
                        assert_eq!($get(bad, 4, map, len, data, len, 0, 571), 571);
                        assert_eq!($remove(bad, 4, map, len, data, len, 0), 0);
                        assert_eq!($pop(bad, 4, map, len, data, len, 431), 431);
                        assert_eq!(gvec_drop(bad, 4, map, len), 0);
                        assert_eq!(old, stale);
                        counts[8] += 1;
                    }
                }
                assert_eq!(expected, *actual);
                assert_eq!(tags, table);
                assert_eq!(bytes, model);
                for (state, items) in vectors.iter().zip(&content) {
                    let q = state[0] as usize;
                    assert_eq!(state[3] as usize, items.len());
                    assert_eq!(&bytes[q..q + items.len()], items);
                }
            }
            for v in &mut vectors {
                if v[0] != 0 {
                    assert_eq!(unsafe { gvec_drop(v.as_mut_ptr(), 4, tags.as_mut_ptr(), len) }, 1);
                }
                assert_eq!(*v, [0; 4]);
            }
            assert!(tags[1..].iter().all(|id| *id == 0));
            assert!(counts.iter().all(|n| *n > 0), "{:?}", counts);
        }
    };
}

exercise!(narrow, u8, gvec_get8, gvec_push8, gvec_pop8, gvec_insert8, gvec_remove8, gvec_resize8);
exercise!(wide, u64, gvec_get64, gvec_push64, gvec_pop64, gvec_insert64, gvec_remove64, gvec_resize64);

fn main() {
    narrow(193, 32768);
    wide(97, 32768);
}
