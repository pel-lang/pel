include!(env!("PEL_BINDINGS"));

use std::collections::{BTreeMap, VecDeque};

fn next(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn free(table: &[u64]) -> usize {
    let mut cells = 1..table.len();
    if cfg!(pel_high) { cells.rfind(|&i| table[i] == 0) } else { cells.find(|&i| table[i] == 0) }.unwrap_or(0)
}

macro_rules! check {
    ($name:ident, $ty:ty, $put:ident, $change:ident, $read:ident, $enqueue:ident, $dequeue:ident) => {
        unsafe fn $name(n: usize) {
            let mut seed = 0xc1dc255fafa8ae99usize;
            let mut tags = vec![0u64; n];
            let mut keys = tags.clone();
            let mut items = vec![0 as $ty; n];
            let mut table = tags.clone();
            let mut names = keys.clone();
            let mut values = items.clone();
            let mut map = BTreeMap::<usize, (usize, usize, $ty)>::new();
            let mut dead = Vec::new();
            for _ in 0..8192 {
                let k = next(&mut seed) % (n + 4);
                let value = next(&mut seed) as $ty;
                let (p, id, old) = map.get(&k).copied().unwrap_or_default();
                let found = collections_find(tags.as_ptr(), n, keys.as_ptr(), n, k);
                assert_eq!(found, p);
                assert_eq!(collections_resolve(tags.as_ptr(), n, id), p);
                let got = $read(tags.as_ptr(), n, items.as_ptr(), n, p, id, 77);
                assert_eq!(got, if p == 0 { 77 } else { old as usize });
                match next(&mut seed) % 4 {
                    0 => {
                        assert_eq!(collections_erase(tags.as_mut_ptr(), n, keys.as_ptr(), n, k), p);
                        if p != 0 {
                            map.remove(&k);
                            table[p] = 0;
                            dead.push((p, id));
                        }
                    }
                    1 => {
                        let ok = $change(tags.as_ptr(), n, items.as_mut_ptr(), n, p, id, value as usize);
                        assert_eq!(ok, usize::from(p != 0));
                        if p != 0 {
                            map.insert(k, (p, id, value));
                            values[p] = value;
                        }
                    }
                    _ => {
                        let q = if p == 0 { free(&table) } else { p };
                        assert_eq!($put(tags.as_mut_ptr(), n, keys.as_mut_ptr(), n, items.as_mut_ptr(),
                                        n, k, value as usize), q);
                        if q != 0 {
                            if p == 0 {
                                table[0] += 1;
                                table[q] = table[0];
                                names[q] = k as u64;
                            }
                            values[q] = value;
                            map.insert(k, (q, table[q] as usize, value));
                        }
                    }
                }
                if !dead.is_empty() {
                    let (slot, stale) = dead[next(&mut seed) % dead.len()];
                    assert_eq!(collections_detach(tags.as_mut_ptr(), n, slot, stale), 0);
                    assert_eq!($change(tags.as_ptr(), n, items.as_mut_ptr(), n, slot, stale, 99), 0);
                    assert_eq!($read(tags.as_ptr(), n, items.as_ptr(), n, slot, stale, 91), 91);
                    assert_eq!(collections_resolve(tags.as_ptr(), n, stale), 0);
                }
                assert_eq!((&tags, &keys, &items), (&table, &names, &values));
            }
            tags.fill(0);
            table.fill(0);
            let mut fifo = VecDeque::new();
            for _ in 0..8192 {
                let f = fifo.front().map_or(0, |&(i, _)| i);
                assert_eq!(collections_front(tags.as_ptr(), n), f);
                if next(&mut seed) % 5 < 3 {
                    let value = next(&mut seed) as $ty;
                    let p = free(&table);
                    assert_eq!($enqueue(tags.as_mut_ptr(), n, items.as_mut_ptr(), n, value as usize), p);
                    if p != 0 {
                        table[0] += 1;
                        table[p] = table[0];
                        values[p] = value;
                        fifo.push_back((p, value));
                    }
                } else {
                    let mut out = [42 as $ty, 67 as $ty];
                    let (p, value) = fifo.pop_front().unwrap_or((0, 42));
                    assert_eq!($dequeue(tags.as_mut_ptr(), n, items.as_ptr(), n, out.as_mut_ptr(), 2), p);
                    assert_eq!(out, [value, 67]);
                    if p != 0 { table[p] = 0; }
                }
                assert_eq!((&tags, &items), (&table, &values));
            }
        }
    }
}

check!(narrow, u8, collections_put8, collections_change8, collections_read8, collections_enqueue8, collections_dequeue8);
check!(wide, u64, collections_put64, collections_change64, collections_read64, collections_enqueue64, collections_dequeue64);

unsafe fn graph() {
    const N: usize = 19;
    const E: usize = 31;
    let mut seed = 0xc9185284663db89busize;
    let mut items = [0u64; N];
    let mut nodes = [0u64; N];
    let mut edges = [0u64; E];
    let mut pairs = [0u64; E * 2];
    let mut live = [0u64; N];
    let mut links = [0u64; E];
    let mut endpoints = [0u64; E * 2];
    let mut removed = Vec::new();
    let mut counts = [0; 5];
    for step in 0..32768 {
        let p = next(&mut seed) % (N - 1) + 1;
        let q = next(&mut seed) % (N - 1) + 1;
        let e = next(&mut seed) % (E - 1) + 1;
        match next(&mut seed) % 7 {
            0 => {
                let slot = free(&live);
                assert_eq!(collections_enqueue64(nodes.as_mut_ptr(), N, items.as_mut_ptr(), N, step), slot);
                if slot > 0 {
                    live[0] += 1;
                    live[slot] = live[0];
                }
            }
            1 => {
                let id = live[p];
                assert_eq!(collections_detach(nodes.as_mut_ptr(), N, p, id as usize), usize::from(id != 0));
                live[p] = 0;
            }
            2 | 3 => {
                let (src, dst) = (live[p], live[q]);
                let slot = if src != 0 && dst != 0 { free(&links) } else { 0 };
                assert_eq!(collections_connect(nodes.as_ptr(), N, edges.as_mut_ptr(), E,
                                               pairs.as_mut_ptr(), E * 2, src as usize, dst as usize), slot);
                if slot != 0 {
                    links[0] += 1;
                    links[slot] = links[0];
                    endpoints[2 * slot] = src;
                    endpoints[2 * slot + 1] = dst;
                    counts[0] += 1;
                } else { counts[1] += 1; }
            }
            _ => {
                let id = links[e] as usize;
                let (src, dst) = (endpoints[2 * e], endpoints[2 * e + 1]);
                let visible = id != 0 && live[1..].contains(&src) && live[1..].contains(&dst);
                let target = collections_target(nodes.as_ptr(), N, edges.as_ptr(), E, pairs.as_ptr(), E * 2, e, id);
                assert_eq!(target, if visible { dst as usize } else { 0 });
                if visible { counts[2] += 1; }
                let ok = collections_prune(nodes.as_ptr(), N, edges.as_mut_ptr(), E, pairs.as_ptr(), E * 2, e, id);
                assert_eq!(ok, usize::from(id != 0 && !visible));
                if ok != 0 {
                    links[e] = 0;
                    removed.push((e, id));
                    counts[3] += 1;
                }
                if !removed.is_empty() {
                    let (s, old) = removed[next(&mut seed) % removed.len()];
                    assert_eq!(collections_target(nodes.as_ptr(), N, edges.as_ptr(), E, pairs.as_ptr(), E * 2, s, old), 0);
                    assert_eq!(collections_prune(nodes.as_ptr(), N, edges.as_mut_ptr(), E, pairs.as_ptr(), E * 2, s, old), 0);
                    if links[s] != 0 { counts[4] += 1; }
                }
            }
        }
        assert_eq!((nodes, edges, pairs), (live, links, endpoints));
    }
    assert!(counts.iter().all(|&n| n > 100));
}

fn main() {
    unsafe {
        for n in [1, 2, 13, 64] {
            narrow(n);
            wide(n);
        }
        graph();
    }
}
