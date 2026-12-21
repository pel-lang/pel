include!(env!("PEL_BINDINGS"));

const SLOTS: usize = 32;
const BLOCKS: usize = 97;
const WORDS: usize = SLOTS * 3;
const N: usize = BLOCKS + 1;
type Ticket = [u64; 3];

fn next(state: &mut usize) -> usize {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn available(tags: &[u64; N], units: usize) -> usize {
    if units == 0 || units > BLOCKS { return 0; }
    tags[1..].windows(units).position(|w| w.iter().all(|&v| v == 0)).map_or(0, |p| p + 1)
}

fn main() {
    let mut ledger = [9, 3, 3, 2, 8];
    unsafe {
        assert_eq!(ownedslots_refresh(ledger.as_mut_ptr(), ledger.len(), 1, 1, 3), 0);
        assert_eq!(ownedslots_refresh(ledger.as_mut_ptr(), ledger.len(), 2, 1, 3), 0);
        assert_eq!(ownedslots_refresh(ledger.as_mut_ptr(), ledger.len(), 1, 2, 3), 10);
        assert_eq!(ownedslots_refresh(ledger.as_mut_ptr(), ledger.len(), 1, 2, 3), 0);
    }
    assert_eq!(ledger, [10, 10, 10, 2, 8]);
    macro_rules! run {
        ($ty:ty, $open:ident, $close:ident, $read:ident, $write:ident, $give:ident, $shift:ident) => {{
            const SCALE: usize = 64 / std::mem::size_of::<$ty>();
            let mut seed = 0x93cd01ffa621b7;
            let mut tags = [0u64; N];
            let mut expected = tags;
            let mut table = [0u64; WORDS];
            let mut owners = [[0u64; 3]; SLOTS];
            let mut stale: Ticket = [0; 3];
            let mut data = [0 as $ty; BLOCKS * SCALE];
            let mut model = data;
            let mut coverage = [0usize; 8];
            for _ in 0..65536 {
                let i = next(&mut seed) % SLOTS;
                let j = (i + 1 + next(&mut seed) % (SLOTS - 1)) % SLOTS;
                let src = 3 * i;
                let dst = 3 * j;
                let a = owners[i];
                let p = a[0] as usize;
                let len = a[1] as usize;
                let units = len.div_ceil(SCALE);
                let base = p.saturating_sub(1) * SCALE;
                let op = next(&mut seed) % 11;
                let ptr = table.as_mut_ptr();
                unsafe {
                    match op {
                        0..=2 if p == 0 => {
                            let n = next(&mut seed) % (10 * SCALE);
                            let need = n.div_ceil(SCALE);
                            let at = available(&expected, need);
                            assert_eq!($open(ptr.add(src), 3, tags.as_mut_ptr(), N, n), at);
                            if at > 0 {
                                expected[0] += 1;
                                let fresh = expected[0];
                                expected[at..at+need].fill(fresh);
                                owners[i] = [at as u64, n as u64, fresh];
                            }
                            coverage[(at == 0) as usize] += 1;
                        }
                        3 | 4 if p != 0 => {
                            assert_eq!($close(ptr.add(src), 3, tags.as_mut_ptr(), N), 1);
                            stale = a;
                            owners[i] = [0; 3];
                            expected[p..p+units].fill(0);
                            coverage[2] += 1;
                        }
                        5..=7 => {
                            let code = if owners[j][0] != 0 { 1 } else if p == 0 { 2 } else { 0 };
                            let rc = if op == 5 {
                                $give(ptr.add(src), 3, ptr.add(dst), 3, tags.as_mut_ptr(), N)
                            } else {
                                $shift(ptr, WORDS, tags.as_mut_ptr(), N, src, dst)
                            };
                            assert_eq!(rc, code);
                            if rc == 0 {
                                stale = a;
                                owners[i] = [0; 3];
                                expected[0] += 1;
                                let fresh = expected[0];
                                expected[p..p+units].fill(fresh);
                                owners[j] = [a[0], a[1], fresh];
                            }
                            coverage[3 + rc] += 1;
                        }
                        8 | 9 if p != 0 => {
                            let k = next(&mut seed) % (len + SCALE);
                            let x = next(&mut seed) as $ty;
                            assert_eq!($write(ptr.add(src), 3, tags.as_ptr(), N, data.as_mut_ptr(), data.len(), k, x as usize), (k < len) as usize);
                            if k < len { model[base+k] = x; }
                            let value = if k < len { model[base+k] as usize } else { 999 };
                            assert_eq!($read(ptr.add(src), 3, tags.as_ptr(), N, data.as_ptr(), data.len(), k, 999), value);
                            coverage[6] += 1;
                        }
                        _ if stale[0] != 0 => {
                            let mut ghost = stale;
                            assert_eq!($close(ghost.as_mut_ptr(), 3, tags.as_mut_ptr(), N), 0);
                            assert_eq!($write(ghost.as_ptr(), 3, tags.as_ptr(), N, data.as_mut_ptr(), data.len(), 0, 111), 0);
                            assert_eq!($read(ghost.as_ptr(), 3, tags.as_ptr(), N, data.as_ptr(), data.len(), 0, 999), 999);
                            assert_eq!($give(ghost.as_mut_ptr(), 3, ptr.add(src), 3, tags.as_mut_ptr(), N), if p == 0 { 2 } else { 1 });
                            assert_eq!(ghost, stale);
                            coverage[7] += 1;
                        }
                        _ => {}
                    }
                }
                assert_eq!(owners.as_flattened(), table.as_slice());
                assert_eq!(tags, expected);
                assert_eq!(data, model);
            }
            for (i, slot) in table.chunks_exact_mut(3).enumerate() {
                let live = (owners[i][0] != 0) as usize;
                assert_eq!(unsafe { $close(slot.as_mut_ptr(), 3, tags.as_mut_ptr(), N) }, live);
            }
            assert!(table.iter().chain(&tags[1..]).all(|&v| v == 0));
            assert!(coverage.iter().all(|&n| n > 100));
        }};
    }
    run!(u8, ownedslots_open_slot8, ownedslots_close_slot8, ownedslots_read_slot8,
         ownedslots_write_slot8, ownedslots_transfer8, ownedslots_move_slot8);
    run!(u64, ownedslots_open_slot64, ownedslots_close_slot64, ownedslots_read_slot64,
         ownedslots_write_slot64, ownedslots_transfer64, ownedslots_move_slot64);
}
