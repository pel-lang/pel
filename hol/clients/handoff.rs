include!(env!("PEL_BINDINGS"));

const ROOM: usize = 160;

fn main() {
    let mut seed = 0x6a09_e667_f3bc_c908usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut seen = [0usize; 9];
    for round in 0..65536 {
        let op = round % 9;
        let cap = if op == 5 { 2 + draw() % 63 } else { draw() % 65 };
        let len = draw() % (cap + 1);
        let mut count = match draw() % 4 {
            0 => cap - len,
            1 => cap - len + 1,
            _ => draw() % 70,
        };
        count = match op {
            3 | 4 => count.min(cap),
            5 => count.min(cap - 2),
            6 | 7 => count.min(cap / 2),
            _ => count,
        };
        let mark = [0, 1, usize::MAX][draw() % 3];
        let offset = draw() % 16;
        let source: [u64; ROOM] = std::array::from_fn(|_| draw() as u64);
        let input = source.map(|x| x as u8);
        let original: [u64; ROOM] = std::array::from_fn(|_| draw() as u64);
        let start = draw() % 16;
        let src = &source[start..start + count];
        let mut words = original;
        let mut bytes = original.map(|x| x as u8);
        let mut expected = original;
        let region = &mut expected[offset..offset + cap];
        let (owned, target) = match op {
            0 | 1 | 2 => {
                let used = if op == 2 { 0 } else { len };
                let mut kept: Vec<u64> = region[..used].to_vec();
                if src.len() <= cap - used {
                    kept.extend_from_slice(src);
                }
                region[..kept.len()].copy_from_slice(&kept);
                (true, kept.len())
            }
            3 | 4 => {
                if op == 3 {
                    region[..count].copy_from_slice(src);
                } else {
                    region[..count].fill(source[start]);
                }
                (false, count)
            }
            5 => {
                let mut out = vec![];
                if mark != 0 {
                    out.push(source[0]);
                }
                out.extend_from_slice(src);
                out.push(source[0]);
                region[..out.len()].copy_from_slice(&out);
                (false, out.len())
            }
            6 | 7 => {
                region[..count].copy_from_slice(src);
                region[count..2 * count].copy_from_slice(src);
                (false, 2 * count)
            }
            _ => {
                if count <= cap {
                    region[..count].copy_from_slice(src);
                    (false, count)
                } else {
                    (false, 0)
                }
            }
        };
        let (r8, r64) = unsafe {
            let b = bytes.as_mut_ptr().add(offset);
            let w = words.as_mut_ptr().add(offset);
            let (i, s) = (input.as_ptr().add(start), source.as_ptr().add(start));
            match op {
                0 => (handoff_push_all8(b, cap, len, i, count), handoff_push_all64(w, cap, len, s, count)),
                1 => (handoff_append8(b, cap, len, i, count), handoff_append64(w, cap, len, s, count)),
                2 => (handoff_start8(b, cap, i, count), handoff_start64(w, cap, s, count)),
                3 => (handoff_copy8(b, cap, i, count), handoff_copy64(w, cap, s, count)),
                4 => (handoff_fill8(b, cap, i, 1, count), handoff_fill64(w, cap, s, 1, count)),
                5 => (
                    handoff_tagged8(b, cap, i, count, (source[0] & 255) as usize, mark),
                    handoff_tagged64(w, cap, s, count, source[0] as usize, mark),
                ),
                6 => (handoff_twice8(b, cap, i, count), handoff_twice64(w, cap, s, count)),
                7 => (handoff_chain8(b, cap, i, count), handoff_twice64(w, cap, s, count)),
                _ => (handoff_reserved8(b, cap, i, count), handoff_reserved64(w, cap, s, count)),
            }
        };
        assert_eq!((r8, r64), (target, target), "operation {op}");
        let checked = |j: usize| !owned || j < offset + target || j >= offset + cap;
        for j in (0..ROOM).filter(|&j| checked(j)) {
            assert_eq!(words[j], expected[j], "operation {op} word {j}");
            assert_eq!(bytes[j], expected[j] as u8, "operation {op} byte {j}");
        }
        assert_eq!(input, source.map(|x| x as u8));
        seen[op] += 1;
    }
    assert!(seen.into_iter().all(|n| n > 0));
}
