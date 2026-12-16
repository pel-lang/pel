include!(env!("PEL_BINDINGS"));

fn grow(mut model: [u64; 64], cap: usize, mut used: usize, mut base: usize, n: usize, x: u64) {
    let mut words = model;
    let mut bytes = words.map(|v| v as u8);
    let mut wide = words[base..][..n].to_vec();
    let mut narrow = bytes[base..][..n].to_vec();
    let bp = bytes.as_mut_ptr();
    let wp = words.as_mut_ptr();
    let mut a = PelRecordPelArenaU8 { field_storage: PelBufferU8 { data: bp, len: used, cap } };
    let mut z = PelRecordPelArenaU64 { field_storage: PelBufferU64 { data: wp, len: used, cap } };
    for j in 0..8 {
        let value = x.rotate_left(3 * j);
        let n = wide.len();
        let (left, right) = unsafe {
            (vecuse_grow_push8(&mut a, base, n, value as u8 as usize),
             vecuse_grow_push64(&mut z, base, n, value as usize))
        };
        let dest = if base + n == used { base } else { used };
        let mut result = 0;
        if n < cap - dest {
            wide.push(value);
            narrow.push(value as u8);
            base = dest;
            used = base + wide.len();
            result = base + 1;
            model[base..used].copy_from_slice(&wide);
        }
        assert_eq!((left, right), (result, result));
        assert_eq!((a.field_storage.data, a.field_storage.len, a.field_storage.cap), (bp, used, cap));
        assert_eq!((z.field_storage.data, z.field_storage.len, z.field_storage.cap), (wp, used, cap));
        assert_eq!(&words[base..][..wide.len()], &wide);
        assert_eq!(&bytes[base..][..narrow.len()], &narrow);
        assert_eq!(words, model);
        assert_eq!(bytes, model.map(|v| v as u8));
    }
}

fn main() {
    let mut seed = 0x513a_fa3e_72cb_7267usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..65_536 {
        let mut model: [u64; 64] = std::array::from_fn(|_| draw() as u64);
        let room = draw() % (model.len() + 1);
        let used = draw() % (room + 1);
        let offset = draw() % (used + 1);
        let live_len = if draw() & 1 == 0 { used - offset } else { draw() % (used - offset + 1) };
        grow(model, room, used, offset, live_len, draw() as u64);
        let base = 1 + draw() % 12;
        let cap = draw() % (model.len() - base);
        let len = draw() % (cap + 1);
        let mut live = model[base..][..len].to_vec();
        let mut words = model;
        let mut bytes = words.map(|x| x as u8);
        let bp = bytes[base..].as_mut_ptr();
        let wp = words[base..].as_mut_ptr();
        let mut a = PelRecordByteStack { field_stack: PelBufferU8 { data: bp, len, cap } };
        let mut w = PelRecordWordStack { field_stack: PelBufferU64 { data: wp, len, cap } };
        for _ in 0..24 {
            let index = match draw() % 8 {
                0 => usize::MAX,
                1 => len,
                2 => cap,
                _ => draw() % (len + 1),
            };
            let x = draw() as u64;
            let mut prev = !x;
            let mut b = [17, prev as u8, 31];
            let mut z = [17, prev, 31];
            let (rb, rw) = unsafe {
                if draw() & 1 == 0 {
                    if let Some(v) = live.get_mut(index) { prev = std::mem::replace(v, x); }
                    (vecuse_exchange8(&mut a, index, x as u8 as usize, &mut b[1], 1),
                     vecuse_exchange64(&mut w, index, x as usize, &mut z[1], 1))
                } else {
                    if let Some(v) = live.last_mut() { prev = std::mem::replace(v, x); }
                    (vecuse_replace8(&mut a, x as u8 as usize, &mut b[1], 1),
                     vecuse_replace64(&mut w, x as usize, &mut z[1], 1))
                }
            };
            model[base..][..len].copy_from_slice(&live);
            assert_eq!((rb, rw), (len, len));
            assert_eq!(b, [17, prev as u8, 31]);
            assert_eq!(z, [17, prev, 31]);
            assert_eq!((a.field_stack.data, a.field_stack.len, a.field_stack.cap), (bp, len, cap));
            assert_eq!((w.field_stack.data, w.field_stack.len, w.field_stack.cap), (wp, len, cap));
            assert_eq!(words, model);
            assert_eq!(bytes, model.map(|x| x as u8));
        }
    }
}
