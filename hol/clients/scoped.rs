include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x62837584950501usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut data = [23u8; 260];
    let initial: [u64; 260] = std::array::from_fn(|_| draw() as u64);
    let mut words = initial;
    let mut model = data;
    for round in 0..32768 {
        let cap = draw() % 257;
        let offset = draw() % 4;
        let len = if round % 5 == 0 { cap } else { draw() % (cap + 1) };
        let room = cap - len;
        let n = draw() % 129;
        let at = [0, usize::MAX, draw() % (cap + 1), draw() % (n + 1)][round % 4];
        let x = draw() % 256;
        let bytes = data[offset..].as_mut_ptr();
        let wp = words[offset..].as_mut_ptr();
        let mut a = PelRecordPelArenaU8 { field_storage: PelBufferU8 { data: bytes, len, cap } };
        let mut b = PelRecordPelArenaU64 { field_storage: PelBufferU64 { data: wp, len, cap } };
        unsafe {
            assert_eq!(scoped_pair(&mut a, n), if n < room { n + 1 } else { 0 });
            assert_eq!(a.field_storage.len, len);
            assert_eq!(scoped_repeat(&mut a, n, at), if len < cap { n.min(at) } else { 0 });
            assert_eq!(a.field_storage.len, len);
            let want = if n <= room && at < n { initial[offset + len + at] as usize } else { 0 };
            assert_eq!(scoped_peek64(&mut b, n, at), want);
            let r = if room == 0 { 0 } else if at == 0 { model[offset + len] = x as u8; x } else { at };
            assert_eq!(scoped_dispatch(&mut a, at, x), r);
        }
        assert_eq!((a.field_storage.data, a.field_storage.len, a.field_storage.cap), (bytes, len, cap));
        assert_eq!((b.field_storage.data, b.field_storage.len, b.field_storage.cap), (wp, len, cap));
        assert_eq!(model, data);
        assert_eq!(initial, words);
    }
}
