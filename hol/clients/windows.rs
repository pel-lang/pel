include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0xa2f7_5a5a_9c8d_712bu64;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for trial in 0..16384 {
        let mut data: [u64; 66] = std::array::from_fn(|_| draw());
        let mut expected = data;
        let cap = draw() as usize % 65;
        let len = draw() as usize % (cap + 1);
        let i = if trial % 31 == 0 { usize::MAX } else { draw() as usize % (cap + 2) };
        let ptr = data[1..].as_mut_ptr();
        let mut v = PelRecordCells { field_items: PelBufferU64 { data: ptr, len, cap } };
        let old = draw();
        let mut out = old;
        assert_eq!(unsafe { windows_read(&mut v, i, &mut out, 1) }, len);
        assert_eq!(out, expected[1..][..len].get(i).copied().unwrap_or(old));
        assert_eq!(data, expected);
        let value = draw();
        assert_eq!(unsafe { windows_write(&mut v, i, value as usize) }, len);
        if i < len {
            expected[i + 1] = value;
        }
        assert_eq!(data, expected);
        assert_eq!((v.field_items.data, v.field_items.len, v.field_items.cap), (ptr, len, cap));
    }
}
