include!(env!("PEL_BINDINGS"));

fn main() {
    let mut data = [41u8; 128];
    let mut keys = [u64::MAX; 128];
    let mut seed = 0xe02d387d1912e4cfusize;
    for i in 0..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let dn = 2 + i % 127;
        let kn = 1 + seed.rotate_left(16) % 128;
        let k = seed % kn;
        let pos = seed.rotate_left(31) % kn.min(dn);
        let prior = keys;
        let mut expected = data;
        let mut wanted = keys;
        let (p, q) = (data.as_mut_ptr(), keys.as_mut_ptr());
        let mut table = PelRecordTable {
            field_data: PelBufferU8 { data: p, len: dn, cap: 128 },
            field_keys: PelBufferU64 { data: q, len: kn, cap: 128 },
        };
        unsafe {
            assert_eq!(fieldviews_key(&mut table, k), prior[k] as usize);
            assert_eq!(data, expected);
            assert_eq!(keys, wanted);
            let value = (seed >> 11) & 255;
            assert_eq!(fieldviews_pair(&mut table, pos, value), prior[pos] as usize);
            expected[pos] = value as u8;
            wanted[pos] = value as u64;
            assert_eq!(data, expected);
            assert_eq!(keys, wanted);
            assert_eq!((table.field_keys.data, table.field_keys.len, table.field_keys.cap), (q, kn, 128));
            let mut buffer = PelRecordBuffer { field_data: table.field_data };
            assert_eq!(fieldviews_write(&mut buffer, pos, seed & 255), expected[pos] as usize);
            expected[pos] = seed as u8;
            assert_eq!(data, expected);
            assert_eq!(fieldviews_rotate(&mut buffer), expected[0] as usize);
            expected.swap(0, 1);
            assert_eq!(data, expected);
            assert_eq!((buffer.field_data.data, buffer.field_data.len, buffer.field_data.cap), (p, dn, 128));
        }
    }
}
