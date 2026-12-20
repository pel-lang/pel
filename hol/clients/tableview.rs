include!(env!("PEL_BINDINGS"));

fn main() {
    let mut bytes = [89u8; 1056];
    let mut expected = bytes;
    let mut seed = 0x86068e4629bf09bdusize;
    for i in 0usize..32768 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let n = i % 64 + 1;
        let j = seed % n;
        let shift = (seed >> 11) % 16;
        let row = shift + j * 16;
        let wire = shift + j * 5;
        let x = (seed >> 5) as u32;
        let p = bytes[shift..].as_mut_ptr();
        let little = u32::from_le_bytes(expected[row + 4..row + 8].try_into().unwrap());
        unsafe {
            assert_eq!(tableview_keyitem(p, 16 * n, j), little as usize);
            assert_eq!(tableview_nested(p, 16 * n, 16 * j), little as usize);
            assert_eq!(tableview_countitem(p, 16 * n, 16 * j, 16 * n), n - j);
            assert_eq!(
                tableview_swapitem(p, 16 * n, j, x as usize),
                little as usize
            );
            expected[row + 4..row + 8].copy_from_slice(&x.to_le_bytes());
            assert_eq!(bytes, expected);
            let big = u32::from_be_bytes(expected[wire + 1..wire + 5].try_into().unwrap());
            assert_eq!(tableview_keywire(p, 5 * n, j), big as usize);
            assert_eq!(tableview_countwire(p, 5 * n, 5 * j, 5 * n), n - j);
            assert_eq!(tableview_swapwire(p, 5 * n, j, x as usize), big as usize);
            expected[wire + 1..wire + 5].copy_from_slice(&x.to_be_bytes());
            assert_eq!(bytes, expected);
            let a = (seed >> 42) % 16;
            let b = (seed >> 41) % 5;
            let c = seed % 256;
            assert_eq!(
                tableview_byteitem(p, 16 * n, j, a, c),
                expected[row + a] as usize
            );
            expected[row + a] = c as u8;
            assert_eq!(
                tableview_bytewire(p, 5 * n, j, b, c),
                expected[wire + b] as usize
            );
            expected[wire + b] = c as u8;
            assert_eq!(tableview_scratch(x as usize), x as u8 as usize);
            assert_eq!(tableview_select(p, 8 * n, j, seed % 65536), seed % 65536);
            let at = shift + 8 * j;
            expected[at] = 7;
            expected[at + 4..at + 6].copy_from_slice(&(seed as u16).to_le_bytes());
        }
        assert_eq!(bytes, expected);
    }
}
