include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0xd81e_a23f_95dc_8c23usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..32768 {
        let mut bytes = [0u8; 128];
        bytes.iter_mut().for_each(|v| *v = draw() as u8);
        let shift = draw() % 16;
        let n = draw() % 97;
        let a = &bytes[shift..shift + n];
        let p = a.as_ptr();
        unsafe {
            let head = a
                .get(..2)
                .map(|x| u16::from_be_bytes(x.try_into().unwrap()))
                .unwrap_or(0);
            assert_eq!(packed_leading16(p, n), usize::from(head));
            if n >= 2 {
                let i = draw() % (n - 1);
                let x = u16::from_le_bytes(a[i..i + 2].try_into().unwrap());
                assert_eq!(packed_little16(p, n, i), usize::from(x));
                assert_eq!(packed_split(p, n, p, n, i), usize::from(x));
            }
            if n >= 3 {
                let i = draw() % (n - 2);
                let x = u16::from_be_bytes([a[i], a[i + 2]]);
                assert_eq!(packed_gapped(p, n, i), usize::from(x));
            }
            if n >= 5 {
                let i = draw() % (n - 4);
                let x = u32::from_le_bytes(a[1..5].try_into().unwrap());
                let y = u32::from_be_bytes(a[i + 1..i + 5].try_into().unwrap());
                assert_eq!(packed_little32(p, n), x as usize);
                assert_eq!(packed_network32(i, p, n), y as usize);
            }
            if n >= 8 {
                let i = draw() % (n - 7);
                let bytes = a[i..i + 8].try_into().unwrap();
                assert_eq!(packed_little64(p, n, i), usize::from_le_bytes(bytes));
                assert_eq!(packed_network64(p, n, i), usize::from_be_bytes(bytes));
            }
        }
    }
}
