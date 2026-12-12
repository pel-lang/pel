include!(env!("PEL_BINDINGS"));

fn main() {
    let mut state = 0x13d8b10100ad00ff_usize;
    let mut data = [0x7b; 29];
    let mut expected = data;
    for step in 0..131072 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let b = state.to_be_bytes();
        let n = b[2] as usize % 24;
        let i = if step % 29 == 0 {
            usize::MAX
        } else {
            b[3] as usize % 25
        };
        let size = if step % 2 == 0 { 2 } else { 4 };
        let value = match step % 7 {
            0 => state,
            1 => 1 << (8 * size),
            2 => (1 << (8 * size)) - 1,
            _ => state & ((1 << (8 * size)) - 1),
        };
        let ptr = data[3..3 + n].as_mut_ptr();
        let mut end = 0;
        if let Some(dst) = expected[3..3 + n]
            .get_mut(i..)
            .and_then(|tail| tail.get_mut(..size))
        {
            if value < (1 << (8 * size)) {
                dst.copy_from_slice(&value.to_be_bytes()[8 - size..]);
                end = i + size;
            }
        }
        let fallback = state.rotate_left(17);
        let fields = expected[3..3 + n].get(i..).unwrap_or_default();
        unsafe {
            let result = if size == 2 {
                netword_put16(ptr, n, i, value)
            } else {
                netword_put32(ptr, n, i, value)
            };
            assert_eq!(result, end);
            assert_eq!(data, expected);
            assert_eq!(netword_swap(state), (state as u16).swap_bytes() as usize);
            let a = (state as u16).to_be_bytes();
            let c = (fallback as u16).to_be_bytes();
            assert_eq!(
                netword_pack16(state, fallback),
                u32::from_be_bytes([a[0], a[1], c[0], c[1]]) as usize
            );
            let mut patched = fallback.to_be_bytes();
            patched[4..].copy_from_slice(&state.to_be_bytes()[4..]);
            assert_eq!(
                netword_patch32(fallback, state),
                usize::from_be_bytes(patched)
            );
            for k in 0..6 {
                assert_eq!(
                    netword_octet(state, k),
                    b[4..].get(k).map_or(256, |v| *v as usize)
                );
            }
            let v16 = fields.get(..2).map_or(fallback, |v| {
                u16::from_be_bytes(v.try_into().unwrap()) as usize
            });
            let v32 = fields.get(..4).map_or(fallback, |v| {
                u32::from_be_bytes(v.try_into().unwrap()) as usize
            });
            assert_eq!(netword_read16(ptr, n, i, fallback), v16);
            assert_eq!(netword_read32(ptr, n, i, fallback), v32);
        }
    }
}
