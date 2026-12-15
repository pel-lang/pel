include!(env!("PEL_BINDINGS"));

type Store = unsafe extern "C" fn(*mut u8, usize, usize, usize) -> usize;

fn main() {
    let mut state = 0x3c5d_961f_71e8_62d9usize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..32768 {
        let mut memory = [0u8; 128];
        memory.iter_mut().for_each(|v| *v = draw() as u8);
        let mut expected = memory;
        let base = 1 + draw() % 16;
        let n = draw() % 97;
        let p = memory[base..base + n].as_mut_ptr();
        let value = draw();
        if n >= 4 {
            expected[base..base + 4].copy_from_slice(&(value as u32).to_le_bytes());
        }
        unsafe {
            assert_eq!(stores_header(p, n, value), if n >= 4 { 4 } else { 0 });
        }
        assert_eq!(memory, expected);
        for (width, functions) in [
            (2, [stores_emit16 as Store, stores_send16]),
            (4, [stores_emit32, stores_send32]),
            (8, [stores_emit64, stores_send64]),
        ] {
            if n < width {
                continue;
            }
            for (big, store) in functions.into_iter().enumerate() {
                let i = draw() % (n - width + 1);
                let x = draw();
                let mut bytes = x.to_le_bytes();
                if big != 0 {
                    bytes[..width].reverse();
                }
                expected[base + i..base + i + width].copy_from_slice(&bytes[..width]);
                assert_eq!(unsafe { store(p, n, i, x) }, i + width);
                assert_eq!(memory, expected);
            }
        }
        if n >= 2 {
            let i = draw() % (n - 1);
            let x = draw();
            let y = draw();
            expected[base + i] = x as u8;
            expected[base + i + 1] = (y >> 8) as u8;
            assert_eq!(unsafe { stores_two(p, n, i, x, y) }, i + 2);
            assert_eq!(memory, expected);
        }
        if n >= 3 {
            let i = draw() % (n - 2);
            let x = draw();
            expected[base + i] = x as u8;
            expected[base + i + 2] = (x >> 8) as u8;
            assert_eq!(unsafe { stores_gap(p, n, i, x) }, i + 3);
            assert_eq!(memory, expected);
        }
    }
}
