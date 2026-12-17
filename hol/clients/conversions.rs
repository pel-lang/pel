include!(env!("PEL_BINDINGS"));

fn main() {
    for high in [0, 0x827ba50480000000, 0x800000007fff0000, 0xffffffffffff0000] {
        for low in 0usize..65536 {
            let x = high | low;
            let b = x as i8;
            let h = x as i16;
            unsafe {
                assert_eq!(conversions_extend8(x), b as i32);
                assert_eq!(conversions_extend16(x), h as i32);
                assert_eq!(conversions_bits8(x), b as u32 as usize);
                assert_eq!(conversions_bits16(x), h as u32 as usize);
                assert_eq!(conversions_low8(x as i32), x as u8 as usize);
                assert_eq!(conversions_low16(x as i32), x as u16 as usize);
                assert_eq!(conversions_plus8(x), b as i32 + 1);
                assert_eq!(conversions_minus16(x), h as i32 - 7);
                assert_eq!(conversions_next8(x), b.wrapping_add(1) as i32);
                assert_eq!(conversions_prev16(x), h.wrapping_sub(1) as i32);
                assert_eq!(conversions_checked8(b as i32), b as i32);
                assert_eq!(conversions_checked16(h as i32), h as i32);
                if let Some(v) = b.checked_add(1) {
                    assert_eq!(conversions_bump8(b as i32), v as i32);
                }
                if let Some(v) = h.checked_add(1) {
                    assert_eq!(conversions_bump16(h as i32), v as i32);
                }
            }
        }
    }
}
