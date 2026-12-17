#[no_mangle]
pub extern "C" fn conversions_extend8(x: usize) -> i32 {
    x as i8 as i32
}

#[no_mangle]
pub extern "C" fn conversions_extend16(x: usize) -> i32 {
    x as i16 as i32
}

#[no_mangle]
pub extern "C" fn conversions_bits8(x: usize) -> usize {
    x as i8 as u32 as usize
}

#[no_mangle]
pub extern "C" fn conversions_bits16(x: usize) -> usize {
    x as i16 as u32 as usize
}

#[no_mangle]
pub extern "C" fn conversions_low8(x: i32) -> usize {
    x as u8 as usize
}

#[no_mangle]
pub extern "C" fn conversions_low16(x: i32) -> usize {
    x as u16 as usize
}

#[no_mangle]
pub extern "C" fn conversions_plus8(x: usize) -> i32 {
    x as i8 as i32 + 1
}

#[no_mangle]
pub extern "C" fn conversions_minus16(x: usize) -> i32 {
    x as i16 as i32 - 7
}

#[no_mangle]
pub extern "C" fn conversions_next8(x: usize) -> i32 {
    (x as i8).wrapping_add(1) as i32
}

#[no_mangle]
pub extern "C" fn conversions_prev16(x: usize) -> i32 {
    (x as i16).wrapping_sub(1) as i32
}

#[no_mangle]
pub extern "C" fn conversions_checked8(x: i32) -> i32 {
    x
}

#[no_mangle]
pub extern "C" fn conversions_checked16(x: i32) -> i32 {
    x
}

#[no_mangle]
pub extern "C" fn conversions_bump8(x: i32) -> i32 {
    x + 1
}

#[no_mangle]
pub extern "C" fn conversions_bump16(x: i32) -> i32 {
    x + 1
}
