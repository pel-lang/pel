#![no_std]

#[no_mangle]
pub unsafe extern "C" fn stores_emit16(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i)
        .cast::<u16>()
        .write_unaligned((value as u16).to_le());
    i + 2
}

#[no_mangle]
pub unsafe extern "C" fn stores_emit32(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i)
        .cast::<u32>()
        .write_unaligned((value as u32).to_le());
    i + 4
}

#[no_mangle]
pub unsafe extern "C" fn stores_emit64(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i).cast::<usize>().write_unaligned(value.to_le());
    i + 8
}

#[no_mangle]
pub unsafe extern "C" fn stores_gap(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    *a.add(i) = value as u8;
    *a.add(i + 2) = (value >> 8) as u8;
    i + 3
}

#[no_mangle]
pub unsafe extern "C" fn stores_header(a: *mut u8, n: usize, value: usize) -> usize {
    if n < 4 {
        return 0;
    }
    a.cast::<u32>().write_unaligned((value as u32).to_le());
    4
}

#[no_mangle]
pub unsafe extern "C" fn stores_send16(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i)
        .cast::<u16>()
        .write_unaligned((value as u16).to_be());
    i + 2
}

#[no_mangle]
pub unsafe extern "C" fn stores_send32(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i)
        .cast::<u32>()
        .write_unaligned((value as u32).to_be());
    i + 4
}

#[no_mangle]
pub unsafe extern "C" fn stores_send64(a: *mut u8, _n: usize, i: usize, value: usize) -> usize {
    a.add(i).cast::<usize>().write_unaligned(value.to_be());
    i + 8
}

#[no_mangle]
pub unsafe extern "C" fn stores_two(a: *mut u8, _n: usize, i: usize, x: usize, y: usize) -> usize {
    *a.add(i) = x as u8;
    *a.add(i + 1) = (y >> 8) as u8;
    i + 2
}
