#![no_std]

#[no_mangle]
pub unsafe extern "C" fn packed_gapped(a: *const u8, _n: usize, i: usize) -> usize {
    256 * usize::from(*a.add(i)) + usize::from(*a.add(i + 2))
}

#[no_mangle]
pub unsafe extern "C" fn packed_leading16(a: *const u8, n: usize) -> usize {
    if n < 2 {
        return 0;
    }
    u16::from_be(a.cast::<u16>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn packed_little16(a: *const u8, _n: usize, i: usize) -> usize {
    u16::from_le(a.add(i).cast::<u16>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn packed_little32(a: *const u8, _n: usize) -> usize {
    u32::from_le(a.add(1).cast::<u32>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn packed_little64(a: *const u8, _n: usize, i: usize) -> usize {
    usize::from_le(a.add(i).cast::<usize>().read_unaligned())
}

#[no_mangle]
pub unsafe extern "C" fn packed_network32(i: usize, a: *const u8, _n: usize) -> usize {
    u32::from_be(a.add(i + 1).cast::<u32>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn packed_network64(a: *const u8, _n: usize, i: usize) -> usize {
    usize::from_be(a.add(i).cast::<usize>().read_unaligned())
}

#[no_mangle]
pub unsafe extern "C" fn packed_split(
    a: *const u8,
    _n: usize,
    b: *const u8,
    _m: usize,
    i: usize,
) -> usize {
    usize::from(*a.add(i)) + 256 * usize::from(*b.add(i + 1))
}
