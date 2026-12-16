use std::mem::{offset_of, size_of};

#[repr(C)]
union Payload {
    count: u16,
    address: u32,
    status: u8,
    code: [u8; 3],
}

#[repr(C)]
struct Choice {
    kind: u8,
    payload: Payload,
}

#[repr(C)]
struct Batch {
    version: u8,
    items: [Choice; 3],
    check: u16,
}

const OFFSET: usize = offset_of!(Choice, payload);

#[no_mangle]
pub unsafe extern "C" fn variants_count(data: *const u8, _: usize, at: usize) -> usize {
    if *data.add(at) == 7 {
        data.add(at + OFFSET).cast::<u16>().read_unaligned() as usize
    } else {
        65536
    }
}

#[no_mangle]
pub unsafe extern "C" fn variants_set_count(data: *mut u8, _: usize, at: usize, v: usize) -> usize {
    data.add(at + OFFSET)
        .cast::<u16>()
        .write_unaligned(v as u16);
    at + size_of::<Choice>()
}

#[no_mangle]
pub unsafe extern "C" fn variants_select(data: *mut u8, n: usize, at: usize, v: usize) -> usize {
    let end = variants_set_count(data, n, at, v);
    *data.add(at) = 7;
    end
}

#[no_mangle]
pub unsafe extern "C" fn variants_code(
    data: *const u8,
    _: usize,
    at: usize,
    row: usize,
    col: usize,
) -> usize {
    let p = data.add(at + offset_of!(Batch, items) + row * size_of::<Choice>());
    if *p == 255 {
        *p.add(OFFSET + col) as usize
    } else {
        256
    }
}

#[no_mangle]
pub unsafe extern "C" fn variants_status(data: *const u8, _: usize, at: usize) -> usize {
    if *data.add(at) != 2 {
        257
    } else if *data.add(at + 1) != 0 {
        256
    } else {
        *data.add(at + 1 + OFFSET) as usize
    }
}

#[no_mangle]
pub unsafe extern "C" fn variants_assign(data: *mut u8, _: usize, at: usize, v: usize) -> usize {
    data.add(at + 1 + OFFSET)
        .cast::<u32>()
        .write_unaligned((v as u32).to_be());
    *data.add(at + 1) = 42;
    at + 1 + size_of::<Choice>()
}
