use std::mem::{offset_of, size_of};

#[repr(C, align(16))]
struct Reading {
    state: u8,
    flags: u16,
    total: u32,
    stamp: u64,
    samples: [u16; 3],
}

#[repr(C)]
struct Frame {
    tag: u8,
    count: [u8; 4],
    sequence: [u8; 2],
}

#[no_mangle]
pub unsafe extern "C" fn records_read_stamp(p: *const u8, _: usize, at: usize) -> usize {
    p.add(at + offset_of!(Reading, stamp))
        .cast::<u64>()
        .read_unaligned() as usize
}

#[no_mangle]
pub unsafe extern "C" fn records_write_stamp(
    p: *mut u8,
    _: usize,
    at: usize,
    value: usize,
) -> usize {
    p.add(at + offset_of!(Reading, stamp))
        .cast::<u64>()
        .write_unaligned(value as u64);
    at + size_of::<Reading>()
}

#[no_mangle]
pub unsafe extern "C" fn records_read_sample(
    p: *const u8,
    _: usize,
    at: usize,
    index: usize,
) -> usize {
    p.add(at + offset_of!(Reading, samples) + 2 * index)
        .cast::<u16>()
        .read_unaligned() as usize
}

#[no_mangle]
pub unsafe extern "C" fn records_write_sample(
    p: *mut u8,
    _: usize,
    at: usize,
    index: usize,
    value: usize,
) -> usize {
    p.add(at + offset_of!(Reading, samples) + 2 * index)
        .cast::<u16>()
        .write_unaligned(value as u16);
    at + size_of::<Reading>()
}

#[no_mangle]
pub unsafe extern "C" fn records_read_count(p: *const u8, _: usize, at: usize) -> usize {
    u32::from_be(
        p.add(at + offset_of!(Frame, count))
            .cast::<u32>()
            .read_unaligned(),
    ) as usize
}

#[no_mangle]
pub unsafe extern "C" fn records_write_count(
    p: *mut u8,
    _: usize,
    at: usize,
    value: usize,
) -> usize {
    p.add(at + offset_of!(Frame, count))
        .cast::<u32>()
        .write_unaligned((value as u32).to_be());
    at + size_of::<Frame>()
}
