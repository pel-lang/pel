use std::mem::{offset_of, size_of};

#[repr(C)]
struct Sensor {
    kind: u8,
    values: [i16; 3],
    tick: i32,
}

#[repr(C)]
struct Batch {
    revision: u8,
    readings: [Sensor; 2],
}

#[repr(C)]
struct Sample {
    tag: u8,
    temp: [u8; 2],
    delta: [u8; 4],
    code: u8,
    shift: [u8; 4],
    tail: u8,
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_code(data: *const u8, _len: usize, at: usize) -> i32 {
    let offset = at + offset_of!(Sample, code);
    data.add(offset).cast::<i8>().read_unaligned() as i32
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_code(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, code);
    data.add(offset).cast::<i8>().write_unaligned(x as i8);
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_wrap_code(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, code);
    data.add(offset).cast::<i8>().write_unaligned(x as i8);
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_temp(data: *const u8, _len: usize, at: usize) -> i32 {
    let offset = at + offset_of!(Sample, temp);
    i16::from_be(data.add(offset).cast::<i16>().read_unaligned()) as i32
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_temp(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, temp);
    data.add(offset)
        .cast::<i16>()
        .write_unaligned((x as i16).to_be());
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_wrap_temp(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, temp);
    data.add(offset)
        .cast::<i16>()
        .write_unaligned((x as i16).to_be());
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_delta(data: *const u8, _len: usize, at: usize) -> i32 {
    let offset = at + offset_of!(Sample, delta);
    data.add(offset).cast::<i32>().read_unaligned()
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_delta(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, delta);
    data.add(offset).cast::<i32>().write_unaligned(x);
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_shift(data: *const u8, _len: usize, at: usize) -> i32 {
    let offset = at + offset_of!(Sample, shift);
    i32::from_be(data.add(offset).cast::<i32>().read_unaligned())
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_shift(data: *mut u8, _len: usize, at: usize, x: i32) -> usize {
    let offset = at + offset_of!(Sample, shift);
    data.add(offset).cast::<i32>().write_unaligned((x).to_be());
    at + size_of::<Sample>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_value(
    data: *const u8,
    _len: usize,
    at: usize,
    row: usize,
    col: usize,
) -> i32 {
    let offset = at
        + offset_of!(Batch, readings)
        + row * size_of::<Sensor>()
        + offset_of!(Sensor, values)
        + col * size_of::<i16>();
    data.add(offset).cast::<i16>().read_unaligned() as i32
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_value(
    data: *mut u8,
    _len: usize,
    at: usize,
    row: usize,
    col: usize,
    x: i32,
) -> usize {
    let offset = at
        + offset_of!(Batch, readings)
        + row * size_of::<Sensor>()
        + offset_of!(Sensor, values)
        + col * size_of::<i16>();
    data.add(offset).cast::<i16>().write_unaligned(x as i16);
    at + size_of::<Batch>()
}

#[no_mangle]
pub unsafe extern "C" fn samples_get_tick(
    data: *const u8,
    _len: usize,
    at: usize,
    row: usize,
) -> i32 {
    let offset =
        at + offset_of!(Batch, readings) + row * size_of::<Sensor>() + offset_of!(Sensor, tick);
    data.add(offset).cast::<i32>().read_unaligned()
}

#[no_mangle]
pub unsafe extern "C" fn samples_set_tick(
    data: *mut u8,
    _len: usize,
    at: usize,
    row: usize,
    x: i32,
) -> usize {
    let offset =
        at + offset_of!(Batch, readings) + row * size_of::<Sensor>() + offset_of!(Sensor, tick);
    data.add(offset).cast::<i32>().write_unaligned(x);
    at + size_of::<Batch>()
}
