use std::mem::{offset_of, size_of};

#[repr(C)]
struct Point {
    kind: u8,
    values: [u16; 3],
    tick: u64,
}

#[repr(C)]
struct Series {
    revision: u32,
    points: [Point; 4],
    flags: u32,
}

#[repr(C)]
struct Catalog {
    status: u8,
    series: [Series; 2],
    total: u32,
}

#[repr(C)]
struct Label {
    tag: u8,
    id: [u8; 4],
    pair: [[u8; 2]; 2],
}

#[repr(C)]
struct Wire {
    version: u8,
    labels: [Label; 3],
    checksum: [u8; 4],
}

fn value_at(at: usize, row: usize, col: usize) -> usize {
    at + offset_of!(Series, points)
        + row * size_of::<Point>()
        + offset_of!(Point, values)
        + col * size_of::<u16>()
}

fn kind_at(at: usize, i: usize, j: usize) -> usize {
    at + offset_of!(Catalog, series)
        + i * size_of::<Series>()
        + offset_of!(Series, points)
        + j * size_of::<Point>()
}

fn id_at(at: usize, i: usize) -> usize {
    at + offset_of!(Wire, labels) + i * size_of::<Label>() + offset_of!(Label, id)
}

#[no_mangle]
pub unsafe extern "C" fn nested_get_value(
    data: *const u8,
    _: usize,
    at: usize,
    row: usize,
    col: usize,
) -> usize {
    data.add(value_at(at, row, col))
        .cast::<u16>()
        .read_unaligned() as usize
}

#[no_mangle]
pub unsafe extern "C" fn nested_set_value(
    data: *mut u8,
    _: usize,
    at: usize,
    row: usize,
    col: usize,
    x: usize,
) -> usize {
    data.add(value_at(at, row, col))
        .cast::<u16>()
        .write_unaligned(x as u16);
    at + size_of::<Series>()
}

#[no_mangle]
pub unsafe extern "C" fn nested_get_kind(
    data: *const u8,
    _: usize,
    at: usize,
    i: usize,
    j: usize,
) -> usize {
    data.add(kind_at(at, i, j)).read() as usize
}

#[no_mangle]
pub unsafe extern "C" fn nested_set_kind(
    data: *mut u8,
    _: usize,
    at: usize,
    i: usize,
    j: usize,
    x: usize,
) -> usize {
    data.add(kind_at(at, i, j)).write(x as u8);
    at + size_of::<Catalog>()
}

#[no_mangle]
pub unsafe extern "C" fn nested_get_id(data: *const u8, _: usize, at: usize, i: usize) -> usize {
    u32::from_be(data.add(id_at(at, i)).cast::<u32>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn nested_set_id(
    data: *mut u8,
    _: usize,
    at: usize,
    i: usize,
    x: usize,
) -> usize {
    data.add(id_at(at, i))
        .cast::<u32>()
        .write_unaligned((x as u32).to_be());
    at + size_of::<Wire>()
}
