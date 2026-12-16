include!(env!("PEL_BINDINGS"));
use std::mem::{align_of, offset_of, size_of};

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

fn main() {
    assert_eq!((size_of::<Point>(), align_of::<Point>(), offset_of!(Point, tick)), (16, 8, 8));
    assert_eq!((size_of::<Series>(), align_of::<Series>(), offset_of!(Series, flags)), (80, 8, 72));
    assert_eq!((size_of::<Catalog>(), align_of::<Catalog>(), offset_of!(Catalog, total)), (176, 8, 168));
    assert_eq!((size_of::<Label>(), align_of::<Label>(), offset_of!(Label, pair)), (9, 1, 5));
    assert_eq!((size_of::<Wire>(), align_of::<Wire>(), offset_of!(Wire, checksum)), (32, 1, 28));
    let mut seed = 0x13f6_0039_7264_0123usize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..16384 {
        let mut data: [u8; 240] = std::array::from_fn(|_| draw() as u8);
        let mut model = data;
        let n = data.len();
        let at = draw() % 9 * 8;
        let (i, j, k) = (draw() % 4, draw() % 3, draw() % 2);
        let v = at + offset_of!(Series, points) + i * size_of::<Point>() + offset_of!(Point, values) + 2*j;
        let value = draw() as u16;
        let expected = u16::from_le_bytes(model[v..v+2].try_into().unwrap());
        assert_eq!(unsafe { nested_get_value(data.as_ptr(), n, at, i, j) }, expected as usize);
        assert_eq!(unsafe { nested_set_value(data.as_mut_ptr(), n, at, i, j, value as usize) }, at + size_of::<Series>());
        model[v..v+2].copy_from_slice(&value.to_le_bytes());
        assert_eq!(data, model);

        let p = at + offset_of!(Catalog, series) + k * size_of::<Series>() + offset_of!(Series, points) + i * size_of::<Point>();
        let kind = draw() as u8;
        assert_eq!(unsafe { nested_get_kind(data.as_ptr(), n, at, k, i) }, model[p] as usize);
        assert_eq!(unsafe { nested_set_kind(data.as_mut_ptr(), n, at, k, i, kind as usize) }, at + size_of::<Catalog>());
        model[p] = kind;
        assert_eq!(data, model);

        let base = draw() % (n - size_of::<Wire>() + 1);
        let off = base + offset_of!(Wire, labels) + j * size_of::<Label>() + offset_of!(Label, id);
        let id = draw() as u32;
        let expected = u32::from_be_bytes(model[off..off+4].try_into().unwrap());
        assert_eq!(unsafe { nested_get_id(data.as_ptr(), n, base, j) }, expected as usize);
        assert_eq!(unsafe { nested_set_id(data.as_mut_ptr(), n, base, j, id as usize) }, base + size_of::<Wire>());
        model[off..off+4].copy_from_slice(&id.to_be_bytes());
        assert_eq!(data, model);
    }
}
