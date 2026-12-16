include!(env!("PEL_BINDINGS"));
use std::mem::{align_of, offset_of, size_of};

#[repr(C)]
#[derive(Clone, Copy)]
union Value {
    count: u16,
    address: u32,
    status: u8,
    code: [u8; 3],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Choice {
    kind: u8,
    value: Value,
}

#[repr(C)]
struct Batch {
    version: u8,
    items: [Choice; 3],
    check: u16,
}

#[repr(C)]
union Payload {
    resource: u32,
    details: Choice,
}

#[repr(C, packed)]
struct Event {
    kind: u8,
    payload: Payload,
}

fn main() {
    assert_eq!((size_of::<Choice>(), align_of::<Choice>(), offset_of!(Choice, value)), (8, 4, 4));
    assert_eq!((size_of::<Batch>(), align_of::<Batch>(), offset_of!(Batch, items), offset_of!(Batch, check)), (32, 4, 4, 28));
    assert_eq!((size_of::<Event>(), align_of::<Event>(), offset_of!(Event, payload)), (9, 1, 1));
    let mut seed: usize = 0x7da7_a4f1_6542_9e11;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for t in 0..=u16::MAX {
        let mut data: [u8; 64] = std::array::from_fn(|_| draw() as u8);
        let n = data.len();
        let at = draw() % ((n - size_of::<Batch>()) / align_of::<Batch>() + 1) * align_of::<Batch>();
        let (row, col) = (draw() % 3, draw() % 3);
        let a = at + offset_of!(Batch, items) + row * size_of::<Choice>();
        let pos = a + offset_of!(Choice, value);
        data[a] = (t >> 8) as u8;
        let mut model = data;
        let code = if model[a] == 255 { model[pos + col] as usize } else { 256 };
        assert_eq!(unsafe { variants_code(data.as_ptr(), n, at, row, col) }, code);
        let count = if model[a] == 7 { u16::from_le_bytes([model[pos], model[pos+1]]) as usize } else { 65536 };
        assert_eq!(unsafe { variants_count(data.as_ptr(), n, a) }, count);
        assert_eq!(data, model);

        assert_eq!(unsafe { variants_select(data.as_mut_ptr(), n, a, t as usize) }, a + size_of::<Choice>());
        model[a] = 7;
        model[pos..pos+2].copy_from_slice(&t.to_le_bytes());
        assert_eq!(data, model);
        assert_eq!(unsafe { variants_count(data.as_ptr(), n, a) }, t as usize);
        let y = t.rotate_left(5) ^ 31245;
        assert_eq!(unsafe { variants_set_count(data.as_mut_ptr(), n, a, y as usize) }, a + size_of::<Choice>());
        model[pos..pos+2].copy_from_slice(&y.to_le_bytes());
        assert_eq!(data, model);
        assert_eq!(unsafe { variants_count(data.as_ptr(), n, a) }, y as usize);

        let b = draw() % (n - size_of::<Event>() + 1);
        let inner = b + offset_of!(Event, payload);
        let value = inner + offset_of!(Choice, value);
        data[b..b+2].copy_from_slice(&t.to_le_bytes());
        model[b..b+2].copy_from_slice(&t.to_le_bytes());
        let status = match (model[b], model[inner]) {
            (2, 0) => model[value] as usize,
            (2, _) => 256,
            _ => 257,
        };
        assert_eq!(unsafe { variants_status(data.as_ptr(), n, b) }, status);
        assert_eq!(data, model);
        data[b] = 2;
        model[b] = 2;
        let id = draw() as u32;
        assert_eq!(unsafe { variants_assign(data.as_mut_ptr(), n, b, id as usize) }, b + size_of::<Event>());
        model[inner] = 42;
        model[value..value+4].copy_from_slice(&id.to_be_bytes());
        assert_eq!(data, model);
        assert_eq!(unsafe { variants_status(data.as_ptr(), n, b) }, 256);
    }
}
