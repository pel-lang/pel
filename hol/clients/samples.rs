include!(env!("PEL_BINDINGS"));
use std::mem::{align_of, offset_of, size_of};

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

fn main() {
    assert_eq!(
        (
            size_of::<Sensor>(),
            align_of::<Sensor>(),
            offset_of!(Sensor, tick)
        ),
        (12, 4, 8)
    );
    assert_eq!(
        (
            size_of::<Batch>(),
            align_of::<Batch>(),
            offset_of!(Batch, readings)
        ),
        (28, 4, 4)
    );
    let mut seed = 0x6a09_e667_f3bc_c909u64;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize
    };
    for i in 0..65536 {
        let mut buf: [u8; 96] = std::array::from_fn(|_| draw() as u8);
        let mut expected = buf;
        let at = draw() % 84;
        let end = at + 13;
        let sample = &buf[at..end];
        let x = match i {
            0 => i32::MIN,
            1 => i32::MAX,
            2 => -1,
            3 => 0,
            _ => draw() as i32,
        };
        let half = i as i16;
        let byte = i as i8;
        unsafe {
            assert_eq!(
                samples_get_code(buf.as_ptr(), end, at),
                sample[7] as i8 as i32
            );
            assert_eq!(
                samples_get_temp(buf.as_ptr(), end, at),
                i16::from_be_bytes(sample[1..3].try_into().unwrap()) as i32
            );
            assert_eq!(
                samples_get_delta(buf.as_ptr(), end, at),
                i32::from_le_bytes(sample[3..7].try_into().unwrap())
            );
            assert_eq!(
                samples_get_shift(buf.as_ptr(), end, at),
                i32::from_be_bytes(sample[8..12].try_into().unwrap())
            );

            assert_eq!(samples_wrap_temp(buf.as_mut_ptr(), end, at, x), end);
            expected[at + 1..at + 3].copy_from_slice(&(x as i16).to_be_bytes());
            assert_eq!(buf, expected);
            assert_eq!(samples_wrap_code(buf.as_mut_ptr(), end, at, x), end);
            expected[at + 7] = x as u8;
            assert_eq!(buf, expected);
            assert_eq!(
                samples_set_temp(buf.as_mut_ptr(), end, at, half.into()),
                end
            );
            expected[at + 1..at + 3].copy_from_slice(&half.to_be_bytes());
            assert_eq!(buf, expected);
            assert_eq!(
                samples_set_code(buf.as_mut_ptr(), end, at, byte.into()),
                end
            );
            expected[at + 7] = byte as u8;
            assert_eq!(buf, expected);
            assert_eq!(samples_set_shift(buf.as_mut_ptr(), end, at, x), end);
            expected[at + 8..at + 12].copy_from_slice(&x.to_be_bytes());
            assert_eq!(buf, expected);
            assert_eq!(samples_set_delta(buf.as_mut_ptr(), end, at, !x), end);
            expected[at + 3..at + 7].copy_from_slice(&(!x).to_le_bytes());
            assert_eq!(buf, expected);

            let at = (draw() % 18) * align_of::<Batch>();
            let end = at + size_of::<Batch>();
            let row = draw() % 2;
            let col = draw() % 3;
            let s = at + offset_of!(Batch, readings) + row * size_of::<Sensor>();
            let t = s + offset_of!(Sensor, tick);
            let v = s + offset_of!(Sensor, values) + col * size_of::<i16>();
            assert_eq!(
                samples_get_tick(buf.as_ptr(), end, at, row),
                i32::from_le_bytes(buf[t..t + 4].try_into().unwrap())
            );
            assert_eq!(
                samples_get_value(buf.as_ptr(), end, at, row, col),
                i16::from_le_bytes(buf[v..v + 2].try_into().unwrap()) as i32
            );
            assert_eq!(samples_set_tick(buf.as_mut_ptr(), end, at, row, x), end);
            expected[t..t + 4].copy_from_slice(&x.to_le_bytes());
            assert_eq!(buf, expected);
            assert_eq!(
                samples_set_value(buf.as_mut_ptr(), end, at, row, col, half.into()),
                end
            );
            expected[v..v + 2].copy_from_slice(&half.to_le_bytes());
            assert_eq!(buf, expected);
        }
    }
}
