include!(env!("PEL_BINDINGS"));

use std::mem::{align_of, offset_of, size_of};

#[repr(C, align(16))]
struct Reading {
    state: u8,
    flags: u16,
    total: u32,
    stamp: u64,
    samples: [u16; 3],
}

#[repr(C, packed)]
struct Frame {
    tag: u8,
    count: u32,
    sequence: u16,
}

fn main() {
    assert_eq!((size_of::<Reading>(), align_of::<Reading>()), (32, 16));
    assert_eq!(offset_of!(Reading, flags), 2);
    assert_eq!(offset_of!(Reading, total), 4);
    assert_eq!(offset_of!(Reading, stamp), 8);
    assert_eq!(offset_of!(Reading, samples), 16);
    assert_eq!((size_of::<Frame>(), align_of::<Frame>()), (7, 1));
    assert_eq!(offset_of!(Frame, count), 1);
    assert_eq!(offset_of!(Frame, sequence), 5);
    let mut seed = 0xd1b54a32d192ed03_u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut data: [u8; 144] = std::array::from_fn(|_| next() as u8);
    let mut reference = data;
    for n in 0..65536 {
        let start = n % 16;
        let at = (next() as usize % 7) * 16;
        let length = at + 32 + (next() as usize % (97 - at));
        let sample = next() as usize % 3;
        let frame = next() as usize % (length - size_of::<Frame>() + 1);
        let base = data[start..start + length].as_mut_ptr();
        let word = start + at + offset_of!(Reading, stamp);
        let index = start + at + offset_of!(Reading, samples) + 2 * sample;
        let count = start + frame + offset_of!(Frame, count);
        let v = match n % 5 {
            0 => 0,
            1 => u64::MAX,
            _ => next(),
        };
        let short = next() as u16;
        let big = next() as u32;
        let expected = u64::from_ne_bytes(reference[word..word + 8].try_into().unwrap());
        assert_eq!(
            unsafe { records_read_stamp(base, length, at) } as u64,
            expected
        );
        assert_eq!(
            unsafe { records_write_stamp(base, length, at, v as usize) },
            at + 32
        );
        reference[word..word + 8].copy_from_slice(&v.to_ne_bytes());
        assert_eq!(data, reference);
        let expected = u16::from_ne_bytes(reference[index..index + 2].try_into().unwrap());
        assert_eq!(
            unsafe { records_read_sample(base, length, at, sample) },
            expected as usize
        );
        assert_eq!(
            unsafe { records_write_sample(base, length, at, sample, short as usize) },
            at + 32
        );
        reference[index..index + 2].copy_from_slice(&short.to_ne_bytes());
        assert_eq!(data, reference);
        let expected = u32::from_be_bytes(reference[count..count + 4].try_into().unwrap());
        assert_eq!(
            unsafe { records_read_count(base, length, frame) },
            expected as usize
        );
        assert_eq!(
            unsafe { records_write_count(base, length, frame, big as usize) },
            frame + 7
        );
        reference[count..count + 4].copy_from_slice(&big.to_be_bytes());
        assert_eq!(data, reference);
        assert_eq!(
            unsafe { records_read_count(base, length, frame) },
            big as usize
        );
    }
}
