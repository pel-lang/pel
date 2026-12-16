use std::mem::{align_of, offset_of, size_of};
use std::ptr::null_mut;
use std::slice::from_raw_parts;

const BLOCK: usize = 65536;
const LIMIT: usize = 1 << 48;

#[repr(C)]
struct Region {
    data: *mut u8,
    capacity: usize,
}

extern "C" {
    fn pel_regiontouch(slot: *mut Region, request: usize, value: usize) -> usize;
    fn pel_regionfill(slot: *mut Region, request: usize, value: usize) -> usize;
    fn pel_regioncopy(slot: *mut Region, request: usize, count: usize) -> usize;
    fn pel_regionarena(slot: *mut Region, request: usize, count: usize) -> usize;
}

fn step(seed: &mut u64) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed as usize
}

fn main() {
    assert_eq!(
        (
            size_of::<Region>(),
            align_of::<Region>(),
            offset_of!(Region, capacity)
        ),
        (16, 8, 8)
    );
    let mut slot = Region {
        data: null_mut(),
        capacity: 0,
    };
    let mut bytes = Vec::<u8>::new();
    let mut seed = 0x6a09e667f3bcc909;
    let mut completed = 0;
    for i in 0..2048 {
        let previous = bytes.len();
        let address = slot.data as usize;
        let n = match i % 64 {
            0 | 63 => 0,
            1 => 1,
            2 => BLOCK,
            3 => BLOCK + 1,
            4 => 2 * BLOCK - 1,
            5 => LIMIT,
            6 => usize::MAX,
            7 => 19 * BLOCK + 31,
            _ => step(&mut seed) % (20 * BLOCK) + 1,
        };
        let action = if i < 1024 { step(&mut seed) % 3 } else { 3 };
        let value = match action {
            2 | 3 => match i % 5 {
                0 => usize::MAX,
                1 => n,
                2 => 0,
                _ => step(&mut seed) % BLOCK,
            },
            _ => step(&mut seed) % 320,
        };
        let result = unsafe {
            match action {
                0 => pel_regiontouch(&mut slot, n, value),
                1 => pel_regionfill(&mut slot, n, value),
                2 => pel_regioncopy(&mut slot, n, value),
                _ => pel_regionarena(&mut slot, n, value),
            }
        };
        if n == 0 {
            bytes.clear();
            assert_eq!(result, 0);
            assert!(slot.data.is_null());
        } else if n >= LIMIT {
            assert_eq!(result, usize::MAX);
            assert_eq!(address, slot.data as usize);
        } else {
            if n <= previous {
                assert_eq!(address, slot.data as usize);
            }
            let length = previous.max(n.next_multiple_of(BLOCK));
            bytes.resize(length, 0);
            let expected = match action {
                0 => std::mem::replace(&mut bytes[n - 1], value.min(255) as u8) as usize,
                1 => {
                    bytes[previous..].fill(value.min(255) as u8);
                    length - previous
                }
                2 if value <= n && value <= length - n => {
                    bytes.copy_within(..value, n);
                    value
                }
                3 if value > 0 && value <= length - n => {
                    bytes[n] = 37;
                    n + value
                }
                _ => 0,
            };
            assert_eq!(result, expected);
        }
        assert_eq!(bytes.len(), slot.capacity);
        if !bytes.is_empty() {
            assert!(!slot.data.is_null());
            assert_eq!(slot.data as usize % 4096, 0);
            let found = unsafe { from_raw_parts(slot.data, slot.capacity) };
            assert!(
                found == bytes.as_slice(),
                "byte mismatch after operation {i}"
            );
        }
        completed += 1;
    }
    assert!(slot.data.is_null() && slot.capacity == 0);
    println!("{completed}");
}
