use std::ffi::c_void;
use std::hint::black_box;
use std::time::Instant;

#[repr(C)]
struct Buffer<T> {
    data: *mut T,
    len: usize,
    cap: usize,
}

extern "C" {
    fn cpu_ns() -> u64;
    fn rss_bytes() -> u64;
}

struct Case {
    native: bool,
    n: usize,
    variant: usize,
    seed: u64,
    grow: bool,
    target: u128,
}

fn sample(mut run: impl FnMut(usize) -> usize, target: u128) -> (usize, usize, u128, u64) {
    let expected = run(1);
    let mut passes = 1;
    loop {
        let cpu = unsafe { cpu_ns() };
        let start = Instant::now();
        let result = black_box(run(passes));
        let wall = start.elapsed().as_nanos();
        let cost = unsafe { cpu_ns() } - cpu;
        assert_eq!(result, expected.wrapping_mul(passes));
        if wall >= target {
            assert!(cost > 0);
            return (expected, passes, wall, cost);
        }
        passes = passes.checked_mul(2).unwrap();
        assert!(passes <= 1 << 28);
    }
}

macro_rules! runner {
    ($name:ident, $t:ty, $ins:ident, $del:ident, $add:ident, $ext:ident) => {
        extern "C" {
            fn $ins(v: *mut c_void, i: usize, value: usize) -> usize;
            fn $del(v: *mut c_void, i: usize, value: *mut $t, count: usize) -> usize;
            fn $add(v: *mut c_void, value: usize) -> usize;
            fn $ext(v: *mut c_void, src: *const $t, count: usize) -> usize;
        }

        fn $name(c: Case) {
            let n = c.n;
            let values: Vec<$t> = (0..=n).map(|i| {
                (i as u64).wrapping_mul(0x6272e584ecb2fe97).rotate_left(21).wrapping_add(c.seed) as $t
            }).collect();
            let caps = if c.grow {
                assert!(c.variant <= 8 && n >= 1 << c.variant && n.is_power_of_two());
                (0..=c.variant).rev().map(|i| n >> i).collect::<Vec<_>>()
            } else {
                vec![n + 1]
            };
            let mut vectors: Vec<Vec<$t>> = caps.iter().map(|&cap| vec![0; cap]).collect();
            let mut headers: Vec<_> = vectors.iter_mut().zip(&caps).map(|(v, &cap)| {
                assert_eq!(v.capacity(), cap);
                if !c.grow {
                    v[..n].copy_from_slice(&values[..n]);
                }
                let len = if c.grow { 0 } else { n };
                if c.native {
                    v.truncate(len);
                }
                Buffer { data: v.as_mut_ptr(), len, cap }
            }).collect();
            let (expected, passes, wall, cpu) = if c.grow {
                sample(|passes| {
                    let mut check = 0usize;
                    for _ in 0..passes {
                        let mut copied = 0;
                        let mut src = std::ptr::null();
                        for ((v, h), &cap) in vectors.iter_mut().zip(&mut headers).zip(&caps) {
                            let target = if c.native {
                                v.clear();
                                (v as *mut Vec<$t>).cast()
                            } else {
                                h.len = 0;
                                (h as *mut Buffer<$t>).cast()
                            };
                            if copied > 0 {
                                check = check.wrapping_add(unsafe { $ext(target, src, copied) });
                            }
                            for &x in &values[copied..cap] {
                                check = check.wrapping_add(unsafe { $add(target, x as usize) });
                            }
                            copied = cap;
                            src = v.as_ptr();
                        }
                    }
                    check
                }, c.target)
            } else {
                let slot = match c.variant { 0 => 0, 1 => n / 2, 2 => n, _ => unreachable!() };
                let target = if c.native {
                    std::ptr::addr_of_mut!(vectors[0]).cast()
                } else {
                    std::ptr::addr_of_mut!(headers[0]).cast()
                };
                sample(|passes| {
                    let mut sum = 0usize;
                    let mut output = 0;
                    for _ in 0..passes {
                        let added = unsafe { $ins(target, slot, values[n] as usize) };
                        let left = unsafe { $del(target, slot, &mut output, 1) };
                        sum = sum.wrapping_add(added + left).wrapping_add(output as usize);
                    }
                    sum
                }, c.target)
            };
            let sum = if c.grow {
                (1..=n).sum::<usize>() + caps.iter().take(caps.len() - 1).sum::<usize>()
            } else {
                (n + 1 + n).wrapping_add(values[n] as usize)
            };
            assert_eq!(expected, sum);
            for ((v, h), &cap) in vectors.iter().zip(&headers).zip(&caps) {
                let len = if c.grow { cap } else { n };
                assert_eq!(if c.native { v.len() } else { h.len }, len);
                assert_eq!(v.capacity(), cap);
                assert_eq!(v.as_ptr(), h.data);
                assert_eq!(h.cap, cap);
                assert_eq!(&v[..len], &values[..len]);
            }
            let rss = unsafe { rss_bytes() };
            assert!(rss > 0);
            println!("{passes} {wall} {cpu} {rss} {expected}");
        }
    };
}

runner!(bytes, u8, vectors_insert8, vectors_remove8, vectors_push8, vectors_extend8);
runner!(words, u64, vectors_insert64, vectors_remove64, vectors_push64, vectors_extend64);

fn main() {
    let a: Vec<_> = std::env::args().collect();
    assert_eq!(a.len(), 8);
    let c = Case {
        native: match a[1].as_str() { "rust" => true, "buffer" => false, _ => unreachable!() },
        grow: match a[3].as_str() { "grow" => true, "shift" => false, _ => unreachable!() },
        n: a[4].parse().unwrap(),
        variant: a[5].parse().unwrap(),
        seed: a[6].parse().unwrap(),
        target: a[7].parse::<u128>().unwrap() * 1_000_000,
    };
    assert!(c.n <= 1 << 20 && c.target > 0);
    match a[2].as_str() {
        "8" => bytes(c),
        "64" => words(c),
        _ => unreachable!(),
    }
}
