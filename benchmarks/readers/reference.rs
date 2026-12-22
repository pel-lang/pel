#![no_std]
use core::slice;

#[no_mangle]
pub unsafe extern "C" fn rust_lookup(p: *const u8, _: usize, at: usize, _: usize) -> usize {
    *p.add(at) as usize
}

#[no_mangle]
pub unsafe extern "C" fn rust_prefix(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    let data = slice::from_raw_parts(p, n);
    if n == 0 {
        return 0;
    }
    if data[0] > 1 {
        return 2;
    }
    if n < 3 {
        return 1;
    }
    if data[0] == 0 && data[2] != 0 {
        return 2;
    }
    let size = 3 + data[1] as usize + data[2] as usize;
    if n < size {
        1
    } else {
        size
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_command(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    let data = slice::from_raw_parts(p, n);
    if n < 3 || data[0] > 2 || (data[0] != 1 && data[2] != 0) {
        return 0;
    }
    if n != 3 + data[1] as usize + data[2] as usize {
        return 0;
    }
    if data[0] == 2 {
        2
    } else {
        1
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_header(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    slice::from_raw_parts(p, n).starts_with(b"pel-hol-3\n") as usize
}

#[no_mangle]
pub unsafe extern "C" fn rust_record_size(p: *const u8, n: usize, at: usize, _: usize) -> usize {
    if at > n || n - at < 4 {
        return 0;
    }
    let length = u32::from_le_bytes(p.add(at).cast::<[u8; 4]>().read());
    let size = length as usize + 4;
    if size <= n - at {
        size
    } else {
        0
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_journal(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    let mut log = slice::from_raw_parts(p, n);
    while log.len() >= 4 {
        if log.starts_with(b"DONE") {
            log = &log[4..];
            continue;
        }
        if log.len() < 8 || !log.starts_with(b"DATA") {
            break;
        }
        let size = 8 + u32::from_le_bytes(log[4..8].try_into().unwrap()) as usize;
        if size > log.len() {
            break;
        }
        log = &log[size..];
    }
    n - log.len()
}

#[no_mangle]
pub unsafe extern "C" fn rust_find_block(p: *const u8, n: usize, start: usize, _: usize) -> usize {
    if start >= n {
        return n;
    }
    let rest = slice::from_raw_parts(p.add(start), n - start);
    rest.windows(7)
        .position(|part| part == b"\nbegin\n")
        .map_or(n, |offset| start + offset)
}

#[no_mangle]
pub unsafe extern "C" fn rust_find_from(
    p: *const u8,
    n: usize,
    target: usize,
    start: usize,
) -> usize {
    let data = slice::from_raw_parts(p, n);
    for i in start..n {
        if data[i] as usize == target {
            return i;
        }
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn rust_line_end(p: *const u8, n: usize, start: usize, _: usize) -> usize {
    let data = slice::from_raw_parts(p, n);
    for i in start..n {
        if data[i] == 10 || data[i] == 13 {
            return i;
        }
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn rust_next_line(p: *const u8, n: usize, start: usize, _: usize) -> usize {
    let data = slice::from_raw_parts(p, n);
    for i in start..n {
        if data[i] == b'\n' {
            return i + 1;
        }
    }
    0
}

#[no_mangle]
pub unsafe extern "C" fn rust_field_end(
    p: *const u8,
    _: usize,
    start: usize,
    limit: usize,
) -> usize {
    slice::from_raw_parts(p.add(start), limit - start)
        .iter()
        .position(|&byte| byte == b' ')
        .map_or(limit, |offset| start + offset)
}

#[no_mangle]
pub unsafe extern "C" fn rust_parse_index(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    const LIMIT: usize = i64::MAX as usize;
    let mut value = 0;
    for &byte in slice::from_raw_parts(p, n) {
        let digit = byte.wrapping_sub(b'0') as usize;
        if digit > 9 || value > LIMIT / 10 || (value == LIMIT / 10 && digit > 7) {
            return LIMIT + 1;
        }
        value = value * 10 + digit;
    }
    if n == 0 {
        LIMIT + 1
    } else {
        value
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_read_be32(p: *const u8, n: usize, _: usize, _: usize) -> usize {
    let mut value = 0;
    for &byte in slice::from_raw_parts(p, n) {
        if value > (u32::MAX / 256) as usize {
            return u32::MAX as usize + 1;
        }
        value = value * 256 + byte as usize;
    }
    value
}

#[no_mangle]
pub unsafe extern "C" fn rust_field_index(p: *const u8, n: usize, sep: usize, _: usize) -> usize {
    let text = slice::from_raw_parts(p, n);
    let first = text.split(|&b| b as usize == sep).next().unwrap();
    rust_parse_index(first.as_ptr(), first.len(), 0, 0)
}

#[no_mangle]
pub unsafe extern "C" fn rust_operand(p: *const u8, n: usize, at: usize, _: usize) -> usize {
    rust_field_index(p.add(at), n - at, b' ' as usize, 0)
}

#[no_mangle]
pub unsafe extern "C" fn rust_read_size(p: *const u8, _: usize, at: usize, _: usize) -> usize {
    p.add(at).cast::<u32>().read_unaligned().swap_bytes() as usize
}

#[no_mangle]
pub unsafe extern "C" fn rust_common(p: *const u8, n: usize, q: *const u8, m: usize) -> usize {
    let a = slice::from_raw_parts(p, n);
    let b = slice::from_raw_parts(q, m);
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

#[no_mangle]
pub unsafe extern "C" fn rust_copy_bytes(
    dst: *mut u8,
    _: usize,
    src: *const u8,
    n: usize,
) -> usize {
    core::ptr::copy_nonoverlapping(src, dst, n);
    n
}

#[no_mangle]
pub unsafe extern "C" fn rust_equal(p: *const u8, n: usize, q: *const u8, m: usize) -> u8 {
    u8::from(slice::from_raw_parts(p, n) == slice::from_raw_parts(q, m))
}

#[no_mangle]
pub unsafe extern "C" fn rust_copy_value(
    dst: *mut u8,
    capacity: usize,
    src: *const u8,
    n: usize,
) -> usize {
    if n > 255 || n > capacity {
        return 0;
    }
    rust_copy_bytes(dst, capacity, src, n)
}

#[no_mangle]
pub unsafe extern "C" fn rust_try_encode(
    dst: *mut u8,
    cap: usize,
    src: *const u8,
    n: usize,
) -> usize {
    if cap < 4 || n > cap - 4 || n > u32::MAX as usize {
        return 0;
    }
    core::ptr::copy_nonoverlapping(src, dst.add(4), n);
    dst.cast::<u32>().write_unaligned((n as u32).to_le());
    n + 4
}

#[no_mangle]
pub unsafe extern "C" fn rust_field_is(
    p: *const u8,
    n: usize,
    q: *const u8,
    m: usize,
    sep: usize,
) -> u8 {
    let text = slice::from_raw_parts(p, n);
    let first = text.split(|&b| b as usize == sep).next().unwrap();
    u8::from(first == slice::from_raw_parts(q, m))
}
