use std::slice::from_raw_parts;

#[no_mangle]
pub unsafe extern "C" fn probes_first_zero(data: *const u8, n: usize) -> usize {
    from_raw_parts(data, n)
        .iter()
        .position(|&x| x == 0)
        .unwrap_or(n)
}

#[no_mangle]
pub unsafe extern "C" fn probes_common_prefix(
    a: *const u8,
    n: usize,
    b: *const u8,
    m: usize,
) -> usize {
    let end = n.min(m);
    let left = from_raw_parts(a, end);
    let right = from_raw_parts(b, end);
    left.iter()
        .zip(right)
        .position(|(x, y)| x != y)
        .unwrap_or(end)
}

#[no_mangle]
pub unsafe extern "C" fn probes_first_zero_from(data: *const u8, n: usize, start: usize) -> usize {
    let i = start.min(n);
    i + from_raw_parts(data, n)[i..]
        .iter()
        .position(|&x| x == 0)
        .unwrap_or(n - i)
}

#[no_mangle]
pub unsafe extern "C" fn probes_common_nonzero(
    a: *const u8,
    n: usize,
    b: *const u8,
    m: usize,
) -> usize {
    let end = n.min(m);
    let left = from_raw_parts(a, end);
    let right = from_raw_parts(b, end);
    left.iter()
        .zip(right)
        .position(|(x, y)| *x == 0 || x != y)
        .unwrap_or(end)
}
