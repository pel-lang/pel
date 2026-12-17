#[no_mangle]
pub extern "C" fn returns_reduce(x: usize) -> usize {
    x % 256
}

#[no_mangle]
pub extern "C" fn returns_narrow(x: usize) -> usize {
    returns_reduce(x) % 256
}

#[no_mangle]
pub extern "C" fn returns_bucket(x: usize) -> usize {
    returns_reduce(x) / 256
}

#[no_mangle]
pub extern "C" fn returns_pair(x: usize, y: usize) -> usize {
    let a = returns_narrow(x);
    let b = returns_reduce(y);
    a + b % 256
}
