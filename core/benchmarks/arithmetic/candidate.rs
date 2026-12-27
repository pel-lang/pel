#[cfg(not(assume))]
unsafe extern "C" {
    fn abort() -> !;
}

#[cfg_attr(remain, export_name = "advance")]
#[cfg_attr(not(remain), export_name = "crossings")]
pub extern "C" fn compute(pos: usize, delta: usize, size: usize) -> usize {
    if pos >= size || delta > size || size > 1usize << 63 {
        #[cfg(not(assume))]
        unsafe {
            abort()
        }
        #[cfg(assume)]
        unsafe {
            core::hint::unreachable_unchecked()
        }
    }
    let total = pos + delta;
    if cfg!(remain) {
        if cfg!(direct) {
            if total >= size {
                total - size
            } else {
                total
            }
        } else {
            total % size
        }
    } else if cfg!(direct) {
        (total >= size) as usize
    } else {
        total / size
    }
}
