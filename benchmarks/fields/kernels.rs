#![no_std]

#[repr(C)]
pub struct Buffer<T> {
    data: *mut T,
    len: usize,
    cap: usize,
}

#[repr(C)]
pub struct Line {
    text: Buffer<u8>,
    cut: usize,
}

#[repr(C)]
pub struct History {
    cut: u64,
    text: Buffer<u64>,
}

impl<T: Copy> Buffer<T> {
    unsafe fn extend(&mut self, src: *const T, n: usize) -> usize {
        if n <= self.cap - self.len {
            core::ptr::copy_nonoverlapping(src, self.data.add(self.len), n);
            self.len += n;
        }
        self.len
    }
}

#[no_mangle]
pub unsafe extern "C" fn fields_line_extend(s: &mut Line, src: *const u8, n: usize) -> usize {
    s.text.extend(src, n)
}

#[no_mangle]
pub unsafe extern "C" fn fields_history_extend(s: &mut History, src: *const u64, n: usize) -> usize {
    s.text.extend(src, n)
}
