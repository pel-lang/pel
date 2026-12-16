#![no_std]

struct Buffer<'a, T> {
    data: &'a mut [T],
    len: usize,
}

impl<T: Copy> Buffer<'_, T> {
    fn append(&mut self, source: &[T]) -> usize {
        if let Some(space) = self.data.get_mut(self.len..) {
            if let Some(dest) = space.get_mut(..source.len()) {
                dest.copy_from_slice(source);
                self.len += source.len();
            }
        }
        self.len
    }
}

unsafe fn push_all<T: Copy>(data: *mut T, cap: usize, len: usize, src: *const T, count: usize) -> usize {
    let mut buffer = Buffer { data: core::slice::from_raw_parts_mut(data, cap), len };
    buffer.append(core::slice::from_raw_parts(src, count))
}

#[no_mangle]
pub unsafe extern "C" fn handoff_push_all8(data: *mut u8, cap: usize, len: usize, src: *const u8, count: usize) -> usize {
    push_all(data, cap, len, src, count)
}

#[no_mangle]
pub unsafe extern "C" fn handoff_push_all64(data: *mut u64, cap: usize, len: usize, src: *const u64, count: usize) -> usize {
    push_all(data, cap, len, src, count)
}
