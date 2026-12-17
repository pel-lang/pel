use core::ptr::copy_nonoverlapping;

macro_rules! row {
    ($get:ident, $set:ident, $push:ident, $size:literal) => {
        #[no_mangle]
        pub unsafe extern "C" fn $get(
            s: *const u8,
            _: usize,
            i: usize,
            out: *mut u8,
            _: usize,
        ) -> usize {
            copy_nonoverlapping(s.add(i * $size), out, $size);
            $size
        }

        #[no_mangle]
        pub unsafe extern "C" fn $set(
            s: *mut u8,
            _: usize,
            i: usize,
            value: *const u8,
            _: usize,
        ) -> usize {
            copy_nonoverlapping(value, s.add(i * $size), $size);
            $size
        }

        #[no_mangle]
        pub unsafe extern "C" fn $push(
            s: *mut u8,
            n: usize,
            i: usize,
            value: *const u8,
            _: usize,
        ) -> usize {
            if n - i * $size < $size {
                return i;
            }
            copy_nonoverlapping(value, s.add(i * $size), $size);
            i + 1
        }
    };
}
