macro_rules! functions {
    ($t:ty, $insert:ident, $remove:ident, $push:ident, $extend:ident) => {
        #[no_mangle]
        pub extern "C" fn $insert(v: &mut Vec<$t>, i: usize, x: usize) -> usize {
            if i <= v.len() && v.len() < v.capacity() {
                v.insert(i, x as $t);
            }
            v.len()
        }

        #[no_mangle]
        pub extern "C" fn $remove(v: &mut Vec<$t>, i: usize, value: &mut $t, _: usize) -> usize {
            if i < v.len() {
                *value = v.remove(i);
            }
            v.len()
        }

        #[no_mangle]
        pub extern "C" fn $push(v: &mut Vec<$t>, x: usize) -> usize {
            if v.len() < v.capacity() {
                v.push(x as $t);
            }
            v.len()
        }

        #[no_mangle]
        pub unsafe extern "C" fn $extend(v: &mut Vec<$t>, src: *const $t, n: usize) -> usize {
            if n <= v.capacity() - v.len() {
                v.extend_from_slice(std::slice::from_raw_parts(src, n));
            }
            v.len()
        }
    };
}

functions!(u8, vectors_insert8, vectors_remove8, vectors_push8, vectors_extend8);
functions!(u64, vectors_insert64, vectors_remove64, vectors_push64, vectors_extend64);
