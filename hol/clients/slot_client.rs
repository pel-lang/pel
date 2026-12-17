type Store = unsafe extern "C" fn(*mut u8, usize, usize, *const u8, usize) -> usize;
type Fetch = unsafe extern "C" fn(*const u8, usize, usize, *mut u8, usize) -> usize;
type Key = unsafe extern "C" fn(*const u8, usize, usize) -> usize;

#[repr(align(16))]
struct Aligned([u8; 160]);

pub fn exercise<T>(push: Store, set: Store, get: Fetch, key: Option<(Key, usize, bool)>) {
    let width = std::mem::size_of::<T>();
    let mut state = 0x91af_c90e_691b_423dusize;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for step in 0..8192 {
        let mut storage = Aligned(std::array::from_fn(|_| draw() as u8));
        let mut model = storage.0;
        let mut v: [u8; 16] = std::array::from_fn(|_| draw() as u8);
        let mut out: [u8; 35] = std::array::from_fn(|_| draw() as u8);
        let mut result = out;
        let offset = 16 * (step % 2);
        let n = draw() % 7;
        let cap = n * width + draw() % (2 * width + 1);
        let data = storage.0[offset..].as_mut_ptr();
        let fit = cap - n * width >= width;
        if fit {
            let at = offset + n * width;
            model[at..at + width].copy_from_slice(&v[..width]);
        }
        let count = unsafe { push(data, cap, n, v.as_ptr(), width) };
        assert_eq!(count, n + usize::from(fit));
        assert_eq!(storage.0, model);
        let i = draw() % 8;
        let j = offset + i * width;
        let len = i * width + width + draw() % (width + 1);
        v[..width].reverse();
        model[j..j + width].copy_from_slice(&v[..width]);
        let p = draw() % 3;
        let bytes = width + draw() % (width + 1);
        result[p..p + width].copy_from_slice(&model[j..j + width]);
        unsafe {
            assert_eq!(set(data, len, i, v.as_ptr(), width), width);
            assert_eq!(get(data, len, i, out[p..].as_mut_ptr(), bytes), width);
            if let Some((read, field, big)) = key {
                let start = field + j;
                let raw = model[start..start + 4].try_into().unwrap();
                let value = if big {
                    u32::from_be_bytes(raw)
                } else {
                    u32::from_le_bytes(raw)
                };
                assert_eq!(read(data, len, i * width), value as usize);
            }
        }
        assert_eq!(storage.0, model);
        assert_eq!(out, result);
    }
}
