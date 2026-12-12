include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x94d049bb133111ebusize;
    let mut next = || {
        seed = seed.wrapping_mul(0x9e3779b185ebca87).wrapping_add(1);
        seed ^ (seed >> 33)
    };
    let mut bytes: [u8; 544] = std::array::from_fn(|_| next() as u8);
    let mut words: [u64; 544] = std::array::from_fn(|_| next() as u64);
    let (mut b, mut w) = (bytes, words);
    for trial in 0..65536 {
        let n = next() % 513;
        let off = 1 + next() % 16;
        let i = match trial % 8 {
            0 => usize::MAX,
            1 => n,
            2 => 0,
            3 => n.saturating_sub(1),
            _ => next() % (n + 3),
        };
        let v = next();
        let byte = v as u8;
        let before = b[off..off + n]
            .get_mut(i)
            .map(|x| std::mem::replace(x, byte))
            .unwrap_or(byte);
        let previous = w[off..off + n]
            .get_mut(i)
            .map(|x| std::mem::replace(x, v as u64))
            .unwrap_or(v as u64);
        unsafe {
            assert_eq!(
                edit_replace_byte(bytes[off..].as_mut_ptr(), n, i, byte as usize),
                before as usize
            );
            assert_eq!(
                edit_replace_word(words[off..].as_mut_ptr(), n, i, v),
                previous as usize
            );
        }
        assert_eq!((b, w), (bytes, words));
    }
}
