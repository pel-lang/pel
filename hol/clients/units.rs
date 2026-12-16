#[repr(align(16))]
struct Block([u8; 512]);

extern "C" {
    fn pel_stack_read(data: *const u8, len: usize, base: usize, depth: usize) -> usize;
    fn pel_stack_view(data: *const u8, len: usize, base: usize, depth: usize) -> usize;
    fn pel_packet_get(data: *const u8, len: usize, at: usize, kind: usize) -> usize;
}

fn next(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn main() {
    let mut seed = 0xcc6d78923579a231;
    let mut block = Block([0; 512]);
    let bytes = &mut block.0;
    for _ in 0..64 {
        for b in bytes.iter_mut() {
            *b = next(&mut seed) as u8;
        }
        let saved = *bytes;
        for _ in 0..256 {
            let len = 1 + next(&mut seed) % bytes.len();
            let base = next(&mut seed) % len;
            let depth = next(&mut seed) % (len - base);
            let top = bytes[len - 1 - depth] as usize;
            let at = (next(&mut seed) % 31) * 16;
            let kind = if next(&mut seed) % 2 == 0 {
                0
            } else {
                next(&mut seed) | 1
            };
            let field = if kind == 0 {
                u32::from_be_bytes(bytes[at + 1..at + 5].try_into().unwrap()) as usize
            } else {
                u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap()) as usize
            };
            unsafe {
                assert_eq!(pel_stack_read(bytes.as_ptr(), len, base, depth), top);
                assert_eq!(pel_stack_view(bytes.as_ptr(), len, base, depth), top);
                assert_eq!(pel_packet_get(bytes.as_ptr(), bytes.len(), at, kind), field);
            }
        }
        assert_eq!(*bytes, saved);
    }
}
