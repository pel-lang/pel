#![no_std]

include!("../copy.rs");

row!(entries_getitem, entries_setitem, entries_pushitem, 16);
row!(entries_getwire, entries_setwire, entries_pushwire, 5);

#[no_mangle]
pub unsafe extern "C" fn entries_keyitem(s: *const u8, _: usize, at: usize) -> usize {
    u32::from_le(s.add(at + 4).cast::<u32>().read_unaligned()) as usize
}

#[no_mangle]
pub unsafe extern "C" fn entries_keywire(s: *const u8, _: usize, at: usize) -> usize {
    u32::from_be(s.add(at + 1).cast::<u32>().read_unaligned()) as usize
}
