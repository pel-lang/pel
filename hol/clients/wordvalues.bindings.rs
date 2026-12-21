#[cfg(not(all(target_pointer_width = "64", target_endian = "little")))]
compile_error!("Pel values require 64-bit little endian");
#[derive(Clone, Copy)]
#[repr(C)]
pub struct PelValueReply {
    pub field_value: u32,
    pub field_status: u32,
}
const _: () = {
    assert!(::core::mem::size_of::<PelValueReply>() == 8);
    assert!(::core::mem::offset_of!(PelValueReply, field_value) == 0);
    assert!(::core::mem::offset_of!(PelValueReply, field_status) == 4);
};
const _: () = assert!(::core::mem::align_of::<PelValueReply>() == 4);
#[derive(Clone, Copy)]
#[repr(C)]
pub struct PelValueWindow {
    pub field_start: usize,
    pub field_limit: usize,
}
const _: () = {
    assert!(::core::mem::size_of::<PelValueWindow>() == 16);
    assert!(::core::mem::offset_of!(PelValueWindow, field_start) == 0);
    assert!(::core::mem::offset_of!(PelValueWindow, field_limit) == 8);
};
const _: () = assert!(::core::mem::align_of::<PelValueWindow>() == 8);
#[link(name = "wordvalues", kind = "static")]
unsafe extern "C" {
    pub fn wordvalues_fits(a0: *const u8, n0: usize, a1: PelValueWindow, a2: PelValueWindow) -> usize;
    pub fn wordvalues_readbe(a0: *const u8, n0: usize, a1: PelValueWindow) -> PelValueReply;
    pub fn wordvalues_readle(a0: *const u8, n0: usize, a1: PelValueWindow) -> PelValueReply;
    pub fn wordvalues_writebe(a0: *mut u8, n0: usize, a1: PelValueWindow, a2: usize) -> PelValueReply;
    pub fn wordvalues_writele(a0: *mut u8, n0: usize, a1: PelValueWindow, a2: usize) -> PelValueReply;
}
pub type PelCallbackRead = unsafe extern "C" fn(*const u8, usize, PelValueWindow) -> PelValueReply;
pub struct PelTableRead;
impl PelTableRead {
    pub fn get(index: usize) -> ::core::option::Option<PelCallbackRead> {
        match index {
            0 => ::core::option::Option::Some(wordvalues_readbe),
            1 => ::core::option::Option::Some(wordvalues_readle),
            _ => ::core::option::Option::None,
        }
    }
}
pub type PelCallbackWrite = unsafe extern "C" fn(*mut u8, usize, PelValueWindow, usize) -> PelValueReply;
pub struct PelTableWrite;
impl PelTableWrite {
    pub fn get(index: usize) -> ::core::option::Option<PelCallbackWrite> {
        match index {
            0 => ::core::option::Option::Some(wordvalues_writebe),
            1 => ::core::option::Option::Some(wordvalues_writele),
            _ => ::core::option::Option::None,
        }
    }
}
