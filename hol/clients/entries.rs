include!(env!("PEL_BINDINGS"));
mod slot_client;
use std::mem::{align_of, offset_of, size_of};

#[repr(C, align(8))]
struct ItemRow {
    kind: u8,
    key: u32,
    weight: u16,
}

#[repr(C, packed)]
struct Wire {
    kind: u8,
    key: u32,
}

fn main() {
    assert_eq!(
        (
            size_of::<ItemRow>(),
            align_of::<ItemRow>(),
            offset_of!(ItemRow, weight)
        ),
        (16, 8, 8)
    );
    assert_eq!((size_of::<Wire>(), align_of::<Wire>()), (5, 1));
    slot_client::exercise::<ItemRow>(
        entries_pushitem,
        entries_setitem,
        entries_getitem,
        Some((entries_keyitem, offset_of!(ItemRow, key), false)),
    );
    slot_client::exercise::<Wire>(
        entries_pushwire,
        entries_setwire,
        entries_getwire,
        Some((entries_keywire, offset_of!(Wire, key), true)),
    );
}
