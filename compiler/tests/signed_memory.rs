pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn signed_lanes_survive_byte_order_and_storage_changes() {
    let module = build(include_str!("signed_memory.pel")).unwrap();
    for linux in [false, true] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        for object in [
            arm64::compile(&module, &options).unwrap(),
            arm64::compile_without_search(&module, &options).unwrap(),
        ] {
            if linux == cfg!(target_os = "linux") {
                support::run(&object, include_str!("signed_memory.c"));
            } else {
                object.encode(linux).unwrap();
            }
        }
    }
}
