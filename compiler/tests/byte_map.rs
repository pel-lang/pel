pub mod support;

use pel_compiler::{arm64, workspace::Workspace};

#[test]
fn byte_keys_and_owned_values_survive_growth_and_allocation_failures() {
    let mut project = Workspace::default();
    project
        .set(0, "byte_map", include_str!("../../lib/byte_map.pel"))
        .unwrap();
    project
        .set(1, "client", include_str!("byte_map_client.pel"))
        .unwrap();
    let module = project
        .snapshot("client", "rows")
        .unwrap()
        .compile(true)
        .unwrap();
    let image = arm64::compile(
        &module,
        &arm64::Options {
            hooks: true,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        },
    )
    .unwrap();
    support::run(
        &image,
        concat!(
            include_str!("host.h"),
            r#"
typedef struct { size_t value, status; } Result;
extern Result rows(size_t);

int main(void) {
    const size_t n = 25;
    reset(0);
    Result r = rows(n);
    require(!r.status && r.value == n * n && moved);
    clean();
    size_t count = attempts;
    for (size_t i = 1; i <= count; ++i) {
        reset(i);
        r = rows(n);
        require(r.status == ENOMEM && !r.value && attempts == i);
        clean();
    }
    return 0;
}
"#
        ),
    );
}
