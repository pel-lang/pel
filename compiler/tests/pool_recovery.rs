pub mod support;

use pel_compiler::{arm64, workspace::Workspace};

#[test]
fn pool_growth_and_transfers_survive_allocation_failure() {
    let mut project = Workspace::default();
    for (name, source) in [
        ("option", include_str!("../../lib/option.pel")),
        ("pool", include_str!("../../lib/pool.pel")),
        ("client", include_str!("pool_recovery.pel")),
    ] {
        project.set(project.revision(), name, source).unwrap();
    }
    let module = project
        .snapshot("client", "exercise")
        .unwrap()
        .compile(true)
        .unwrap();
    let options = arm64::Options {
        abi: arm64::Abi::Mixed,
        hooks: true,
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let driver = concat!(
        include_str!("host.h"),
        r#"
typedef struct { W retried, error; } Result;
Result exercise(W);

int main(void) {
    const W n = 37;
    reset(0);
    Result r = exercise(n);
    require(!r.error && !r.retried && moved);
    clean();
    size_t count = attempts, inserts = 0, transfers = 0;
    for (size_t i = 1; i <= count; ++i) {
        reset(i);
        r = exercise(n);
        clean();
        if (i <= 2) {
            require(r.error == ENOMEM && !r.retried);
        } else {
            require(!r.error && (r.retried == 1 || r.retried == 2));
            if (r.retried == 1) ++inserts;
            else ++transfers;
        }
    }
    require(inserts >= n + 4 && transfers >= 4);
    return 0;
}
"#
    );
    for compile in [arm64::compile, arm64::compile_without_search] {
        support::run(&compile(&module, &options).unwrap(), driver);
    }
}
