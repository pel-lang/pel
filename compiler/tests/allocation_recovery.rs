pub mod support;

use pel_compiler::{arm64, workspace::Workspace};

fn exercise(entry: &str, driver: &str) {
    let mut project = Workspace::default();
    for (name, source) in [
        ("option", include_str!("../../lib/option.pel")),
        ("result", include_str!("../../lib/result.pel")),
        ("hash_map", include_str!("../../lib/hash_map.pel")),
        ("byte_map", include_str!("../../lib/byte_map.pel")),
        ("ordering", include_str!("../../lib/ordering.pel")),
        ("client", include_str!("allocation_recovery.pel")),
    ] {
        project.set(project.revision(), name, source).unwrap();
    }
    let module = project
        .snapshot("client", entry)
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
    let driver = format!("{}\n{driver}", include_str!("host.h"));
    for compile in [arm64::compile, arm64::compile_without_search] {
        let image = compile(&module, &options).unwrap();
        if entry == "arrange" {
            assert!(image.relocations.iter().any(|r| r.name == "pthread_create"));
        }
        support::run(&image, &driver);
    }
}

#[test]
fn owned_map_entries_survive_allocation_failure_and_retry() {
    let driver = r#"
typedef struct { W retried, error; } Result;
Result populate(W);

int main(void) {
    const W n = 25;
    reset(0);
    Result r = populate(n);
    require(!r.error && !r.retried);
    clean();

    size_t count = attempts, entries = 0, growths = 0;
    size_t expected[sizeof sizes / sizeof *sizes];
    for (size_t i = 0; i < count; ++i) {
        if (sizes[i] == 1) ++entries;
        else if (i && sizes[i-1] == 1) ++growths;
        expected[i] = entries;
    }
    require(entries == n && growths >= 3);
    for (size_t i = 0; i < count; ++i) {
        reset(i + 1);
        r = populate(n);
        require(!r.error && r.retried == expected[i]);
        require(attempts > count && releases + 1 == attempts);
        clean();
    }
    return 0;
}
"#;
    for entry in ["populate", "ensure_entries"] {
        exercise(entry, &driver.replace("populate", entry));
    }
}

#[test]
fn map_clients_distinguish_rejection_from_storage_failure() {
    exercise(
        "check_entries",
        r#"
typedef struct { W cause, status; } Answer;
Answer check_entries(W, W);

int main(void) {
    for (W strings = 0; strings < 2; ++strings) {
        const W n = 25;
        reset(0);
        Answer r = check_entries(n, strings);
        require(!r.status && r.cause == 3);
        clean();
        size_t count = attempts;
        size_t entries = 0;
        size_t causes[256];
        for (size_t i = 0; i < count; ++i) {
            causes[i] = sizes[i] == 1 ? 1 : 2;
            entries += causes[i] == 1;
        }
        require(entries == n + 1 && count > entries + 2);
        for (size_t i = 0; i < count; ++i) {
            reset(i + 1);
            r = check_entries(n, strings);
            require(!r.status && r.cause == causes[i] && attempts == i + 1);
            clean();
        }
    }
    return 0;
}
"#,
    );
}

#[test]
fn failed_parallel_sort_preserves_input_for_a_stable_retry() {
    exercise(
        "arrange",
        r#"
typedef struct { W key, position; } Row;
W arrange(Row *, W);

int main(void) {
    Row rows[] = {{9,9}, {2,0}, {1,1}, {2,2}, {0,3}, {2,4}, {1,5}, {0,6}, {8,8}};
    Row sorted[] = {{9,9}, {0,3}, {0,6}, {1,1}, {1,5}, {2,0}, {2,2}, {2,4}, {8,8}};
    Row original[9];
    memcpy(original, rows, sizeof rows);
    reset(1);
    require(!arrange(rows + 1, 0) && !arrange(rows + 1, 1) && !attempts);
    require(arrange(rows + 1, 7) == ENOMEM);
    require(attempts == 1 && sizes[0] == 7 * sizeof(Row));
    require(!memcmp(rows, original, sizeof rows));
    clean();

    require(!arrange(rows + 1, 7));
    require(attempts == 2 && sizes[1] == sizes[0] && releases == 1);
    require(!memcmp(rows, sorted, sizeof rows));
    clean();
    return 0;
}
"#,
    );
}
