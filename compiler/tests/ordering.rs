mod support;

use pel_compiler::{arm64, workspace::Workspace};

#[test]
fn stable_sort_preserves_ties_and_survives_allocation_failure() {
    let mut workspace = Workspace::default();
    workspace
        .set(0, "ordering", include_str!("../../lib/ordering.pel"))
        .unwrap();
    workspace
        .set(
            workspace.revision(),
            "client",
            r#"
        use ordering: stable_sort;

        struct Row { key: usize, tag: usize }

        fn earlier(rank: &[u16], a: Row, b: Row) -> bool {
            return rank[a.key] < rank[b.key];
        }

        fn descending(context: &[u8], a: u16, b: u16) -> bool {
            return a > b;
        }

        pub fn order(rank: &[u16], rows: &mut [Row], numbers: &mut [u16]) -> error with alloc {
            stable_sort[Row, u16, fn earlier](rank, rows)?;
            stable_sort[u16, u8, fn descending]("", numbers)?;
            return 0;
        }
    "#,
        )
        .unwrap();
    let module = workspace
        .snapshot("client", "order")
        .unwrap()
        .compile(false)
        .unwrap();
    let sorts = module
        .graphs
        .iter()
        .map(|g| g.symbol())
        .filter(|s| s.starts_with("pel_local.local8_ordering_stable_sort."))
        .collect::<Vec<_>>();
    assert_eq!(sorts.len(), 2);
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                hooks: true,
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::function(&image, "order", false, &sorts);
        support::run(&image, include_str!("ordering.c"));
    }
}

#[test]
fn stable_key_sort_reuses_storage_and_checks_capacity_before_writing() {
    let mut workspace = Workspace::default();
    workspace
        .set(0, "ordering", include_str!("../../lib/ordering.pel"))
        .unwrap();
    workspace
        .set(
            workspace.revision(),
            "client",
            r#"
        use ordering: stable_sort_by_key, stable_sort_by_key_with;

        struct Row { key: usize, tag: usize }

        fn lookup(rank: &[usize], row: Row) -> usize {
            return rank[row.key + 1];
        }

        pub fn order(rank: &[usize], rows: &mut [Row],
            scratch: &mut [Row], offsets: &mut [usize]) -> error with alloc {
            if rank[0] < 2 {
                stable_sort_by_key[Row, usize, fn lookup](rank, rows, rank[0] == 1)?;
            } else {
                stable_sort_by_key_with[Row, usize, fn lookup](
                    rank, rows, rank[0] == 3, scratch, offsets)?;
            }
            return 0;
        }
    "#,
        )
        .unwrap();
    let module = workspace
        .snapshot("client", "order")
        .unwrap()
        .compile(false)
        .unwrap();
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                hooks: true,
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::run(&image, include_str!("ordering_keys.c"));
    }
}
