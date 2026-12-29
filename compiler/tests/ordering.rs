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
        .filter(|s| s.starts_with("pel_local.stable_sort."))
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
