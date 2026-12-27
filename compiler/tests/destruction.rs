use pel_compiler::{build, contracts, llvm, proposal};
use std::collections::{BTreeMap, BTreeSet};

fn emit(program: &str) -> String {
    let m = build(program).unwrap();
    llvm::emit(
        &m,
        &llvm::Options {
            hooks: true,
            ..Default::default()
        },
    )
    .unwrap()
}

fn symbol(line: &str) -> &str {
    line.split_once('@').unwrap().1.split_once('(').unwrap().0
}

fn check_calls(ir: &str) {
    let mut calls = BTreeMap::new();
    for body in ir.split("define internal ").skip(1) {
        let body = body.split_once("\n}").unwrap().0;
        let name = symbol(body.lines().next().unwrap());
        if !["pel.release", "pel.trim.", "pel.walk.", "pel.begin."]
            .iter()
            .any(|p| name.starts_with(p))
        {
            continue;
        }
        for op in ["alloca ", "ptrtoint ", "inttoptr "] {
            assert!(!body.contains(op), "{name} uses {op}");
        }
        let mut edges = BTreeSet::new();
        for line in body.lines().filter(|line| line.contains("call ")) {
            let to = symbol(line);
            if to != "pel_free" {
                edges.insert(to);
            }
        }
        calls.insert(name, edges);
    }
    assert!(calls.contains_key("pel.release"));
    while !calls.is_empty() {
        let old = calls.len();
        let leaves = calls
            .iter()
            .filter(|(_, edges)| edges.is_empty())
            .map(|(name, _)| *name)
            .collect::<BTreeSet<_>>();
        calls.retain(|name, outgoing| {
            outgoing.retain(|target| !leaves.contains(target));
            !leaves.contains(name)
        });
        assert!(
            calls.len() < old,
            "destructor cycle or unexpected callee {calls:?}"
        );
    }
}

const ROOT: &str = "pub fn run(n:usize)->error with alloc {let v=allocate[Root](n)?;return 0;}";

#[test]
fn one_loop_per_recursive_component() {
    let sources = [
        "struct Root { stem: Buffer[Branch], notes: Buffer[Name] }",
        "struct Name { text: Buffer[u8] }",
        "struct Branch { left: Buffer[Branch], right: Buffer[Row], index: Buffer[Index] }",
        "struct Row { a: Buffer[Name], entries:Buffer[Branch] }",
        "struct Index { next:Buffer[Index] }",
    ];
    let code = emit(&(sources.join("\n") + ROOT));
    assert_eq!(
        code,
        emit(&(sources.into_iter().rev().collect::<Vec<_>>().join("\n") + ROOT))
    );
    assert_eq!(code.matches("define internal void @pel.walk.").count(), 2);
    assert_eq!(code.matches("define internal ptr @pel.begin.").count(), 3);
    for row in ["Root", "Name", "Branch", "Row", "Index"] {
        assert!(code.contains(&format!(
            "define internal void @pel.release.{row}(ptr %slot)"
        )));
    }
    check_calls(&code);
}

#[test]
fn generic_recursive_and_bounded_rows() {
    let recursive = emit(
        "
        struct Node[T] { label:T, children:Buffer[Node[T]] }
        pub fn both(n:usize)->error with alloc {
            let first=allocate[Node[u8]](n)?;
            let second=allocate[Node[u64]](n)?;
            return 0;
        }",
    );
    assert_eq!(
        recursive.matches("define internal void @pel.walk.").count(),
        2
    );
    check_calls(&recursive);
    let direct = emit(&format!(
        "struct Root {{ rows:Buffer[Row] }} struct Row {{ bytes:Buffer[u8] }}{ROOT}"
    ));
    assert!(!direct.contains("@pel.walk."));
    assert!(direct.contains("call void @pel.release.Row(ptr %ptr0)"));
    check_calls(&direct);
}

#[test]
fn stored_owners_need_independent_machine_support() {
    let source = format!(
        "{}{}{}",
        include_str!("../programs/prefix.pel"),
        include_str!("spine.pel"),
        include_str!("grove.pel")
    );
    let module = build(&source).unwrap();
    check_calls(&emit(&source));
    for name in ["prefix", "spine", "grove", "woven"] {
        let f = &module.graphs[module.find(name).unwrap()];
        assert!(contracts::page(f, 4096).is_err());
        assert!(proposal::synthesize(f).is_err());
    }
}

#[test]
fn emit_only_reachable_storage_shapes() {
    let plain = emit(
        "struct Unused { inner:Buffer[Unused] }
        pub fn length(a:&[u8])->usize {return a.len();}",
    );
    assert!(!plain.contains("@pel.release.Unused"));
    assert!(!plain.contains("@pel.walk."));
    let selected = emit(
        "struct Tree { children:Buffer[Tree] }
        struct Sibling { children:Buffer[Sibling] }
        struct Root { child:Buffer[Tree] }
        pub fn allocate_some(n:usize)->error with alloc {
            let v=allocate[Root](n)?;
            return 0;
        }",
    );
    assert!(selected.contains("@pel.walk.Tree"));
    assert!(selected.contains("@pel.release.Root"));
    assert!(!selected.contains("Sibling"));
    check_calls(&selected);
}
