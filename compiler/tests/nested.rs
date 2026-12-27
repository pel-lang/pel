use pel_compiler::{build, llvm};

fn attempt(body: &str) -> Result<(), String> {
    let src = format!(
        "
        struct Row {{ tag:usize, data:Buffer[u16] }}
        fn contents(r:&Row)->&[u16]{{ return r.data[..]; }}
        fn insert(r:&mut Row,n:usize)->error with alloc {{
            resize(r.data,n)?;
            return 0;
        }}
        fn conflict(a:&mut Row,b:&mut Row)->error with alloc {{
            resize(a.data,3)?;
            resize(b.data,5)?;
            return 0;
        }}
        fn grow(rows:&mut Buffer[Row])->(usize,error) with alloc {{
            resize(rows,4)?;
            return (1,0);
        }}
        pub fn trial(n:usize)->(usize,error) with alloc {{
            let mut rows=allocate[Row](3)?;
            resize(rows[1].data,n)?;
            {body}
        }}"
    );
    let module = build(&src)?;
    for ranges in [false, true] {
        llvm::emit(
            &module,
            &llvm::Options {
                ranges,
                ..Default::default()
            },
        )?;
    }
    Ok(())
}

#[test]
fn owner_fields_require_explicit_transfers() {
    for expr in [
        "let value=rows[1];",
        "let row=take(rows[1]); rows[0]=row;",
        "let row=take(rows[1]); rows[0]=move(row); rows[2]=move(row);",
        "let owner=take(rows[1].data); rows[0].data=move(owner); let n2=owner.len();",
        "let v=rows[1].data; rows[0].data=move(v);",
        "let shared=rows[..]; let item=take(shared[0]);",
        "let shared=rows[..]; insert(shared[1],n)?;",
    ] {
        let err = attempt(&format!("{expr} return (0,0);")).unwrap_err();
        assert!(!err.is_empty(), "{expr}");
    }
    attempt("let item=take(rows[1]); rows[2]=move(item); return (rows[1].data.len(),0);").unwrap();
    attempt("let payload=take(rows[1].data); rows[2].data=move(payload); return (rows[1].tag,0);")
        .unwrap();
}

#[test]
fn derived_loans_block_replacement_until_last_use() {
    for borrow in ["rows[1].data[..]", "contents(rows[1])", "rows[1].data"] {
        for action in [
            "let other=move(rows);",
            "let row=take(rows[1]);",
            "drop(rows);",
            "resize(rows[1].data,0)?;",
            "resize(rows,0)?;",
            "insert(rows[1],6)?;",
            "let a=Row{tag:1,data:allocate[u16](5)?}; rows[1]=move(a);",
            "let mut i=0; while i<n {resize(rows,4)?; i=i+1;}",
        ] {
            let bad = format!("let loan={borrow};{action}return (loan.len(),0);");
            let err = attempt(&bad).unwrap_err();
            assert!(
                err.contains("live view") || err.contains("moved or released"),
                "{bad} {err}"
            );
            let good = format!("let loan={borrow};let used=loan.len();{action}return (used,0);");
            attempt(&good).unwrap_or_else(|err| panic!("{good} {err}"));
        }
    }
}

#[test]
fn expression_temporaries_keep_parent_storage_alive() {
    for action in [
        "conflict(rows[0],rows[n])?;",
        "insert(rows[1],grow(rows)?)?;",
        "resize(rows[1].data,grow(rows)?)?;",
        "rows[0].tag=grow(rows)?;",
        "rows[0].data[grow(rows)?]=1;",
    ] {
        let err = attempt(&format!("{action} return (0,0);")).unwrap_err();
        assert!(err.contains("conflict"), "{action} {err}");
    }
    attempt("insert(rows[1],n)?; return (rows[1].data.len(),0);").unwrap();
}

#[test]
fn recursive_links_cannot_escape_or_swallow_their_parent() {
    let prefix = "struct Node { data:Buffer[u8], children:Buffer[Node] }";
    for (body,reason) in [
        ("pub fn exposed(input:&[Node])->usize{return input.len();}", "public slices"),
        ("fn dangling(n:usize)->(&[u8],error) with alloc {let roots=allocate[Node](n)?;return (roots[0].data[..],0);}", "escapes"),
        ("fn cycle(n:usize)->error with alloc {
            let mut roots=allocate[Node](1)?;
            resize(roots[0].children,n)?;
            let mut parent=take(roots[0]);
            parent.children[0]=move(parent);
            return 0;
        }","conflict")
    ]{
        let msg=build(&format!("{prefix} {body}")).unwrap_err();
        assert!(msg.contains(reason),"{body} {msg}");
    }
}

#[test]
fn generic_exchange_and_removal_use_normal_language_operations() {
    let all=format!("{}\n{}\n{}\n{}",
        include_str!("../programs/vector.pel"),
        include_str!("../programs/sequence.pel"),
        include_str!("../programs/groups.pel"),
        "pub fn small(x:&mut [u8],i:usize,j:usize)->error with alloc {exchange[u8](x,i,j)?; return 0;}"
    );
    let m = build(&all).unwrap();
    let inventory = m.obligations();
    assert!(inventory.contains("open body pel_local.exchange.Group"));
    assert!(inventory.contains("open body pel_local.exchange.8"));
    assert!(inventory.contains("open body groups"));
}
