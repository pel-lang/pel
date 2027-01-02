mod support;

use pel_compiler::{
    arm64::{self, Options},
    build, build_with, contracts, proposal,
    workspace::{Session, Workspace},
};

#[test]
fn checked_views_preserve_bytes_and_addresses() {
    let m = build_with(
        include_str!("le_view.pel"),
        &["fn inspect_words(a:&[u32])->usize ensures result==a.len();"],
    )
    .unwrap();
    for linux in [false, true] {
        let opts = Options {
            ranges: true,
            hooks: true,
            linux,
            ..Default::default()
        };
        for object in [
            arm64::compile(&m, &opts).unwrap(),
            arm64::compile_without_search(&m, &opts).unwrap(),
        ] {
            support::function(&object, "sample", false, &[]);
            let mut offsets = object
                .constants
                .iter()
                .filter(|s| &object.data[s.offset..s.offset + s.size] == b"abcdefgh")
                .map(|s| s.offset % 8)
                .collect::<Vec<_>>();
            offsets.sort_unstable();
            assert_eq!(offsets, [0, 1, 2]);
            if linux == cfg!(target_os = "linux") {
                support::run(&object, include_str!("le_view.c"));
            } else {
                object.encode(linux).unwrap();
            }
        }
    }
}

fn reject(source: &str, needle: &str) {
    let msg = build(source).unwrap_err();
    assert!(msg.contains(needle), "{source}\n{msg} expected {needle}");
}

#[test]
fn type_and_propagation_are_explicit() {
    for (body, msg) in [
        ("let v=le_view[bool](a)?;", "integer"),
        ("let v=le_view[Buffer[u8]](a)?;", "integer"),
        ("let v=le_view(a)?;", "integer"),
        ("let v=le_view[u32](b)?;", "byte slice"),
        ("let v=le_view[u32](a,a)?;", "one byte slice"),
        ("let v=le_view[u32](a);", "fallible"),
        ("le_view[u32](a)?;", "unused result"),
        ("let v=le_view[u32](a)?; v[0]=3;", "shared slice"),
        (
            "let mut v=le_view[u32](a)?;",
            "expected &mut [u32], found &[u32]",
        ),
        (
            "let v:&mut[u32]=le_view[u32](a)?;",
            "expected &mut [u32], found &[u32]",
        ),
    ] {
        reject(
            &format!("fn f(a:&mut[u8],b:&[u16])->error{{{body}return 0;}}"),
            msg,
        );
    }
    reject(
        "fn f(a:&[u8])->usize{return le_view[u32](a)?.len();}",
        "fallible",
    );
}

#[test]
fn loans_keep_their_byte_origin_through_calls_and_slices() {
    let helper = "fn view(a:&[u8])->(&[u32],error){return (le_view[u32](a)?,0);}
        fn change(a:&mut[u8],b:&[u32])->error{a[0]=b[0];return 0;}";
    for action in [
        "let words=le_view[u32](a)?; a[7]=1; let n=words[1];",
        "let words=le_view[u32](a[4..12])?; a[9]=1; let n=words[1];",
        "let words=view(a[4..12])?; a[9]=1; let n=words[1];",
        "let words=le_view[u32](a)?[1..2]; a[6]=1; let n=words[0];",
        "change(a,le_view[u32](a)?)?;",
        "change(a[5..6],view(a[4..12])?)?;",
        "let mut bytes=a[..8]; let words=le_view[u32](a)?; bytes[1]=1; let n=words[0];",
        "let words=view(a)?; resize(a,4)?; let n=words[0];",
        "let words=le_view[u32](a)?; let copy=words[1..]; a[4]=3; let n=copy.len();",
    ] {
        let source = format!(
            "{helper} fn f()->error with alloc{{let mut a=allocate[u8](16)?;{action}return 0;}}"
        );
        reject(&source, "conflict");
    }
    reject(
        "fn f()->error with alloc { let mut a=allocate[u8](16)?;
        let words=le_view[u32](a)?; drop(a); let n=words[0]; return 0; }",
        "moved or released",
    );
    reject(
        "fn f()->error with alloc { let mut a=allocate[u8](16)?;
        let words=le_view[u32](a)?; let b=move(a); let n=words[0]; return 0; }",
        "moved or released",
    );
    reject(
        "struct Pair { words:&[u32] }
        fn leak()->(Pair,error) {let mut a=local_array[u8](4);
            return (Pair { words: le_view[u32](a)? },0);}",
        "escapes local storage",
    );
    for action in [
        "let mut a=local_array[u8](16);return (le_view[u32](a)?,0);",
        "let mut a=local_array[u8](16);return (view(a[4..12])?,0);",
        "let a=allocate[u8](8)?;return (view(a)?,0);",
    ] {
        reject(
            &format!("{helper} fn leak()->(&[u32],error) with alloc{{{action}}}"),
            "escapes local storage",
        );
    }
    build(&format!(
        "{helper} fn ok(a:&mut[u8])->error {{
        let words=le_view[u32](a[4..12])?;
        change(a[..4],words)?;
        a[4]=1;
        return 0;
    }}"
    ))
    .unwrap();
}

#[test]
fn pending_views_exclude_writes_in_later_arguments_and_indices() {
    let sample = |value: &str| {
        format!(
            "fn edit(a:&mut[u8])->usize {{a[0]=8;return 0;}}
         fn get[T](a:&[T],i:usize)->usize {{return a[i];}}
         fn first(a:&[u8])->&[u8] {{return a;}}
         fn f(a:&mut[u8])->(usize,error) {{return ({value},0);}}"
        )
    };
    for expr in [
        "get[u16](le_view[u16](a)?,edit(a))",
        "le_view[u16](a)?[edit(a)]",
        "le_view[u16](a[2..4])?[edit(a[3..4])]",
        "le_view[u16](a)?[edit(a)..].len()",
        "get[u8](a,edit(a))",
        "get[u8](first(a),edit(a))",
        "a[..][edit(a)]",
        "a[edit(a)]",
        "take(a[edit(a)])",
        "a[2..4][edit(a[2..])]",
    ] {
        reject(&sample(expr), "conflict");
    }
    for expr in [
        "le_view[u16](a[2..4])?[edit(a[..2])]",
        "get[u8](a[..2],edit(a[2..]))",
        "get[u8](a,a[0])",
        "a[a[0]]",
    ] {
        build(&sample(expr)).unwrap_or_else(|e| panic!("{expr}: {e}"));
    }
    build("fn f(a:&mut[u8])->error {a[0]=take(a[1]);return 0;}").unwrap();
}

#[test]
fn projected_buffers_keep_their_loan_during_index_evaluation() {
    let sample = |expr: &str| {
        format!(
            "struct Row {{data:Buffer[u8]}}
         fn edit(a:&mut[u8])->usize {{a[0]=8;return 0;}}
         fn touch(rows:&mut[Row])->usize {{rows[0].data[0]=8;return 0;}}
         fn inspect(rows:&mut[Row])->(usize,error) {{return ({expr},0);}}"
        )
    };
    for expr in [
        "le_view[u16](rows[0].data)?[edit(rows[0].data)]",
        "le_view[u16](rows[0].data)?[touch(rows)]",
        "rows[0].data[edit(rows[0].data)]",
        "rows[touch(rows)].data[0]",
    ] {
        reject(&sample(expr), "conflict");
    }
    build(&sample("le_view[u16](rows[0].data)?[edit(rows[1].data)]")).unwrap();
}

#[test]
fn separation_tracks_the_byte_range_before_reinterpreting() {
    for lo in [0, 4, 8] {
        for hi in (lo..=12).step_by(4) {
            for index in 0..=12 {
                let source = format!(
                    "fn f(a:&mut[u8])->(usize,error){{
                    let words=le_view[u32](a[{lo}..{hi}])?;
                    a[{index}]=1;
                    return (words.len(),0);
                }}"
                );
                if (lo..hi).contains(&index) {
                    reject(&source, "conflict");
                } else {
                    build(&source).unwrap();
                }
            }
        }
    }
}

#[test]
fn page_export_tracks_transitive_view_use_across_edits() {
    let mut ws = Workspace::default();
    let mut session = Session::default();
    let plain = "return b.len();";
    let view = "match try le_view[usize](b) {ok(w){return w.len();} error(e){return 0;}}";
    let mut source = format!(
        "fn inner(b:&[u8])->usize{{{plain}}}
        pub fn outer(b:&[u8])->usize ensures result<=b.len() {{return inner(b);}}"
    );
    ws.set(0, "sample", &source).unwrap();
    for body in [plain, view, plain] {
        let start = source.find('{').unwrap() + 1;
        let end = source.find("}\n").unwrap();
        if &source[start..end] != body {
            ws.edit(ws.revision(), "sample", start..end, body).unwrap();
            source.replace_range(start..end, body);
        }
        session.analyze(&mut ws, "sample", "outer").unwrap();
        let m = session.program(&ws, "sample", "outer").unwrap();
        let graph = &m.graphs[m.entry("outer").unwrap()];
        if body == view {
            assert!(contracts::page(graph, 0).unwrap_err().contains("le_view"));
            assert!(proposal::synthesize(graph).is_err());
            assert!(contracts::exact_result(graph, 0).is_err());
        } else {
            contracts::page(graph, 0).unwrap();
        }
        let opts = Options {
            ranges: true,
            ..Default::default()
        };
        assert_eq!(
            arm64::emit(m, &opts).unwrap(),
            arm64::emit(&build(&source).unwrap(), &opts).unwrap()
        );
    }
}
