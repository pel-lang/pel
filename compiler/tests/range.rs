use pel_compiler::{arm64, build, range};

fn allocations(obj: &pel_compiler::object::Object, name: &str) -> usize {
    let f = obj.functions.iter().find(|s| s.name == name).unwrap();
    obj.relocations
        .iter()
        .filter(|r| r.name == "pel.allocate" && (f.offset..f.offset + f.size).contains(&r.offset))
        .count()
}

fn removed(text: &str, name: &str) -> (usize, usize) {
    let m = build(text).unwrap();
    let graph = &m.graphs[m.find(name).unwrap()];
    let plan = range::plan(graph);
    (plan.removable().len(), plan.decisions.len())
}

#[test]
fn model_source_of_checked_bounds() {
    let source = include_str!("../programs/reverse_positions.pel");
    assert_eq!(removed(source, "reverse_positions"), (4, 4));
    let unbound = source.replace("requires lines.len() <= out.len()", "");
    assert_eq!(removed(&unbound, "reverse_positions"), (3, 4));
    let wrong = source.replace(
        "requires lines.len() <= out.len()",
        "requires lines.len() >= out.len()",
    );
    assert_eq!(removed(&wrong, "reverse_positions"), (3, 4));
    let less = source.replace("out[i] =", "out[i+1] =");
    let (a, n) = removed(&less, "reverse_positions");
    assert_eq!(a + 1, n);
    let extra = source.replace("lines.len() - i - 1];", "lines.len() - i];");
    let (a, n) = removed(&extra, "reverse_positions");
    assert_eq!(a + 1, n);
}

#[test]
fn preconditions_do_not_discharge_their_own_faults() {
    let src = "pub fn inspect(s:&[u8],i:usize)->usize requires s[i]>0, i<s.len() {return s[i];}";
    let m = build(src).unwrap();
    let image = arm64::compile(
        &m,
        &arm64::Options {
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(removed(src, "inspect"), (1, 2));
    let traps = image
        .text
        .as_chunks::<4>()
        .0
        .iter()
        .filter(|w| **w == 0xd4200000u32.to_le_bytes())
        .count();
    assert_eq!(traps, 3);
    let open = "pub fn get(s:&[u8],i:usize)->usize ensures i<s.len() {return s[i];}";
    assert_eq!(removed(open, "get"), (0, 1));
    let bad = "pub fn get(s:&[u8],i:usize)->usize requires i<s.len() || i==0 {return s[i];}";
    assert_eq!(removed(bad, "get"), (0, 1));
}

#[test]
fn relocation_discards_old_extent() {
    let src = "fn reset(s:&mut Buffer[u8])->error with alloc {resize(s,0)?;return 0;}
        pub fn read_now(n:usize)->(usize,error) with alloc {
            let mut s=allocate[u8](n)?;
            if n>1 {reset(s)?;return (s[1],0);}
            return (0,0);
        }";
    assert_eq!(removed(src, "read_now"), (0, 1));
    assert_eq!(removed(&src.replace("reset(s)?;", ""), "read_now"), (1, 1));
    assert_eq!(
        removed(&src.replace("reset(s)?;", "resize(s,0)?;"), "read_now"),
        (0, 1)
    );
    let scalar = "struct Box {i:usize}
      fn bump(x:&mut Box)->usize {x.i=99;return 0;}
      pub fn get(s:&[u8])->usize {
        let mut index=Box{i:0};
        if 0<s.len() {let y=bump(index);return s[index.i];}
        return 0;
      }";
    assert_eq!(removed(scalar, "get"), (0, 1));
}

#[test]
fn checks_follow_paths_and_lifetimes() {
    let body = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        if x>=s.len() {return (1,0);}
        let a=s[x];
        return (a,0);}";
    assert_eq!(removed(body, "read_now"), (1, 1));
    let join = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        let mut i=0;
        if x<s.len(){i=x;}
        return (s[i],0);}";
    assert_eq!(removed(join, "read_now"), (0, 1));
    let step = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        let mut i=0;
        while i<x {let b=s[i];i=i+1;}
        return (0,0);}";
    assert_eq!(removed(step, "read_now"), (1, 2));
}

#[test]
fn trap_and_arithmetic_boundaries() {
    for (expr, k) in [
        ("x+1", 0),
        ("x+0", 1),
        ("x-0", 1),
        ("x-1", 0),
        ("x*0", 1),
        ("x*1", 1),
        ("x*2", 0),
        ("x/3", 1),
        ("x/0", 0),
        ("x%0", 0),
        ("x<<1", 0),
        ("x<<0", 1),
        ("x>>64", 0),
        ("x>>63", 1),
    ] {
        assert_eq!(
            removed(
                &format!("pub fn f(x:usize)->(usize,error){{return ({expr},0);}}"),
                "f"
            ),
            (k, 1),
            "{expr}"
        );
    }
    let src = "pub fn mul(x:usize)->usize requires x<=9223372036854775807 {return x*2;}";
    assert_eq!(removed(src, "mul"), (1, 1));
    assert_eq!(removed(&src.replace("5807", "5808"), "mul"), (0, 1));
    let src="pub fn cut(s:&[u8],a:usize,b:usize)->usize requires a<=b && b<=s.len(){return s[a..b].len();}";
    assert_eq!(removed(src, "cut"), (1, 1));
    assert_eq!(removed(&src.replace("a<=b && ", ""), "cut"), (0, 1));
}
#[test]
fn entry_checks_rely_only_on_earlier_dominating_conditions() {
    let ordered =
        "pub fn at(x:&[u8],i:usize)->usize requires i<=x.len(),x.len()-i>=8 {return x[i: le u64];}";
    assert_eq!(removed(ordered, "at"), (2, 2));
    let reversed = ordered.replace("i<=x.len(),x.len()-i>=8", "x.len()-i>=8,i<=x.len()");
    assert_eq!(removed(&reversed, "at"), (1, 2));
    let read="pub fn at(x:&[u8],i:usize)->usize requires x[i: le u64]>0,i<=x.len(),x.len()-i>=8 {return x[i: le u64];}";
    assert_eq!(removed(read, "at"), (2, 3));
    let guarded = read.replace(
        "x[i: le u64]>0,i<=x.len(),x.len()-i>=8",
        "i<=x.len(),x.len()-i>=8,x[i: le u64]>0",
    );
    assert_eq!(removed(&guarded, "at"), (3, 3));
    let insufficient = guarded.replace(">=8", ">=7");
    assert_eq!(removed(&insufficient, "at"), (1, 3));
}

#[test]
fn fresh_storage_must_still_be_empty_when_resized() {
    let programs = [
        ("let mut x=allocate[u8](0)?;resize(x,n)?;", 2),
        ("let mut x=allocate[u8](n)?;resize(x,n)?;", 1),
        ("let mut x=allocate[u8](n)?;resize(x,0)?;resize(x,n)?;", 2),
        ("let y=allocate[u8](0)?;let mut x=move(y);resize(x,n)?;", 2),
        ("let mut x=allocate[u8](0)?;edit(x)?;resize(x,n)?;", 1),
        (
            "let mut x=allocate[u8](0)?;if n>3 { edit(x)?; } resize(x,n)?;",
            1,
        ),
        (
            "let mut x=allocate[u8](0)?;for i in 0..n {resize(x,i)?;}",
            1,
        ),
        ("let mut x=out(n)?;resize(x,n)?;", 0),
        ("let mut x=allocate[Node](0)?;resize(x,n)?;resize(x,n)?;", 2),
        ("let mut x=allocate[Node](1)?;resize(x[0].data,n)?;", 1),
    ];
    for (body, expected) in programs {
        let src = format!(
            "struct Node{{data:Buffer[u8]}}
        fn edit(x:&mut Buffer[u8])->error with alloc{{resize(x,10)?;return 0;}}
        fn out(n:usize)->(Buffer[u8],error) with alloc{{return (allocate[u8](n)?,0);}}
        pub fn entry(n:usize)->(usize,error) with alloc{{{body} return (x.len(),0);}}"
        );
        let m = build(&src).unwrap();
        let graph = &m.graphs[m.find("entry").unwrap()];
        let plan = range::plan(graph);
        assert_eq!(plan.fresh.len(), expected, "{body}");
        let image = arm64::compile(
            &m,
            &arm64::Options {
                ranges: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(allocations(&image, "entry"), expected, "{body}");
    }
}

#[test]
fn fresh_representations_need_support_from_every_call_path() {
    let body = "fn resize_twice(x:&mut Buffer[u8])->error with alloc {
            resize(x,4)?;
            resize(x,6)?;
            return 0;
        }";
    let forward = "fn relay(b:&mut Buffer[u8])->error with alloc {resize_twice(b)?;return 0;}";
    let use_case = |helper: &str, text: &str| {
        let src = format!(
            "{body}\n{helper}\npub fn client(n:usize)->error with alloc{{
            let mut p=allocate[u8](0)?;
            {text}
            return 0;
        }}"
        );
        let module = build(&src).unwrap();
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges: true,
                ..Default::default()
            },
        )
        .unwrap();
        allocations(&image, "pel_local.resize_twice")
    };
    assert_eq!(use_case(forward, "relay(p)?;"), 1);
    assert_eq!(use_case(forward, "relay(p)?;relay(p)?;"), 0);
    assert_eq!(use_case(forward, "if n>0 {resize(p,17)?;}relay(p)?;"), 0);
    assert_eq!(use_case(forward, "for i in 0..n {relay(p)?;}"), 0);
    assert_eq!(
        use_case(
            "fn relay(b:&mut Buffer[u8],n:usize)->error with alloc{
            if n>0 { relay(b,n-1)?; } else { resize_twice(b)?; }
            return 0;
        }",
            "relay(p,n)?;"
        ),
        0
    );
    assert_eq!(
        use_case(
            "fn relay(b:&mut Buffer[u8])->error with alloc{
            resize(b,11)?;
            resize_twice(b)?;
            return 0;
        }",
            "relay(p)?;"
        ),
        0
    );
}

#[test]
fn joins_keep_bounds_valid_on_every_path() {
    let source = r#"
        pub fn prefix(a:&[u8], b:&[u8]) -> (usize,error) {
            let mut limit=a.len();
            if b.len()<limit { limit=b.len(); }
            let mut count=0;
            let mut i=0;
            while i<limit {
                if a[i]==b[i] { count=count+1; }
                i=i+1;
            }
            return (count,0);
        }
    "#;
    let remaining = |text: &str| {
        let m = build(text).unwrap();
        let g = &m.graphs[m.find("prefix").unwrap()];
        let plan = range::plan(g);
        let removed = plan.removable();
        g.blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter(|s| {
                matches!(s.op, pel_compiler::ir::Op::Locate(..))
                    && !removed.contains(&s.error.unwrap())
            })
            .count()
    };
    assert_eq!(remaining(source), 0);
    assert_eq!(
        remaining(&source.replace("b.len()<limit", "b.len()>limit")),
        2
    );
    assert_eq!(
        remaining(&source.replace("i=i+1;", "i=i+1; limit=a.len();")),
        1
    );
    let unsafe_change = source.replace("if a[i]", "limit=b.len(); if a[i]");
    assert_eq!(remaining(&unsafe_change), 1);
}
