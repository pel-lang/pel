use pel_compiler::{
    arm64::{self, Options},
    build, build_with, contracts,
    ir::Op,
    parse, proposal,
    tree::{Type, Unit},
    workspace::{Generator, Session, Settings, Workspace},
};

fn reject(src: &str, why: &str) {
    let error = build(src).unwrap_err();
    assert!(error.contains(why), "{src}\n{error}");
}

fn object(text: &str) -> Vec<u8> {
    arm64::emit(&build(text).unwrap(), &Options::default()).unwrap()
}

#[test]
fn exact_byte_tokens_survive_delimiters_and_escape_every_octet() {
    let encoded = (0..=255).map(|i| format!("\\x{i:02x}")).collect::<String>();
    let source = format!(
        r#"const TEXT:&[u8]="{encoded}";
        pub fn octet(i:usize)->(usize,error){{return (TEXT[i],0);}}"#
    );
    let m = build(&source).unwrap();
    let g = &m.graphs[0];
    let step = g
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .find(|s| matches!(s.op, Op::Bytes(_)))
        .unwrap();
    let Op::Bytes(data) = &step.op else { panic!() };
    assert_eq!(data.as_slice(), &(0..=255).collect::<Vec<_>>());
    assert_eq!(
        g.regs[step.value.unwrap()].ty,
        Type::View(Unit::BYTE, false)
    );
    let raw = r#"const A:&[u8]=";} fn enum // use xyz;\\\"";
        fn quoted()->&[u8]{return A;}
        pub fn size()->usize{return quoted().len() + "".len();}"#;
    parse::complete_file(raw).unwrap();
    let img = arm64::compile(&build(raw).unwrap(), &Options::default()).unwrap();
    assert!(img.constants.iter().any(|v| !v.public && v.size == 0));
    assert!(img
        .constants
        .iter()
        .any(|v| img.data[v.offset..v.offset + v.size].ends_with(&[92, 34])));
    assert!(!img.text.windows(7).any(|w| w == b"fn enum"));
    assert_eq!(
        object(r#"fn x()->&[u8]{return "X";}"#),
        object(r#"fn x()->&[u8]{return "\x58";}"#)
    );
}

#[test]
fn unterminated_strings_and_ambiguous_encodings_are_errors() {
    for bad in [
        "\"",
        "\"abc\\",
        "\"bad\\q\"",
        "\"\\x\"",
        "\"\\x1\"",
        "\"\\xzz\"",
        "\"bad\\u00ff\"",
        "\"a\nb\"",
        "\"\r\"",
        "\"\t\"",
        "\"\0\"",
        "\"\u{7f}\"",
        "\"\u{e9}\"",
    ] {
        let src = format!("fn f()->&[u8]{{\nreturn {bad};}}");
        let err = build(&src).unwrap_err();
        assert!(
            err.contains("line 2") && err.contains("byte"),
            "{bad:?}\n{err}"
        );
    }
    assert!(build(r#"fn f()->&[u8]{return "one""two";}"#).is_err());
}

#[test]
fn static_initializers_have_checked_byte_bounds_and_exact_widths() {
    let source = r#"
        const B:&[u8]=A[1..];
        const LE:u32=B[0: le u32];
        const BE:u32=A[1: be u32];
        const TAIL:&[u8]=B[B.len()..];
        const A:&[u8]="\0\xAA\xBB\xCC\xDD";
        const BYTE:u8=B[1];
        pub fn run()->usize{return LE+BE+BYTE+TAIL.len();}"#;
    let m = build(source).unwrap();
    let numbers = m
        .graphs
        .iter()
        .flat_map(|g| &g.blocks)
        .flat_map(|b| &b.steps)
        .filter_map(|step| match step.op {
            Op::Constant(n) => Some(n),
            _ => None,
        })
        .collect::<Vec<_>>();
    for n in [3721182122, 2864434397, 187] {
        assert!(numbers.contains(&n));
    }
    let img = arm64::compile(&m, &Options::default()).unwrap();
    assert!(!img.constants.iter().any(|v| v.size == 5));
    for (rhs, why) in [
        (r#"A:&[u8]=B; const B:&[u8]=A[..]"#, "cyclic"),
        (r#"A:&[u8]="xyz"[2..1]"#, "bounds"),
        (r#"A:&[u8]="xyz"[..4]"#, "bounds"),
        (r#"A:u8=""[0]"#, "bounds"),
        (r#"A:u16="xyz"[2: be u16]"#, "bounds"),
        (r#"A:u8="xy"[0: le u16]"#, "width"),
        (r#"A:u8="a"[0xffffffffffffffff]"#, "bounds"),
        (r#"A:u8="xx"[false]"#, "incompatible"),
        (r#"A:u8="xx".len()+255"#, "width"),
        (r#"A:&[u8]=1[..]"#, "incompatible"),
        (r#"A:bool="x"=="x""#, "incompatible"),
        (r#"A:&mut[u8]="x""#, "constant type"),
        (r#"A:&[u16]="x""#, "constant type"),
        (r#"A:u8="x""#, "incorrect type"),
    ] {
        reject(&format!("const {rhs};"), why);
    }
}

#[test]
fn literals_and_all_their_projections_are_shared() {
    for (body, why) in [
        (r#""ab"[0]=1;"#, "shared"),
        (r#"let mut s="text";"#, "expected"),
        (r#"let mut s:&[u8]="ab"; s[0]=0;"#, "shared"),
        (r#"let s="ab"[..]; s[0: le u16]=1;"#, "shared"),
        (r#"let x=take("x"[0]);"#, "shared"),
        (r#"let n=read(0,"ab")?;"#, "expected"),
        (r#"let n=write_byte("ab");"#, "expected"),
        (r#"let n=write_byte(held());"#, "expected"),
        (r#"let q=put(Packet{data:"a"});"#, "expected"),
    ] {
        reject(
            &format!(
                r#"
            struct Packet {{data:&mut [u8]}}
            fn held()->&[u8] {{return "ab";}}
            fn put(x:Packet)->usize {{return x.data.len();}}
            fn write_byte(x:&mut [u8])->usize {{x[0]=1;return x.len();}}
            pub fn use_it()->error with io {{{body}return 0;}}"#
            ),
            why,
        );
    }
    reject(r#"fn bad()->&mut[u8]{return "x";}"#, "expected");
    reject(
        r#"fn bad()->Buffer[u8] with alloc{return "x";}"#,
        "expected Buffer",
    );
    reject(r#"pub fn export()->&[u8]{return "x";}"#, "public ABI");
}

#[test]
fn returning_a_literal_or_a_loan_preserves_the_loan_constraint() {
    let source = r#"
        fn identity[T](data:&[T])->&[T]{return data;}
        fn or_empty(x:&[u8])->&[u8] {
            if x.len()==0 {return "";}
            return identity[u8](x);
        }
        pub fn run(x:&mut[u8])->usize {
            let s=or_empty(x);
            x[0]=0;
            return s.len();
        }"#;
    reject(source, "live view");
    build(&source.replace("identity[u8](x)", r#"identity[u8]("abc"[1..])"#)).unwrap();
    reject(
        r#"fn bad(n:usize)->(&[u8],error) with alloc {
        if n==0 {return ("",0);}
        let data=allocate[u8](n)?;
        return (data[..],0);
    }"#,
        "escapes local",
    );
    let choices = r#"fn select(x:&[u8],y:&[u8])->&[u8]{
        if x.len()==0{return "empty";} if y.len()==0{return x;}return y;
    }"#;
    build(choices).unwrap();
    for source in ["x", "y"] {
        reject(
            &format!(
                "{choices} fn use_it(x:&mut[u8],y:&mut[u8])->usize{{
                let v=select(x,y);{source}[0]=0;return v.len();}}"
            ),
            "conflicts",
        );
    }
    build(include_str!("literals.pel")).unwrap();
}

#[test]
fn machine_exports_refuse_static_dependencies_even_through_recursive_calls() {
    let src = r#"
        pub fn run(x:&[u8], out:&mut [u8])->usize
        requires x.len()>=1,out.len()>=1
        ensures result==1,forall j in 0..1:out[j]==x[j],
           forall j in 1..out.len():out[j]==old(out[j])
        {let offset=offset_of(0);out[offset]=x[0];return 1;}
        fn offset_of(n:usize)->usize {if n==0{return num();}return lookup(n-1);}
        fn lookup(n:usize)->usize{return offset_of(n);}
        fn num()->usize{return "".len();}
        const COUNT:usize="s".len();
        pub fn other()->usize ensures result==COUNT {return COUNT;}"#;
    let m = build(src).unwrap();
    let g = &m.graphs[m.find("run").unwrap()];
    assert!(contracts::page(g, 64).unwrap_err().contains("static byte"));
    assert!(proposal::synthesize(g).unwrap_err().contains("static byte"));
    assert!(contracts::page(&m.graphs[m.find("other").unwrap()], 64)
        .unwrap()
        .contains("result == 1"));
    let plain = build(&src.replace(r#""".len()"#, "0")).unwrap();
    let pure = &plain.graphs[plain.find("run").unwrap()];
    contracts::page(pure, 64).unwrap();
    proposal::synthesize(pure).unwrap();
    reject(
        r#"pub fn f()->usize ensures result=="x".len(){return 1;}"#,
        "unsupported",
    );
    reject(
        r#"const A:&[u8]="x"; pub fn f()->usize requires A.len()>0{return 1;}"#,
        "unsupported",
    );
    let declaration = r#"fn f()->usize ensures result=="x".len();"#;
    assert!(build_with("", &[declaration])
        .unwrap_err()
        .contains("byte literals"));
    assert!(proposal::from_policy(declaration)
        .unwrap_err()
        .contains("byte literals"));
}

fn edit(w: &mut Workspace, name: &str, text: &mut String, old: &str, new: &str) {
    assert_eq!(text.matches(old).count(), 1);
    let i = text.find(old).unwrap();
    w.edit(w.revision(), name, i..i + old.len(), new).unwrap();
    text.replace_range(i..i + old.len(), new);
}

#[test]
fn chunks_own_their_literals_and_track_transitive_imports() {
    let mut w = Workspace::default();
    let mut table = r#"const RAW:&[u8]="ABCD";const UNUSED:&[u8]="other";"#.to_owned();
    let mut code = r#"use table: RAW as content;
        const HEAD:&[u8]=content[..2];
        fn choose(i:usize)->&[u8] {if i==0{return "xyz";}return HEAD;}
        pub fn run(i:usize)->usize {return choose(i).len()+"root".len();}"#
        .to_owned();
    w.set(0, "table", &table).unwrap();
    w.set(1, "app", &code).unwrap();
    let mut gen = Generator::default();
    let opts = Settings {
        width: 1,
        ..Default::default()
    };
    let mut version = 0;
    let mut chunks = vec![];
    for (module, from, to, sent, unique) in [
        ("", "", "", 2, 3),
        ("table", "other", "spare", 0, 3),
        ("app", "xyz", "XYZ", 1, 3),
        ("app", "XYZ", "AB", 1, 2),
        ("table", "ABCD", "ZBCD", 2, 3),
        ("app", "AB", "content; // {} fn run", 1, 3),
        ("table", "ZBCD", "x", -1, 0),
        ("table", "x", "ZBCD", 2, 3),
    ] {
        if !module.is_empty() {
            edit(
                &mut w,
                module,
                if module == "app" {
                    &mut code
                } else {
                    &mut table
                },
                from,
                to,
            );
        }
        let step = gen.generate(&mut w, "app", "run", opts, version);
        let cold = Generator::default().generate(&mut w, "app", "run", opts, 0);
        if sent < 0 {
            assert!(step.unwrap_err().contains("bounds"));
            assert!(cold.is_err());
            continue;
        }
        let step = step.unwrap();
        assert_eq!(step.total, 2);
        assert_eq!(step.chunks.len(), sent as usize, "{from} to {to}");
        assert_eq!(step.reset, sent == 2);
        version = step.generation;
        if step.reset {
            chunks = vec![Vec::new(); 2];
        }
        for (id, ir) in step.chunks {
            chunks[id] = ir;
        }
        assert_eq!(
            chunks,
            cold.unwrap()
                .chunks
                .into_iter()
                .map(|(_, s)| s)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            chunks
                .iter()
                .map(|s| s.windows(10).filter(|w| *w == b"pel.bytes.").count())
                .sum::<usize>(),
            unique
        );
        for chunk in &chunks {
            assert!(chunk.windows(12).any(|w| w == b"pel.bytes.0\0"));
        }
    }
    edit(&mut w, "app", &mut code, "content; // {} fn run", r#"\q"#);
    assert!(gen.generate(&mut w, "app", "run", opts, version).is_err());
    edit(&mut w, "app", &mut code, r#"\q"#, "fixed");
    let repair = gen.generate(&mut w, "app", "run", opts, 0).unwrap();
    assert!(repair.reset);
    assert_eq!(
        repair.chunks,
        Generator::default()
            .generate(&mut w, "app", "run", opts, 0)
            .unwrap()
            .chunks
    );
}

#[test]
fn resident_rejects_a_newly_borrowed_input_and_recomputes_page_eligibility() {
    let mut text = r#"fn pick(s:&[u8])->&[u8]{if s.len()==0{return "";}return "ok";}
        pub fn run(x:&mut[u8])->usize{let t=pick(x);x[0]=0;return t.len();}"#
        .to_owned();
    let mut w = Workspace::default();
    w.set(0, "app", &text).unwrap();
    let mut state = Session::default();
    state.analyze(&mut w, "app", "run").unwrap();
    let snapshot = w.snapshot("app", "run").unwrap();
    edit(&mut w, "app", &mut text, r#""ok""#, "s");
    assert!(!w.current(&snapshot));
    assert!(state
        .analyze(&mut w, "app", "run")
        .unwrap_err()
        .contains("live view"));
    assert!(state.program(&w, "app", "run").is_none());
    assert!(snapshot.compile(false).is_ok());

    let mut text =
        "fn size()->usize{return 4;} pub fn run()->usize ensures result==4{return size();}"
            .to_owned();
    w.set(w.revision(), "app", &text).unwrap();
    for (from, to, rebuilt, allow) in [
        ("", "", true, true),
        ("return 4", r#"return "zero".len()"#, true, false),
        ("zero", "four", false, false),
        (r#"return "four".len()"#, "return 4", true, true),
    ] {
        if !from.is_empty() {
            edit(&mut w, "app", &mut text, from, to);
        }
        let update = state.analyze(&mut w, "app", "run").unwrap();
        assert_eq!(update.rebuilt, rebuilt);
        let program = state.program(&w, "app", "run").unwrap();
        let graph = &program.graphs[program.find("run").unwrap()];
        assert_eq!(contracts::page(graph, 128).is_ok(), allow);
    }
}
