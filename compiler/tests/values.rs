use pel_compiler::{
    build, build_with, contracts,
    ir::{Module, Op},
    llvm::{self, Options},
    parse, proposal,
    tree::{Type, Unit},
    workspace::{Analyzer, Generator, Session, Settings, Workspace},
};

fn reject(source: &str, why: &str) {
    let problem = build(source).unwrap_err();
    assert!(problem.contains(why), "{source}\n{problem}");
}

fn literals(m: &Module) -> Vec<(u64, Type)> {
    let graph = &m.graphs[0];
    graph
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| match s.op {
            Op::Constant(n) => Some((n, graph.regs[s.value.unwrap()].ty)),
            _ => None,
        })
        .collect()
}

#[test]
fn exact_literals_and_named_integer_widths() {
    for (ty, bits, unit) in [
        ("u8", 8, Unit::Byte),
        ("u16", 16, Unit::Half),
        ("u32", 32, Unit::Int),
        ("usize", 64, Unit::Word),
        ("u64", 64, Unit::Word),
    ] {
        let n = (1u128 << bits) - 1;
        let src = format!("pub fn tag()->usize{{return MAX;}} const MAX:{ty}=0X{n:X};");
        assert_eq!(
            literals(&build(&src).unwrap()),
            [(n as u64, Type::Number(unit))]
        );
        let direct = format!("pub fn tag()->usize{{return 0x{n:x};}}");
        assert_eq!(
            literals(&build(&direct).unwrap()),
            [(n as u64, Type::Number(Unit::Word))]
        );
        reject(
            &src.replace(&format!("0X{n:X}"), &(n + 1).to_string()),
            if bits == 64 {
                "invalid unsigned"
            } else {
                "declared width"
            },
        );
    }
    for bad in [
        "0x",
        "0XN",
        "0xFF_00",
        "0xg0",
        "0x1u8",
        "0x10000000000000000",
        "18446744073709551616",
        "1e2",
    ] {
        reject(
            &format!("pub fn f()->usize{{return {bad};}}"),
            "invalid unsigned integer",
        );
        reject(&format!("const X:u64={bad};"), "invalid unsigned integer");
    }
    parse::complete_file("const X:usize=0x80; fn get()->usize{return X;} const Y:bool=true;")
        .unwrap();
    assert!(parse::complete_file("const X:usize=0x80").is_err());
    assert!(parse::complete_file("pub fn f()->usize;").is_err());
}

#[test]
fn forward_dependency_graph_is_checked_once_per_value() {
    let src = "const Good:bool=!(W!=18) && ok || false;
        const W:u16=(BASE >> 4) + (BASE % 16) * (19 / 6) + (BASE & 0);
        const ok:bool=true == (FLAG >= 0x80);
        const FLAG:u8=(1 << 7) | 1;
        const BASE:u32=(0xD1 ^ 0x20);
        pub fn value()->bool{return Good;}";
    assert_eq!(literals(&build(src).unwrap()), [(1, Type::Bool)]);
    let mut chain = String::from("pub fn value()->usize{return A0;}");
    for i in 0..2048 {
        chain.push_str(&format!("const A{i}:usize=A{}+1;", i + 1));
    }
    chain.push_str("const A2048:usize=1;");
    assert_eq!(literals(&build(&chain).unwrap())[0].0, 2049);
    reject(&chain.replace("A2048:usize=1", "A2048:usize=A0"), "cyclic");
    let mut dag = String::from("const B0:usize=1; pub fn value()->usize{return B63;}");
    for i in 1..64 {
        let prev = i - 1;
        dag.push_str(&format!("const B{i}:usize=B{prev}+B{prev};"));
    }
    assert_eq!(literals(&build(&dag).unwrap())[0].0, 1 << 63);
    reject(&(dag + "const More:usize=B63+B63;"), "overflow");
}

#[test]
fn no_unchecked_or_ambient_initializers() {
    for (rhs, why) in [
        ("0 - 1 + 1", "overflow"),
        ("(0xFFFFFFFFFFFFFFFF + 1) & 0", "overflow"),
        ("0x8000000000000000 * 2", "overflow"),
        ("0x8000000000000000 << 1", "overflow"),
        ("1 << 64", "invalid shift"),
        ("1 >> 0x100000000", "invalid shift"),
        ("1 / 0", "zero divisor"),
        ("1 % 0", "zero divisor"),
        ("true + 1", "incompatible"),
        ("true", "incorrect type"),
        ("raw", "unknown constant"),
        ("read(0, data)?", "pure scalar"),
        ("allocate[u8](8)?", "pure scalar"),
        ("read_only()", "pure scalar"),
        ("old(1)", "pure scalar"),
        ("data.len()", "unknown constant"),
        ("data[0]", "unknown constant"),
        ("X", "cyclic"),
    ] {
        reject(
            &format!("fn read_only()->usize{{return 1;}} const X:usize={rhs};"),
            why,
        );
    }
    for (src, why) in [
        ("const A:bool=1;", "incorrect type"),
        ("const A:bool=false && 9/0 == 0;", "zero divisor"),
        ("const A:bool=true || A;", "cyclic"),
        ("const A:u32=0x100000000;", "width"),
        ("const X:u8=0x80+0x80;", "width"),
        ("const X:&[u8]=0;", "incorrect type"),
        ("const X:Buffer[u8]=0;", "constant type"),
        ("const X:u8=1; const X:u64=2;", "repeated"),
        ("const error:u32=0;", "reserved"),
        ("const result:u32=0;", "reserved"),
        ("const Item:u32=0; struct Item{x:u8}", "conflicting"),
        ("const A:u32=0; fn A()->usize{return 0;}", "repeated"),
        ("seal { const A:u8=1; }", "module scope"),
        (
            "const X:u8=0; pub fn f()->usize{X=1;return X;}",
            "assignable",
        ),
    ] {
        reject(src, why);
    }
}

fn set(w: &mut Workspace, name: &str, text: &str) {
    w.set(w.revision(), name, text).unwrap();
}

#[test]
fn value_uses_follow_lexical_binders() {
    let text = "const K:usize=5;
        struct Boxed { K:usize }
        enum Choice { K(usize), Empty }
        fn pick(v:Choice)->usize {
            match v { K(K) { return K; } Empty {return K;} }
        }
        fn extract(K:&Boxed)->usize{return K.K;}
        pub fn run(out:&mut[usize])->usize
            requires out.len()>=K
            ensures result==K, forall K in 0..K: out[K]==K
        {
            for K in 0..K {out[K]=K;}
            if K>0 {let K=K+1;let item=Boxed{K:K};let ignored=extract(item);}
            return pick(Choice::Empty);
        }";
    let mut w = Workspace::default();
    set(&mut w, "src", text);
    let entry = w.snapshot("src", "run").unwrap();
    let m = entry.compile(false).unwrap();
    assert_eq!(m.graphs.len(), 3);
    let constant = entry.declarations().iter().find(|b| b.constant).unwrap();
    assert_ne!(constant.resolved, "K");
    assert_eq!(constant.interface_end, constant.source.end);
    assert!(entry.source().contains("return K.K;"));
    assert!(entry.source().contains("K(K) { return K; }"));
    assert!(entry.source().contains("out[K]=K;"));
    let flat = build(text).unwrap();
    let id = m.find("run").unwrap();
    let page = contracts::page(&m.graphs[id], 0).unwrap();
    assert_eq!(
        page,
        contracts::page(&flat.graphs[flat.find("run").unwrap()], 0).unwrap()
    );
    assert!(page.contains("forall K in 0..5"));
}

#[test]
fn aliases_are_hygienic_and_never_cross_kinds() {
    let mut w = Workspace::default();
    set(&mut w, "a", "const width:u16=0x11;const broken:u8=256;");
    set(&mut w, "b", "const width:u16=0x21;");
    set(
        &mut w,
        "app",
        "use a: width as x;use b: width as y;
        pub fn run(width:usize)->usize{return x+y+width;}",
    );
    let snap = w.snapshot("app", "run").unwrap();
    let m = snap.compile(false).unwrap();
    assert_eq!(
        literals(&m)
            .iter()
            .filter(|(_, ty)| *ty == Type::Number(Unit::Half))
            .map(|x| x.0)
            .collect::<Vec<_>>(),
        [17, 33]
    );
    assert_eq!(snap.declarations().len(), 3);
    assert_ne!(
        snap.declarations()[0].resolved,
        snap.declarations()[1].resolved
    );
    set(
        &mut w,
        "app",
        "use a: width as take_width; pub fn run(width:usize)->usize{return take_width+width;}",
    );
    let single = w.snapshot("app", "run").unwrap();
    assert_ne!(single.declarations()[0].resolved, "width");
    assert_eq!(literals(&single.compile(false).unwrap())[0].0, 17);
    assert!(w.snapshot("a", "width").is_err());
    for (source, reason) in [
        (
            "use a;use b;pub fn run()->usize{return width;}",
            "ambiguous",
        ),
        (
            "use a;pub fn run()->usize{return width();}",
            "wrong declaration kind",
        ),
        (
            "use a: width as R;pub fn run(x:R)->usize{return 0;}",
            "wrong declaration kind",
        ),
        (
            "use a: width as error;pub fn run()->usize{return 0;}",
            "invalid import alias",
        ),
        (
            "use a: width as true;pub fn run()->bool{return true;}",
            "invalid import alias",
        ),
        ("pub fn run()->usize{return width;}", "unknown constant"),
        (
            "fn width()->usize{return 1;} pub fn run()->usize{return width;}",
            "wrong declaration kind",
        ),
    ] {
        set(&mut w, "app", source);
        assert!(
            w.snapshot("app", "run").unwrap_err().contains(reason),
            "{source}"
        );
    }
}

#[test]
fn checked_values_are_inlined_before_proposal_and_policy_is_independent() {
    let source = "const MAX:u8=0xff;const N:usize=0x10;
        pub fn filter(x:&[u64], out:&mut[u64])->usize
        requires x.len()>=N,out.len()>=N
        ensures result==N,forall j in 0..N:out[j]==(x[j]&MAX),
            forall j in N..out.len():out[j]==old(out[j])
        {for j in 0..N {out[j]=x[j]&MAX;}return N;}";
    let named = build(source).unwrap();
    let decimal = build(
        &source[source.find("pub fn").unwrap()..]
            .replace("MAX", "255")
            .replace('N', "16"),
    )
    .unwrap();
    let candidate = proposal::synthesize(&named.graphs[0]).unwrap();
    assert_eq!(candidate, proposal::synthesize(&decimal.graphs[0]).unwrap());
    assert_eq!(
        contracts::page(&named.graphs[0], 0),
        contracts::page(&decimal.graphs[0], 0)
    );
    let policy = "fn filter(x:&[u64], out:&mut[u64])->usize
        requires x.len()>=16,out.len()>=16
        changes out[0..16]
        ensures result==16,forall j in 0..16:out[j]==(x[j]&255);";
    assert_eq!(candidate, proposal::from_policy(policy).unwrap());
    for bad in [
        policy.replace("255", "MAX"),
        policy.replace("255", "0xff"),
        format!("const MAX:u8=255;{policy}"),
    ] {
        assert!(proposal::from_policy(&bad).is_err());
        assert!(build_with("const MAX:u8=0xff;", &[&bad]).is_err());
    }
    let changed = build(&source.replace("0xff", "0xfe")).unwrap();
    assert_ne!(proposal::synthesize(&changed.graphs[0]).unwrap(), candidate);
    assert_ne!(
        contracts::page(&named.graphs[0], 0),
        contracts::page(&changed.graphs[0], 0)
    );
}

fn edit(w: &mut Workspace, name: &str, text: &mut String, from: &str, to: &str) {
    assert_eq!(text.matches(from).count(), 1);
    let at = text.find(from).unwrap();
    w.edit(w.revision(), name, at..at + from.len(), to).unwrap();
    text.replace_range(at..at + from.len(), to);
}

#[test]
fn updates_track_transitive_values_and_replay_unchanged_dependencies() {
    let mut w = Workspace::default();
    let mut values = "const MASK:u8=0x1f; const spare:u8=9;".to_string();
    let mut logic = "use values: MASK as low;const WIDTH:usize=low+1;
        fn combine[T](data:&[T])->usize{return WIDTH+data.len()+1;}
        pub fn run(x:&[u8],y:&[u16])->usize
        requires x.len()>=WIDTH
        ensures result>=WIDTH
        {return combine[u8](x)+combine[u16](y);}"
        .to_string();
    set(&mut w, "values", &values);
    set(&mut w, "logic", &logic);
    let mut session = Session::default();
    let mut cache = Analyzer::new(3);
    let mut generator = Generator::default();
    let mut generation = 0;
    let settings = Settings {
        ranges: true,
        width: 1,
        ..Settings::default()
    };
    let mut chunks = Vec::new();
    let first = w.snapshot("logic", "run").unwrap();
    assert!(!cache.check(first.clone()).reused);
    for (name, from, to, reset) in [
        ("", "", "", Some(true)),
        ("values", "spare:u8=9", "spare:u8=999", Some(false)),
        ("logic", "len()+1", "len()+2", Some(false)),
        ("values", "0x1f", "0x7f", Some(true)),
        ("logic", "len()+2", "len()+4", Some(false)),
        ("values", "0x7f", "0x100", None),
        ("values", "0x100", "0x80", Some(true)),
        ("logic", "WIDTH+data.len()", "low+data.len()", Some(true)),
        ("logic", "low+data.len()", "WIDTH+data.len()", Some(true)),
        ("values", "0x80", "0x1f", Some(true)),
        ("logic", "len()+4", "len()+1", Some(false)),
    ] {
        if !name.is_empty() {
            edit(
                &mut w,
                name,
                if name == "logic" {
                    &mut logic
                } else {
                    &mut values
                },
                from,
                to,
            );
            assert!(session.program(&w, "logic", "run").is_none());
        }
        let actual = session.analyze(&mut w, "logic", "run");
        let emitted = generator.generate(&mut w, "logic", "run", settings, generation);
        let selected = w.snapshot("logic", "run").unwrap();
        let cold = selected.compile(false);
        let Some(reset) = reset else {
            assert_eq!(actual.unwrap_err(), cold.unwrap_err());
            assert!(emitted.is_err());
            assert!(session.program(&w, "logic", "run").is_none());
            continue;
        };
        let update = actual.unwrap();
        let emitted = emitted.unwrap();
        assert_eq!(reset, update.rebuilt);
        assert_eq!(reset, emitted.reset);
        if !reset {
            if name == "values" {
                assert!(update.reused);
                assert!(emitted.chunks.is_empty());
            } else {
                assert_eq!(update.changed.len(), 2);
            }
        }
        if reset {
            chunks = vec![String::new(); emitted.total];
        }
        for (index, text) in emitted.chunks {
            chunks[index] = text;
        }
        generation = emitted.generation;
        let fresh = Generator::default()
            .generate(&mut w, "logic", "run", settings, 0)
            .unwrap();
        assert_eq!(
            chunks,
            fresh
                .chunks
                .into_iter()
                .map(|(_, text)| text)
                .collect::<Vec<_>>()
        );
        let current = session.program(&w, "logic", "run").unwrap();
        let cold = cold.unwrap();
        assert_eq!(current.info(), cold.info());
        assert_eq!(current.obligations(), cold.obligations());
        let opts = Options {
            ranges: true,
            ..Options::default()
        };
        assert_eq!(
            llvm::emit(current, &opts).unwrap(),
            llvm::emit(&cold, &opts).unwrap()
        );
    }
    assert!(cache.check(w.snapshot("logic", "run").unwrap()).reused);
    let other = values.clone();
    set(&mut w, "other", &other);
    set(&mut w, "logic", &logic.replace("use values", "use other"));
    let second = w.snapshot("logic", "run").unwrap();
    assert_eq!(first.source(), second.source());
    assert!(!first.same_inputs(&second));
    assert!(!cache.check(second).reused);
    set(
        &mut w,
        "logic",
        "use values;const WIDTH:usize=MASK;pub fn run()->usize{return WIDTH;}",
    );
    set(&mut w, "values", "use logic;const MASK:usize=WIDTH;");
    assert!(session
        .analyze(&mut w, "logic", "run")
        .unwrap_err()
        .contains("cyclic"));
    assert!(session.program(&w, "logic", "run").is_none());
}
