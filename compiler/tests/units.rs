use pel_compiler::{
    arm64::{self, Abi, Options},
    build,
    workspace::{Session, SnapshotSession, Update, Workspace},
};

#[derive(Default)]
struct Project {
    world: Workspace,
    analyzer: Session,
    review: SnapshotSession,
    text: String,
}

impl Project {
    fn new(source: &str) -> Self {
        let mut p = Self {
            text: source.into(),
            ..Self::default()
        };
        p.world.set(0, "entry", &p.text).unwrap();
        let update = p.confirm().unwrap();
        assert!(update.rebuilt);
        p
    }
    fn replace(&mut self, old: &str, new: &str) {
        assert_eq!(self.text.matches(old).count(), 1);
        let begin = self.text.find(old).unwrap();
        let range = begin..begin + old.len();
        self.world
            .edit(self.world.revision(), "entry", range.clone(), new)
            .unwrap();
        self.text.replace_range(range, new);
        assert!(self
            .analyzer
            .program(&self.world, "entry", "start")
            .is_none());
    }

    fn confirm(&mut self) -> Result<Update, String> {
        let reply = self.analyzer.analyze(&mut self.world, "entry", "start");
        let selected = self.world.snapshot("entry", "start");
        let program = self.analyzer.program(&self.world, "entry", "start");
        if let Err(reason) = selected {
            assert!(program.is_none());
            assert_eq!(reply.as_ref().unwrap_err(), &reason);
            return reply;
        }
        let selected = selected.unwrap();
        let reviewed = self.review.check(&selected);
        match build(selected.source()) {
            Err(why) => {
                assert_eq!(reviewed.unwrap_err(), why);
                assert_eq!(reply.as_ref().unwrap_err(), &why);
                assert!(program.is_none());
            }
            Ok(current) => {
                let summary = reply.as_ref().unwrap();
                assert_eq!(summary.selected_bytes, selected.source().len());
                assert_eq!(summary.declarations, selected.declarations().len());
                assert_eq!(summary.revision, self.world.revision());
                let got = program.unwrap();
                let edited = reviewed.unwrap();
                assert_eq!(current.info(), edited.info());
                assert_eq!(current.obligations(), edited.obligations());
                assert_eq!(current.info(), got.info());
                assert_eq!(current.obligations(), got.obligations());
                for abi in [Abi::Fields, Abi::Mixed, Abi::Indirect] {
                    let options = Options {
                        abi,
                        ranges: true,
                        ..Default::default()
                    };
                    assert_eq!(
                        arm64::emit(&current, &options).unwrap(),
                        arm64::emit(got, &options).unwrap()
                    );
                }
            }
        }
        reply
    }
}

#[test]
fn body_rechecks_only_its_instantiations() {
    let mut p = Project::new(
        "
        fn tagged[T](x:T)->usize{return 22;}
        fn item(v:usize)->usize{return tagged[u64](v);}
        pub fn start(v:usize)->usize{return item(v)+tagged[u8](1);}
        fn spare()->usize{return 91;}
    ",
    );
    p.replace("22", "333");
    let update = p.confirm().unwrap();
    assert!(!update.rebuilt);
    assert_eq!(update.changed.len(), 2);
    assert!(p.confirm().unwrap().reused);
    p.replace("91", "true");
    assert!(p.confirm().unwrap().reused);
    p.replace("item(v)+", "item(v+1)+");
    assert_eq!(p.confirm().unwrap().changed.len(), 1);
    p.replace("tagged[u64]", "tagged[u16]");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("tagged[u16]", "tagged[Unknown]");
    assert!(p.confirm().is_err());
    p.replace("tagged[Unknown]", "tagged[u64]");
    assert!(p.confirm().unwrap().rebuilt);
}

#[test]
fn a_new_result_origin_rechecks_the_caller() {
    let mut p = Project::new(
        "
        fn lend(a:&[u8],b:&[u8])->&[u8]{return a[..];}
        pub fn start(n:usize)->(usize,error) with alloc{
            let mut a=allocate[u8](4)?;
            let mut b=allocate[u8](4)?;
            let v=lend(a,b);
            resize(b,n)?;
            return (v.len(),0);
        }
    ",
    );
    p.replace("a[..]", "a[0..]");
    assert!(!p.confirm().unwrap().rebuilt);
    p.replace("a[0..]", "b[0..]");
    assert!(p.confirm().unwrap_err().contains("conflicts"));
    p.replace("resize(b,n)", "resize(a,n)");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("resize(a,n)?;", "let spare=n;");
    p.confirm().unwrap();
    p.replace("b[0..]", "a[0..]");
    assert!(p.confirm().unwrap().rebuilt);
}

#[test]
fn changes_to_a_returned_set_reach_indirect_callers() {
    let mut p = Project::new(
        "fn pick(a:&[u8],b:&[u8],c:&[u8],flag:bool)->&[u8]{
             if flag{return a;}return b[..];
         }
         fn wrap(x:&[u8],y:&[u8],z:&[u8],flag:bool)->&[u8]{return pick(x,y,z,flag);}
         pub fn start(x:&mut[u8],y:&mut[u8],z:&mut[u8],flag:bool)->usize{
             let v=wrap(x,y,z,flag);z[0]=1;return v.len();
         }",
    );
    p.replace("b[..]", "b[0..]");
    assert!(!p.confirm().unwrap().rebuilt);
    p.replace("b[0..]", "c[0..]");
    assert!(p.confirm().unwrap_err().contains("conflicts"));
    p.replace("z[0]=1", "y[0]=1");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("c[0..]", "a[0..]");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("a[0..]", "b[0..]");
    assert!(p.confirm().unwrap_err().contains("conflicts"));
}

#[test]
fn cycles_of_borrowed_results_cannot_be_admitted_by_an_old_solution() {
    let mut p = Project::new(
        "
       fn keep(s:&[u8],x:usize)->&[u8]{
           if x>1 {let sub=keep(s,x-1);return s;}
           return s;
       }
       pub fn start(s:&[u8])->usize{return keep(s,3).len();}
    ",
    );
    p.replace("x-1", "x-2");
    assert!(!p.confirm().unwrap().rebuilt);
    p.replace("return s;}", "return sub;}");
    assert!(p.confirm().unwrap_err().contains("finite return loan"));
}

#[test]
fn failures_never_publish_a_partial_family() {
    let mut p = Project::new(
        "
       struct Cargo { bytes:Buffer[u8] }
       fn moved[T](x:T)->T with alloc{ return move(x); }
       fn size(x:Buffer[u8])->usize with alloc{return x.len();}
       pub fn start(n:usize)->(usize,error) with alloc{
           let v=allocate[u8](n)?;
           let q=moved[u64](n);
           let packet=moved[Cargo](Cargo{bytes:allocate[u8](n)?});
           let extra=packet.bytes.len();
           return (q+size(move(v)),0);
       }
    ",
    );
    p.replace("q+size(move(v))", "q+size(move(v))+v.len()");
    assert!(p.confirm().is_err());
    p.replace("q+size(move(v))+v.len()", "v.len()+size(move(v))");
    p.confirm().unwrap();
    p.replace("return move(x);", "return  move(x);");
    let update = p.confirm().unwrap();
    assert_eq!(update.changed.len(), 2);
    assert!(!update.rebuilt);
    p.replace("return  move(x);", "return move(x)+1;");
    assert!(p.confirm().is_err());
    p.replace("return move(x)+1;", "return move(x);");
    assert!(!p.confirm().unwrap().rebuilt);
}

#[test]
fn language_changes_rebuild_and_deletions_drop_inaccessible_graphs() {
    let mut p = Project::new(
        "
       struct Datum { tag:u16 }
       fn decode(x:&Datum)->usize{return x.tag;}
       pub fn start()->usize { let item=Datum{tag:239}; return decode(item); }
    ",
    );
    p.replace("tag:u16", "tag:u8");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("tag:239", "tag:251");
    p.replace("x.tag", "x.tag+1");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("return x.tag+1;", "return x.tag+2;");
    assert!(!p.confirm().unwrap().rebuilt);
    p.replace("decode(item)", "item.tag");
    assert_eq!(p.confirm().unwrap().declarations, 2);
    p.replace("struct Datum { tag:u8 }", "");
    assert!(p.confirm().is_err());
}

#[test]
fn generic_collections_match_cold_graphs_across_body_and_layout_edits() {
    let text = [
        include_str!("../programs/vector.pel"),
        include_str!("../programs/sequence.pel"),
        include_str!("../programs/groups.pel"),
    ]
    .join("\n")
    .replace("pub fn groups(", "pub fn start(");
    let mut p = Project::new(&text);
    let mut previous = "allocate[T](0)".to_string();
    for i in 1..=20 {
        let current = format!("allocate[T]({})", i * 11);
        p.replace(&previous, &current);
        let status = p.confirm().unwrap();
        assert_eq!(status.changed.len(), 2);
        assert!(!status.rebuilt);
        previous = current;
    }
    p.replace(&previous, "allocate[u8](0)");
    assert!(p.confirm().is_err());
    p.replace("allocate[u8](0)", "allocate[T](0)");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("v.data[..v.count]", "v.data[0..v.count]");
    assert!(!p.confirm().unwrap().rebuilt);
}

#[test]
fn publication_is_versioned_and_bound_to_the_active_target() {
    let mut p = Project::new("pub fn start()->usize{return 1;} pub fn next()->usize{return 2;}");
    let update = p.analyzer.analyze(&mut p.world, "entry", "next").unwrap();
    assert!(update.rebuilt);
    assert!(p.analyzer.program(&p.world, "entry", "start").is_none());
    assert!(p
        .analyzer
        .program(&Workspace::default(), "entry", "next")
        .is_none());
    let mut w = Workspace::default();
    w.set(0, "entry", "pub fn next()->usize{return 3;}")
        .unwrap();
    assert_eq!(w.revision(), p.world.revision());
    assert!(p.analyzer.program(&w, "entry", "next").is_none());
    let next = p.analyzer.analyze(&mut w, "entry", "next").unwrap();
    assert!(next.rebuilt);
    w.remove(w.revision(), "entry").unwrap();
    assert!(p.analyzer.program(&w, "entry", "next").is_none());
    assert!(p.analyzer.analyze(&mut w, "entry", "next").is_err());
}

#[test]
fn rejected_revisions_are_reusable_only_inside_the_same_definition() {
    let mut p =
        Project::new("fn fetch()->usize{return 217;} pub fn start()->usize{return fetch()+4;}");
    p.replace("217", "true");
    let reason = p.confirm().unwrap_err();
    assert_eq!(reason, p.confirm().unwrap_err());
    p.replace("true", "false");
    assert!(p.confirm().is_err());
    p.replace("false", "218888");
    let update = p.confirm().unwrap();
    assert!(!update.rebuilt);
    assert_eq!(update.changed.len(), 1);
    p.replace("218888", "false");
    assert!(p.confirm().is_err());
    p.replace("+4", "+13");
    assert!(p.confirm().is_err());
    p.replace("false", "2");
    assert!(p.confirm().unwrap().rebuilt);
    p.replace("return 2;", "return true;");
    assert!(p.confirm().is_err());
    p.replace("+13", "+14");
    p.replace("true", "12");
    assert!(p.confirm().unwrap().rebuilt);
}

#[test]
fn the_real_client_is_equivalent_to_a_fresh_world_after_each_transition() {
    let library = include_str!("../programs/vector.pel");
    for (source, entry) in [
        (
            concat!(
                include_str!("../programs/stable.pel"),
                "\n",
                include_str!("../programs/bytes.pel"),
                "\n",
                include_str!("../programs/sort.pel")
            )
            .to_string(),
            "sort_all",
        ),
        (
            include_str!("../programs/catalog.pel").to_string(),
            "catalog_probe",
        ),
        (
            [
                include_str!("../programs/sequence.pel"),
                include_str!("../programs/groups.pel"),
            ]
            .join("\n"),
            "groups",
        ),
    ] {
        let mut world = Workspace::default();
        let text = format!("use vectors;\n{source}");
        let mut lib = library.to_string();
        world.set(0, "vectors", &lib).unwrap();
        world.set(1, "main", &text).unwrap();
        let mut session = Session::default();
        let mut confirm = |world: &mut Workspace, lib: &str| {
            let mut fresh = Workspace::default();
            fresh.set(0, "main", &text).unwrap();
            fresh.set(1, "vectors", lib).unwrap();
            let expected = fresh
                .snapshot("main", entry)
                .and_then(|s| build(s.source()));
            let reply = session.analyze(world, "main", entry);
            let program = session.program(world, "main", entry);
            match expected {
                Err(reason) => {
                    assert!(program.is_none());
                    assert_eq!(reply.as_ref().unwrap_err(), &reason);
                }
                Ok(f) => {
                    let got = program.unwrap();
                    assert_eq!(format!("{got:?}"), format!("{f:?}"));
                    let options = Options {
                        ranges: true,
                        abi: Abi::Mixed,
                        ..Default::default()
                    };
                    assert_eq!(arm64::emit(got, &options), arm64::emit(&f, &options));
                }
            }
            reply
        };
        assert!(confirm(&mut world, &lib).unwrap().rebuilt);
        for (old, new, expected) in [
            ("n = 8;", "n = true;", None),
            ("n = true;", "n = 17;", Some(false)),
            ("n = 17;", "n = 3;\n", Some(true)),
            ("n = 3;\n", "n = 8;", Some(true)),
            ("allocate[T](0)", "allocate[T](7)", Some(false)),
            ("allocate[T](7)", "allocate[T](false)", None),
            ("allocate[T](false)", "allocate[T](0)", Some(false)),
            ("n = n * 2;", "n = n * 3;", Some(false)),
            ("count: usize,", "count: u64,", Some(true)),
            ("count: u64,", "count: usize,", Some(true)),
            (
                "v.count = end;\n    return 0;\n}\n\nfn extend",
                "v.count = end;\n    return 0;\n}\n\nfn  extend",
                Some(true),
            ),
        ] {
            assert_eq!(lib.matches(old).count(), 1);
            let begin = lib.find(old).unwrap();
            let range = begin..begin + old.len();
            world
                .edit(world.revision(), "vectors", range.clone(), new)
                .unwrap();
            lib.replace_range(range, new);
            assert_eq!(
                confirm(&mut world, &lib).ok().map(|v| v.rebuilt),
                expected,
                "{entry}: {old}"
            );
        }
        world.set(world.revision(), "vectors", "").unwrap();
        assert!(confirm(&mut world, "").is_err());
        world.set(world.revision(), "vectors", library).unwrap();
        assert!(confirm(&mut world, library).unwrap().rebuilt);
    }
}
