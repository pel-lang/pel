use pel_compiler::{
    build,
    llvm::{self, Abi, Options},
};

fn boundary(abi: Abi) -> String {
    let module = build(include_str!("boundary.pel")).unwrap();
    llvm::emit(
        &module,
        &Options {
            abi,
            ..Default::default()
        },
    )
    .unwrap()
}

fn header<'a>(body: &'a str, name: &str) -> &'a str {
    let part = format!("@{name}(");
    body.lines()
        .find(|x| x.starts_with("define ") && x.contains(&part))
        .unwrap()
}

#[test]
fn physical_types_do_not_change_the_external_interface() {
    let split = boundary(Abi::Fields);
    let grouped = boundary(Abi::Indirect);
    let mixed = boundary(Abi::Mixed);
    for name in ["trigger", "project_entry", "evaluation"] {
        for variant in [&grouped, &mixed] {
            assert_eq!(header(&split, name), header(variant, name));
        }
    }
    for name in [
        "pel_local.again",
        "pel_local.empty",
        "pel_local.present",
        "pel_local.inspect",
    ] {
        assert!(header(&split, name).contains(','));
        for variant in [&grouped, &mixed] {
            assert!(!header(variant, name).contains(','));
        }
    }
    assert_eq!(
        header(&split, "pel_local.tiny"),
        header(&mixed, "pel_local.tiny")
    );
    assert!(!header(&grouped, "pel_local.tiny").contains(','));
}

#[test]
fn direct_read_avoids_a_copy_only_if_the_source_is_stable() {
    let m = build(
        "
    struct Triple {a:usize,b:usize,c:usize}
    fn value(t:&Triple)->usize{return t.a;}
    fn maybe(t:&Triple,x:&mut Triple)->usize{x.a=21;return t.a;}
    fn literal(n:usize)->Triple{return Triple{b:1,a:n,c:0};}
    pub fn get(n:usize)->usize{let item=literal(n);return value(item);}
    pub fn get2(n:usize)->usize{let mut item=literal(n);return maybe(item,item);}
    ",
    )
    .unwrap();
    for abi in [Abi::Mixed, Abi::Indirect] {
        let body = llvm::emit(
            &m,
            &Options {
                abi,
                ..Default::default()
            },
        )
        .unwrap();
        let inner = |sym: &str| {
            body.split(&format!("@{sym}("))
                .nth(1)
                .unwrap()
                .split('}')
                .next()
                .unwrap()
        };
        assert!(!inner("get").contains("%copies"));
        assert!(inner("get2").contains("%copies = alloca [24 x i8]"));
    }
}
