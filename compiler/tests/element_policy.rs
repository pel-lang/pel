pub mod support;

use pel_compiler::{
    arm64, build,
    workspace::{Generator, Settings, Workspace},
};

#[test]
fn ownership_is_a_property_of_the_concrete_type() {
    let module = build(
        r#"
        seal {
            struct Owned { a:Buffer[u8] }
            zero struct Key { slot:usize, generation:usize }
        }
        struct Pair[T] { first:T, second:T }
        struct View { fields:&[u8] }
        zero enum Message { none, data(Owned) }
        fn owns[T]()->bool {return needs_drop[T]();}
        pub fn policy()->usize {
            if owns[usize]() || owns[bool]() || owns[i32]() {return 1;}
            if owns[&[Key]]() || owns[View]() || owns[Key]() {return 2;}
            if owns[Pair[Key]]() || owns[Pair[usize]]() {return 3;}
            if !owns[Owned]() || !owns[Pair[Owned]]() {return 4;}
            if !owns[Message]() || !owns[Buffer[u8]]() {return 5;}
            if !owns[Buffer[Buffer[u16]]]() {return 6;}
            if needs_drop[&mut [u32]]() {return 7;}
            return 0;
        }
    "#,
    )
    .unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for image in [
        arm64::compile(&module, &options),
        arm64::compile_without_search(&module, &options),
    ] {
        support::run(
            &image.unwrap(),
            "W policy(void); int main(void){return policy()!=0;}",
        );
    }
    for invalid in [
        "fn f()->bool{return needs_drop();}",
        "seal {struct X {id:usize}} fn f()->bool{return needs_drop[&[X]]();}",
        "seal {struct X {id:usize}} fn f()->bool{return needs_drop[Buffer[X]]();}",
        "fn f()->bool{return needs_drop[usize,usize]();}",
        "fn f()->bool{return needs_drop[u8](1);}",
        "fn f()->(bool,error){return (needs_drop[u8]()?,0);}",
        "fn needs_drop() -> bool {return false;}",
        "fn f(b:Buffer[u8])->usize with alloc{if !needs_drop[Buffer[u8]](){let v=move(b);return b.len();}return 0;}",
    ]{
        assert!(build(invalid).is_err(),"{invalid}");
    }
}

#[test]
fn zeroable_keys_copy_without_revealing_fields_or_copying_authority() {
    let body = "
        seal {
            zero struct Key { value:usize }
            fn create(i:usize)->Key{return Key{value:i};}
            fn show(k:Key)->usize{return k.value;}
        }
        struct Holder { key:Key }
        fn key(h:&Holder)->Key{return h.key;}
        fn snapshot(h:&mut Holder)->Holder{return h;}
        pub fn example(i:usize)->usize{
            let mut h=Holder{key:create(i)};
            let k=key(h);
            let earlier=snapshot(h);
            h.key=create(3);
            if show(k)!=show(earlier.key) {return 0;}
            return show(k);
        }";
    let module = build(body).unwrap();
    let image = arm64::compile(
        &module,
        &arm64::Options {
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        },
    )
    .unwrap();
    support::run(
        &image,
        "W example(W); int main(void){return example(97)!=97;}",
    );
    for (from, to) in [
        ("return h.key;", "return Key{value:3};"),
        ("return show(k);", "return h.key.value;"),
        ("zero struct Key", "struct Key"),
        ("zero struct Key", "affine struct Key"),
        ("return h.key;", "return move(h.key);"),
    ] {
        assert!(build(&body.replace(from, to)).is_err(), "{to}");
    }
    for member in ["Buffer[u8]", "&[u8]", "Lease", "Private"] {
        let program=format!("affine struct Lease {{token:usize}} seal {{ struct Private {{tag:usize}} zero struct Row {{field:{member}}} }} fn copy(row:&Row)->Row {{return row;}}");
        assert!(build(&program).is_err(), "{member}");
    }
}

#[test]
fn layout_edits_invalidate_specialized_ownership() {
    let mut workspace = Workspace::default();
    let client = "use types: Row;
        fn query[T]()->bool {return needs_drop[T]();}
        pub fn policy()->usize {if query[Row]() {return 1;} return 0;}";
    workspace.set(0, "client", client).unwrap();
    let mut generator = Generator::default();
    let settings = Settings {
        width: 1,
        ..Default::default()
    };
    let mut generation = 0;
    let mut chunks = Vec::new();
    let mut original = None;
    for ty in ["usize", "Buffer[usize]", "usize"] {
        let source = format!("struct Payload {{value:{ty}}} struct Row {{value:Payload}}");
        workspace
            .set(workspace.revision(), "types", &source)
            .unwrap();
        let change = generator
            .generate(&mut workspace, "client", "policy", settings, generation)
            .unwrap();
        if change.reset {
            chunks = vec![Vec::new(); change.total];
        }
        for (i, part) in change.chunks {
            chunks[i] = part;
        }
        generation = change.generation;
        let fresh = Generator::default()
            .generate(&mut workspace, "client", "policy", settings, 0)
            .unwrap();
        assert_eq!(
            chunks,
            fresh
                .chunks
                .into_iter()
                .map(|(_, part)| part)
                .collect::<Vec<_>>()
        );
        if let Some(first) = &original {
            assert_eq!(first == &chunks, ty == "usize");
        } else {
            original = Some(chunks.clone());
        }
    }
}
