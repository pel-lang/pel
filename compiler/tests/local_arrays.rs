mod support;

use pel_compiler::{
    arm64::{self, Options},
    build, contracts, proposal,
    workspace::{Session, Workspace},
};

fn reject(source: &str, message: &str) {
    let error = build(source).unwrap_err();
    assert!(
        error.contains(message),
        "{source}\n{error}, wanted {message}"
    );
}

#[test]
fn sizes_and_activations_are_bounded() {
    build("fn f()->usize{let mut local_array=local_array[u8](3);return local_array.len();}")
        .unwrap();
    for (body, message) in [
        ("let mut error=local_array[u8](3);", "reserved binding"),
        ("let mut result=local_array[u8](3);", "reserved binding"),
        ("let mut error=3;", "reserved binding"),
        ("let mut x=local_array[u8](0);", "positive"),
        ("let mut x=local_array[u8](n);", "literal or named constant"),
        (
            "let mut x=local_array[u8](1+2);",
            "literal or named constant",
        ),
        ("let mut x=local_array[u64](0xffffffffffffffff);", "2048"),
        ("let mut x=local_array[u16](1025);", "2048"),
        (
            "let mut x=local_array[u32](511);let mut y=local_array[u8](1);",
            "2048",
        ),
        ("let mut x=local_array[Buffer[u8]](2);", "integer element"),
        ("let mut x=local_array[bool](2);", "integer element"),
        ("let x=local_array[u8](7);", "let mut"),
        ("let mut x=local_array[u8](7)?;", "propagation"),
        ("let mut x:Buffer[u8]=local_array[u8](7);", "mutable slice"),
        ("let nbytes=local_array[u8](7).len();", "direct let mut"),
        (
            "for i in 0..n {let mut x=local_array[u8](8);}",
            "outside the loop",
        ),
        (
            "while n>0 {if n==1 {let mut x=local_array[u8](8);} break;}",
            "outside the loop",
        ),
    ] {
        reject(&format!("fn f(n:usize)->error{{{body}return 0;}}"), message);
    }
    for callee in ["f", "also"] {
        reject(
            &format!(
                "fn f(x:usize)->usize{{let mut a=local_array[u8](1); return {callee}(x);}}
             fn also(x:usize)->usize{{return f(x);}}"
            ),
            "recursive functions",
        );
    }
    build(
        "fn size[T]()->usize{let mut a=local_array[T](256);return a.len();}
           pub fn f()->usize{return size[usize]();}",
    )
    .unwrap();
}

#[test]
fn local_views_follow_loan_and_ownership_rules() {
    for body in [
        "return a;",
        "return a[1..];",
        "let mut v=tail(a);return v;",
        "return tail(tail(a));",
    ] {
        reject(
            &format!(
                "fn tail(a:&mut[u8])->&mut[u8]{{return a[1..];}}
             fn leak()->&mut[u8]{{let mut a=local_array[u8](8);{body}}}"
            ),
            "escapes local storage",
        );
    }
    reject(
        "struct Leak{data:&[u8]} fn f()->Leak{let mut a=local_array[u8](8);return Leak{data:a};}",
        "escapes local storage",
    );
    for (body, message) in [
        ("let v=a[2..]; a[3]=3; let n=v[1];", "conflict"),
        ("fill(a, a)?;", "conflicting arguments"),
        ("let mut b=move(a);", "owner"),
        ("resize(a, 4)?;", "own"),
        ("drop(a);", "owner"),
        ("a=a[1..];", "reassign"),
    ] {
        reject(
            &format!(
                "fn fill(a:&mut[u8],b:&[u8])->error{{a[0]=b[0];return 0;}}
             fn f()->error with alloc{{let mut a=local_array[u8](8);{body}return 0;}}"
            ),
            message,
        );
    }
}

#[test]
fn caller_page_and_incremental_lengths_are_checked() {
    let mut project = Workspace::default();
    let mut session = Session::default();
    let mut previous = Vec::new();
    let mut text = "fn inner()->usize{let mut a=local_array[u8](3);return a.len();}
        pub fn start()->usize ensures result>0 {return inner();}"
        .to_string();
    project.set(0, "app", &text).unwrap();
    for (old, new) in [("", ""), ("3", "4"), ("4", "256"), ("256", "7")] {
        if !old.is_empty() {
            let at = text.find(&format!("({old})")).unwrap() + 1;
            let range = at..at + old.len();
            project
                .edit(project.revision(), "app", range.clone(), new)
                .unwrap();
            text.replace_range(range, new);
        }
        let update = session.analyze(&mut project, "app", "start").unwrap();
        if new == "4" {
            assert!(!update.rebuilt);
        }
        let program = session.program(&project, "app", "start").unwrap();
        let caller = &program.graphs[program.entry("start").unwrap()];
        assert!(contracts::page(caller, 0)
            .unwrap_err()
            .contains("local arrays"));
        assert!(proposal::synthesize(caller).is_err());
        let bytes = arm64::emit(program, &Options::default()).unwrap();
        assert_ne!(bytes, previous);
        assert_eq!(
            bytes,
            arm64::emit(&build(&text).unwrap(), &Options::default()).unwrap()
        );
        previous = bytes;
    }
}

#[test]
fn fresh_zeroes_typed_access_io_and_unused_storage() {
    let program = build(
        r#"
        const COUNT:usize=240+4;
        fn tail(v:&mut[u8])->&mut[u8]{return v[1..];}
        pub fn dead(n:usize)->usize{let mut a=local_array[u8](2048);return n;}
        pub fn identity(n:usize)->usize{return n;}
        pub fn fresh(n:usize, at:usize, out:&mut[usize])->error {
            let mut a:&mut[u8]=local_array[u8](7);
            let mut b=local_array[u16](3);
            let mut c=local_array[u32](19);
            let mut d=local_array[usize](COUNT);
            for i in 0..a.len() {if a[i]!=0 {return 11;} a[i]=n;}
            for i in 0..b.len() {if b[i]!=0 {return 12;} b[i]=n+256;}
            for i in 0..c.len() {if c[i]!=0 {return 13;} c[i]=n+65536;}
            for i in 0..d.len() {if d[i]!=0 {return 14;} d[i]=n+(1<<32);}
            let mut v=tail(a);
            v[5]=n+1;
            d[at]=n;
            out[0]=a[0];
            out[1]=a[6];
            out[2]=b[2];
            out[3]=c[18];
            out[4]=d[243];
            return 0;
        }
        pub fn relay(fd:usize)->(usize,error) with io {
            let mut data=local_array[u8](33);
            let n=read(fd,data)?;
            return (write(5,data[..n])?,0);
        }
    "#,
    )
    .unwrap();
    let options = Options {
        hooks: true,
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for image in [
        arm64::compile_without_search(&program, &options).unwrap(),
        arm64::compile(&program, &options).unwrap(),
    ] {
        support::function(&image, "dead", false, &[]);
        let code = |name: &str| {
            let f = image.functions.iter().find(|f| f.name == name).unwrap();
            &image.text[f.offset..f.offset + f.size]
        };
        assert_eq!(code("dead"), code("identity"));
        support::run(&image, include_str!("local_arrays.c"));
    }
}
