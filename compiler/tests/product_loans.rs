pub mod support;
use pel_compiler::{arm64, build};

#[test]
fn held_products_reach_the_original_storage_across_calls() {
    let module = build(include_str!("product_loans.pel")).unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Mixed, arm64::Abi::Indirect] {
        let options = arm64::Options {
            abi,
            hooks: true,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for compile in [arm64::compile, arm64::compile_without_search] {
            support::run(
                &compile(&module, &options).unwrap(),
                concat!(
                    include_str!("host.h"),
                    r#"
extern W exercise(void);
int main(void) {
    reset(0);
    require(exercise()==0);
    clean();
    size_t count=attempts;
    require(count>0);
    for(size_t i=1;i<=count;i++) {
        reset(i);
        require(exercise()==12);
        clean();
    }
    return 0;
}
"#,
                ),
            );
        }
    }
}

const TYPES: &str = "
struct Pick[T] { value: T }
struct Pair[T] { first: T, second: T }
struct Row { n: usize, bytes: Buffer[u8] }
fn select[T](a: &mut [T]) -> Pair[&mut T] {
    return Pair[&mut T] { first: a[0], second: a[1] };
}
";

fn valid(source: &str) {
    build(&format!("{TYPES}{source}")).unwrap_or_else(|e| panic!("{e}\n{source}"));
}

fn reject(source: &str, why: &str) {
    let error = build(&format!("{TYPES}{source}")).expect_err(source);
    assert!(error.contains(why), "expected {why}, got {error}\n{source}");
}

#[test]
fn constructors_only_lend_matching_elements() {
    for x in ["x", "v", "v[..]", "v[0: le u8]", "1"] {
        reject(
            &format!("fn f(x:&u8,v:&[u8])->Pick[&u8]{{return Pick[&u8]{{value:{x}}};}}"),
            "indexed element",
        );
    }
    reject(
        "fn f(v:&[u8])->Pick[&mut u8]{return Pick[&mut u8]{value:v[0]};}",
        "needs a mutable element",
    );
    reject(
        "fn f(v:&[usize])->Pick[&u8]{return Pick[&u8]{value:v[0]};}",
        "expected u8, found usize",
    );
    reject(
        "fn f()->Pick[&usize]{let x=7;return Pick[&usize]{value:x};}",
        "indexed element",
    );
    reject(
        "fn f()->Pick[&usize]{let mut a=local_array[usize](1);return Pick[&usize]{value:a[0]};}",
        "escapes local",
    );
    reject(
        "fn f()->(Pair[&mut usize],error) with alloc{
            let mut a=allocate[usize](2)?;
            let pick=fn select[usize];
            return (pick(a),0);
        }",
        "escapes local",
    );
    valid(
        "struct Call[T]{a:&mut T,b:&mut T}
        fn f(a:&mut [usize])->Call[usize]{return Call{a:a[0],b:a[1]};}",
    );
    reject(
        "struct Call[T]{a:&mut T,b:&mut T}
        fn f(a:&mut [usize])->Call[usize]{return Call{a:a[0],b:a[0]};}",
        "conflict",
    );
}

#[test]
fn fields_coexist_even_when_only_one_is_read() {
    valid("fn f(x:&[usize])->Pair[&usize] {return Pair[&usize]{first:x[0],second:x[0]};}");
    for indices in ["0", "i"] {
        reject(
            &format!(
                "fn f(a:&mut [usize],i:usize)->usize{{
                    let p=Pair[&mut usize]{{first:a[0],second:a[{indices}]}};
                    return p.second;
                }}"
            ),
            "conflicts",
        );
    }
    reject(
        "fn f(a:&mut [usize],i:usize,j:usize)->Pair[&mut usize]{
            return Pair[&mut usize]{first:a[i],second:a[j]};
        }",
        "conflict",
    );
    reject(
        "fn both(x:&mut usize,y:&mut usize)->error{return 0;}
        fn f(p:&mut Pair[&mut usize])->error{both(p.first,p.first)?;return 0;}",
        "overlapping loans",
    );
    reject(
        "struct Hold[T]{slot:T,items:&[usize]}
        fn f(a:&mut [usize])->Hold[&mut usize]{return Hold[&mut usize]{slot:a[0],items:a[..]};}",
        "conflict",
    );
}

#[test]
fn exclusive_loans_keep_their_permissions_and_owners() {
    for (before, why) in [
        ("let b=move(a);", "moved"),
        ("a[0]=4;", "conflicts"),
        ("let b=a[0];", "conflicts"),
        ("resize(a,5)?;", "conflicts"),
        ("let b=move(p);", "moved"),
        ("let b=p;", "use move"),
        ("if p.first==0 {let b=move(p);}", "moved"),
    ] {
        reject(
            &format!(
                "fn f()->error with alloc{{
                    let mut a=allocate[usize](2)?;
                    let get=fn select[usize];
                    let mut p=get(a);
                    {before}
                    p.first=8;
                    return 0;
                }}"
            ),
            why,
        );
    }
    reject(
        "fn f(p:&Pair[&mut usize])->error{p.first=7;return 0;}",
        "mutable place",
    );
    reject(
        "fn f(p:&mut Pair[&usize])->error{p.first=7;return 0;}",
        "mutable place",
    );
    reject(
        "fn f(p:&mut Pair[&mut Row])->error with alloc{
            let v=p.first.bytes[..];
            resize(p.first.bytes,4)?;
            let n=v.len();
            return 0;
        }",
        "conflicts",
    );
    reject(
        "fn f(p:&mut Pair[&mut Row])->error with alloc{
            let b=move(p.first.bytes);
            return 0;
        }",
        "move needs an owner",
    );
}

#[test]
fn nested_values_and_contracts_see_the_element() {
    valid(
        "struct Outer[T]{inner:Pair[T]}
        enum Choice[T]{some(T),none}
        fn f(a:&mut [usize])->usize{
            let box=Outer[&mut usize]{inner:select(a)};
            let e=Choice[Outer[&mut usize]]::some(move(box));
            match e{some(mut p){p.inner.first=p.inner.second;return p.inner.first;} none{return 0;}}
        }",
    );
    valid(
        "fn inc(p:&mut Pair[&mut usize])->error
            requires p.first<42 ensures p.first==old(p.first)+1
            {p.first=p.first+1;return 0;}",
    );
    reject(
        "fn f(p:&Pair[&usize])->usize{return p.first[0];}",
        "expected a slice",
    );
    reject(
        "fn f(p:&Pair[&usize])->usize ensures p.first.len()==1 {return 0;}",
        "length needs a slice",
    );
    reject(
        "seal {struct Secret[T]{key:T}}
        fn f(s:&Secret[&usize])->usize{return s.key;}",
        "sealed",
    );
}

#[test]
fn imported_products_keep_their_access_after_edits() {
    use pel_compiler::workspace::{Session, Workspace};
    let mut workspace = Workspace::default();
    let mut session = Session::default();
    let client = "use source: select;
        pub fn run(a:&mut [usize])->usize{
            let lookup=fn select[usize];
            let mut p=lookup(a);
            p.first=p.second+1;
            return p.first;
        }";
    workspace
        .set(workspace.revision(), "client", client)
        .unwrap();
    for (library, allowed) in [
        (TYPES.to_owned(), true),
        (TYPES.replace("second: a[1]", "second: a[0]"), false),
        (TYPES.replace("Pair[&mut T]", "Pair[&T]"), false),
        (TYPES.to_owned(), true),
    ] {
        workspace
            .set(workspace.revision(), "source", &library)
            .unwrap();
        let fresh = workspace
            .snapshot("client", "run")
            .and_then(|s| s.compile(false));
        let edited = session.analyze_with(&mut workspace, "client", "run", false);
        assert_eq!(fresh.is_ok(), allowed, "{fresh:?}");
        assert_eq!(edited.err(), fresh.err());
        assert_eq!(
            session.program(&workspace, "client", "run").is_some(),
            allowed
        );
    }
}
