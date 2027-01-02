pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn direct_and_generic_loans_share_one_layout_and_evaluation_order() {
    let direct = include_str!("loan_forms.pel");
    let generic = direct
        .replace("first: &mut T, second: &mut T", "first: T, second: T")
        .replace("value: &mut T", "value: T")
        .replace("pair: Pair[T]", "pair: Pair[&mut T]")
        .replace("(Pair[T], error)", "(Pair[&mut T], error)")
        .replace("Pair[usize]", "Pair[&mut usize]")
        .replace("Mark[usize]", "Mark[&mut usize]");
    let left = build(direct).unwrap();
    let right = build(&generic).unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect, arm64::Abi::Mixed] {
        let options = arm64::Options {
            entry: Some("main"),
            abi,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for compile in [arm64::compile, arm64::compile_without_search] {
            let a = compile(&left, &options).unwrap();
            let b = compile(&right, &options).unwrap();
            assert_eq!(
                a.encode(options.linux).unwrap(),
                b.encode(options.linux).unwrap()
            );
            support::run(&a, "");
        }
    }
}

#[test]
fn a_sealed_record_can_be_forwarded_without_inspecting_it() {
    let source = "
        seal {
            struct Links { left:&mut usize,right:&mut usize }
            fn split(a:&mut [usize])->Links{return Links{left:a[0],right:a[1]};}
            fn update(p:&mut Links)->error{p.left=p.right;return 0;}
        }
        fn forward(p:&mut Links)->error{return update(p);}
        fn f(a:&mut [usize])->error{let mut p=split(a);return forward(p);}
    ";
    build(source).unwrap();
    for action in [
        "p.left=0;return 0;",
        "return update(Links{left:p.right,right:p.left});",
        "return update(Links{left:a[1],right:a[0]});",
    ] {
        let point = if action.contains("a[1]") {
            "return forward(p);"
        } else {
            "return update(p);"
        };
        let error = build(&source.replace(point, action)).unwrap_err();
        assert!(error.contains("sealed"), "{error}");
    }
}

#[test]
fn neither_spelling_lets_a_loan_outlive_its_source_or_change_permissions() {
    let cases = [
        ("fn f()->Pair[usize]{let mut a=local_array[usize](2);return Pair{first:a[0],second:a[1]};}","escapes local"),
        ("fn f(x:&mut usize,y:&mut usize)->Pair[usize]{return Pair{first:x,second:y};}","indexed element"),
        ("fn f(a:&[usize])->Pair[usize]{return Pair{first:a[0],second:a[1]};}","mutable element"),
        ("fn f(a:&mut [usize])->Pair[usize]{return Pair{first:a[0],second:a[0]};}","conflict"),
        ("fn f(a:&mut [usize])->error{let mut p=Pair[usize]{first:a[0],second:a[1]}; a[1]=3; p.second=4; return 0;}","conflict"),
        ("fn alter(p:&mut Pair[usize])->error{p.first=1;return 0;}
          fn f(a:&mut [usize])->error{return alter(Pair[usize]{first:a[0],second:a[0]});}","conflict"),
        ("fn f(p:&Pair[usize])->error{p.first=7;return 0;}","mutable"),
        ("enum Slot[T] { none,some(T) }
          fn get(a:&mut [usize])->Slot[&mut usize]{return Slot::some(a[0]);}
          fn f(a:&mut [usize])->Pair[usize]{
             let some(mut x)=get(a) else {return Pair{first:a[0],second:a[1]};};
             return Pair{first:x,second:x};
          }","conflict"),
        ("fn f(a:&mut [usize])->Pair[usize]{
             let mut p=Pair[usize]{first:a[0],second:a[1]};
             return Pair{first:p.first,second:p.first};
          }","conflict"),
        ("fn f(a:&mut [usize])->error{
             let mut p=Pair[usize]{first:a[0],second:a[1]};
             let mut q=Pair[usize]{first:p.first,second:p.second};
             p.first=0; q.second=q.first; return 0;
          }","conflict"),
    ];
    for (body, why) in cases {
        for source in [
            format!("struct Pair[T]{{first:&mut T,second:&mut T}}{body}"),
            format!(
                "struct Pair[T]{{first:T,second:T}}{}",
                body.replace("Pair[usize]", "Pair[&mut usize]")
            ),
        ] {
            let error = build(&source).expect_err(&source);
            assert!(error.contains(why), "{error} expected {why} in {source}");
        }
    }
}
