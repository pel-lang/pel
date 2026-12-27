use pel_compiler::{arm64, build};

#[test]
fn nested_instances_preserve_nominal_layout() {
    let data = "
        struct Pair[K,V] { key: K, value: V }
        struct Table[K,V] { rows:Buffer[Pair[K,V]], size: usize }
        fn create[K,V](n:usize)->(Table[K,V],error) with alloc {
            return (Table[K,V]{ rows:allocate[Pair[K,V]](n)?, size:n },0);
        }
        pub fn test(n:usize)->(usize,error) with alloc {
            let a=create[u8,Pair[u64,u16]](n)?;
            let b=create[Pair[u16,u8],u32](n)?;
            let c=create[u8,Pair[usize,u16]](n)?;
            return (a.size+b.rows.len()+c.size,0);
        }";
    let m = build(data).unwrap();
    let layout = m.memory.layout("Pair.8.Pair.64.16").unwrap();
    assert_eq!(layout.stride, 24);
    assert_eq!(layout.field("value").unwrap().0, 8);
    assert_eq!(m.memory.layout("Pair.Pair.16.8.32").unwrap().stride, 8);
    assert_eq!(
        m.graphs
            .iter()
            .filter(|g| g.symbol().starts_with("pel_local.create."))
            .count(),
        2
    );
    assert!(build(&data.replace("a.size", "a.rows[0].wrong")).is_err());
}

#[test]
fn recursive_storage_and_bounded_parameter_permutations_are_finite() {
    let data = "
        struct Node[T]{ children:Buffer[Node[T]], key:T }
        fn alternate[K,V](n:usize)->usize{
            if n==0{return 0;}
            return alternate[V,K](n-1);
        }
        pub fn use_nodes(n:usize)->(usize,error) with alloc{
            let nodes=allocate[Node[u16]](n)?;
            return (nodes.len()+alternate[u8,u64](n),0);
        }";
    let m = build(data).unwrap();
    assert_eq!(m.memory.layout("Node.16").unwrap().stride, 24);
    assert_eq!(m.graphs.len(), 3);
}

#[test]
fn detect_growing_cycles_before_materializing_an_unbounded_family() {
    for tree in [
        "fn first[T]()->usize{return first[Wrap[T]]();}",
        "fn first[X]()->usize{return second[u8,X]();}
         fn second[A,B]()->usize{return first[Wrap[B]]();}",
        "fn first[X]()->usize{return step[u64,X]();}
         fn step[A,B]()->usize{return step[Wrap[B],A]();}",
    ] {
        let src = format!("struct Wrap[P]{{v:P}} {tree} fn test()->usize{{return first[u8]();}}");
        let e = build(&src).unwrap_err();
        assert!(e.contains("grow on a recursive path"), "{e}");
    }
    let data = "
        struct Box[A]{x:A}
        struct Branch[A,B]{next:Buffer[Branch[B,Box[A]]]}
        fn sample(data:&[Branch[u64,u8]])->usize{return data.len();}";
    assert!(build(data)
        .unwrap_err()
        .contains("grow on a recursive path"));
}

#[test]
fn a_reset_to_a_closed_type_and_one_way_growth_can_terminate() {
    let data = "
        struct Wrap[T]{ x:T }
        fn test[A,B](i:usize)->usize{
            if i==0 {return 1;}
            return test[Wrap[B],Wrap[u8]](i-1);
        }
        fn start()->usize{return test[u16,u8](1);}";
    assert_eq!(build(data).unwrap().graphs.len(), 4);
}

#[test]
fn reject_malformed_parameters_and_untyped_operations() {
    for code in [
        "struct A[X,X]{value:X}",
        "fn invalid[A,A]()->usize{return 0;}",
        "struct Pair[A,B]{a:A,b:B} fn f(x:&Pair[u8])->usize{return 0;}",
        "struct Pair[A]{a:A} fn f(x:&[Pair[u8,u64]])->usize{return 0;}",
        "fn f[X,Y]()->usize{return 0;} fn start()->usize{return f[u64]();}",
        "fn f()->usize{return read[u8](0,0)?;}",
    ] {
        assert!(build(code).is_err(), "{code}");
    }
}

#[test]
fn record_declaration_order_is_absent_from_code_identities() {
    let a = "struct NamesSTRIDE{data:Buffer[u64]}";
    let b = "struct FIELDS{next:Buffer[NamesSTRIDE]}";
    let image = |defs: String| {
        let m = build(&format!(
            "{defs}
            pub fn demo(n:usize)->(usize,error) with alloc {{
                let v=allocate[FIELDS](n)?;
                return (v.len(),0);
            }}"
        ))
        .unwrap();
        arm64::compile(&m, &Default::default()).unwrap()
    };
    let first = image(format!("{a} {b}"));
    let second = image(format!("{b} {a}"));
    for linux in [false, true] {
        assert_eq!(first.encode(linux).unwrap(), second.encode(linux).unwrap());
    }
    assert!(first
        .functions
        .iter()
        .any(|f| f.name == "pel.release.FIELDS"));
}
