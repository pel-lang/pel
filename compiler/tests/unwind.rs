use pel_compiler::{
    build,
    ir::{End, Op},
    llvm,
};

fn graph(fields: usize) -> String {
    let mut p = String::from("pub fn sample(n:usize)->(usize,error) with alloc {\n");
    for i in 0..fields {
        p.push_str(&format!("    let mut item{i}=allocate[u8](0)?;\n"));
    }
    for i in 0..fields {
        p.push_str(&format!("    resize(item{i}, n)?;\n    item{i}[0]=1;\n"));
    }
    p.push_str("return (0, 0);}");
    p
}

#[test]
fn failed_operations_share_the_live_suffix() {
    for width in [1, 8, 23, 64, 128] {
        let m = build(&graph(width)).unwrap();
        let g = &m.graphs[0];
        assert_eq!(g.cleanup.len(), width);
        assert_eq!(
            g.blocks.iter().filter(|b| b.unwind.is_some()).count(),
            4 * width + 1
        );
        let mut chain = g
            .blocks
            .iter()
            .find(|b| matches!(b.end, End::Return(..)))
            .unwrap()
            .unwind;
        for i in (1..=width).rev() {
            assert_eq!(chain, Some(i));
            chain = g.cleanup[&i];
        }
        assert_eq!(chain, None);
        let ir = llvm::emit(&m, &llvm::Options::default()).unwrap();
        let scalar = ir.matches("call void @pel.release(ptr %p").count();
        let grouped = ir.matches("call void @pel.dispose(ptr %p").count();
        assert_eq!((scalar, grouped), if width == 1 { (1, 0) } else { (0, 1) });
        assert_eq!(ir.matches("\nleave").count(), 1);
        if width > 1 {
            assert!(ir.contains(" = phi i64 [ 1, %"));
            assert!(ir.contains(&format!("[ {width}, %")));
        }
    }
}

#[test]
fn scope_controls_leave_inner_owners_locally() {
    let src = "pub fn f(mode:usize)->error with alloc{
        let a=allocate[u8](8)?;
        for i in 0..3{
            let b=allocate[u8](1)?;
            if mode==1 {break;}
            if mode==2 {continue;}
            if mode==3 {fail 9;}
        }
        return 0;}";
    let m = build(src).unwrap();
    let g = &m.graphs[0];
    assert_eq!(g.cleanup.len(), 2);
    let a = g.places.iter().position(|p| p.name == "a").unwrap();
    let b = g.places.iter().position(|p| p.name == "b").unwrap();
    assert_eq!(g.cleanup[&b], Some(a));
    assert_eq!(
        g.blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter(|s| matches!(s.op,Op::Release(p) if p==b))
            .count(),
        3
    );
    assert!(g
        .blocks
        .iter()
        .filter(|b| matches!(b.end, End::Return(..)))
        .all(|b| b.unwind == Some(a)));
}
