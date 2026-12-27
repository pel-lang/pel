use pel_compiler::build;

#[test]
fn monomorphization_follows_typed_calls() {
    let helpers = "
        fn every[T](s:&[T])->usize {return nested[T](s);}
        fn nested[T](s:&[T])->usize {return s.len();}
        fn identity[T](s:&[T], x:usize)->usize {
            if x>0 {return identity[T](s,x-1);}
            return every[T](s);
        }";
    let all = format!(
        "{helpers}
        pub fn f(x:&[u16], y:&[u8])->usize {{
            return every[u16](x)+identity[u8](y,2)+every[u8](y);
        }}"
    );
    let module = build(&all).unwrap();
    let mut symbols: Vec<_> = module.graphs.iter().map(|g| g.symbol()).collect();
    symbols.sort();
    assert_eq!(
        symbols,
        [
            "f",
            "pel_local.every.16",
            "pel_local.every.8",
            "pel_local.identity.8",
            "pel_local.nested.16",
            "pel_local.nested.8"
        ]
    );
    assert_eq!(build(helpers).unwrap().graphs.len(), 0);
    let inferred = build(&all.replace("every[u16](x)", "every(x)")).unwrap();
    assert_eq!(inferred.info(), module.info());
    assert!(build(&all.replace("nested[T](s)", "nested[u8](s)")).is_err());
}
