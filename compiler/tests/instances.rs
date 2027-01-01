pub mod support;

use pel_compiler::{arm64, build};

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

#[test]
fn signed_and_unsigned_operations_call_distinct_instances() {
    let module = build(
        "fn before[T](x:T,y:T)->bool {return x < y;}
         fn apply[T,op:fn(T,T)->bool](x:T,y:T)->bool {return op(x,y);}
         pub fn probe(x:i32,y:u32)->usize {
             if !apply[i32,fn before](x,0) {return 1;}
             if apply[u32,fn before](y,1) {return 2;}
             return 0;
         }",
    )
    .unwrap();
    let obligations = module.obligations();
    for suffix in ["i32", "32"] {
        assert!(obligations.contains(&format!(
            " to pel_local.apply.{suffix}.fn.before.{suffix}\n"
        )));
        assert!(obligations.contains(&format!(" to pel_local.before.{suffix}\n")));
    }
    let image = arm64::compile(&module, &Default::default()).unwrap();
    support::run(
        &image,
        "W probe(W, W);
         int main(void) {
             return probe(UINT32_MAX, UINT32_MAX) != 0
                 || probe(1, 0) != 1 || probe(UINT32_MAX, 0) != 2;
         }",
    );
}

#[test]
fn nested_signed_elements_keep_distinct_layouts_and_cleanup() {
    let module = build(
        "struct Entry[T] { value:T }
         fn count[T](s:T)->usize {return s.len();}
         pub fn pair(n:usize)->error with alloc {
             let a=allocate[Entry[Buffer[i16]]](n)?;
             let b=allocate[Entry[Buffer[u16]]](n)?;
             let x=allocate[Buffer[i16]](n)?;
             let y=allocate[Buffer[u16]](n)?;
             if count(x[..]) != count(y[..]) {return 1;}
             return 0;
         }",
    )
    .unwrap();
    for suffix in ["i16", "16"] {
        module
            .memory
            .layout(&format!("Entry.buf.{suffix}"))
            .unwrap();
        assert!(module
            .graphs
            .iter()
            .any(|g| g.symbol() == format!("pel_local.count.view.buf.{suffix}")));
    }
    let image = arm64::compile(&module, &Default::default()).unwrap();
    image.encode(false).unwrap();
    image.encode(true).unwrap();
}
