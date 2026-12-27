use pel_compiler::build;

#[test]
fn borrowed_results_preserve_their_actual_provenance() {
    let common = "
        fn view(v:&[u8])->&[u8]{return v[..];}
        fn size(v:&[u8])->usize{return v.len();}
        fn own(v:Buffer[u8])->usize with alloc {return v.len();}
        fn consume(a:Buffer[u8],b:&[u8])->usize with alloc{return a.len()+b.len();}
        fn reverse(a:&[u8],b:Buffer[u8])->usize with alloc{return a.len()+b.len();}
    ";
    for bad in [
        "fn leak(v:Buffer[u8])->&[u8] with alloc {return v[..];}",
        "fn leak(v:Buffer[u8])->&[u8] with alloc {return view(view(v));}",
        "fn leak(v:Buffer[u8])->usize with alloc {return consume(move(v),v);}",
        "fn leak(v:Buffer[u8])->usize with alloc {return reverse(view(v),move(v));}",
        "fn leak(v:Buffer[u8])->usize with alloc {return own(move(v))+v.len();}",
        "fn leak(v:Buffer[u8])->usize with alloc {return own(v);}",
        "fn leak(v:Buffer[u8])->usize {return v.len();}",
        "pub fn leak(v:Buffer[u8])->usize with alloc {return v.len();}",
    ] {
        assert!(build(&format!("{common}{bad}")).is_err(), "{bad}");
    }
    build(&format!("{common}fn allowed(v:Buffer[u8])->usize with alloc{{return size(view(view(v)))+own(move(v));}}")).unwrap();
}

#[test]
fn transferred_inputs_cannot_be_reborrowed_by_the_caller() {
    let common = "
        struct Block {bytes:Buffer[u8], len:usize}
        fn bytes(b:&Block)->&[u8]{return b.bytes[..b.len];}
        fn first(b:Block)->usize with alloc {return b.bytes[0];}
    ";
    for bad in [
        "fn f(b:Block)->&[u8] with alloc{return bytes(b);}",
        "fn f(b:Block)->usize with alloc{return first(b);}",
        "fn f(b:Block)->usize with alloc{return first(move(b))+first(move(b));}",
        "fn f(b:Block)->usize with alloc{let s=bytes(b);return first(move(b))+s.len();}",
        "fn f(b:Block)->usize with alloc{let m=move(b.bytes);return first(move(b));}",
        "fn f(b:Block)->usize with alloc{let n=first(move(b));return bytes(b).len()+n;}",
    ] {
        assert!(build(&format!("{common}{bad}")).is_err(), "{bad}");
    }
    build(&format!(
        "{common}fn f(b:Block)->usize with alloc{{let s=bytes(b);return s.len()+first(move(b));}}"
    ))
    .unwrap();
}

#[test]
fn short_lived_owner_results_do_not_escape() {
    let header = "
        fn loan(v:&[u8])->&[u8]{return v[..];}
        fn fresh(n:usize)->(Buffer[u8],error) with alloc{return (allocate[u8](n)?,0);}
    ";
    let leaked = "fn danger()->(&[u8],error) with alloc{return (loan(fresh(12)?),0);}";
    let e = build(&format!("{header}{leaked}")).unwrap_err();
    assert!(e.contains("escapes"), "{e}");
    let ok = "fn f()->(usize,error) with alloc{let v=loan(fresh(12)?);return (v.len(),0);}";
    build(&format!("{header}{ok}")).unwrap();
}
