use pel_compiler::build;

const VECTOR: &str = include_str!("../programs/vector.pel");
const POOL: &str = include_str!("../programs/pool.pel");
const STRIPE: &str = include_str!("../programs/stripe.pel");

fn program(extra: &str, body: &str) -> String {
    format!(
        "{VECTOR}\n{POOL}\n{STRIPE}\n{extra}
        pub fn test(n:usize)->(usize,error) with alloc {{
            {body}
            return (n,0);
        }}"
    )
}

fn reject(extra: &str, body: &str, why: &str) {
    let source = program(extra, body);
    let msg = build(&source).unwrap_err();
    assert_eq!(pel_compiler::compile(&source, &[], true).unwrap_err(), msg);
    assert!(msg.contains(why), "expected {why}\n{msg}\n{extra}\n{body}");
}

#[test]
fn shared_code_still_distinguishes_runtime_types() {
    let source = program(
        "",
        "
        let mut first=brand A in pool[usize]()?;
        let mut other=brand B in pool[usize]()?;
        let mut small=brand C in pool[u8]()?;
        let one=insert[A,usize](first,12)?;
        let two=insert[B,usize](other,7)?;
        let byte=insert[C,u8](small,3)?;",
    );
    for (shared, expected) in [(false, 3), (true, 2)] {
        let graph = pel_compiler::compile(&source, &[], shared).unwrap();
        let count = graph
            .graphs
            .iter()
            .filter(|g| g.symbol().starts_with("pel_local.insert."))
            .count();
        assert_eq!(count, expected);
    }
}

#[test]
fn caller_cannot_select_or_interchange_identities() {
    let roots = "
        let mut a=brand A in pool[usize]()?;
        let mut b=brand B in pool[usize]()?;
        let h=insert[A,usize](a,123)?;
        let k=insert[B,usize](b,456)?;";
    build(&program(
        "",
        &format!("{roots}let v=lookup[B,usize](b,k)?;"),
    ))
    .unwrap();
    for operation in [
        "let v=lookup[B,usize](b,h)?;",
        "let v=lookup[A,usize](b,h)?;",
        "let mut v=edit[B,usize](b,h)?;",
        "let value=remove[A,usize](a,k)?;",
        "let same=same_handle[A,usize](h,k);",
        "let z=relocate[B,A,usize](b,a,h)?;",
    ] {
        reject(
            "",
            &format!("{roots}{operation}"),
            "record type or access mode mismatch",
        );
    }
    reject(
        "",
        &format!("{roots}let c=pool[A,usize]()?;"),
        "generative function",
    );
    reject(
        "",
        &format!("{roots}let c=brand A in pool[usize]()?;"),
        "fresh type name",
    );
    reject("", "let p=pool[usize,usize]()?;", "generative function");
    reject("", "let v=brand K in vector()?;", "generative function");
    reject("", "let v=brand K in allocate(1)?;", "generative function");
    reject(
        "seal { generative fn erasing[A]()->usize{return 0;} }",
        "",
        "seal its first type parameter",
    );
    reject(
        "generative fn loose[A]()->usize{return 0;}",
        "",
        "need a seal",
    );
}

#[test]
fn fields_are_private_at_every_projection() {
    let root = "let mut a=brand A in pool[usize]()?;let mut h=insert[A,usize](a,7)?;";
    for code in [
        "let fake=Handle[A,usize]{slot:0,generation:1};",
        "let slot=h.slot;",
        "h.generation=1;",
        "let x=missing[A,usize]().slot;",
        "let x=a.slots.count;",
        "let b=move(a.values);",
        "let mut keys=allocate[Handle[A,usize]](1)?;keys[0].slot=1;",
        "let mut keys=allocate[Holder[A]](1)?;keys[0].ticket.slot=1;",
        "let packed=Holder[A]{ticket:move(h)};let x=packed.ticket.generation;",
        "let keys=allocate[Handle[A,usize]](1)?;let slot=peek[Handle[A,usize]](keys);",
    ] {
        reject(
            "struct Holder[T] {ticket:Handle[T,usize]} fn peek[T](keys:&[T])->usize{return keys[0].slot;}",
            &format!("{root}{code}"),
            "is sealed",
        );
    }
    reject(
        "seal {fn extrude(key:&Handle[u8,u8])->usize{return key.slot;}}",
        "",
        "is sealed",
    );
    for clause in ["requires h.slot == 0", "ensures result == old(h.slot)"] {
        reject(
            &format!("fn leak(h:&Handle[u8,u8])->usize {clause} {{return 0;}}"),
            "",
            "contract cannot inspect a sealed field",
        );
    }
}

#[test]
fn default_and_boundary_are_explicit() {
    let extra = "struct Wrap[T] {inside:T}";
    build(&program(
        extra,
        "let raw=allocate[Wrap[Handle[usize,u8]]](n)?;",
    ))
    .unwrap();
    for row in ["Pool[u8,u8]", "Reservation[u8]", "Wrap[Pool[u8,u8]]"] {
        reject(
            extra,
            &format!("let array=allocate[{row}](n)?;"),
            "without a zero constructor",
        );
    }
    reject(
        extra,
        "let array=allocate[Vector[Pool[u8,u8]]](n)?;",
        "invalid element type",
    );
    for kind in [
        "Handle[u8,u8]",
        "Wrap[Handle[u8,u8]]",
        "Wrap[Reservation[u8]]",
    ] {
        reject(
            &format!("{extra} pub fn forged(a:&[{kind}])->usize{{return a.len();}}"),
            "",
            "public slices cannot convey sealed values",
        );
    }
    reject(
        "zero struct X{x:usize}",
        "",
        "zero applies to sealed records",
    );
}

#[test]
fn scope_and_erasure_survive_specialization() {
    let start = "let a=brand A in pool[usize]()?;";
    for expr in ["allocate[A](1)?", "allocate[Wrap[A]](1)?", "vector[A]()?"] {
        reject(
            "struct Wrap[T]{item:T}",
            &format!("{start}let v={expr};"),
            "no runtime representation",
        );
    }
    for prefix in ["if n>0", "for i in 0..n", "while false"] {
        reject(
            "",
            &format!("{prefix} {{{start}}} let h=missing[A,usize]();"),
            "expected an element type",
        );
    }
    reject(
        "fn leak[S]()->(Handle[S,usize],error) with alloc {
          let mut a=brand A in pool[usize]()?;
          return (insert[A,usize](a,2)?,0);
        }",
        "let bad=leak[usize]()?;",
        "incompatible record",
    );
    reject(
        "fn push[S](keys:&mut Vector[Handle[S,usize]])->error with alloc {
           let mut a=brand A in pool[usize]()?;
           append[Handle[S,usize]](keys,insert[A,usize](a,2)?)?;
           return 0;
        }",
        "let mut keys=vector[Handle[usize,usize]]()?;push[usize](keys)?;",
        "incompatible record",
    );
    for arg in ["A", "Wrap[Handle[A,usize]]"] {
        let helpers = format!(
            "struct Wrap[T]{{x:T}}
            fn again[T]()->error with alloc {{
                {start} bounce[{arg}]()?;return 0;
            }}
            fn bounce[T]()->error with alloc {{again[T]()?;return 0;}}"
        );
        reject(&helpers, "again[usize]()?;", "pass a local brand back");
    }
    reject(
        "fn recur[T](n:usize)->error with alloc {
            let local=brand A in pool[usize]()?;
            if n>0 {recur[A](n-1)?;} return 0;
        }",
        "recur[usize](n)?;",
        "pass a local brand back",
    );
    build(&program(
        "fn repeat[S](q:&mut Pool[S,usize], n:usize)->error with alloc {
            if n>0 {let h=insert[S,usize](q,n)?;repeat[S](q,n-1)?;} return 0;
        }",
        "for i in 0..n {let mut q=brand A in pool[usize]()?;repeat[A](q,i)?;}
         let other=brand A in pool[usize]()?;",
    ))
    .unwrap();
}

#[test]
fn resources_keep_owner_and_loan_rules() {
    let setup = "let mut first=brand A in tape()?;
        let mut second=brand B in tape()?;
        let mut ticket=book[A](first,n)?;";
    let submit = "commit[A](first,move(ticket))?;";
    build(&program("", &format!("{setup}{submit}"))).unwrap();
    reject(
        "",
        &format!("{setup}commit[B](second,move(ticket))?;"),
        "incompatible record",
    );
    reject("", &format!("{setup}{submit}{submit}"), "moved or released");
    reject(
        "",
        &format!("{setup}let slice=writable[A](ticket);{submit}let used=slice.len();"),
        "moved or released",
    );
    reject(
        "",
        "let mut p=brand A in pool[usize]()?;
        let h=insert[A,usize](p,n)?;
        let v=lookup[A,usize](p,h)?;
        let old=remove[A,usize](p,h)?;
        let observed=v[0];",
        "live view",
    );
}
