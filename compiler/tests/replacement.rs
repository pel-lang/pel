pub mod support;
use pel_compiler::{arm64, build};

const VALUES: &str = include_str!("replacement.pel");

#[test]
fn replacement_is_staged_before_destination_writes() {
    let module = build(VALUES).unwrap();
    for (abi, ranges) in [
        (arm64::Abi::Fields, false),
        (arm64::Abi::Mixed, true),
        (arm64::Abi::Indirect, true),
    ] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                abi,
                ranges,
                hooks: true,
                linux: cfg!(target_os = "linux"),
                ..Default::default()
            },
        )
        .unwrap();
        support::run(
            &image,
            concat!(
                include_str!("host.h"),
                r#"
typedef struct { W value, code; } Result;
extern W copy_rows(W,W);
extern Result replace_row(W);

int main(void) {
    for(W n=0; n<150; n++) {
        reset(0);
        require(!copy_rows(n,~n));
        clean();
    }
    for(W fail=0;fail<=7;fail++) {
        reset(fail);
        Result r=replace_row(1);
        clean();
        require(releases==attempts-(fail!=0));
        if(!fail) {
            require(attempts==7 && !r.code && r.value==92);
        } else if(fail==3 || fail==4) {
            require(!r.code && r.value==12);
        } else {
            require(r.code==12);
        }
    }
    reset(0);
    Result r=replace_row(0);
    clean();
    require(!r.code && r.value==33 && releases==4);
    return 0;
}
"#
            ),
        );
    }
}

#[test]
fn moving_owning_fields_and_copying_values_are_distinct() {
    let records = "
    struct Span { a: usize, b: usize }
    struct Other { a: usize, b: usize }
    struct Owned { data: Buffer[u8] }
    struct View { data: &[u8] }
    affine struct Token { id: usize }
    struct Wrapper { item: Token }
    ";
    for (source, reason) in [
        ("fn f(v:Owned)->Owned with alloc {return v;}", "use move"),
        ("fn f(v:&Span)->Span {return move(v);}", "borrowed record"),
        ("fn f(v:&mut Span)->Span {let a = move(v); return a;}", "borrowed record"),
        ("fn f(v:&Owned)->Owned with alloc {return v;}", "borrowed record"),
        ("fn f(v:&mut View)->View {return v;}", "borrowed record"),
        ("fn f(v:&Wrapper)->Wrapper {return v;}", "borrowed record"),
        ("fn f(v:&mut Wrapper)->Token {return v.item;}", "borrowed record"),
        ("struct Bag {v:Owned} fn f(v:&mut Bag)->Owned with alloc {return v.v;}", "borrowed record"),
        ("fn start_of(x:Span)->usize{return x.a;} fn f(v:&Span)->usize{return start_of(move(v));}", "borrowed record"),
        ("seal {struct Hidden {x:usize}} struct Boxed {h:Hidden} fn f(v:&Boxed)->Boxed {return v;}", "borrowed record"),
        ("fn f(v:View)->View {return v;}", "use move"),
        ("fn f(v:Wrapper)->Wrapper {return v;}", "use move"),
        ("fn f(v:&mut Wrapper,w:Wrapper)->error {v=move(w);return 0;}", "affine"),
        ("fn f(v:&mut View,w:View)->error {v=move(w);return 0;}", "views"),
        ("fn f(v:&Span,w:Span)->error {v=w;return 0;}", "mutable"),
        ("fn f(v:&mut Span,w:Other)->error {v=w;return 0;}", "incompatible record"),
        ("fn f(v:&mut Owned,w:Owned)->error with alloc {v=w;return 0;}", "use move"),
        ("fn f(v:&mut Owned,w:Owned)->error with alloc {v=move(w);return w.data.len();}", "moved"),
        ("fn f(v:&mut Owned,w:Owned)->error with alloc {let q=v.data[..];v=move(w);return q.len();}", "live view"),
        ("fn f(v:&mut Owned,w:Owned)->error with alloc {let q=v.data[..];v.data=move(w.data);return q.len();}", "live view"),
        ("fn f(v:&mut Owned,w:Owned)->error with alloc {let q=v.data[..];v.data=move(w.data);return q[0];}", "live view"),
    ] {
        let error = build(&format!("{records}{source}")).expect_err(source);
        assert!(error.contains(reason), "{source}: {error}");
    }
}
