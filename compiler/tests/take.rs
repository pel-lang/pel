mod support;

use pel_compiler::{arm64, build};

#[test]
fn take_moves_the_value_and_keeps_the_place() {
    let module = build(include_str!("take.pel")).unwrap();
    for abi in [arm64::Abi::Mixed, arm64::Abi::Indirect, arm64::Abi::Fields] {
        let opt = arm64::Options {
            abi,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for make in [arm64::compile, arm64::compile_without_search] {
            let image = make(&module, &opt).unwrap();
            support::function(&image, "offset", false, &[]);
            support::run(
                &image,
                r#"
#include <assert.h>
extern W offset(W);
extern W cycle(W);

int main(void) {
    assert(offset(UINT64_MAX) == UINT64_MAX);
    assert(cycle(0) == 0);
    assert(cycle(1) == 0);
    assert(cycle(64) == 0);
    return 0;
}
"#,
            );
        }
    }
}

#[test]
fn require_a_writable_live_place_with_a_valid_empty_state() {
    for (source, why) in [
        ("fn f() -> usize { let n=8; return take(n); }", "mutable"),
        ("fn f() -> usize { return take(1); }", "binding"),
        ("fn f(s:&mut [u8]) -> usize { let mut v=s[..]; let y=take(v); return 1; }", "borrowed view"),
        ("fn f() -> error with alloc { let mut a=allocate[u8](1)?; let v:Buffer[u32]=take(a); return 0; }", "different type"),
        ("struct V { n:usize } fn f(v:&V) -> usize { let y=take(v); return 1; }", "mutable"),
        ("struct V { s:&[u8] } fn f(v:&mut V) -> usize { let y=take(v); return 1; }", "owning buffers"),
        ("enum V { a, b } fn f(v:&mut V) -> usize { let y=take(v); return 1; }", "zero constructor"),
        ("seal { struct V { n:usize } } fn f(v:&mut V) -> usize { let y=take(v); return 1; }", "zero constructor"),
        ("fn f(b:&mut Buffer[u8]) -> usize { let v=take(b); return 0; }", "Alloc"),
        ("fn f(b:&mut Buffer[u8]) -> usize with alloc { let a=b[..]; let v=take(b); return a.len(); }", "live"),
        ("fn f() -> error with alloc { let mut a=allocate[u8](1)?; let b=move(a); let v=take(a); return 0; }", "moved"),
        ("struct H { n:usize } fn close(h:&mut H)->error{return h.n;} fn open()->(H,error) finally close {return (H{n:1},0);} fn f()->error {using h=open()?;let y=take(h);return 0;}", "affine struct"),
        ("affine struct H { n:usize } fn close(h:&mut H)->error{return h.n;} fn open()->(H,error) finally close {return (H{n:1},0);} fn f()->error {using h=open()?;let y=take(h);return 0;}", "affine record"),
        ("affine struct H { bytes:Buffer[u8] } fn detach(h:&mut H)->(H,error) with alloc {return (take(h),0);}", "affine record"),
    ] {
        match build(source) {
            Ok(_) => panic!("accepted {source}"),
            Err(e) => assert!(e.contains(why), "{source} produced {e}"),
        }
    }
}
