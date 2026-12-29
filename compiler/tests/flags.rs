pub mod support;

use pel_compiler::{arm64, build, contracts};

#[test]
fn boolean_storage_is_byte_addressed_and_distinct_from_u8() {
    let module = build(r#"
        struct Flags { lo: u8, first: bool, other: bool, id: u32 }
        struct Row { flags: Flags, tag: bool, count: u16 }
        fn flip(f:&mut Flags) -> error {
            f.first = !f.first;
            f.other = !f.other;
            return 0;
        }
        fn copy[T](a:&[T], b:&mut [T]) -> error {
            for i in 0..a.len() { b[i]=a[i]; }
            return 0;
        }
        pub fn update(rows:&mut [Row], a:&[bool], b:&mut [bool], src:&[u8], dst:&mut [u8]) -> error {
            copy(a,b)?;
            copy(src,dst)?;
            for i in 0..rows.len() {
                flip(rows[i].flags)?;
                let mut item = rows[i];
                item.tag = !item.tag;
                rows[i] = item;
            }
            return 0;
        }
        pub fn defaults(n:usize) -> error with alloc {
            let mut rows = allocate[Row](n)?;
            let mut sets = allocate[Buffer[bool]](1)?;
            let mut bytes = allocate[Buffer[u8]](1)?;
            resize(sets[0], n)?;
            resize(bytes[0], n)?;
            for i in 0..n {
                if sets[0][i] || bytes[0][i] != 0 || rows[i].tag || rows[i].flags.first { return 1; }
                rows[i].flags.other = true;
                sets[0][i] = rows[i].flags.other;
                let row = take(rows[i]);
                if !row.flags.other || rows[i].flags.other || !take(sets[0][i]) || sets[0][i] { return 2; }
            }
            return 0;
        }
    "#).unwrap();
    let row = module.memory.layout("Row").unwrap();
    assert_eq!((row.stride, row.align), (12, 4));
    let flags = row.field("flags").unwrap().1;
    assert_eq!(flags.field("first").unwrap().0, 1);
    assert_eq!(flags.field("other").unwrap().0, 2);
    assert_eq!(flags.field("id").unwrap().0, 4);
    assert_eq!(row.field("tag").unwrap().0, 8);
    assert_eq!(row.field("count").unwrap().0, 10);
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect, arm64::Abi::Mixed] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                abi,
                ranges: true,
                linux: cfg!(target_os = "linux"),
                ..Default::default()
            },
        )
        .unwrap();
        support::run(
            &image,
            r#"
#include <string.h>
typedef struct { uint8_t lo, first, other; uint32_t id; } Flags;
typedef struct { Flags flags; uint8_t tag; uint16_t count; } Row;
W update(Row*,W,const uint8_t*,W,uint8_t*,W,const uint8_t*,W,uint8_t*,W);
W defaults(W);
int main(void) {
    Row rows[256],want[256];
    uint8_t in[256],a[258],b[258];
    memset(rows,0xa5,sizeof rows);
    memset(a,42,sizeof a);
    memset(b,24,sizeof b);
    for (W i=0;i<256;i++) {
        in[i]=i;
        rows[i].flags.first=i;
        rows[i].flags.other=255-i;
        rows[i].tag=i%4;
    }
    memcpy(want,rows,sizeof rows);
    if (sizeof(Row)!=12 || update(rows,256,in,256,a+1,256,in,256,b+1,256)) return 1;
    for (W i=0;i<256;i++) {
        if (a[i+1]!=(i!=0) || b[i+1]!=i) return 2;
        want[i].flags.first=!want[i].flags.first;
        want[i].flags.other=!want[i].flags.other;
        want[i].tag=!want[i].tag;
    }
    if (a[0]!=42 || a[257]!=42 || b[0]!=24 || b[257]!=24) return 3;
    if (memcmp(rows,want,sizeof rows)) return 4;
    return defaults(0) || defaults(513);
}
"#,
        );
    }
}

#[test]
fn boolean_views_are_not_numeric_claims() {
    let module = build(
        "pub fn invert(x:&[bool])->bool requires x.len()>0 ensures result != x[0] {return !x[0];}",
    )
    .unwrap();
    assert!(contracts::page(&module.graphs[module.find("invert").unwrap()], 0).is_err());
    for source in [
        "fn wrong(b: &mut [bool])->error {b[0]=1;return 0;}",
        "fn wrong(b:&[bool])->usize{return b[0]+1;}",
        "fn wrong(b:&[bool])->usize{return b[0: le u8];}",
        "fn wrong(b:&[u8])->bool{return b[0: le bool];}",
        "fn wrong(b:&[bool])->bool requires b[0] == 1 {return b[0];}",
    ] {
        assert!(build(source).is_err(), "{source}");
    }
}
