pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn code<'a>(image: &'a Object, name: &str) -> &'a [u8] {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    &image.text[f.offset..f.offset + f.size]
}

#[test]
fn wrapping_unit_slices_and_element_loans_use_the_index_check() {
    let module = build(
        r#"
        struct Slot[T] { item: T }

        pub fn direct(a:&[usize],i:usize)->(usize,error) {
            return (a[i],0);
        }
        pub fn single(a:&[usize],i:usize)->(usize,error) {
            let end=i.wrapping_add(1);
            return (a[i..end][0],0);
        }
        pub fn loan(a:&[usize],i:usize)->(usize,error) {
            let slot=Slot[&usize]{item:a[i]};
            return (slot.item,0);
        }
        pub fn trapping(a:&[usize],i:usize)->usize {
            return a[i..i.wrapping_add(1)][0];
        }
        pub fn checked(a:&[usize],i:usize)->(usize,error) {
            return (a[i..i+1].len(),0);
        }
        pub fn wider(a:&[usize],i:usize)->(usize,error) {
            return (a[i..i.wrapping_add(2)].len(),0);
        }
        pub fn joined(a:&[usize],i:usize,j:usize)->(usize,error) {
            let mut end=i.wrapping_add(1);
            if j!=0 { end=j.wrapping_add(1); }
            return (a[i..end].len(),0);
        }
        fn next(cursor:&mut [usize])->usize {
            let i=cursor[0];
            cursor[0]=i.wrapping_add(1);
            return i;
        }
        pub fn stepped(a:&[usize],cursor:&mut [usize])->(usize,error) {
            return (a[next(cursor)..next(cursor).wrapping_add(1)].len(),0);
        }
        pub fn update(a:&mut [usize],cursor:&mut [usize])->error {
            let mut slot=Slot[&mut usize]{item:a[next(cursor)]};
            slot.item=42;
            return 0;
        }
    "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let plain = arm64::compile_without_search(&module, &options).unwrap();
    let selected = arm64::compile(&module, &options).unwrap();
    for name in ["single", "loan"] {
        assert_eq!(code(&selected, name), code(&selected, "direct"), "{name}");
    }
    assert!(code(&selected, "trapping").len() < code(&plain, "trapping").len());
    for image in [selected, plain] {
        support::function(&image, "trapping", true, &[]);
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct { W value, error; } Reply;
Reply single(W*,W,W), loan(W*,W,W), checked(W*,W,W), wider(W*,W,W), joined(W*,W,W,W);
Reply stepped(W*,W,W*,W);
W trapping(W*,W,W), update(W*,W,W*,W);
static void expect(Reply got, W value, W error) {
    assert(got.value==value && got.error==error);
}
int main(void) {
    W data[]={7,11,19}, indices[]={0,1,2,3,4,UINT64_MAX-1,UINT64_MAX};
    W count=sizeof indices/sizeof *indices;
    for(W n=0;n<=3;n++) for(W k=0;k<count;k++) {
        W i=indices[k], error=i<n?0:34, value=i<n?data[i]:0;
        expect(single(data,n,i),value,error);
        expect(loan(data,n,i),value,error);
        if(i<n) assert(trapping(data,n,i)==value);
        expect(checked(data,n,i),i<n,i==UINT64_MAX?75:error);
        int two=i<n && n-i>=2;
        expect(wider(data,n,i),two?2:0,two?0:34);
        for(W m=0;m<count;m++) {
            W j=indices[m], end=(j?j:i)+1;
            int valid=i<=end && end<=n;
            expect(joined(data,n,i,j),valid?end-i:0,valid?0:34);
        }
        W out[]={7,11,19}, cursor=i;
        expect(stepped(data,n,&cursor,1),two?2:0,two?0:34);
        assert(cursor==i+2);
        cursor=i;
        assert(update(out,n,&cursor,1)==error && cursor==i+1);
        for(W p=0;p<3;p++) assert(out[p]==(p==i && i<n?42:data[p]));
    }
    signal(SIGTRAP,trapped);
    trapping(data,3,UINT64_MAX);
    return 1;
}
"#,
        );
    }
}
