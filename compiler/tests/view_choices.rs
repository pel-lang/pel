pub mod support;
use pel_compiler::{arm64, build};

const CHOICES: &str = include_str!("view_choices.pel");

fn reject(text: &str, why: &str) {
    let error = build(&format!("{CHOICES}{text}")).expect_err(text);
    assert!(error.contains(why), "{error}\n{text}");
}

#[test]
fn each_returned_field_keeps_its_own_set_of_sources() {
    let check = |body: &str| format!("fn run(x:&mut[u8],y:&mut[u8],z:&mut[u8])->usize{{{body}}}");
    for (select, live) in [
        ("let m=Metadata{name:y,kind:x};let v=label(m,z);", "yz"),
        ("let p=pair(x,y,z);let v=p.first[..];", "xyz"),
        ("let p=pair(x,y,z);let v=p.second[..];", "yz"),
        ("let v=longer(longer(z,x),y);", "xyz"),
        ("let v=longer(x,x);", "x"),
    ] {
        for source in ['x', 'y', 'z'] {
            let trial = check(&format!("{select}{source}[0]=3;return v.len();"));
            if live.contains(source) {
                reject(&trial, "conflicts");
            } else {
                build(&format!("{CHOICES}{trial}")).unwrap();
            }
        }
    }
    let ok = check("let p=pair(x,y,z);let n=p.first.len();x[0]=1;return n+p.second.len();");
    build(&format!("{CHOICES}{ok}")).unwrap();
}

#[test]
fn a_live_choice_also_conflicts_during_argument_evaluation() {
    let functions = "
        fn set(x:&mut[u8])->usize{x[0]=0;return 1;}
        fn use_view(v:&[u8],n:usize)->usize{return v[0]+n;}
        fn copy(x:&mut[u8],y:&[u8])->usize{x[0]=y[0];return x[0];}
        fn test(x:&mut[u8],y:&mut[u8])->usize{";
    for source in ["x", "y"] {
        reject(
            &format!("{functions}return use_view(longer(x,y),set({source}));}}"),
            "live view",
        );
        reject(
            &format!("{functions}return copy({source},longer(x,y));}}"),
            "conflicting arguments",
        );
        reject(&format!("{functions}let v=longer(x,y);for i in 0..2{{let k=v[i];{source}[i]=0;}}return 0;}}"),"live view");
    }
    for i in [0, 1, 4, 5, 6] {
        let changed = CHOICES.replace("x[2]=9", &format!("x[{i}]=9"));
        assert!(build(&changed).unwrap_err().contains("conflicts"));
    }
}

#[test]
fn storage_cannot_escape_or_move_through_a_choice() {
    reject(
        "fn escape(x:&[u8])->&[u8]{
        let mut y=local_array[u8](5);return longer(x,longer(y,x));}",
        "escapes local",
    );
    reject(
        "fn escape(x:&[u8],y:Buffer[u8])->&[u8] with alloc{return longer(y,x);}",
        "escapes local",
    );
    for owner in ["a", "b"] {
        for (change, why) in [
            (format!("drop({owner});"), "moved or released"),
            (format!("let other=move({owner});"), "moved or released"),
            (format!("let other=take({owner});"), "live view"),
            (format!("resize({owner},0)?;"), "live view"),
        ] {
            reject(
                &format!(
                    "fn run()->(usize,error) with alloc{{
                let mut a=allocate[u8](8)?;
                let mut b=allocate[u8](8)?;
                let v=longer(a,b);
                {change}
                return (v.len(),0);
            }}"
                ),
                why,
            );
        }
    }
}

#[test]
fn returned_views_choose_each_possible_input() {
    let module = build(CHOICES).unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Mixed, arm64::Abi::Indirect] {
        let opts = arm64::Options {
            abi,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for image in [
            arm64::compile(&module, &opts).unwrap(),
            arm64::compile_without_search(&module, &opts).unwrap(),
        ] {
            support::run(
                &image,
                r#"
#include <assert.h>
extern W inspect(const uint8_t *,W,const uint8_t *,W,const uint8_t *,W);
extern W change(uint8_t *,W,W);
static W score(const uint8_t *p,W n) {
    W total=n;
    for (W i=0;i<n;i++) total+=p[i];
    return total;
}
int main(void) {
    const uint8_t a[]={1,2,3,4,5,6,7,8}, b[]={180,1,4,9,16,25,36,49};
    const uint8_t *choices[]={a,b,b+1};
    for (W q=0;q<3;q++) for (W i=0;i<=8;i++) for (W j=0;j<=8;j++) for (W k=0;k<=7;k++) {
        const uint8_t *c=choices[q];
        W n=j ? j : k;
        W first=i>=n ? score(a,i) : score(j ? b : c,n);
        W second=j>=k ? score(b,j) : score(c,k);
        assert(inspect(a,i,b,j,c,k)==4096*first+second);
    }
    for (W n=0;n<=3;n++) {
        uint8_t x[]={4,8,1,0,128,10,25};
        W expected=n<=2 ? score(x,2) : score(x+4,n);
        assert(change(x,7,n)==expected);
        assert(x[0]==11 && x[1]==8 && x[2]==9 && !x[3] && x[4]==12 && x[5]==10 && x[6]==25);
    }
    return 0;
}
"#,
            );
        }
    }
}
