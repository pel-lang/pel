mod support;

use pel_compiler::{arm64, build};

const HEADER: &str = "
pub fn offset(data:&[u8])->(usize,error)
    ensures error == 0 ==> result + 2 <= data.len()
{
    if data.len()<10 {fail 34;}
    if data[0]==1 {return (4,0);}
    if data[0]==2 {return (8,0);}
    fail 22;
}

pub fn extent(data:&[u8])->(usize,error) {
    let pos=offset(data)?;
    return (data[pos:le u16],0);
}";

fn options() -> arm64::Options<'static> {
    arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    }
}

#[test]
fn a_conditional_postcondition_must_follow_from_every_possible_success() {
    let options = options();
    let unannotated = HEADER.replace("ensures error == 0 ==> result + 2 <= data.len()", "");
    let mut cache = arm64::Cache::default();
    let mut sizes = vec![];
    let mut originals = vec![];
    let mut writes = vec![];
    for (text, index) in [
        (HEADER.to_owned(), 8),
        (unannotated, 8),
        (HEADER.replace("(8,0)", "(9,0)"), 9),
    ] {
        let text = format!(
            "{text}
        pub fn decode(data:&[u8], out:&mut[u16])->error {{
            let pos=offset(data)?;
            out[0]=data[pos:le u16];
            return 0;
        }}"
        );
        let program = build(&text).unwrap();
        let plain = arm64::compile_without_search(&program, &options).unwrap();
        let fast = arm64::compile(&program, &options).unwrap();
        support::function(&fast, "offset", false, &[]);
        sizes.push(
            fast.functions
                .iter()
                .find(|f| f.name == "extent")
                .unwrap()
                .size,
        );
        writes.push(
            fast.functions
                .iter()
                .find(|f| f.name == "decode")
                .unwrap()
                .size,
        );
        originals.push(plain.text.clone());
        for (search, image) in [(true, fast), (false, plain)] {
            let reply = if search {
                cache.emit(&program, &options)
            } else {
                cache.emit_without_search(&program, &options)
            }
            .unwrap();
            assert_eq!(reply.object, image.encode(options.linux).unwrap());
            support::run(
                &image,
                &r#"
typedef struct {W value,status;} Pair;
extern Pair extent(const unsigned char *, W);
extern W decode(const unsigned char *, W, unsigned short *, W);
int main(void) {
    unsigned char b[13]={0,0,0,0,29,7,0,0,47,9,33,0,0};
    for(W n=0;n<=12;n++) for(W tag=0;tag<4;tag++) {
        b[0]=tag;
        W pos=tag==1?4:INDEX;
        W status=n<10?34:(tag!=1 && tag!=2)?22:pos+2>n?34:0;
        W value=status?0:b[pos]+256*b[pos+1];
        Pair r=extent(b,n);
        if(r.value!=value || r.status!=status) return 1;
        unsigned short out=65535;
        if(decode(b,n,&out,1)!=status || out!=(status?65535:value)) return 2;
    }
    return 0;
}
"#
                .replace("INDEX", &index.to_string()),
            );
        }
    }
    assert_eq!(originals[0], originals[1]);
    assert!(sizes[0] <= sizes[1] && sizes[0] < sizes[2], "{sizes:?}");
    assert!(writes[0] < writes[1] && writes[0] < writes[2], "{writes:?}");
}

#[test]
fn a_checked_window_only_survives_a_successful_call_on_the_original_arguments() {
    let s = "
    pub fn check_window(a:&[u8],p:usize)->error {
        if p>a.len() || a.len()-p<5 {fail 22;}
        return 0;
    }
    pub fn inspect(a:&[u8],b:&[u8],p:usize)->(usize,error) {
        check_window(a,p)?;
        let key=a[p+1:le u32];
        return (key+b[p+1],0);
    }
    pub fn maybe(a:&[u8],code:usize)->error {
        if a.len()>=2 {return 0;}
        return code;
    }
    pub fn variable(a:&[u8],code:usize)->(usize,error) {
        maybe(a,code)?;
        return (a[1],0);
    }
    pub fn recover(a:&[u8])->(usize,error) {
        match try check_window(a,0) {
            ok {return (a[4],0);}
            error(e) {return (a[2],0);}
        }
    }";
    let m = build(s).unwrap();
    let o = options();
    for image in [
        arm64::compile(&m, &o).unwrap(),
        arm64::compile_without_search(&m, &o).unwrap(),
    ] {
        support::run(
            &image,
            r#"
typedef struct {W value,status;} Pair;
extern Pair inspect(const unsigned char *, W, const unsigned char *, W, W);
extern Pair variable(const unsigned char *, W, W);
extern Pair recover(const unsigned char *, W);
int main(void) {
    unsigned char a[9]={0,1,2,3,4,5,6,7,8}, b[9]={0,17,18,19,20,21,22,23,24};
    W places[]={0,1,2,4,5,8,9,UINT64_MAX};
    for(W n=0;n<=9;n++) {
        for(W m=0;m<=9;m++) for(W j=0;j<sizeof places/sizeof places[0];j++){
            W p=places[j];
            W status=p>n || n-p<5?22:p+1>=m?34:0;
            W value=status?0:b[p+1]+a[p+1]+256*a[p+2]+65536*a[p+3]+16777216*a[p+4];
            Pair r=inspect(a,n,b,m,p);
            if(r.value!=value || r.status!=status) return 1;
        }
        for(W err=0;err<2;err++) {
            Pair r=variable(a,n,err);
            if(r.value!=(n<2?0:1) || r.status!=(n>=2?0:err?err:34)) return 2;
        }
        Pair r=recover(a,n);
        if(r.value!=(n<3?0:n<5?2:4) || r.status!=(n<3?34:0)) return 3;
    }
    return 0;
}
"#,
        );
    }
}
