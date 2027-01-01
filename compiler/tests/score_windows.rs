pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn windows(image: &Object, name: &str) -> Vec<(usize, usize)> {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    let words = image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|v| u32::from_le_bytes(*v))
        .collect::<Vec<_>>();
    let mut sections = vec![(0, 0)];
    for (pc, &word) in words.iter().enumerate() {
        if word >> 26 == 0b100101 {
            sections.push((0, 0));
        } else if word & 0xffff_fc1f == 0x4e08_0c1c {
            sections.last_mut().unwrap().0 += 1;
        } else if word & 0xffe0_ffe0 == 0x4e00_6380 {
            sections.last_mut().unwrap().1 += 1;
            let end = pc
                + words[pc..]
                    .iter()
                    .position(|w| w >> 26 == 0b000101)
                    .unwrap();
            let start = end
                .checked_add_signed(((words[end] << 6) as i32 >> 6) as isize)
                .unwrap();
            assert!(start <= pc);
            assert!(!words[start..end].iter().any(|w| {
                matches!(w & 0xffff_fc1c, 0x4e08_0c1c | 0x4e08_1c1c)
                    || w & 0xfff8_fc1c == 0x4f00_e41c
            }));
        }
    }
    sections
}

#[test]
fn inlined_windows_share_their_rows_until_the_next_call() {
    let module = build(
        r#"
fn scale(p:&[u8],lo:usize,hi:usize,start:usize)->(usize,error) {
    let mut n=start;
    for i in lo..hi {
        let x=p[i];
        if x==68 || x==73 || x==86 || x==93 || x==123 { n=n+149; }
        else if x>=67 && x<=127 { n=n+2; }
        else if x==255 { n=n+11; }
    }
    return (n,0);
}
pub fn rotate(p:&[u8])->usize {
    let mut n=0;
    for i in 0..p.len() {
        let x=p[i];
        if x==1 || x==3 || x==22 || x==43 || x==54 { n=n+7; }
        else if x<61 { n=n+19; }
    }
    return n;
}
pub fn combined(p:&[u8],mid:usize,hi:usize,start:usize)->(usize,error) {
    let first=scale(p,0,mid,start)?;
    let bias=rotate(p);
    let last=scale(p,mid,hi,first)?;
    return (last^bias,0);
}
"#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let fast = arm64::compile(&module, &options).unwrap();
    let ordinary = arm64::compile_without_search(&module, &options).unwrap();
    assert_eq!(windows(&fast, "rotate"), [(1, 5)]);
    assert_eq!(windows(&fast, "combined"), [(1, 5), (1, 5)]);
    assert_eq!(windows(&ordinary, "rotate"), [(0, 0)]);
    assert_eq!(windows(&ordinary, "combined"), [(0, 0), (0, 0)]);
    for image in [fast, ordinary] {
        support::run(
            &image,
            r#"
typedef struct { W value, error; } Reply;
Reply combined(const uint8_t *, W, W, W, W);
int main(void) {
    uint8_t bytes[816];
    for (W i=0;i<816;i++) bytes[i]=(uint8_t)(i*73+17);
    W sizes[]={0,1,15,16,17,31,32,47,48,63,64,65,79,80,95,127,128,129,199,256,321,512,783};
    W starts[]={0,37,UINT64_MAX,UINT64_MAX-149,UINT64_MAX-65536};
    W good=0, bounds=0, overflow=0;
    for (W pos=0;pos<16;pos++) for (W k=0;k<sizeof sizes/sizeof *sizes;k++) {
        const uint8_t *p=bytes+pos;
        W size=sizes[k], bias=0;
        for (W i=0;i<size;i++) {
            W x=p[i];
            bias+=(x==1 || x==3 || x==22 || x==43 || x==54)?7:x<61?19:0;
        }
        W cuts[]={0,1,15,16,63,64,80,129,size/2,size,size+1};
        for (W j=0;j<sizeof cuts/sizeof *cuts;j++) for (W s=0;s<sizeof starts/sizeof *starts;s++)
        for (W hi=size;hi<=size+1;hi++) {
            W mid=cuts[j], limit=mid>hi?mid:hi, n=starts[s], err=0;
            for (W i=0;i<limit;i++) {
                if (i>=size) { err=34; break; }
                W x=p[i];
                W d=(x==68 || x==73 || x==86 || x==93 || x==123)?149:x>=67 && x<=127?2:x==255?11:0;
                if (n>UINT64_MAX-d) { err=75; break; }
                n+=d;
            }
            Reply r=combined(p,size,mid,hi,starts[s]);
            if (r.error!=err || r.value!=(err?0:(n^bias))) return 1;
            good+=!err;
            bounds+=err==34;
            overflow+=err==75;
        }
    }
    return good && bounds && overflow ? 0 : 2;
}
"#,
        );
    }
}
