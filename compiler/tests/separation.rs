use pel_compiler::{
    build,
    workspace::{Generator, Settings, Workspace},
};

const PARTS: &str = include_str!("../programs/parts.pel");
const SORT: &str = include_str!("../programs/arrange.pel");
const DIR: &str = include_str!("../programs/directory.pel");
const USE: &str = "fn apply(x:&mut [u8],y:&mut [u8])->error{ x[0]=41; y[0]=17; return 0; }
fn read_write(x:&[u8],y:&mut [u8])->error{ y[0]=x[0]; return 0; }
fn lend(x:&mut [u8])->&mut [u8]{return x;}";

fn body(stmt: &str) -> String {
    format!(
        "{PARTS}{USE} pub fn subject(values:&mut[u8],i:usize,j:usize)->error{{{stmt} return 0;}}"
    )
}

fn reject(source: &str, phrase: &str) {
    let why = build(source).expect_err(source);
    assert!(
        why.contains(phrase),
        "expected {phrase}, got {why} for {source}"
    );
}

#[test]
fn grants_follow_ranges_and_projections() {
    build(&format!("{PARTS}{DIR}{SORT}")).unwrap();
    for example in [
        "apply(values[..i],values[i..])?;",
        "apply(values[i..],values[..i])?;",
        "apply(values[0..2],values[3..5])?;",
        "apply(values[i..i],values[j..])?;",
        "let mut a=values[..i]; let mut b=values[i..]; apply(a,b)?;",
        "let a=lend(values[..i]); let b=lend(values[i..]); apply(a,b)?;",
        "let a=cut[u8](values[..i],2)?;let b=cut[u8](values[i..],3)?;apply(a.second,b.first)?;",
        "let p=cut[u8](values,i)?;let q=cut[u8](p.first,j)?;apply(q.first,q.second)?;apply(p.second,q.second)?;",
        "let p=cut[u8](values,i)?;let a=p.first;read_write(a,p.second)?;",
        "let a=values[..i]; values[i]=a[0];",
        "let p=cut[u8](values,i)?;apply(p.first,p.second)?;values[0]=99;",
        "let p=cut[u8](values,i)?;for index in 0..j {apply(p.first,p.second)?;}",
    ]{
        build(&body(example)).unwrap_or_else(|e|panic!("{e} for {example}"));
    }
}

#[test]
fn overlapping_access_still_fails() {
    for stmt in [
        "apply(values[..i],values[j..])?;",
        "read_write(values[..i],values[j..])?;",
        "apply(values[..i+1],values[i..])?;",
        "apply(values[3..5],values[4..7])?;",
        "apply(values[1..][..i],values[i..])?;",
        "apply(values[..i],values[..i])?;",
        "let mut k=i; let mut a=values[..k]; k=0; let mut b=values[k..];apply(a,b)?;",
        "let p=cut[u8](values,i)?;apply(p.first,p.first)?;",
        "let p=cut[u8](values,i)?;let q=cut[u8](p.first,1)?;apply(p.first,q.second)?;",
        "let p=cut[u8](values,i)?;values[0]=0;apply(p.second,p.first)?;",
        "let p=cut[u8](values,i)?;let q=cut[u8](values,j)?;apply(p.first,q.first)?;",
        "let mut a=values[1..];let mut b=values[2..];apply(a[..i],b[i..])?;",
        "let p=cut[u8](values,i)?; let a=p.second; p.second[0]=0; read_write(a,p.first)?;",
        "let a=lend(values[..i]); let b=lend(values[j..]); apply(a,b)?;",
    ] {
        reject(&body(stmt), "conflict")
    }
    for operation in ["resize(buf,32)?;", "let other=move(buf);", "drop(buf);"] {
        let source=format!("{PARTS}{USE} pub fn stale()->error with alloc{{let mut buf=allocate[u8](12)?;let p=cut[u8](buf,8)?; {operation}apply(p.first,p.second)?; return 0;}}");
        reject(
            &source,
            if operation.starts_with("resize") {
                "conflict"
            } else {
                "moved or released"
            },
        );
    }
    reject(&format!("{PARTS}fn leak()->(Pieces[u8],error) with alloc{{let mut tmp=allocate[u8](3)?;return (cut[u8](tmp,2)?,0);}}"),"escapes local");
    reject(
        &format!("{PARTS}fn cycle(v:&mut[u8])->(Pieces[u8],error){{return (cycle(v)?,0);}}"),
        "finite return loan",
    );
}

#[test]
fn a_result_can_only_export_pairwise_disjoint_writes() {
    let normal = "return (Pieces[T] { first: values[..at], second: values[at..] }, 0);";
    let reverse = "return (Pieces[T] { second: values[..at], first: values[at..] }, 0);";
    let flipped = PARTS.replace(normal, &format!("if at==2 {{{reverse}}} {normal}"));
    assert_ne!(flipped, PARTS);
    build(&format!("{flipped}{SORT}")).unwrap();
    for bad in ["values[..at]", "values[0..]", "values[at-1..]"] {
        let wrong = reverse.replace("values[at..]", bad);
        reject(
            &format!("{}{}", flipped.replace(reverse, &wrong), SORT),
            "conflict",
        );
    }
}

#[test]
fn an_edited_result_loses_its_old_separation_rights() {
    let mut world = Workspace::default();
    let mut gen = Generator::default();
    world.set(0, "lib", PARTS).unwrap();
    world.set(1, "main", &format!("use lib;\n{SORT}")).unwrap();
    let config = Settings {
        width: 1,
        ranges: true,
        ..Default::default()
    };
    let start = gen
        .generate(&mut world, "main", "arrange", config, 0)
        .unwrap();
    let at = PARTS.find("values[at..]").unwrap();
    let stop = at + "values[at..]".len();
    world.edit(2, "lib", at..stop, "values[..at]").unwrap();
    assert!(gen
        .generate(&mut world, "main", "arrange", config, start.generation)
        .unwrap_err()
        .contains("conflict"));
    world.edit(3, "lib", at..stop, "values[at..]").unwrap();
    let repaired = gen
        .generate(&mut world, "main", "arrange", config, start.generation)
        .unwrap();
    assert!(!repaired.reset);
    assert_eq!(repaired.update.changed.len(), 1);
    for (index, chunk) in repaired.chunks {
        assert_eq!(start.chunks[index].1, chunk);
    }
}

#[test]
fn every_admitted_pair_is_disjoint_on_the_finite_model() {
    let words = ["0", "1", "3", "i", "j", "values.len()"];
    let mut saw = 0;
    let mut blocked = 0;
    for (a, lo) in words.iter().enumerate() {
        for (b, hi) in words.iter().enumerate() {
            for (c, start) in words.iter().enumerate() {
                for (d, stop) in words.iter().enumerate() {
                    let slices = format!("values[{lo}..{hi}],values[{start}..{stop}]");
                    let text = body(&format!("apply({slices})?;"));
                    if let Err(err) = build(&text) {
                        assert!(err.contains("conflict"), "{err}");
                        blocked += 1;
                        continue;
                    }
                    saw += 1;
                    for len in 0..=5 {
                        for i in 0..=6 {
                            for j in 0..=6 {
                                let ns = [0, 1, 3, i, j, len];
                                let (l, h, r, e) = (ns[a], ns[b], ns[c], ns[d]);
                                if l < h && h <= len && r < e && e <= len {
                                    assert!(h <= r || e <= l, "{slices} on {ns:?}");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(saw > 100 && blocked > 100);
}

#[test]
fn projected_fields_and_ranges_keep_their_coordinates() {
    let access = |a: &str, b: &str| {
        format!(
            "
        struct Leaf {{ count: usize, value: usize }}
        struct Row {{ left: Leaf, right: Leaf }}
        fn pair(x: &mut Leaf, y: &mut Leaf) -> error {{
            x.value = 1;
            y.value = 2;
            return 0;
        }}
        fn visit(data: &mut [Row], i: usize, j: usize) -> error {{
            return pair({a},{b});
        }}"
        )
    };
    for (x, y) in [
        ("data[i].left", "data[j].right"),
        ("data[2..][1].left", "data[..4][3].right"),
        ("data[1..][0].left", "data[..4][3].left"),
        ("data[i..][j].right", "data[j..][i].left"),
    ] {
        build(&access(x, y)).unwrap();
    }
    for (x, y) in [
        ("data[i].left", "data[j].left"),
        ("data[2..][1].left", "data[..4][3].left"),
        ("data[1..][0].right", "data[1].right"),
        ("data[i..][j].right", "data[j..][i].right"),
    ] {
        reject(&access(x, y), "conflict");
    }

    for stmt in [
        "apply(values[1..][0..3], values[2..][2..4])?;",
        "apply(values[2..][1..2], values[1..][0..2])?;",
        "let mut a=values[2..];apply(a[1..3], values[1..3])?;",
        "let words=le_view[u32](values[..12])?;let a=words[1..2];values[8]=2;let x=a[0];",
        "let words=le_view[u16](values[2..10])?;let a=words[2..3];values[5]=2;let x=a[0];",
        "let a=values[2..][4..5];values[1..][1: le u32]=1;let x=a[0];",
    ] {
        build(&body(stmt)).unwrap_or_else(|e| panic!("{e} for {stmt}"));
    }
    for stmt in [
        "apply(values[1..][0..3], values[2..][1..4])?;",
        "apply(values[2..][1..2], values[1..][0..3])?;",
        "let mut a=values[2..];apply(a[1..3],values[2..4])?;",
        "let a=values[2..][3..4];values[1..][1: le u32]=1;let x=a[0];",
        "let words=le_view[u32](values[..12])?;let a=words[1..2];values[7]=2;let x=a[0];",
        "let words=le_view[u16](values[2..10])?;let a=words[2..3];values[6]=2;let x=a[0];",
        "let words=le_view[u32](values)?;values[5]=2;let x=words[1];",
        "let mut at=2;let mut a=values[0..][..at];at=1;apply(a,values[at..])?;",
        "let mut a=lend(values[2..]);apply(a[..1],values[2..3])?;",
        "apply(values[18446744073709551615..][2..4],values[i..])?;",
    ] {
        reject(&body(stmt), "conflict");
    }
}
