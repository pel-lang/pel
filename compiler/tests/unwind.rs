use pel_compiler::{
    arm64, build,
    ir::{End, Op},
    object::Kind,
};

fn graph(fields: usize) -> String {
    let mut p = String::from("pub fn sample(n:usize)->(usize,error) with alloc {\n");
    for i in 0..fields {
        p.push_str(&format!("    let mut item{i}=allocate[u8]({})?;\n", i + 1));
    }
    for i in 0..fields {
        p.push_str(&format!("    resize(item{i}, n)?;\n    item{i}[0]=1;\n"));
    }
    p.push_str("return (0, 0);}");
    p
}

#[test]
fn failed_operations_share_the_live_suffix() {
    for width in [1, 8, 23, 64, 128] {
        let m = build(&graph(width)).unwrap();
        let g = &m.graphs[0];
        assert_eq!(g.cleanup.len(), width);
        assert_eq!(
            g.blocks.iter().filter(|b| b.unwind.is_some()).count(),
            4 * width + 1
        );
        let mut chain = g
            .blocks
            .iter()
            .find(|b| matches!(b.end, End::Return(..)))
            .unwrap()
            .unwind;
        for i in (1..=width).rev() {
            assert_eq!(chain, Some(i));
            chain = g.cleanup[&i];
        }
        assert_eq!(chain, None);
        let code = arm64::compile(
            &m,
            &arm64::Options {
                hooks: true,
                ..Default::default()
            },
        )
        .unwrap();
        let calls = |name: &str| {
            let f = code.functions.iter().find(|f| f.name == name).unwrap();
            let range = f.offset..f.offset + f.size;
            code.relocations
                .iter()
                .filter(|r| r.kind == Kind::Branch26 && range.contains(&r.offset))
                .map(|r| r.name.as_str())
                .filter(|&to| name != "sample" || to != "pel.resize")
                .collect::<Vec<_>>()
        };
        if width == 1 {
            assert_eq!(calls("sample"), ["pel.release"]);
        } else {
            assert_eq!(calls("sample"), ["pel.dispose.pel.release"]);
            assert_eq!(calls("pel.dispose.pel.release"), ["pel.release"]);
        }
        #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
        if matches!(width, 1 | 128) {
            check_faults(&code, width);
        }
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
fn check_faults(code: &pel_compiler::object::Object, width: usize) {
    use std::{env, fs, process};
    let dir = env::temp_dir().join(format!("pel-unwind-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let driver = dir.join("driver.c");
    let object = dir.join("sample.o");
    let program = dir.join("run");
    fs::write(&object, code.encode(cfg!(target_os = "linux")).unwrap()).unwrap();
    fs::write(
        &driver,
        r#"
#include "host.h"
typedef struct { size_t value, status; } Result;
extern Result sample(size_t);
int main(void) {
    for(size_t fault=0; fault<=2*WIDTH; fault++) {
        reset(fault);
        Result r=sample(WIDTH+1);
        require(!r.value && r.status==(fault ? ENOMEM : 0));
        require(attempts==(fault ? fault : 2*WIDTH));
        size_t made=fault ? fault-1 : 2*WIDTH;
        size_t owners=made<WIDTH ? made : WIDTH;
        require(releases==owners);
        for(size_t i=0; i<owners; i++) {
            size_t initial=owners-i;
            require(release_order[i]==(initial<=made-owners ? WIDTH+1 : initial));
        }
        clean();
    }
    reset(0);
    require(sample(0).status==34 && releases==WIDTH);
    clean();
    return 0;
}
"#,
    )
    .unwrap();
    let built = process::Command::new("cc")
        .args(["-std=c11", "-Itests"])
        .arg(format!("-DWIDTH={width}"))
        .arg(driver)
        .arg(object)
        .arg("-o")
        .arg(&program)
        .status()
        .unwrap();
    assert!(built.success());
    let ran = process::Command::new(program).status().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(ran.success());
}

#[test]
fn scope_controls_leave_inner_owners_locally() {
    let src = "pub fn f(mode:usize)->error with alloc{
        let a=allocate[u8](8)?;
        for i in 0..3{
            let b=allocate[u8](1)?;
            if mode==1 {break;}
            if mode==2 {continue;}
            if mode==3 {fail 9;}
        }
        return 0;}";
    let m = build(src).unwrap();
    let g = &m.graphs[0];
    assert_eq!(g.cleanup.len(), 2);
    let a = g.places.iter().position(|p| p.name == "a").unwrap();
    let b = g.places.iter().position(|p| p.name == "b").unwrap();
    assert_eq!(g.cleanup[&b], Some(a));
    assert_eq!(
        g.blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter(|s| matches!(s.op,Op::Release(p) if p==b))
            .count(),
        3
    );
    assert!(g
        .blocks
        .iter()
        .filter(|b| matches!(b.end, End::Return(..)))
        .all(|b| b.unwind == Some(a)));
}
