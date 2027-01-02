use pel_compiler::build;

const TYPES: &str = "
enum Maybe[T] { none,some(T) }
struct Row { size:usize, bytes:Buffer[u8] }
";

fn valid(text: &str) {
    build(&format!("{TYPES}{text}")).unwrap_or_else(|e| panic!("{e}\n{text}"));
}
fn reject(text: &str, why: &str) {
    let error = build(&format!("{TYPES}{text}")).expect_err(text);
    assert!(error.contains(why), "expected {why}, got {error}\n{text}");
}

#[test]
fn loans_survive_calls_and_failures() {
    build(include_str!("element_loans.pel")).unwrap();
    valid(
        "
        enum Entry[T] { empty, present(&T) }
        fn first[T](a:&[T])->Entry[T] {
            if a.len()==0 { return Entry[T]::empty; }
            return Entry[T]::present(a[0]);
        }
        fn test(a:&[usize])->usize {
            match first(a) { empty {return 0;} present(n) {return n;} }
        }
        fn forward(x:Maybe[&mut usize])->Maybe[&mut usize] { return move(x); }
    ",
    );
    reject(
        "fn f()->(Maybe[&usize],error) with alloc {
        let a=allocate[usize](3)?;
        return (Maybe[&usize]::some(a[1]),0);
    }",
        "escapes local",
    );
    reject(
        "zero enum Loan { absent,present(&usize) } fn f(x:&[Loan])->usize{return x.len();}",
        "stored records",
    );
}

#[test]
fn propagation_preserves_the_permission_and_origin_of_a_loan() {
    let types = "enum Result[T,E]{ok(T),error(E)}
        fn at(a:&mut [usize])->Result[&mut usize,usize]{
            if a.len()==0 { fail 1; }
            return Result[&mut usize,usize]::ok(a[0]);
        }";
    for conflict in ["a[0]=2;", "match try resize(a,4){ok{}error(e){fail e;}}"] {
        let text = format!(
            "{types}
            fn f(a:&mut Buffer[usize])->Result[usize,usize] with alloc {{
                let mut item=at(a)?;
                {conflict}
                item=3;
                return Result[usize,usize]::ok(item);
            }}"
        );
        reject(&text, "conflicts");
    }
    reject(
        &format!(
            "{types}
        fn f(a:&mut [usize])->Result[usize,usize] {{
            let item=at(a)?; item=3; return Result[usize,usize]::ok(item);
        }}"
        ),
        "mutable place",
    );
    reject(
        "enum A{ok(bool),error(&usize)}
        enum B{ok(bool),error(&mut usize)}
        fn f(a:&[usize])->A{fail a[0];}
        fn g(a:&[usize])->B{let b=f(a)?;return B::ok(b);}",
        "cannot propagate",
    );
    reject(
        "enum A{ok(bool),error(&usize)}
        fn f(a:&[usize])->A{fail a[0];}
        fn g()->A with alloc {
            match try allocate[usize](1) {
                ok(a) {let v=f(a)?;return A::ok(v);}
                error(_) {return A::ok(false);}
            }
        }",
        "escapes local",
    );
}

#[test]
fn variants_need_a_matching_stored_element() {
    for value in ["1", "a", "a[..]", "a[0: le u8]"] {
        reject(
            &format!("fn f(a:&[u8])->Maybe[&u8]{{return Maybe[&u8]::some({value});}}"),
            "indexed element",
        );
    }
    reject(
        "fn f(a:&[usize])->Maybe[&u8]{return Maybe[&u8]::some(a[0]);}",
        "expected u8, found usize",
    );
    reject(
        "fn f(a:&[u8])->Maybe[&mut u8]{return Maybe[&mut u8]::some(a[0]);}",
        "needs a mutable element",
    );
    reject(
        "fn f(m:Maybe[&usize])->error{match m{none{}some(mut x){x=1;}}return 0;}",
        "immutable binding",
    );
    reject(
        "fn f(m:Maybe[&mut usize])->error{match &m{none{}some(mut x){x=1;}}return 0;}",
        "shared match",
    );
    reject(
        "fn f(m:Maybe[&mut usize])->error{match m{none{}some(x){x=1;}}return 0;}",
        "mutable place",
    );
}

#[test]
fn rewrapped_elements_keep_their_permissions_and_origin() {
    let pick = "
        fn pick(a:&mut [usize])->Maybe[&mut usize]{
            return Maybe[&mut usize]::some(a[0]);
        }";
    for before in [
        "let some(v)=pick(a) else{return Maybe[&mut usize]::none;};",
        "let h=pick(a); let some(v)=&h else{return Maybe[&mut usize]::none;};",
    ] {
        reject(
            &format!(
                "{pick} fn f(a:&mut [usize])->Maybe[&mut usize]{{
                {before} return Maybe[&mut usize]::some(v);
            }}"
            ),
            "mutable element",
        );
    }
    for local in ["1", "a[0]", "a[..]"] {
        reject(
            &format!(
                "fn f(a:&[usize])->Maybe[&usize]{{
                let n={local}; return Maybe[&usize]::some(n);
            }}"
            ),
            "indexed element",
        );
    }
    reject(
        "fn f(a:Maybe[&Row])->Maybe[&usize]{
        let some(row)=a else{return Maybe[&usize]::none;};
        return Maybe[&usize]::some(row.size);
    }",
        "indexed element",
    );
    reject(
        &format!(
            "{pick} fn f()->(Maybe[&mut usize],error) with alloc {{
        let mut a=allocate[usize](1)?;
        let some(mut v)=pick(a) else{{return (Maybe[&mut usize]::none,0);}};
        return (Maybe[&mut usize]::some(v),0);
    }}"
        ),
        "escapes local",
    );
    reject(
        "enum R[T] {ok(T),error(usize)}
        fn slice(a:&[usize])->R[&[usize]]{return R[&[usize]]::ok(a);}
        fn f(a:&[usize])->R[&usize]{return R[&usize]::ok(slice(a)?);}",
        "indexed element",
    );
    reject(
        &format!(
            "{pick} fn f(a:&mut [usize])->error {{
        let h=pick(a);
        let some(v)=&h else{{return 1;}};
        let remember=Maybe[&usize]::some(v);
        let some(mut w)=h else{{return 2;}};
        w=12;
        let some(old)=remember else{{return 3;}};
        return old;
    }}"
        ),
        "conflicts",
    );
    for interference in ["v=12;", "a[0]=3;", "let t=v;", "resize(a,0)?;"] {
        reject(
            &format!(
                "{pick} fn f(a:&mut Buffer[usize])->error with alloc {{
            let some(mut v)=pick(a) else{{return 1;}};
            let m=Maybe[&mut usize]::some(v);
            {interference}
            let some(mut w)=m else{{return 2;}};
            w=13;
            return 0;
        }}"
            ),
            "conflicts",
        );
    }
}

fn body(prefix: &str, change: &str) -> String {
    format!(
        "fn f()->error with alloc {{
        let mut data=allocate[usize](3)?;
        let loan=Maybe[&mut usize]::some(data[1]);
        {prefix}
        match loan{{none{{}} some(mut item){{{change}}}}}
        return 0;
    }}"
    )
}

#[test]
fn a_later_write_keeps_the_address_live() {
    for before in [
        "resize(data,4)?;",
        "let a=move(data);",
        "data=allocate[usize](2)?;",
        "data[1]=2;",
        "let b=data[1];",
        "let r=data[1..]; let n=r[0];",
        "let second=Maybe[&mut usize]::some(data[1]);match second{none{}some(mut y){y=2;}}",
    ] {
        reject(&body("", &format!("{before}item=7;")), "conflicts");
    }
    reject(&body("data[1]=2;", "item=7;"), "conflicts");
    reject(&body("let a=move(data);", "item=7;"), "moved");
    reject(&body("", "let b=data[1..];item=2;let v=b[0];"), "conflicts");
    valid(&body("", "data[0]=3; data[2]=4; item=1; resize(data,6)?;"));
    valid(
        "fn f(a:&mut [usize])->error{
        for i in 0..a.len(){
            let choice=Maybe[&mut usize]::some(a[i]);
            match choice{none{}some(mut x){x=i;}}
        } return 0;
    }",
    );
}

#[test]
fn a_projection_keeps_its_own_descendants_live() {
    for (unit, member) in [("Buffer[u8]", "x"), ("Row", "x.bytes")] {
        reject(
            &format!(
                "fn f(a:&mut [{unit}])->error with alloc {{
            match Maybe[&mut {unit}]::some(a[0]) {{
                none {{}} some(mut x) {{
                    let v={member}[..];
                    resize({member},4)?;
                    let n=v.len();
                }}
            }}
            return 0;
        }}"
            ),
            "conflicts",
        );
    }
    reject(
        "fn f(a:&mut [Row])->error with alloc {
        match Maybe[&Row]::some(a[1]) {
            none {} some(x) { resize(a[1].bytes,4)?;let size=x.bytes.len(); }
        }
        return 0;
    }",
        "conflicts",
    );
    valid(
        "fn f(a:&mut [Row])->error with alloc {
        match Maybe[&mut Row]::some(a[1]) {
            none {} some(mut x) {
                let v=x.bytes[..]; x.size=5;let size=v.len();
                resize(x.bytes,4)?;x.bytes[0]=1;
            }
        }
        return 0;
    }",
    );
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn updates_reach_the_caller_and_bounds_survive_wrapping() {
    use std::process::{self, Command};
    let dir = std::env::temp_dir().join(format!("pel-element-loans-{}", process::id()));
    std::fs::create_dir(&dir).unwrap();
    let binary = dir.join("exercise");
    for abi in ["fields", "indirect", "mixed"] {
        for ordinary in [false, true] {
            let mut compiler = Command::new(env!("CARGO_BIN_EXE_pel-compiler"));
            compiler.args(["exe", "--abi", abi, "--ranges", "--entry", "exercise"]);
            if ordinary {
                compiler.arg("--without-search");
            }
            let result = compiler
                .args(["tests/element_loans.pel", "-o"])
                .arg(&binary)
                .output()
                .unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            let code = Command::new(&binary).status().unwrap();
            assert!(code.success(), "abi={abi}, ordinary={ordinary}, {code}");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
