mod support;

use pel_compiler::{arm64, build, contracts};

fn exact(source: &str) -> Result<String, String> {
    let module = build(source).unwrap();
    contracts::program_page(&module, module.find("project").unwrap(), 0)
}

#[test]
fn the_body_determines_the_result_even_with_a_false_helper_postcondition() {
    let s = "fn keep(x:usize,y:usize)->usize ensures result==0 {return x;}
    fn nested(n:usize,a:usize)->usize {return keep(a,n);}
    pub fn project(left:usize,right:usize)->usize {return nested(left,right);}";
    assert!(exact(s).unwrap().ends_with("ensures result == right;\n"));
    assert!(exact(&s.replace("return x;", "return y;"))
        .unwrap()
        .ends_with("ensures result == left;\n"));
}

#[test]
fn a_literal_length_guard_covers_only_the_fields_inside_its_window() {
    let src = "pub fn project(data:&[u8])->(usize,error) {
        if data.len()<12 {fail 22;}
        let x=data[0: be u32];
        let y=data[4: le u32];
        return (x+y,0);
    }";
    let page = exact(src).unwrap();
    assert!(!page.contains("== 34"), "{page}");
    assert!(page.contains("== 22"), "{page}");
    let past = exact(&src.replace("4: le", "9: le")).unwrap();
    assert!(past.contains("== 34"), "{past}");
}

#[test]
fn a_callee_precondition_is_a_caller_obligation_on_just_its_path() {
    let page = exact(
        "fn fetch(a:&[u8],i:usize)->usize requires i<a.len() {return a[i];}
    pub fn project(bytes:&[u8],pos:usize,mode:usize)->usize {
        if mode==0 {return 0;}
        return fetch(bytes,pos);
    }",
    )
    .unwrap();
    assert!(!page.contains("requires"), "{page}");
    for clause in [
        "mode == 0 ==> result == 0",
        "mode != 0 ==> pos < bytes.len()",
        "mode != 0 ==> result == bytes[pos]",
    ] {
        assert!(page.contains(clause), "{page}");
    }
}

#[test]
fn status_propagation_and_handlers_consume_only_the_call_that_failed() {
    let program = "fn test(x:usize)->error {if x>9 {fail 3;} return 0;}
        fn fetch(x:usize)->(usize,error) {if x==0 {return (100,42);} return (x,0);}
        pub fn project(a:usize,b:usize)->(usize,error) {
            test(a)?;
            let n=fetch(b)?;
            return (n,0);
        }";
    let page = exact(program).unwrap();
    for clause in [
        "a > 9 ==> result.0 == 0 && result.1 == 3",
        "a <= 9 && b == 0 ==> result.0 == 0 && result.1 == 42",
        "a <= 9 && b != 0 ==> result.0 == b && result.1 == 0",
    ] {
        assert!(page.contains(clause), "{page}");
    }
    let caught = program
        .replace(
            "let n=fetch(b)?;",
            "match try fetch(b) {ok(n) {return (n,0);} error(e) {return (a,e);}}",
        )
        .replace("\n            return (n,0);", "");
    let page = exact(&caught).unwrap();
    assert!(
        page.contains("b == 0 ==> result.0 == a && result.1 == 42"),
        "{page}"
    );
}

#[test]
fn narrowing_precedes_the_call_and_only_the_outer_call_reports_a_partial_value() {
    let source = "pub fn part(x:u8,stop:bool)->(u8,error) {
        if stop {return (x,501);}
        return (x,0);
    }
    pub fn project(n:usize,first:usize,last:usize)->(usize,error) {
        match try part(part(n,first!=0)?,last!=0) {
            ok(x) {return (x,0);}
            error(x,status) {return (x,status);}
        }
    }";
    for (ty, max) in [("u8", 255_u64), ("u16", 65535), ("u32", 4294967295)] {
        let module = build(&source.replace("u8", ty)).unwrap();
        let page = |name| contracts::program_page(&module, module.find(name).unwrap(), 0);
        assert!(page("part").is_err());
        let actual = page("project").unwrap();
        for result in [
            format!("n > {max} ==> result.0 == 0 && result.1 == 34"),
            format!("n <= {max} && first != 0 ==> result.0 == 0 && result.1 == 501"),
            format!("n <= {max} && first == 0 && last != 0 ==> result.0 == n && result.1 == 501"),
            format!("n <= {max} && first == 0 && last == 0 ==> result.0 == n && result.1 == 0"),
        ] {
            assert!(actual.contains(&result), "{actual}");
        }
    }
}

#[test]
fn an_inlined_return_keeps_its_source_path_and_its_checked_value() {
    let source = "fn sum(a:usize,b:usize)->(usize,error) {return (a+b,0);}
        pub fn project(x:usize,n:usize)->usize {
            match try sum(x,n) {ok(v){return v;} error(code){return 18446744073709551615;}}
        }";
    let page = exact(source).unwrap();
    assert!(
        page.contains("x.add_high(n) != 0 ==> result == 18446744073709551615"),
        "{page}"
    );
    assert!(
        page.contains("x.add_high(n) == 0 ==> result == x + n"),
        "{page}"
    );
}

#[test]
fn bounded_projection_excludes_loops_writes_and_excessive_call_depth() {
    for source in [
        "fn count(x:usize)->usize {let mut total=0; for i in 0..x {total=total+1;} return total;}
         pub fn project(n:usize)->usize {return count(n);}",
        "fn set(a:&mut [u8])->usize {a[0]=1;return 1;}
         pub fn project(buffer:&mut [u8])->usize {return set(buffer);}",
    ] {
        assert!(exact(source).is_err());
    }
    let mut s = "fn level0(x:usize)->usize {return x;}\n".to_owned();
    for i in 1..12 {
        s.push_str(&format!(
            "fn level{i}(x:usize)->usize {{return level{}(x);}}\n",
            i - 1
        ));
    }
    s.push_str("pub fn project(n:usize)->usize {return level11(n);}");
    assert!(exact(&s).unwrap_err().contains("budget"));
    arm64::emit(&build(&s).unwrap(), &Default::default()).unwrap();
}

#[test]
fn field_widths_and_unrestricted_returns_are_distinct_at_joins() {
    let source = "fn fetch(a:&[u8],i:usize)->(usize,error) {return (a[i:le u16],0);}
        pub fn project(a:&[u8])->(usize,error) {return (fetch(a,0)?+fetch(a,2)?,0);}
        fn choose(a:&[u8],i:usize)->usize {if i>0 {return i;} return a[0];}
        pub fn add(a:&[u8],i:usize)->(usize,error){return (choose(a,i)+1,0);}
        pub fn wide(a:&[u8])->(usize,error){return (a[0:be u64]+1,0);}";
    let page = exact(source).unwrap();
    assert!(
        page.contains("a.len() < 2 ==> result.0 == 0 && result.1 == 34"),
        "{page}"
    );
    assert!(
        page.contains("a.len() >= 2 && a.len() < 4 ==> result.0 == 0 && result.1 == 34"),
        "{page}"
    );
    assert!(
        page.contains("result.0 == a[0: le u16] + a[2: le u16] && result.1 == 0"),
        "{page}"
    );
    assert!(!page.contains("75"));
    let m = build(source).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    for image in [
        arm64::compile_without_search(&m, &options).unwrap(),
        arm64::compile(&m, &options).unwrap(),
    ] {
        support::function(&image, "project", false, &[]);
        support::run(
            &image,
            r#"
typedef struct {W value, status;} Pair;
extern Pair project(const unsigned char *, W);
extern Pair add(const unsigned char *, W, W);
extern Pair wide(const unsigned char *, W);
int main(void) {
    unsigned char b[8] = {255,255,255,255,255,255,255,255};
    for (W n=0;n<=8;n++) {
        Pair got=project(b,n);
        if (got.value!=(n<4?0:131070) || got.status!=(n<4?34:0)) return 1;
    }
    Pair v=add(b,8,UINT64_MAX);
    if (v.status!=75 || v.value) return 2;
    v=add(b,8,0);
    if (v.status || v.value!=256) return 3;
    v=wide(b,8);
    if (v.status!=75 || v.value) return 4;
    return 0;
}
"#,
        );
    }
}

#[test]
fn checked_windows_belong_to_one_slice_on_every_path_to_the_read() {
    let source = "
    pub fn field(a:&[u8],i:usize)->(usize,error) {return (a[i:le u16],0);}
    pub fn guarded(a:&[u8],pos:usize)->(usize,error) {
        if pos>a.len() || a.len()-pos<4 {fail 27;}
        return (field(a,pos+2)?,0);
    }
    pub fn joined(a:&[u8],b:&[u8],pos:usize,mode:usize)->(usize,error) {
        if mode==0 {
            if pos>a.len() || a.len()-pos<4 {fail 27;}
        }
        let first=field(a,pos+2)?;
        let second=field(b,pos+2)?;
        return (first+second,0);
    }";
    let m = build(source).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let plain = arm64::compile_without_search(&m, &options).unwrap();
    let fast = arm64::compile(&m, &options).unwrap();
    let size = |image: &pel_compiler::object::Object| {
        image
            .functions
            .iter()
            .find(|f| f.name == "guarded")
            .unwrap()
            .size
    };
    assert!(size(&fast) < size(&plain));
    for image in [plain, fast] {
        support::run(
            &image,
            r#"
typedef struct { W value, status; } Pair;
extern Pair field(const unsigned char *, W, W);
extern Pair guarded(const unsigned char *, W, W);
extern Pair joined(const unsigned char *, W, const unsigned char *, W, W, W);
int main(void) {
    unsigned char a[]={1,2,3,4,5,6,7}, b[]={8,9,10,11,12,13,14};
    W offsets[]={0,1,2,3,4,5,6,7,8,UINT64_MAX-2,UINT64_MAX-1,UINT64_MAX};
    for(W n=0;n<=sizeof a;n++) for(W m=0;m<=sizeof b;m++)
    for(W j=0;j<sizeof offsets/sizeof offsets[0];j++) {
        W p=offsets[j];
        Pair r=field(a,n,p);
        W short_field=p>n || n-p<2;
        W want=short_field?0:a[p]+256*a[p+1];
        if(r.status!=(short_field?34:0) || r.value!=want) return 1;
        W short_a=p>n || n-p<4, short_b=p>m || m-p<4;
        r=guarded(a,n,p);
        want=short_a?0:a[p+2]+256*a[p+3];
        if(r.status!=(short_a?27:0) || r.value!=want) return 2;
        for(W mode=0;mode<2;mode++) {
            r=joined(a,n,b,m,p,mode);
            W status=!mode && short_a?27:p>UINT64_MAX-2?75:short_a || short_b?34:0;
            W value=status?0:want+b[p+2]+256*b[p+3];
            if(r.status!=status || r.value!=value) return 3;
        }
    }
    return 0;
}
"#,
        );
    }
}
