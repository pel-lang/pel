use super::{parse, Item};
use crate::Res;

fn accept(src: &str) -> Res<()> {
    let items = parse(src)?;
    let Item::Fn(f) = &items[0] else { panic!() };
    assert_eq!(f.params.last().map(|(x, _)| x.as_str()), Some("pel__outcome_status"));
    Ok(())
}

fn taken(body: &str) -> String {
    format!("fn edit(b: own [u8], x: usize) -> (r: Result<own b, usize>) {{ {body} }}")
}

fn call(arms: &str) -> String {
    taken(&format!("match retry(move b, x) {{ {arms} }}"))
}

#[test]
fn outcomes_preserve_the_moved_owner() -> Res<()> {
    for body in [
        "let c = move b; if x == 0 { return Ok(c); } return Err(c, x);",
        "if x < b.len() { return Err(b, 0); } return Err(b, x);",
        "return Result::Err(b, b.len());",
    ] {
        accept(&taken(body))?;
    }
    for arms in [
        "Err(c, why) => { return Err(c, why); } Ok(d) => { return Ok(d); }",
        "Ok(c) => { return Ok(c); } Err(c, _) => { return Ok(c); }",
        "Ok(c) => { return Ok(c); } Err(d, why) => {
            match other(move d, why) { Ok(e) => { return Ok(e); } Err(f, n) => { return Err(f, n); } }
        }",
    ] {
        accept(&call(arms))?;
    }
    Ok(())
}

#[test]
fn ownership_patterns_are_exhaustive() {
    let ok = "Ok(c) => { return Ok(c); }";
    let err = "Err(d, why) => { return Err(d, why); }";
    for arms in [
        ok.into(), err.into(), format!("{ok} {ok} {err}"), format!("{ok} {err} {err}"),
        format!("Ok(_) => {{ return Ok(b); }} {err}"),
        format!("{ok} Err(d, d) => {{ return Ok(d); }}"),
        format!("{ok} Err(d) => {{ return Ok(d); }}"),
        format!("{ok} Err(_, why) => {{ return Ok(b); }}"),
        format!("{ok} Err(d, why) => {{ return Err(b, why); }}"),
        format!("{ok} Err(d, why) => {{ let e = move d; return Err(d, why); }}"),
        format!("{ok} Other::Err(d, why) => {{ return Err(d, why); }}"),
    ] {
        assert!(parse(&call(&arms)).is_err(), "{arms}");
    }
}

#[test]
fn outcomes_cannot_fabricate_owners_or_status() {
    let base = taken("return Ok(b);");
    for src in [
        base.replace("own b,", "own other,"),
        base.replace("own [u8]", "&mut own [u8]"),
        base.replace("r: Result", "b: Result"),
        base.replace(", usize>", ", u8>"),
        base.replace("x: usize", "pel__outcome_status: usize"),
        base.replace("{ return", "ensures b.is_ok() { return"),
        taken("return;"), taken("return b;"), taken("return Ok(x);"), taken("return Err(b);"),
        taken("return Err(b, b);"), taken("return Ok(b, x);"), taken("return Other::Ok(b);"),
        taken("let pel__outcome_slot_2 = 3; return Ok(b);"),
        taken("let c = move b; return Err(b, x);"),
        "fn f(b: own [u8], s: &mut [u8]) -> (r: Result<own b, usize>) {
            let mut c = s.adopt(s.len()); return Err(c, 5);
        }".into(),
    ] {
        assert!(parse(&src).is_err(), "{src}");
    }
}

#[test]
fn question_mark_preserves_the_owner_and_stops_on_error() -> Res<()> {
    for src in [
        taken("let c = edit(move b, x)?; return Ok(c);"),
        taken("let c = first::<u8>(move b, x)?; let d = second(move c)?; return Err(d, x);"),
        taken("if x > 0 { let c = f(move b)?; return Ok(c); } return Err(b, x);"),
        "fn work(b: own [u8], a: &mut [u8]) -> (r: Result<own b, usize>) {
            with tmp = a.alloc(8) {
                defer a.free(tmp);
                let owned = edit(move b, tmp.len())?;
                return Ok(owned);
            } else { return Err(b, 5); }
        }".into(),
    ] {
        accept(&src)?;
    }
    Ok(())
}

#[test]
fn missing_transfer_identifies_the_original_call() {
    let source = taken("let c = first(b, x)?; let d = second(move c)?; return Ok(d);");
    let error = parse(&source).err().unwrap();
    assert!(error.contains("c is not an owner") && error.contains("first") && error.contains("one moved owner"), "{error}");
}

#[test]
fn propagation_requires_a_single_transferred_owner() {
    for src in [
        taken("let c = edit(move b, x)?; return Ok(b);"),
        taken("let c = f(move b)?; let d = f(move b)?; return Ok(d);"),
        taken("let c = f(move b, move b)?; return Ok(c);"),
        taken("let c = b?; return Ok(c);"),
        taken("let c: usize = f(move b)?; return Ok(c);"),
        taken("let mut c = f(move b)?; return Ok(c);"),
        taken("let c = f(move b)??; return Ok(c);"),
        taken("return Ok(f(move b)?);"),
        taken("if x > 0 { let c = f(move b)?; } return Ok(b);"),
        "fn bad(b: own [u8]) -> (r: own b) { let c = f(move b)?; return c; }".into(),
        "fn bad(b: &mut [u8]) -> (r: usize) { let mut c = b.adopt(0); let d = f(move c)?; return d.len(); }".into(),
    ] {
        assert!(parse(&src).is_err(), "{src}");
    }
}

fn check_values(text: &str) -> Res<()> {
    super::reset_shared();
    let items = parse(text)?;
    crate::elab::check("values", &crate::spectype::normalize(&[], &items)?)
}

fn value_source(body: &str) -> String {
    format!("fn checked(x: usize) -> (r: Result<usize, usize>) {{ {body} }}")
}

#[test]
fn scalar_results_keep_the_full_error_and_payload_ranges() -> Res<()> {
    for ty in ["u8", "u64", "usize"] {
        check_values(&format!("
            fn read(data: &[{ty}], i: usize) -> (r: Result<{ty}, usize>)
                ensures i < data.len() ==> r.is_ok() && r.value() == data[i],
                        i >= data.len() ==> !r.is_ok() && r.error() == 0
            {{
                if i < data.len() {{ return Result::Ok(data[i]); }}
                return Err(0);
            }}
            fn both(data: &[{ty}], i: usize) -> (r: Result<{ty}, usize>) {{
                let x = read(data, i)?;
                let y = read(data, 0)?;
                if i == 1 {{ return Ok(x); }}
                return Ok(y);
            }}
            fn consume(data: &[{ty}], i: usize) -> (r: usize) {{
                match both(data, i) {{
                    Err(e) => {{ return e; }}
                    Ok(v) => {{
                        match read(data, 2) {{
                            Ok(_) => {{ return v as usize; }}
                            Err(_) => {{ return 18446744073709551615; }}
                        }}
                    }}
                }}
            }}
        "))?;
    }
    Ok(())
}

#[test]
fn checked_words_preserve_type_through_match_and_propagation() -> Res<()> {
    for ty in ["u8", "u16", "u32", "u64", "usize"] {
        let source = format!("
            fn narrow(x: usize) -> (r: Result<{ty}, usize>)
                ensures x <= {ty}::max() ==> r.is_ok() && r.value() == x
            {{
                if x > {ty}::max() {{ return Err(x); }}
                return Ok(x as {ty});
            }}
            fn relay(x: usize) -> (r: Result<{ty}, usize>) {{
                let y = narrow(x)?;
                return Ok(y);
            }}
            fn consume(x: usize) -> (r: usize) {{
                match relay(x) {{
                    Ok(v) => {{ let typed: {ty} = v; return typed as usize; }}
                    Err(e) => {{ return e; }}
                }}
            }}
        ");
        check_values(&source)?;
        let mismatch = if ty == "u8" { "u32" } else { "u8" };
        assert!(check_values(&source.replace(&format!("typed: {ty}"), &format!("typed: {mismatch}"))).is_err());
    }
    for ty in ["i32", "bool", "nat"] {
        assert!(check_values(&format!("fn invalid() -> (v: Result<{ty}, usize>) {{ return Err(0); }}")).is_err());
    }
    Ok(())
}

#[test]
fn named_enums_keep_their_own_ok_and_err_arms() -> Res<()> {
    for ty in ["Choice", "Result"] {
        let src = format!("
            enum {ty} {{ Ok(usize), Err(usize) }}
            fn make(x: usize) -> (r: {ty}) {{
                if x == 0 {{ return {ty}::Err(x); }}
                return {ty}::Ok(x);
            }}
            fn take(x: usize) -> (r: usize) {{
                match make(x) {{ Ok(v) => {{ return v; }} Err(e) => {{ return e; }} }}
            }}
        ");
        check_values(&src)?;
        check_values(&src.replace(" Ok(v)", &format!(" {ty}::Ok(v)")).replace(" Err(e)", &format!(" {ty}::Err(e)")))?;
        if ty == "Choice" {
            check_values(&format!("{src} {}
                fn either(x: usize) -> (r: usize) {{
                    match checked(x) {{ Result::Ok(v) => {{ return v; }} Result::Err(e) => {{ return e; }} }}
                }}", value_source("return Ok(x);")))?;
        }
    }
    Ok(())
}

#[test]
fn scalar_results_need_matching_calls_and_complete_arms() {
    let source = value_source("return Ok(x);");
    let plain = "fn plain(x: usize) -> (r: usize) { return x; }";
    for src in [
        format!("{source} fn f(x: usize) -> (r: usize) {{ let v = checked(x); return v; }}"),
        format!("{plain} {}", value_source("let v = plain(x)?; return Ok(v);")),
        format!("{plain} fn f(x: usize) -> (r: usize) {{ match plain(x) {{ Ok(v) => {{ return v; }} Err(e) => {{ return e; }} }} }}"),
        format!("{source} fn f(x: usize) -> (r: usize) {{ let v = checked(x)?; return v; }}"),
        format!("{source} fn f(x: usize) -> (r: usize) {{ match checked(x) {{ Ok(v) => {{ return v; }} }} }}"),
        format!("{source} fn f(x: usize) -> (r: usize) {{ match checked(x) {{ Ok(v) => {{ return v; }} Err(e) => {{ return v; }} }} }}"),
        format!("{source} fn f(x: usize) -> (r: usize) {{ match checked(x) {{ Ok(v) => {{ return v; }} Err(e, c) => {{ return c; }} }} }}"),
        format!("{source} fn f(x: usize) -> (r: usize) {{ match checked(x) {{ Ok(v) => {{ return v; }} Ok(y) => {{ return y; }} }} }}"),
        format!("{source} fn f(a: &mut [u64], x: usize) -> (r: usize) {{ let n = checked(x,a); return n; }}"),
    ] {
        assert!(check_values(&src).is_err(), "{src}");
    }
}

#[test]
fn scalar_results_hide_the_tag_and_keep_their_declared_types() {
    let valid = value_source("return Ok(x);");
    for src in [
        valid.replace("r: Result", "x: Result"),
        valid.replace("<usize,", "<u8,"),
        valid.replace(", usize>", ", u64>"),
        valid.replace("<usize,", "<bool,"),
        valid.replace(" {", " ensures r == 1 {"),
        valid.replace(" {", " ensures old(r) == 1 {"),
        valid.replace(" {", " requires r.is_ok() {"),
        valid.replace(" {", " ensures x.value() == 1 {"),
        valid.replace("x: usize", "x: u8").replace("Ok(x)", "Err(x)"),
        valid.replace("x: usize", "pel__outcome_payload: usize"),
        valid.replace("x: usize", "a: own [u64], x: usize"),
        value_source("return x;"), value_source("return Ok(x,x);"), value_source("return Err();"),
        value_source("return;"), value_source("if x > 0 { return Err(x); }"),
        value_source("pel__outcome_payload[0] = 1; return Ok(x);"),
        value_source("let pel__outcome_word_1 = 0; return Err(x);"),
        value_source("let v = test(move x)?; return Ok(v);"),
        value_source("return Other::Ok(x);"),
        value_source("return Err(r.error());"),
    ] {
        assert!(check_values(&src).is_err(), "{src}");
    }
}

#[test]
fn scalar_failure_returns_the_owner_at_the_call() -> Res<()> {
    let plain = "fn checked(x: usize) -> (v: usize) { return x; }";
    let read = value_source("if x == 0 { return Err(x); } return Ok(x);");
    let move_it = "fn replace(b: own [u8]) -> (r: Result<own b, usize>) { return Ok(b); }";
    for body in [
        "let n = checked(x)?; return Err(b, n);",
        "let d = move b; let n = checked(x)?; return Err(d, n);",
        "let d = replace(move b)?; let n = checked(x)?; return Err(d, n);",
        "let n = checked(x)?; let c = replace(move b)?; let m = checked(n)?; return Err(c, m);",
        "if x > 0 { let v = checked(x)?; return Err(b, v); } return Ok(b);",
    ] {
        check_values(&format!("{read} {move_it} {}", taken(body)))?;
    }
    for src in [
        format!("{plain} {}", taken("let v = checked(x)?; return Ok(b);")),
        format!("{read} {}", taken("let v = checked(move b)?; return Ok(v);")),
        format!("{read} {}", taken("let d = move b; let n = checked(x)?; return Ok(b);")),
        format!("{move_it} {}", taken("let n = replace(x)?; return Ok(b);")),
        format!("{move_it} {}", taken("let n = replace(b)?; return Ok(b);")),
    ] {
        assert!(check_values(&src).is_err(), "{src}");
    }
    Ok(())
}

#[test]
fn loop_spare_invariants_track_a_whole_live_owner() -> Res<()> {
    for ty in ["u8","u64"] {
        let f = include_str!("../../examples/combine/extend_from.pel");
        let body = f.replace("get_at::<T>(src, i, 1)?", "src[i]").replace("extend_from<T>", "extend_from")
            .replace("[T]", &format!("[{ty}]"));
        parse(&body)?;
        for name in ["src", "unknown", "old(b)"] {
            assert!(parse(&body.replace("b.keeps_spare()", &format!("{name}.keeps_spare()"))).is_err());
        }
        let after = body.replace("let n = b.len();", "let c = move b; let n = c.len();");
        assert!(parse(&after).is_err());
    }
    Ok(())
}
