use super::{parse, reset_shared, Item};
use crate::Res;

fn function(body: &str) -> Res<Vec<Item>> {
    reset_shared();
    parse(&format!(
        "layout Rec {{ kind: u8, key: u16le }} layout Other {{ key: u32 }}
         pub fn main(s: &mut [u8], i: usize) -> (r: usize)
         requires s.len() >= 8 ensures r == i {{ {body} }}"
    ))
}

#[test]
fn record_views_keep_byte_permissions_and_element_offsets() {
    let code = "let p = &mut s[4..8];
        let records = Rec::view(&mut p[0..4]);
        Rec::set(records, 0, key, 1);
        let a = Rec::get(records, 0, key);
        let tail = Rec::bytes(&records[0..1]);
        return a + tail[2] as usize + records.len();";
    let result = function(code).unwrap();
    let Item::Fn(f) = &result[0] else { panic!() };
    let checks = format!("{:?}", f.checks);
    assert!(checks.contains("alignment of Rec view"));
    assert!(checks.contains("whole records of Rec"));
    let body = format!("{:?}", f.body);
    assert!(!body.contains("#record") && !body.contains("#view:"));
}

#[test]
fn views_require_matching_layout_and_explicit_bytes() {
    let head = "let v = Rec::view(&mut s[0..8]);";
    for suffix in [
        "return v[0] as usize;",
        "v[1] = 1 as u8; return i;",
        "return Rec::read(v, 0, key);",
        "return Other::get(v, 0, key);",
        "return Rec::get(s, 0, key);",
        "return use_bytes(v);",
        "let p = &v[0..1]; return p.len();",
        "let p = Other::bytes(&v[0..1]); return p.len();",
        "let p = Rec::view(&v[0..1]); return p.len();",
    ] {
        assert!(function(&format!("{head}{suffix}")).is_err(), "{suffix}");
    }
    for code in [
        "let v = Rec::view(s); return v.len();",
        "let mut v = Rec::view(&s[0..4]); return v.len();",
        "return Rec::view(&s[0..4]).len();",
        "let v = Rec::view(&s[0..4]); Rec::set(v, 0, key, 1); return 0;",
        "let v = Rec::view(&s[0..4]); let a = Rec::bytes(&mut v[0..1]); return a.len();",
        "let v = Rec::view(&s[0..4]); let p = &mut v[0..4]; return p.len();",
        "let mut buf: [u64; 2]; let v = Rec::view(&buf[0..1]); return v.len();",
    ] {
        assert!(function(code).is_err(), "{code}");
    }
}

fn local(body: &str) -> Res<Vec<Item>> {
    function(&format!(
        "let mut buf: [u8; 8]; let p = &mut buf[0..8];
        let r = Rec::view(&mut p[0..8]); {body}"
    ))
}

#[test]
fn stack_views_require_each_byte_on_all_live_paths() {
    let init = "Rec::set(r, 0, key, i);";
    for read in [
        "let bytes = Rec::bytes(&r[0..1]); let ignored = bytes[1]; return 1;",
        "return Rec::get(r, 1, key);",
        "return buf[1] as usize;",
        "return p[5] as usize;",
        "let a = Rec::bytes(&r[0..1]); return process(a);",
        "return Rec::get(r, 0, kind);",
    ] {
        let error = local(&format!("{init} {read}")).unwrap_err();
        assert!(error.contains("initialize all bytes"), "{read} {error}");
    }
    let read = "return Rec::get(r, 0, key);";
    for prefix in [
        "if i == 0 { Rec::set(r, 0, key, 7); }",
        "Rec::set(r, 1, key, 1);",
        "let a = Rec::bytes(&mut r[0..1]); a[2] = 1 as u8;",
    ] {
        assert!(local(&format!("{prefix}{read}"))
            .unwrap_err()
            .contains("initialize all bytes"));
    }
    for prefix in [
        "if i == 0 { Rec::set(r, 0, key, 3); } else { Rec::set(r, 0, key, 7); }",
        "if i == 0 { return 0; } else { Rec::set(r, 0, key, 7); }",
        "let a = Rec::bytes(&mut r[0..1]); a[2] = 1 as u8; a[3] = 2 as u8;",
    ] {
        local(&format!("{prefix}{read}")).unwrap();
    }
}

#[test]
fn record_initialization_tracks_fixed_parameters() {
    local("Rec::set(r, i, key, 7); return Rec::get(r, i, key);").unwrap();
    local("Rec::set(r, i, key, 7); assert forall j in 0..2: Rec::get(r, i, key) == 7; return i;").unwrap();
    for input in [
        "Rec::set(r, i, key, 7); return Rec::get(r, i + 1, key);",
        "Rec::set(r, i, key, 7); assert forall i in 0..2: Rec::get(r, i, key) == 7; return i;",
        "let mut j: usize = i; Rec::set(r, j, key, 1); j = j + 1; return Rec::get(r, j, key);",
        "let x = Rec::get(r, i, key); Rec::set(r, i, key, x); return i;",
    ] {
        assert!(
            local(input).unwrap_err().contains("initialize all bytes"),
            "{input}"
        );
    }
}

#[test]
fn branch_local_storage_cannot_initialize_an_outer_record() {
    for inner in [
        "let mut buf: [u8; 8]; buf[0] = 1 as u8;",
        "let mut buf: [u8; 1]; buf[0] = 1 as u8;",
        "let mut buf: [u64; 1]; buf[0] = 1 as u64;",
        "let mut buf: [u8; 8]; let p = &mut buf[0..1]; p[0] = 1 as u8;",
    ] {
        for other in ["return i;", "buf[0] = 1 as u8;"] {
            let source = format!(
                "let mut buf: [u8; 8];
                 if i == 0 {{ {inner} }} else {{ {other} }}
                 let a = &buf[0..8];
                 let v = Rec::view(&a[0..8]);
                 return Rec::get(v, 0, kind);"
            );
            let error = function(&source).unwrap_err();
            assert!(error.contains("initialize all bytes"), "{inner} {error}");
        }
    }
}

#[test]
fn a_branch_keeps_writes_made_before_shadowing() -> Res<()> {
    for inner in [
        "let mut buf: [u8; 8]; buf[1] = 1 as u8;",
        "let mut buf: [u64; 1]; buf[0] = 0 as u64;",
        "let buf = i; assert buf == i;",
        "assert forall buf in 0..1: buf == 0;",
    ] {
        function(&format!(
            "let mut buf: [u8; 8];
             if i == 0 {{ buf[0] = 1 as u8; {inner} }} else {{ buf[0] = 2 as u8; }}
             let v = Rec::view(&buf[0..8]);
             return Rec::get(v, 0, kind);"
        ))?;
    }
    Ok(())
}
