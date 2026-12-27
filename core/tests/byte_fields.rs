use pel_core::{declaration, page, parse};

fn same(compact: &str, explicit: &str) {
    let claim = |src: &str| page(src, None).unwrap().0;
    assert_eq!(claim(compact), claim(explicit));
    let port = |src: &str| declaration(src).unwrap().interface(false).unwrap().0;
    assert_eq!(port(compact), port(explicit));
}

#[test]
fn unaligned_byte_fields_denote_the_selected_octets() {
    for (ty, len) in [("u8", 1), ("u16", 2), ("u32", 4), ("u64", 8), ("usize", 8)] {
        for endian in ["be", "le"] {
            let compact = format!("fn read(x:&[u8],i:usize)->usize stack 0 requires i<=x.len(), x.len()-i>={len} ensures result==x[i:{endian} {ty}];");
            let expansion = (0..len)
                .map(|i| {
                    let p = if i == 0 {
                        "i".to_owned()
                    } else {
                        format!("i+{i}")
                    };
                    let shift = if endian == "le" {
                        i * 8
                    } else {
                        (len - i - 1) * 8
                    };
                    if shift == 0 {
                        format!("x[{p}]")
                    } else {
                        format!("x[{p}] << {shift}")
                    }
                })
                .collect::<Vec<_>>()
                .join(" | ");
            same(
                &compact,
                &compact.replace(&format!("x[i:{endian} {ty}]"), &format!("({expansion})")),
            );
        }
    }
}

#[test]
fn typed_access_preserves_the_snapshot_and_precedence() {
    let text = "fn edit(buf:&mut [u8],k:usize,new:usize)->usize stack 0 requires k<=buf.len(),buf.len()-k>=4 ensures result==old(buf[k+1:be u16]),buf[k+1:be u16] == new,forall j in 0..k:buf[j]==old(buf[j]);";
    same(
        text,
        &text.replace("buf[k+1:be u16]", "((buf[k+1]<<8)|buf[k+1+1])"),
    );
    let text = "fn read(x:&[u8])->usize requires x.len() >= 2 ensures result == x[0:le u16] & 15;";
    same(text, &text.replace("x[0:le u16]", "(x[0] | x[0+1]<<8)"));
    let claim = |s: &str| page(s, None).unwrap().0;
    assert_ne!(claim(text), claim(&text.replace(":le ", ":be ")));
}

#[test]
fn refuse_wrong_view_and_unknown_encoding() {
    let text = "fn read(x:&[u8])->usize ensures result == x[0:le u16];";
    for bad in [
        "[0:le i16]",
        "[0:be u128]",
        "[0:middle u16]",
        "[0:le]",
        "[0:u16]",
        "[0:le u16..1]",
    ] {
        assert!(page(&text.replace("[0:le u16]", bad), None).is_err());
    }
    for ty in ["&[u16]", "&[i8]", "usize"] {
        assert!(page(&text.replace("&[u8]", ty), None).is_err());
    }
    assert!(parse::plain("pub fn f(v:&[u8])->usize{return v[0:le u16];}").is_err());
}

#[test]
fn reading_nested_indices_bounds_the_expansion() {
    let mut index = "0".to_string();
    for _ in 0..8 {
        index = format!("x[{index}:le u64]");
    }
    let src = format!("fn f(x:&[u8])->usize ensures result=={index};");
    assert!(page(&src, None)
        .unwrap_err()
        .contains("expanded byte fields"));
}
