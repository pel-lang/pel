use super::*;

const VERB: &str = include_str!("../../../../examples/kv/resp.pel");
const SLICE: &str = include_str!("../../../../lib/slice.pel");

fn byte_equality() -> String {
    function(SLICE, "fn equal[T](")
        .replacen("equal[T]", "equal", 1)
        .replace("&[T]", "&[u8]")
}

fn function(source: &'static str, name: &str) -> &'static str {
    let body = &source[source.find(name).unwrap()..];
    &body[..body.find("\n}").unwrap() + 2]
}

fn graph(source: &str) -> Graph {
    crate::build(source)
        .unwrap_or_else(|e| panic!("{e}\n{source}"))
        .graphs
        .pop()
        .unwrap()
}

fn exhaustive(source: &str, expected: fn(u8, u8) -> bool) {
    let g = graph(source);
    assert!(accepts(&g, 2, 0).is_none());
    for fixed in 0..2 {
        for byte in 0..=255 {
            let table = accepts(&g, fixed, byte).unwrap_or_else(|| panic!("{source}"));
            for other in 0..=255 {
                let (x, y) = if fixed == 0 {
                    (byte, other)
                } else {
                    (other, byte)
                };
                assert_eq!(table[other as usize], expected(x, y), "{x} {y}\n{source}");
            }
        }
    }
}

#[test]
fn either_input_and_either_length_bound() {
    let equal = byte_equality();
    let verb = function(VERB, "fn verb(");
    exhaustive(&equal, |x, y| x == y);
    exhaustive(&equal.replace("0..a.len()", "0..b.len()"), |x, y| x == y);
    exhaustive(verb, |x, y| x | 32 == y);
    exhaustive(&verb.replace("0..name.len()", "0..data.len()"), |x, y| {
        x | 32 == y
    });
}

#[test]
fn per_position_relations() {
    exhaustive(
        "pub fn covers(need:&[u8], actual:&[u8])->bool {
        let n=actual.len();
        if n==need.len() {
            for i in 0..n {
                let x:usize=need[i];
                let y=actual[i];
                if x & y == x {continue;}
                return false;
            }
            return true;
        }
        return false;
    }",
        |x, y| x & y == x,
    );
    exhaustive(
        "fn near(a:&[u8], b:&[u8])->bool {
        if !(b.len()==a.len()) {return false;}
        for i in 0..a.len() {
            let x=a[i];
            let y=b[i];
            if x > 127 {return false;}
            if !(y.wrapping_sub(x) <= 3) {return false;}
        }
        return true;
    }",
        |x, y| x <= 127 && (x..=x + 3).contains(&y),
    );
    exhaustive(
        "fn identical(a:&[u8], b:&[u8])->bool ensures false {
        if b.len()!=a.len() {return false;}
        for i in 0..b.len() {
            if a[i] ^ b[i] != 0 {return false;}
        }
        return true;
    }",
        |x, y| x == y,
    );
}

#[test]
fn varying_fixed_bytes_compose_in_order() {
    let g = graph(function(VERB, "fn verb("));
    let cases: &[(&[u8], &[u8], bool)] = &[
        (b"", b"", true),
        (b"", b"a", false),
        (b"get", b"ge", false),
        (b"SeT", b"set", true),
        (b"GET", b"get", true),
        (b"get", b"GET", false),
        (b"GET", b"set", false),
        (b"GET", b"got", false),
        (b"GET", b"gem", false),
        (b"\0\x80\xff", b" \xa0\xff", true),
        (b"@_[", b"\x60\x7f{", true),
    ];
    for &(data, name, expected) in cases {
        for fixed in 0..2 {
            let (known, unknown) = if fixed == 0 {
                (data, name)
            } else {
                (name, data)
            };
            let matches = known.len() == unknown.len()
                && known
                    .iter()
                    .zip(unknown)
                    .all(|(&x, &y)| accepts(&g, fixed, x).unwrap()[y as usize]);
            assert_eq!(matches, expected, "{data:?} {name:?}");
        }
    }
}

fn reject(source: &str) {
    let g = graph(source);
    for fixed in 0..2 {
        assert!(accepts(&g, fixed, 1).is_none(), "{source}");
    }
}

#[test]
fn early_exits_length_and_loop_state() {
    let equal = byte_equality();
    for (needle, replacement) in [
        ("a.len() !=", "a.len() <"),
        ("a.len() !=", "b.len() !="),
        ("0..a.len()", "1..a.len()"),
        ("0..a.len()", "0..1"),
        ("a[i]", "a[0]"),
        ("a[i]", "a[b[i]]"),
        ("a[i]", "i"),
        ("return true;", "return false;"),
        ("if a[i]", "if i == 0 {return true;} if a[i]"),
        ("if a[i]", "if a[i] == 0 {break;} if a[i]"),
        ("if a[i]", "if a[i] == 0 {continue;} if a[i]"),
        ("-> bool", "-> bool requires a.len() > 0"),
        (
            "-> bool",
            "-> bool requires forall j in 0..a.len(): a[j] < 255",
        ),
        ("a[i]", "a.len()"),
        ("a[i]", "a[i: le u16]"),
    ] {
        let source = equal.replace(needle, replacement);
        assert_ne!(equal, source);
        reject(&source);
    }
    reject(
        "fn carry(a:&[u8], b:&[u8])->bool {
        if a.len()!=b.len() {return false;}
        let mut previous=0;
        for i in 0..a.len() {
            if a[i] ^ previous != b[i] {return false;}
            previous=a[i];
        }
        return true;
    }",
    );
}

#[test]
fn traps_calls_and_mutation_even_if_one_slice_looks_safe() {
    let equal = byte_equality();
    for extra in [
        "let unused=1/b[i];",
        "let narrow:u8=b[i].wrapping_add(1);",
        "let unused=(b[i]-1)+1;",
        "let unused=a[i+1];",
    ] {
        reject(&equal.replace("if a[i]", &format!("{extra} if a[i]")));
    }
    reject(&format!(
        "fn test(x:u8)->usize {{return 1/x;}}\n{}",
        equal.replace("if a[i]", "let unused=test(b[i]); if a[i]")
    ));
    reject(&format!(
        "unsafe extern \"C\" fn event(x:usize)->usize with io;\n{}",
        equal
            .replace("-> bool", "-> bool with io")
            .replace("if a[i]", "let unused=event(b[i]); if a[i]")
    ));
    reject(
        &equal
            .replace("a: &[u8]", "a: &mut [u8]")
            .replace("if a[i]", "a[i]=b[i]; if a[i]"),
    );
}

#[test]
fn graph_integrity_and_aliases() {
    let controls: &[fn(&mut Graph)] = &[
        |g| g.places[0].parent = Some(1),
        |g| g.places[0].home = Some((1, 0)),
        |g| g.places[1].reborrow = Some(0),
        |g| g.places[1].address = Some((0, 0)),
        |g| g.sig.by_address[0] = true,
        |g| g.sig.parameters[1].leaves[0].address = true,
        |g| g.blocks[0].end = End::Jump(g.iterations[0].enter),
        |g| g.blocks[g.iterations[0].first].end = End::Jump(g.iterations[0].first),
        |g| g.blocks[g.iterations[0].next].steps[0].value = Some(g.iterations[0].low),
        |g| g.blocks[g.iterations[0].first].steps[0].op = Op::Output(0, 1),
        |g| g.regs[g.iterations[0].high].ty = BYTE,
        |g| g.iterations[0].first = usize::MAX,
        |g| g.iterations[0].cursor = usize::MAX,
        |g| g.iterations[0].next = g.iterations[0].first,
        |g| g.blocks[g.iterations[0].next].steps[0].op = Op::Constant(2),
        |g| g.blocks[g.iterations[0].first].unwind = Some(0),
        |g| {
            for s in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
                if let Op::Locate(_, _, ref mut f) = s.op {
                    f.extent = 2;
                }
            }
        },
        |g| {
            for s in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
                if let Op::Read(_, ref mut lane) = s.op {
                    lane.offset = 1;
                }
            }
        },
        |g| {
            for s in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
                if let Op::Binary(Binary::Bor, x, y) = s.op {
                    s.op = Op::Binary(Binary::Div, x, y);
                }
            }
        },
    ];
    for (id, control) in controls.iter().enumerate() {
        let mut g = graph(function(VERB, "fn verb("));
        control(&mut g);
        assert!(accepts(&g, 1, 32).is_none(), "control {id}");
    }
}
