mod support;

use pel_compiler::{
    arm64, contracts, implement, ir,
    object::{Kind, Object},
    proposal,
};

const READ: &str = "fn load16(table: &[u8], i: usize) -> usize
    stack 0
    requires i <= table.len(), table.len() - i >= 2
    ensures result == table[i] | table[i + 1] << 8;
";
const BODY: &str = "impl load16 { return table[i: le u16]; }";
const WRITE: &str = "fn transform(xs: &[u64], y: usize, out: &mut [u64]) -> usize
    requires xs.len() <= out.len()
    changes out[0..xs.len()]
    ensures result == xs.len(), forall i in 0..xs.len(): out[i] == (xs[i] ^ y);";
const MAP: &str = "impl transform {
    for i in 0..xs.len() { out[i] = xs[i] ^ y; }
    return xs.len();
}";
const IMPORT: &str = "fn offset(x: usize) -> usize ensures result == x;";

fn program(code: &str, pages: &[&str]) -> ir::Module {
    implement(code, &[], pages, false).unwrap()
}

fn native(m: &ir::Module, assume_inputs: bool) -> Object {
    arm64::compile(
        m,
        &arm64::Options {
            assume_inputs,
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap()
}

fn generate(m: &ir::Module) -> Vec<u8> {
    native(m, true).encode(cfg!(target_os = "linux")).unwrap()
}

#[test]
fn a_declaration_supplies_parameters_and_guards() {
    let m = program(BODY, &[READ]);
    let g = &m.graphs[m.find("load16").unwrap()];
    assert_eq!(g.contract.names, ["table", "i"]);
    assert_eq!(g.contract.pre.len(), 2);
    assert_eq!(g.contract.post.len(), 1);
    assert!(g.interface.is_none());
    assert_eq!(contracts::page(g, 0).unwrap(), READ);
    assert!(contracts::page(g, 16).is_err());
    assert!(m.obligations().contains("open body load16\npolicy "));
    assert!(m.obligations().contains(READ));
    support::function(&native(&m, true), "load16", false, &[]);
    support::function(&native(&m, false), "load16", true, &[]);
    let caller = format!("{BODY}\npub fn first(xs:&[u8])->usize {{return load16(xs,0);}}");
    let called = program(&caller, &[READ]);
    let image = native(&called, true);
    support::function(&image, "load16", true, &[]);
    support::function(&image, "first", false, &["load16"]);
    assert_eq!(image.text, native(&called, false).text);
    support::run(
        &image,
        r#"
W first(const uint8_t *, W);
W load16(const uint8_t *, W, W);
int main(void) {
    const uint8_t data[] = {1, 2, 255};
    if (first(data, 2) != 0x0201 || load16(data, 3, 1) != 0xff02) return 1;
    signal(SIGTRAP, trapped);
    first(data, 1);
    return 2;
}
"#,
    );
}

#[test]
fn a_request_is_never_the_answer() {
    let a = program(BODY, &[READ]);
    let different = READ.replace("result ==", "result !=");
    let b = program(BODY, &[&different]);
    assert_ne!(a.obligations(), b.obligations());
    assert_eq!(generate(&a), generate(&b));
    let c = program("impl load16 {return 0;}", &[READ]);
    assert_ne!(generate(&a), generate(&c));
    assert_eq!(a.obligations(), c.obligations());
    let looser = READ.replace(">= 2", ">= 1");
    let d = program(BODY, &[&looser]);
    assert_ne!(generate(&a), generate(&d));
}

#[test]
fn a_frame_can_drive_an_alternative_implementation() {
    let m = program(MAP, &[WRITE]);
    let g = &m.graphs[m.find("transform").unwrap()];
    assert_eq!(g.contract.selected.as_ref().unwrap().stack, None);
    assert!(contracts::page(g, 0).is_err());
    assert_eq!(
        proposal::synthesize(g).unwrap(),
        proposal::from_policy(WRITE).unwrap()
    );
    let stack = WRITE.replace("requires", "stack 0 requires");
    let m = program(MAP, &[&stack]);
    assert_eq!(
        proposal::synthesize(&m.graphs[0]).unwrap(),
        proposal::from_policy(&stack).unwrap()
    );
    assert_ne!(
        proposal::from_policy(WRITE).unwrap(),
        proposal::from_policy(&stack).unwrap()
    );
}

#[test]
fn the_contract_is_independent_of_the_implementation_scope() {
    let source = format!("const i: usize = 42; const out: usize = 23; fn plain[T](n:T)->T{{return n;}}\n{MAP}\n{BODY}");
    let m = program(&source, &[READ, WRITE]);
    assert_eq!(m.graphs.len(), 2);
    let same = program(&format!("{MAP}\n{BODY}"), &[WRITE, READ]);
    assert_eq!(generate(&m), generate(&same));
    let adapted = BODY.replace("table[i:", "table[offset(i):");
    let imported = implement(&adapted, &[IMPORT], &[READ], false).unwrap();
    assert!(imported.obligations().contains(READ));
    assert!(imported.obligations().contains(IMPORT));
    assert!(imported.obligations().contains("open binding offset"));
    let image = native(&imported, true);
    let wrapper = imported
        .graphs
        .iter()
        .find(|g| g.interface.is_some())
        .unwrap();
    support::function(&image, wrapper.symbol(), false, &["offset"]);
    support::function(&image, "load16", true, &[wrapper.symbol()]);
}

#[test]
fn inference_and_page_scope_follow_static_arguments() {
    let m = program(
        r#"
        fn width[T](x:&[T]) -> usize {return x.len();}
        fn read_width() -> usize {return width("offset") + "offset"[0];}
        impl load16 {return read_width();}
    "#,
        &[READ],
    );
    let g = &m.graphs[m.find("load16").unwrap()];
    assert!(g.require_plain_image().is_err());
    assert!(contracts::page(g, 0).unwrap_err().contains("static byte"));
    assert!(proposal::synthesize(g).unwrap_err().contains("static byte"));
    assert!(m.obligations().contains(READ));
    let image = native(&m, true);
    assert_eq!(image.data, b"offset");
    let literal = &image.constants[0];
    assert!(!literal.public);
    for kind in [Kind::Page21, Kind::PageOff12] {
        assert!(image
            .relocations
            .iter()
            .any(|r| r.name == literal.name && r.kind == kind));
    }
}

#[test]
fn reject_ambiguous_or_unsupported_declarations() {
    for (source, pages) in [
        (BODY.to_owned(), vec![]),
        (BODY.to_owned(), vec![WRITE]),
        ("pub fn load16()->usize{return 0;}".to_owned(), vec![READ]),
        (BODY.to_owned(), vec![READ, READ]),
        (BODY.to_owned(), vec![READ, WRITE]),
        (BODY.repeat(2), vec![READ]),
        (
            format!("{BODY}\nfn load16()->usize{{return 0;}}"),
            vec![READ],
        ),
        (
            "impl load16 { table[0]=1; return 0; }".to_owned(),
            vec![READ],
        ),
        ("impl load16 { return wrong; }".to_owned(), vec![READ]),
    ] {
        assert!(
            implement(&source, &[], &pages, false).is_err(),
            "{source}: {pages:?}"
        );
    }
    assert!(implement(BODY, &[READ], &[READ], false).is_err());
    for policy in [
        READ.replace("i: usize", "i: u32"),
        READ.replace("stack 0", "with io"),
        READ.replace("result ==", "ghost =="),
        READ.replace("table.len()", "OTHER"),
        READ.replace("i: usize", "table: usize"),
        READ.replace("-> usize", "-> u16"),
        READ.repeat(2),
        READ.replace("result == table[i] | table[i + 1] << 8", ""),
    ] {
        assert!(implement(BODY, &[], &[&policy], false).is_err(), "{policy}");
    }
    for policy in [
        WRITE.replace("0..xs.len()", "1..xs.len()"),
        WRITE.replace("changes out", "changes xs"),
        WRITE.replace("xs: &", "xs: &mut "),
        WRITE.replace("changes out[0..xs.len()]", "changes out[0..result]"),
    ] {
        assert!(implement(MAP, &[], &[&policy], false).is_err(), "{policy}");
    }
}
