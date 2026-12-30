pub mod support;

use pel_compiler::{arm64, build, object::Object};

const TRIAL: &str = r#"
seal {
    zero struct Item {
        score: usize,
        text: Buffer[u8],
        trail: Buffer[u16],
    }

    fn total(q: &[Item]) -> usize {
        let mut sum = 0;
        for i in 0..q.len() { sum = sum + q[i].score; }
        return sum;
    }

    fn exercise() -> error with alloc {
        let mut q = allocate[Item](9)?;
        for i in 0..q.len() {
            q[i].text = allocate[u8](i + 1)?;
            q[i].score = i + 1;
            q[i].trail = allocate[u16](i + 2)?;
        }
        resize(q, 8)?;
        if total(q) != 36 { fail 1; }
        match try resize(q, 9) {
            ok {}
            error(code) {
                if q.len() != 8 || total(q) != 36 || q[7].text.len() != 8 { fail 2; }
                fail code;
            }
        }
        if total(q) != 36 || q[8].text.len() != 0 || q[8].trail.len() != 0 { fail 3; }
        let old = take(q[1]);
        q[8] = move(old);
        if total(q) != 36 || q[1].score != 0 || q[8].score != 2 { fail 4; }
        if q[1].text.len() != 0 || q[8].trail.len() != 3 { fail 5; }
        resize(q, 0)?;
        return 0;
    }
}

pub fn trial() -> error with alloc {
    exercise()?;
    return 0;
}

fn main() -> error with alloc {
    trial()?;
    return 0;
}
"#;

fn options() -> arm64::Options<'static> {
    arm64::Options {
        entry: Some("main"),
        abi: arm64::Abi::Mixed,
        ranges: true,
        hooks: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    }
}

fn repacks(image: &Object) -> bool {
    image.relocations.iter().any(|r| r.name == "memmove")
}

#[test]
fn release_order_zero_initialization_and_failed_growth_survive_repacking() {
    let m = build(TRIAL).unwrap();
    let o = options();
    let mut image = arm64::compile(&m, &o).unwrap();
    assert!(repacks(&image));
    assert!(!repacks(&arm64::compile_without_search(&m, &o).unwrap()));
    image
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .name = "program".into();
    support::run(
        &image,
        concat!(
            include_str!("host.h"),
            r#"
extern size_t trial(void);
extern size_t program(void);
int main(void) {
    reset(0);
    require(program() == 0);
    clean();
    require(attempts == 20 && sizes[0] == 360 && sizes[19] == 360 && moved == 360);
    const size_t order[] = {20,9,6,2,18,8,16,7,14,6,12,5,10,4,8,3,4,1,360};
    require(releases == sizeof(order) / sizeof(*order));
    require(memcmp(order, release_order, sizeof(order)) == 0);
    for (size_t i = 1; i <= 20; ++i) {
        reset(i);
        require(trial() == ENOMEM && attempts == i);
        clean();
    }
    return 0;
}
"#
        ),
    );
}

#[test]
fn partial_views_contiguous_loans_and_library_objects_retain_their_layout() {
    let partial = TRIAL.replace("if total(q)", "if total(q[..])");
    let loan = TRIAL
        .replace(
            "fn total",
            "fn touch(x:&mut Item)->error { x.score=x.score; return 0; } fn total",
        )
        .replace("resize(q, 8)?;", "touch(q[0])?; resize(q, 8)?;");
    for source in [partial, loan] {
        let m = build(&source).unwrap();
        assert!(!repacks(&arm64::compile(&m, &options()).unwrap()));
    }
    let library = arm64::Options {
        entry: None,
        ..options()
    };
    let m = build(TRIAL).unwrap();
    assert!(!repacks(&arm64::compile(&m, &library).unwrap()));
}

#[test]
fn a_changed_view_replaces_dependent_fragments() {
    let o = options();
    let mut cache = arm64::Cache::default();
    let mut plain = arm64::Cache::default();
    let partial = TRIAL.replace("if total(q)", "if total(q[..])");
    for source in [TRIAL, &partial, TRIAL] {
        let m = build(source).unwrap();
        assert_eq!(
            cache.emit(&m, &o).unwrap().object,
            arm64::emit(&m, &o).unwrap()
        );
        assert_eq!(
            plain.emit_without_search(&m, &o).unwrap().object,
            arm64::compile_without_search(&m, &o)
                .unwrap()
                .encode(o.linux)
                .unwrap()
        );
    }
}
