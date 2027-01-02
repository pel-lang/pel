pub mod support;

use pel_compiler::{arm64, build};

const SOURCE: &str = r#"
struct State {
    total: usize,
    visits: usize,
}

pub fn read_value(value: usize) -> (usize, error) {
    if value == 7 { fail 34; }
    return (value * 2, 0);
}

fn inspect(x: usize) -> (usize, error) {
    let value = read_value(x)?;
    return (value + 1, 0);
}

fn apply(s: &mut State, x: usize) -> (usize, error) {
    s.visits = s.visits + 1;
    let y = inspect(x)?;
    s.total = s.total + y;
    return (s.total, 0);
}

fn main() -> error {
    let mut s = State { total: 9, visits: 0 };
    let mut model = 9;
    for i in 0..16 {
        match try apply(s, i) {
            ok(value) {
                if i == 7 { fail 1; }
                model = model + i * 2 + 1;
                if value != model { fail 2; }
            }
            error(code) {
                if i != 7 || code != 34 { fail 3; }
            }
        }
        if s.total != model || s.visits != i + 1 { fail 4; }
    }
    return 0;
}
"#;

#[test]
fn local_state_and_effects_survive_a_nested_call() {
    let module = build(SOURCE).unwrap();
    let name = "pel_local.apply";
    let options = arm64::Options {
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let inner = "pel_local.inspect";
    let names = [inner.to_owned()];
    let kept = arm64::Options {
        keep_calls: &names,
        ..options
    };
    let ordinary = arm64::program(&module, &options, true).unwrap();
    assert_eq!(ordinary.direct[name], 1);
    let selected = arm64::program(&module, &options, false).unwrap();
    assert!(selected.inlined.contains(name));
    assert!(!selected.direct.contains_key(name));
    assert_eq!(selected.direct["read_value"], 1);
    let retained = arm64::program(&module, &kept, false).unwrap();
    assert_eq!(retained.direct[inner], 1);
    assert_eq!(selected.direct.get(inner), None);
    let edited = build(&SOURCE.replace("value + 1", "value + 2")).unwrap();
    let caller = build(&SOURCE.replace("s.total + y", "s.total ^ y")).unwrap();
    let mut cache = arm64::Cache::default();
    for (input, config) in [
        (&module, &options),
        (&module, &options),
        (&edited, &options),
        (&module, &options),
        (&caller, &options),
        (&module, &options),
        (&module, &kept),
        (&module, &options),
    ] {
        let warm = cache.emit(input, config).unwrap();
        let fresh = arm64::program(input, config, false).unwrap();
        assert_eq!(warm.object, fresh.object);
        assert_eq!(warm.direct, fresh.direct);
        assert_eq!(warm.inlined, fresh.inlined);
    }
    for mut image in [
        arm64::compile(&module, &options).unwrap(),
        arm64::compile_without_search(&module, &options).unwrap(),
        arm64::compile(&module, &kept).unwrap(),
    ] {
        image
            .functions
            .iter_mut()
            .find(|f| f.name == "main")
            .unwrap()
            .name = "program".into();
        support::run(
            &image,
            "extern int program(void); int main(void) { return program(); }",
        );
    }
}
