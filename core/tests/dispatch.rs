use pel_core::arm::{inspect, Insn};
use pel_core::parse::define;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Work(PathBuf);

impl Work {
    fn new(name: &str) -> Self {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("dispatch-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn run(&self, action: &str, source: &str, enabled: bool) {
        let path = self.0.join("program.pel");
        fs::write(&path, source).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pel-core"));
        cmd.env("PEL_DISPATCH", if enabled { "1" } else { "0" });
        cmd.arg(action).arg(path).arg(&self.0);
        if action == "whole-split" {
            cmd.arg(self.0.join("cache"));
        }
        let done = cmd.output().unwrap();
        assert!(
            done.status.success(),
            "{}",
            String::from_utf8_lossy(&done.stderr)
        );
    }

    fn compile(&self, source: &str, enabled: bool) -> Vec<u8> {
        self.run("compile", source, enabled);
        fs::read(self.0.join("body.bin")).unwrap()
    }

    fn hits(&self, source: &str, enabled: bool) -> usize {
        self.run("whole-split", source, enabled);
        let log = fs::read_to_string(self.0.join("search.txt")).unwrap();
        log.split_whitespace().next().unwrap().parse().unwrap()
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn execute(code: &[Insn], value: u64) -> (u64, usize) {
    use Insn::*;
    let mut r = [0u64; 32];
    r[0] = value;
    let mut flags = None;
    let mut at = 0;
    for count in 1..=code.len() {
        let mut advance = 4;
        match code[at] {
            Movz(d, n) => r[d as usize] = n.into(),
            Movk(d, i, n) => {
                let shift = 16 * i;
                let word = &mut r[d as usize];
                *word = *word & !(65535u64 << shift) | u64::from(n) << shift;
            }
            Cmp(a, b) => flags = Some(r[a as usize].cmp(&r[b as usize])),
            Beq(n) if flags.unwrap().is_eq() => advance = n,
            Bne(n) if flags.unwrap().is_ne() => advance = n,
            Bhs(n) if flags.unwrap().is_ge() => advance = n,
            Blo(n) if flags.unwrap().is_lt() => advance = n,
            Beq(_) | Bne(_) | Bhs(_) | Blo(_) => {}
            Jump(n) => advance = n,
            Ret => return (r[0], count),
            other => panic!("unexpected instruction {other:?}"),
        }
        at += advance as usize / 4;
    }
    panic!("unterminated comparison")
}

#[test]
fn sparse_keys_share_flags_and_only_replace_changed_lanes() {
    let site = Work::new("wide");
    let mut text = String::from("fn classify(x: usize) -> usize {\n");
    let mut pairs = Vec::new();
    for i in 0..19 {
        let index = (7 * i + 5) % 19;
        let base = if index < 9 {
            0x4712_1234_4321_1100
        } else {
            0xc4aa_9898_2345_6780
        };
        let key = base + index * 3;
        let result = i + 100;
        let test = if i % 2 == 0 {
            format!("{key} == x")
        } else {
            format!("x == {key}")
        };
        text.push_str(&format!("if {test} {{ return {result}; }}\n"));
        pairs.push((key, result));
    }
    text.push_str("return 42; }");
    let old = inspect(&site.compile(&text, false)).unwrap();
    let bytes = site.compile(&text, true);
    let code = inspect(&bytes).unwrap();
    assert!(code.len() < old.len());
    assert!(code.iter().any(|i| matches!(i, Insn::Movk(_, 0, _))));
    assert!(code
        .windows(2)
        .any(|ops| matches!(ops, [Insn::Beq(_), Insn::Bhs(_) | Insn::Blo(_)])));
    let exact = define(&text).unwrap();
    assert_eq!(site.compile(&exact.source, true), bytes);
    for (key, result) in pairs {
        assert_eq!(execute(&code, key).0, result);
        for miss in [key - 1, key + 1, 0, u64::MAX] {
            let (answer, steps) = execute(&code, miss);
            assert_eq!(answer, 42);
            assert!(steps * 2 < execute(&old, miss).1);
        }
    }
}

#[test]
fn ambiguous_or_effectful_conditions_keep_the_authored_order() {
    let site = Work::new("fallback");
    for test in ["x == 33333", "x == y + 1", "x == a[0]", "x < 12345"] {
        let text = format!(
            "fn select(x: usize, y: usize, a: &[u8]) -> usize {{
            if x == 11111 || x == 22222 {{ return 1; }}
            if x == 33333 {{ return 2; }}
            if {test} {{ return 3; }}
            if x == 55555 {{ return 4; }}
            return 5;
        }}"
        );
        assert_eq!(site.compile(&text, true), site.compile(&text, false));
    }
}

#[test]
fn the_dispatch_switch_invalidates_saved_searches() {
    let site = Work::new("cache");
    let source = "spec fn product(x: usize) -> usize { x * 7 }
        fn multiply(x: usize) -> usize requires x < 1000
          ensures result == product(x) { return x * 7; }";
    assert_eq!(site.hits(source, true), 0);
    assert!(site.hits(source, true) > 0);
    assert_eq!(site.hits(source, false), 0);
    assert!(site.hits(source, false) > 0);
    assert!(site.hits(source, true) > 0);
}

#[test]
fn a_shared_exit_keeps_its_definition_after_reordering() {
    use pel_core::{route, Goal, Route};
    let source = "fn category(x: usize) -> usize {
        let v = x;
        if v == 5178 || x == 5999 { return 8; }
        else if 65085 == x || v == 50420 { return 7; }
        else if v == 51695 || 5556 == x { return 42; }
        else { return x; }
    }";
    let exact = define(source).unwrap();
    let Route::Graph(unit) = route(&exact.source, Goal::Proof).unwrap() else {
        panic!("expected a control graph");
    };
    assert!(unit.whole());
    let site = Work::new("shared");
    assert_eq!(site.compile(source, true), unit.image);
    let changed = exact.source.replace("return 8;", "return 9;");
    assert_ne!(changed, exact.source);
    assert!(!matches!(route(&changed,Goal::Proof), Ok(Route::Graph(u)) if u.whole()));
}

#[test]
fn independent_results_share_one_return() {
    use pel_core::{route, Goal, Route};
    let source = "fn scale(k: usize) -> usize {
        if k == 19013 { return 10; }
        if k == 11173 || k == 3 { return 12; }
        if k == 34114 { return 99; }
        if k == 17999 { return 41; }
        if k == 90311 { return 88; }
        return 99;
    }";
    let site = Work::new("select");
    let bytes = site.compile(source, true);
    assert!(bytes.len() < site.compile(source, false).len());
    let exact = define(source).unwrap();
    let Route::Graph(unit) = route(&exact.source, Goal::Proof).unwrap() else {
        panic!("expected a control graph");
    };
    assert!(unit.whole());
    assert_eq!(bytes, unit.image);
    assert_eq!(unit.listing.matches("Ret").count(), 1);
    assert_eq!(unit.listing.matches("Csel ").count(), 5);
    let changed = exact.source.replace("return 10;", "return 11;");
    assert_ne!(changed, exact.source);
    assert!(!matches!(route(&changed, Goal::Proof), Ok(Route::Graph(u)) if u.whole()));
}
