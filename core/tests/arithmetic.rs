use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Work(PathBuf);

impl Work {
    fn new(name: &str) -> Self {
        let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("arithmetic-{name}-{}", std::process::id()));
        fs::create_dir_all(&folder).unwrap();
        Self(folder)
    }

    fn render(&self, source: &str, action: &str, scale: Option<&str>, without: bool) -> Vec<u8> {
        let program = self.0.join("input.pel");
        fs::write(&program, source).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pel-core"));
        cmd.env_remove("PEL_SCALE").env_remove("PEL_LANE_SCALE");
        if let Some(enabled) = scale {
            cmd.env("PEL_SCALE", enabled);
        }
        if without {
            cmd.args(["--without", "range"]);
        }
        let made = cmd.arg(action).arg(program).arg(&self.0).output().unwrap();
        assert!(
            made.status.success(),
            "{}",
            String::from_utf8_lossy(&made.stderr)
        );
        fs::read(self.0.join("body.bin")).unwrap()
    }

    fn selected(&self, source: &str) -> String {
        let plain = self.render(source, "execution", None, false);
        let same = |name| fs::read(self.0.join(name)).unwrap();
        let reference = same("reference.thy");
        let demands = same("demands.thy");
        assert_eq!(plain, self.render(source, "compile", Some("0"), false));
        assert_eq!(plain, self.render(source, "compile", Some("1"), true));
        let chosen = self.render(source, "compile", Some("1"), false);
        assert_ne!(plain, chosen);
        assert_eq!(chosen, self.render(source, "execution", Some("1"), false));
        assert_eq!(reference, same("reference.thy"));
        assert_eq!(demands, same("demands.thy"));
        assert!(String::from_utf8(same("facts.txt"))
            .unwrap()
            .contains("\trange\t"));
        String::from_utf8(same("body.txt")).unwrap()
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn precision_depends_on_every_use_and_on_the_admitted_domain() {
    let work = Work::new("bounds");
    let source = "fn split(n: usize) -> (usize, usize) requires n <= 4095 { return (n / 17, n); }";
    let short = work.selected(source);
    assert!(short.contains("Dp3 1 6 0"));
    assert_eq!(short.matches("Movw").count(), 1);
    let wide = work.selected(&source.replace("4095", "4096"));
    assert_eq!(wide.matches("Movw").count(), 2);
    let guarded = source.replace("requires n <= 4095 {", "{ if n > 4095 { return (0, 0); }");
    assert_eq!(work.selected(&guarded).matches("Movw").count(), 1);
    let both = guarded.replace("return (0, 0)", "return (n / 17, 0)");
    for original in [
        source.replace("requires n <= 4095", ""),
        source.replace("requires n <= 4095", "ensures n <= 4095"),
        source.replace("requires n <= 4095 {", "{ assert n <= 4095;"),
        source.replace("4095", "4294967295"),
        both,
        source.replace("/ 17", "/ 16"),
    ] {
        assert_eq!(
            work.render(&original, "compile", None, false),
            work.render(&original, "compile", Some("1"), false)
        );
    }
}

#[test]
fn multiply_subtract_reuses_a_checked_quotient_in_a_byte_loop() {
    let source = r#"fn bins(dst: &mut [u8], src: &[u8]) -> usize
    requires src.len() <= dst.len()
    ensures result == src.len(),
        forall j in 0..result: dst[j] == src[j] % 10,
        forall j in result..dst.len(): dst[j] == old(dst[j])
{
    for i in 0..src.len() {
        dst[i] = src[i] % 10;
    }
    return src.len();
}"#;
    let chosen = Work::new("mod").selected(source);
    assert!(!chosen.contains("Udiv"));
    assert!(chosen.contains("Dp3 1 6 0"));
    assert!(chosen.contains("Dp3 1 0 1"));
}
