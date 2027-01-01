use pel_compiler::{build, contracts};
use std::{
    env, fs,
    io::{BufRead, BufReader, Read, Write},
    path::Path,
    process::{self, Command, Stdio},
    thread,
};

const DIGITS: &str = include_str!("../../examples/digits/main.pel");
const EXPECTED: &str = include_str!("../../examples/digits/output.peli");

const SELECT: &str = "pub fn shorten(pixels: &mut [u8]) -> usize {
    let mut n = 0;
    for p in 0..pixels.len() {
        let b = pixels[p];
        if b >= 160 {
            pixels[n] = b - 160;
            n = n + 1;
        }
    }
    return n;
}";

const UPDATE: &str = "pub fn lift(row: &mut [u8]) -> usize
    requires forall k in 0..row.len(): row[k] <= 95
{
    for p in 0..row.len() { row[p] = row[p] + 37; }
    return row.len();
}";

fn project(select: &str, update: &str) -> Result<String, String> {
    let module = build(&format!("{select}\n{update}")).unwrap();
    contracts::chain(&module, 0, 1)
}

#[test]
fn the_update_reads_the_selected_value_and_the_rank_counts_original_inputs() {
    let page = project(SELECT, UPDATE).unwrap();
    assert_eq!(
        page,
        EXPECTED
            .replace("data", "pixels")
            .replace("<= 9", ">= 160")
            .replace("+ 48", "- 123")
    );
    let false_post = UPDATE.replacen("\n{", "\n    ensures result == 0\n{", 1);
    let changed = SELECT.replace("usize {", "usize ensures result == 17 {");
    assert_eq!(project(&changed, &false_post).unwrap(), page);
    let renamed = SELECT
        .replace("shorten", "output")
        .replace("pixels", "count");
    let page = project(&renamed, UPDATE).unwrap();
    assert!(page.contains("fn output_(count: &mut [u8])"));
    assert!(page.contains("result == old(count_(count, count.len()))"));
}

#[test]
fn no_unaccounted_checks_or_partial_effects() {
    for select in [
        SELECT.replace("usize {", "usize requires pixels.len() > 0 {"),
        SELECT.replace("b - 160", "b - 161"),
        SELECT.replace("n + 1", "n + 2"),
    ] {
        assert!(project(&select, UPDATE).is_err(), "{select}");
    }
    for update in [
        UPDATE.replace("<= 95", "< 95"),
        UPDATE.replace("+ 37", "+ 161"),
        UPDATE.replace("requires ", "requires row.len() > 0, "),
        UPDATE.replace("row[p] + 37", "row[0]"),
        UPDATE.replace("return row.len()", "return 1"),
        UPDATE.replace("row[p] + 37", "row[p] % 3"),
    ] {
        assert!(project(SELECT, &update).is_err(), "{update}");
    }
    assert!(project(UPDATE, SELECT).is_err());
}

#[test]
fn watch_rebuilds_the_proposal_separately_from_other_claims_and_code() {
    let dir = env::temp_dir().join(format!(
        "pel-chain-{}-{:?}",
        process::id(),
        thread::current().id()
    ));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.pel");
    let frame = dir.join("build");
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib");
    let claim = frame.join("claim-chain.peli");
    let error = frame.join("claim-chain.error");
    for private in [false, true] {
        let (first, second, original) = if private {
            ("main.digits", "main.ascii", DIGITS.replace("pub fn", "fn"))
        } else {
            ("digits", "ascii", DIGITS.to_owned())
        };
        let flags: &[&str] = if private { &["--without-search"] } else { &[] };
        let mut child = Command::new(env!("CARGO_BIN_EXE_pel-compiler"))
            .arg("watch-build")
            .arg(&source)
            .arg(&library)
            .arg("macos")
            .arg(&frame)
            .args(flags)
            .args([
                "--claim-result",
                first,
                "--claim-chain",
                first,
                second,
                "--claim",
                second,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let mut request = |text: &str| {
            fs::write(&source, text).unwrap();
            child.stdin.as_mut().unwrap().write_all(b"?").unwrap();
            let mut line = String::new();
            out.read_line(&mut line).unwrap();
            let (status, len) = line.trim_end().split_once(' ').unwrap();
            let mut reply = vec![0u8; len.parse().unwrap()];
            out.read_exact(&mut reply).unwrap();
            assert_eq!(status, "built", "{}", String::from_utf8_lossy(&reply));
            assert!(frame.join("unit.o").is_file());
            assert!(frame.join("claim-0.peli").is_file());
        };
        request(&original);
        assert_eq!(fs::read_to_string(&claim).unwrap(), EXPECTED);
        assert!(!error.exists());
        assert!(frame.join("claim-1.error").is_file());
        fs::remove_dir_all(&frame).unwrap();

        request(&original.replace("data[i] <= 9", "data[i] <= 8"));
        assert!(!claim.exists());
        assert!(fs::read_to_string(&error)
            .unwrap()
            .contains("reject a byte"));
        fs::remove_dir_all(&frame).unwrap();

        request(&original.replace("+ 48", "+ 47"));
        assert!(!error.exists());
        assert_eq!(
            fs::read_to_string(&claim).unwrap(),
            EXPECTED.replace("+ 48", "+ 47")
        );
        fs::remove_dir_all(&frame).unwrap();

        request(&original.replace("ascii", "convert"));
        assert!(!claim.exists());
        assert!(fs::read_to_string(&error).unwrap().contains("ascii"));
        fs::remove_dir_all(&frame).unwrap();
        assert!(child.wait().unwrap().success());
    }
    fs::remove_dir_all(&dir).unwrap();
}
