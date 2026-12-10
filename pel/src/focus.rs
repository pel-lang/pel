use crate::Res;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn run(exe: &Path, out: &Path, name: &str, deps: &[PathBuf], thy: &Path, label: &str) -> Res<()> {
    let text = std::fs::read_to_string(thy).map_err(|e| format!("{}: {e}", thy.display()))?;
    let uses = crate::trimuse::trim(deps, &text);
    let unit = format!("{name}_focus");
    let record = out.join(format!("{unit}_body"));
    let _ = std::fs::remove_file(record.with_extension("labels.tsv"));
    let _ = std::fs::remove_dir_all(record.with_extension("goals"));
    let places = out.join(format!("{name}.places"));
    let _ = std::fs::write(&places, crate::sepgen::place_list(name));
    let cert = out.join(format!("{unit}.cert"));
    let _ = std::fs::copy(out.join(format!("{name}.cert")), &cert);
    let lib = out.join(format!("{unit}.lib"));
    let mut cmd = Command::new(exe);
    cmd.env("PEL_LABEL_RECORD", &record)
        .env("PEL_LABEL_CERT", &cert)
        .env("PEL_PLACES", &places)
        .env("PEL_FOCUS", label)
        .env_remove("PEL_STATS");
    if std::env::var("PEL_LABEL_STEPS").is_err() {
        cmd.env("PEL_LABEL_STEPS", crate::sepgen::flowgen::steps());
    }
    let given = out.join(format!("{name}_body.given"));
    if given.exists() {
        cmd.env("PEL_LABEL_GIVEN", &given);
    }
    for u in &uses {
        cmd.arg("--use").arg(u);
    }
    let trace = out.join(format!("{unit}.holproof"));
    cmd.arg("--save").arg(&lib).arg(thy).arg("--export").arg(&trace);
    println!("  focus on label {label} of {name}");
    let start = std::time::Instant::now();
    let got = cmd.output().map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
    let secs = start.elapsed().as_secs_f64();
    let said = String::from_utf8_lossy(&got.stderr).to_string() + &String::from_utf8_lossy(&got.stdout);
    let _ = std::fs::remove_file(&lib);
    let _ = std::fs::remove_file(&trace);
    let _ = std::fs::remove_file(out.join(format!("{unit}.holproof.part")));
    let _ = std::fs::remove_file(&cert);
    let _ = std::fs::remove_file(out.join(format!("{unit}.cert.run")));
    let rows = crate::label::rows(out, &unit);
    let row = rows.iter().rev().find(|r| r.name == label);
    match (said.find("[focus] "), row) {
        (Some(at), Some(r)) => {
            let head = said[at..].lines().next().unwrap_or_default().trim_start_matches("[focus] ").to_string();
            println!("  {head} ({secs:.1} s in all)");
            match r.status.as_str() {
                "proved" | "replayed" | "given" => {
                    println!("  the rest of {name} was not proved (the other labels were admitted); run `pel build` for the whole proof");
                    Ok(())
                }
                _ => {
                    let why: Vec<&str> = said[at..].lines().skip(1).filter(|l| !l.trim().is_empty()).take(12).collect();
                    Err(format!("{name}: label {label} is not proved:\n  {}\n  the goal: `pel goal {} {name} {label}`", why.join("\n  "), out.parent().unwrap_or(Path::new(".")).display()))
                }
            }
        }
        _ => {
            let mut names: Vec<String> = vec![];
            for r in &rows {
                let stem = r.name.rsplit_once('.').filter(|(_, n)| n.parse::<u32>().is_ok()).map_or(r.name.as_str(), |(s, _)| s);
                let count = rows.iter().filter(|x| x.name == stem || x.name.rsplit_once('.').is_some_and(|(s, n)| s == stem && n.parse::<u32>().is_ok())).count();
                let shown = match count {
                    1 => stem.to_string(),
                    n => format!("{stem} (and .2 to .{n})"),
                };
                if !names.contains(&shown) {
                    names.push(shown);
                }
            }
            let first: Vec<&str> = said.lines().filter(|l| !l.trim().is_empty()).take(8).collect();
            Err(format!("{name}: the proof did not reach label {label} ({secs:.1} s)\n  {}\n  labels it passed: {}", first.join("\n  "), names.join(", ")))
        }
    }
}
