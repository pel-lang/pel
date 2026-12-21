#![forbid(unsafe_code)]

use pel::{elab, modular, syntax, Res};
use std::path::Path;

fn parsed(path: &str) -> Res<Vec<syntax::Item>> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    syntax::parse(&text).map_err(|e| format!("{path}: {e}"))
}

fn typed(sets: &[&[syntax::Item]]) -> Res<()> {
    let mut items: Vec<syntax::Item> = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        let same = |old: &syntax::Item| match (old, item) {
            (syntax::Item::Spec(a), syntax::Item::Spec(b)) => a.name == b.name,
            (syntax::Item::Fn(a), syntax::Item::Fn(b)) => a.name == b.name,
            _ => false,
        };
        if !items.iter().any(same) {
            items.push(item.clone());
        }
    }
    elab::elaborate("module", &items)
}

fn write(out: &str, text: Res<String>) -> Res<()> {
    std::fs::write(out, text?).map_err(|e| format!("{out}: {e}"))?;
    println!("wrote {out}");
    Ok(())
}

fn interface(face: &str, out: &str, known: &[&str]) -> Res<()> {
    let mut old = vec![];
    for path in known {
        old.extend(parsed(path)?);
    }
    let items = parsed(face)?;
    typed(&[&old, &items])?;
    write(out, modular::interface(&items, &old))
}

fn direct(kind: &str, face: &str, source: &str, printed: Option<&str>, out: &str, rest: &[&str]) -> Res<()> {
    let theirs: Res<Vec<_>> = rest.iter().map(|t| parsed(t)).collect();
    let theirs = theirs?;
    let (face, mut items) = (parsed(face)?, parsed(source)?);
    let known: Vec<syntax::Item> = theirs.iter().flatten().cloned().collect();
    pel::direct::proof_calls(&face, &mut items, &known).map_err(|e| format!("{source}: {e}"))?;
    let at = printed.unwrap_or_default();
    let printed = match printed {
        Some(p) => Some(std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?),
        None => None,
    };
    let mut opened = None;
    if printed.is_some() {
        let path = Path::new(source).with_extension("steps");
        match std::fs::read_to_string(&path) {
            Ok(text) => opened = Some(modular::step_openings(&text).map_err(|e| format!("{}: {e}", path.display()))?),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{}: {e}", path.display())),
        }
    }
    let text = modular::with_openings(opened, || Ok(match (kind, printed) {
        ("leaf", Some(p)) if let Some(t) = pel::sepmod::leaf(&face, &items, &known, at, &p, out)? => t,
        ("leaf", None) => pel::direct::code(&face, &items, &known)?,
        ("leaf", Some(p)) => pel::direct::proof(&face, &items, &known, &p)?,
        ("caller", None) => pel::caller::code(&face, &theirs, &items)?,
        ("caller", Some(p)) if let Some(t) = pel::sepmod::caller(&face, &theirs, &items, &known, at, &p, out)? => t,
        ("caller", Some(p)) => pel::caller::proof(&face, &theirs, &items, &known, &p)?,
        _ => return Err("the kind should be leaf or caller".into()),
    }))?;
    write(out, Ok(text))
}

fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let stack = if cfg!(target_os = "linux") { 256 << 20 } else { 1 << 30 };
    let worker = std::thread::Builder::new().stack_size(stack).spawn(f);
    match worker.map(|w| w.join()) {
        Ok(Ok(v)) => v,
        Err(e) => {
            eprintln!("pel: could not start build worker: {e}");
            std::process::exit(1);
        }
        Ok(Err(_)) => std::process::exit(101),
    }
}

const HELP: &str = "Pel    ARM64 programs and portable functions with checked contracts

  pel layout FILE --json
  pel edit DIR [FUNCTION] [--keep]     check one body or read names from stdin, optionally keep proofs
  pel edit DIR --snapshot              check editor-provided revisions over stdin
  pel build DIR [--json] [--timeout SECONDS] [--memory-mb MIB]
  pel unit DIR FUNCTION [--interfaces DIR] -o NEW_DIR
  pel policy --units INTERFACES UNIT... -o NEW_FILE
  pel build --units INTERFACES UNIT... --policy FILE -o NEW_DIR
  pel policy --lib DIR -o NEW_FILE
  pel build --lib DIR --policy FILE -o NEW_DIR [--json]
  pel policy --app DIR -o NEW_DIR
  pel build --app DIR --policies DIR -o NEW_DIR [--json]
  pel verify --library DIR --policy FILE [--linked EXECUTABLE] [--json]
  pel report DIR [--json]               inspect a successful local build
  pel review DIR [--all | --main] [--json]
  pel approve DIR [--all | --main] [--expect SHA256]
  pel policy DIR -o NEW_FILE [--serve] [--pin-steps]
  pel model DIR -o NEW_FILE [--serve]   save shared model proofs
  pel pack DIR -o NEW_FILE [--serve] [--model FILE]
  pel verify BUNDLE --policy FILE [--model FILE] [--elf FILE] [--extract NEW_FILE] [--json]
  pel verify BUNDLE --policy FILE --symbol NAME [--object NEW_FILE | --mach-object NEW_FILE] [--linked EXECUTABLE ...] [--model FILE] [--json]
  pel verify --pair BUNDLE POLICY [--pair BUNDLE POLICY ...] [--model FILE] [--json]
  pel door DIR FUNCTION                 write the linker goal
  pel focus DIR FUNCTION LABEL          inspect a proof label
  pel goal DIR FUNCTION LABEL [PROOF]   check a supplied proof
  pel --help | --version

Retain the policy separately from delivered bundles. See docs/delivery.md.";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [c, path, ..] = &args[..] {
        if ["review", "approve", "door", "focus", "goal", "edit", "__unit", "__unit-link"].contains(&c.as_str())
            && !(c == "edit" && args.get(2).is_some_and(|s| s == "--snapshot")) {
            if let Err(e) = pel::exe::settings(Path::new(path)) {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
    }
    let run = move || match &args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["--help"] | ["-h"] | ["help"] => { println!("{HELP}"); Ok(()) }
        ["--version"] | ["-V"] => { println!("pel {}", env!("CARGO_PKG_VERSION")); Ok(()) }
        ["layout", path, "--json"] => {
            let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
            println!("{}", syntax::describe_layouts(&text).map_err(|e| format!("{path}: {e}"))?);
            Ok(())
        }
        ["build", "--help" | "-h"] => { println!("{HELP}"); Ok(()) }
        [action @ ("build" | "policy"), kind @ ("--lib" | "--app" | "--units"), rest @ ..] => pel::evidence::component(action, kind, rest),
        [action @ ("build" | "policy"), path, kind @ ("--lib" | "--app"), rest @ ..] => {
            let mut args = vec![*path];
            args.extend_from_slice(rest);
            pel::evidence::component(action, kind, &args)
        }
        ["__unit-link", dir, options @ ..] => pel::project::units::assemble(dir, options),
        ["__unit", path, name, "-o", out] => pel::project::edit::unit(path, name, out),
        ["unit", rest @ ..] => pel::evidence::component("unit", "--units", rest),
        ["edit", path] => pel::project::edit::run(path, None, false),
        ["edit", path, "--snapshot"] => pel::project::edit::snapshot(path),
        ["edit", path, "--keep"] => pel::project::edit::run(path, None, true),
        ["edit", path, name] => pel::project::edit::run(path, Some(name), false),
        ["edit", path, name, "--keep"] => pel::project::edit::run(path, Some(name), true),
        ["build", path] if Path::new(path).is_dir() => pel::project::build(path),
        ["build", path, options @ ..] if !options.is_empty() => pel::evidence::supervised(path, options),
        [action @ ("policy" | "model" | "pack"), path, "-o", output, rest @ ..] => pel::evidence::package(action, path, output, rest),
        ["verify", rest @ ..] => pel::evidence::verify(rest),
        ["report", path] => pel::evidence::report(Path::new(path), false),
        ["report", path, "--json"] => pel::evidence::report(Path::new(path), true),
        [action @ ("approve" | "review"), path, options @ ..] => pel::project::approval(path, action, options),
        ["door", path, name] => pel::project::door(path, name),
        ["focus", path, name, label] => pel::project::focus(path, name, label),
        ["goal", path, name, label] => pel::label::goal(path, name, label, None),
        ["goal", path, name, label, proof] => pel::label::goal(path, name, label, Some(proof)),
        ["interface", face, out, known @ ..] => interface(face, out, known),
        ["direct-code", kind, face, source, out, rest @ ..] => direct(kind, face, source, None, out, rest),
        ["direct-proof", kind, face, source, printed, out, rest @ ..] => direct(kind, face, source, Some(printed), out, rest),
        ["link", face, out, label, parts @ ..] => {
            parsed(face).and_then(|items| write(out, modular::link_modules(&items, label, parts)))
        }
        ["exe", image, out, mode @ ..] => std::fs::read(image)
            .map_err(|e| format!("{image}: {e}"))
            .and_then(|main| match mode {
                [] => pel::exe::executable(&main, pel::exe::Shape::Whole),
                ["split"] => pel::exe::executable(&main, pel::exe::Shape::Split),
                ["arena"] => pel::exe::executable(&main, pel::exe::Shape::Arena),
                ["words"] => pel::exe::executable(&main, pel::exe::Shape::Words),
                _ => Err("the mode should be split, arena or nothing".into()),
            })
            .and_then(|file| {
                std::fs::write(out, file).map_err(|e| format!("{out}: {e}"))?;
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(out, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("{out}: {e}"))
            }),
        _ => Err(HELP.into()),
    };
    std::thread::spawn(pel::pool::watch_memory);
    if let Err(e) = on_big_stack(run) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
