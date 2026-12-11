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
    let (face, items) = (parsed(face)?, parsed(source)?);
    let known: Vec<syntax::Item> = theirs.iter().flatten().cloned().collect();
    let at = printed.unwrap_or_default();
    let printed = match printed {
        Some(p) => Some(std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?),
        None => None,
    };
    let text = match (kind, printed) {
        ("leaf", Some(p)) if let Some(t) = pel::sepmod::leaf(&face, &items, &known, at, &p, out)? => t,
        ("leaf", None) => pel::direct::code(&face, &items, &known)?,
        ("leaf", Some(p)) => pel::direct::proof(&face, &items, &known, &p)?,
        ("caller", None) => pel::caller::code(&face, &theirs, &items)?,
        ("caller", Some(p)) if let Some(t) = pel::sepmod::caller(&face, &theirs, &items, &known, at, &p, out)? => t,
        ("caller", Some(p)) => pel::caller::proof(&face, &theirs, &items, &known, &p)?,
        _ => return Err("the kind should be leaf or caller".into()),
    };
    write(out, Ok(text))
}

fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let worker = std::thread::Builder::new().stack_size(1 << 30).spawn(f);
    match worker.map(|w| w.join()) {
        Ok(Ok(v)) => v,
        _ => std::process::exit(101),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [c, path, ..] = &args[..] {
        if ["build", "approve", "door", "focus", "goal"].contains(&c.as_str()) {
            if let Err(e) = pel::exe::settings(Path::new(path)) {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
    }
    let run = move || match &args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["build", path] if Path::new(path).is_dir() => pel::project::build(path).and_then(|_| pel::exe::constant_time(Path::new(path))),
        ["approve", path] => pel::project::approve(path, None),
        ["approve", path, "--all"] => pel::project::approve(path, Some(true)),
        ["approve", path, "--main"] => pel::project::approve(path, Some(false)),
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
        _ => Err("usage: pel build <dir>\n       pel door <dir> <function>\n       pel goal <dir> <function> <label> [<proof>]\n       pel approve <dir> [--all | --main]".into()),
    };
    std::thread::spawn(|| loop {
        let pid = std::process::id().to_string();
        let kb = match std::fs::read_to_string("/proc/self/statm") {
            Ok(t) => t.split_whitespace().nth(1).and_then(|n| n.parse::<u64>().ok()).map(|n| n * 4),
            Err(_) => std::process::Command::new("/bin/ps")
                .args(["-o", "rss=", "-p", &pid])
                .output()
                .ok()
                .and_then(|o| String::from_utf8_lossy(&o.stdout).trim().parse::<u64>().ok()),
        };
        if kb.is_some_and(|k| k > 3 << 20) {
            eprintln!("error: pel itself went over 3GB of memory and stopped; this is a fault in pel, not in the program");
            std::process::exit(102);
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    });
    if let Err(e) = on_big_stack(run) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
