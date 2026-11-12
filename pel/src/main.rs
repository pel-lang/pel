#![forbid(unsafe_code)]

use pel::{elab, emit, lower, modular, prove, syntax, Res};
use pel_kernel::check::{Proof, Sequent};
use pel_kernel::interface::{compat_goals, hash};
use pel_kernel::logic::SpecFn;
use pel_kernel::package::{
    encode_compat, ledger, modules, on_big_stack, verify_compat, verify_link, Package, FORMAT,
};
use pel_kernel::semantics::obligations;
use std::path::Path;
use std::time::Instant;

fn prove_all(path: &str, goals: &[Sequent], specs: &[SpecFn]) -> Res<Vec<Proof>> {
    let mut proofs = vec![];
    for goal in goals {
        match prove::prove(goal, specs) {
            Ok(p) => proofs.push(p),
            Err(f) => {
                eprintln!("{path}:{}: not proved: {}", goal.line, goal.name);
                if f.exhausted {
                    eprintln!("    search budget ran out");
                } else {
                    for (name, value) in f.model {
                        eprintln!("    candidate {name} = {value}");
                    }
                }
            }
        }
    }
    match goals.len() - proofs.len() {
        0 => Ok(proofs),
        failed => Err(format!("{failed} of {} obligations are not proved", goals.len())),
    }
}

fn load(path: &str) -> Res<Package> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    Package::decode(&text).map_err(|e| format!("{path}: {e}"))
}

fn closure(dir: &Path, name: &str, open: &mut Vec<String>, out: &mut Vec<Package>) -> Res<()> {
    if out.iter().any(|p| p.module.name == name) {
        return Ok(());
    }
    if open.iter().any(|n| n == name) {
        return Err(format!("import cycle through {name}"));
    }
    let path = dir.join(name).with_extension("pelc");
    let package = load(&path.to_string_lossy())?;
    open.push(name.into());
    for (dep, _) in &package.module.imports {
        closure(dir, dep, open, out)?;
    }
    open.pop();
    out.push(package);
    Ok(())
}

fn load_all(path: &str) -> Res<Vec<Package>> {
    let path = Path::new(path);
    let name = path.file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?;
    let mut out = vec![];
    closure(path.parent().unwrap_or(Path::new("")), name, &mut vec![], &mut out)?;
    Ok(out)
}

fn compat(old: &str, new: &str, out: &str) -> Res<()> {
    let (a, b) = (load_all(old)?, load_all(new)?);
    let (specs, goals) =
        compat_goals(&modules(&a), &modules(&b)).map_err(|e| format!("not compatible: {e}"))?;
    let proofs = prove_all(new, &goals, &specs).map_err(|e| format!("not shown compatible: {e}"))?;
    let text = encode_compat(&proofs);
    let count = verify_compat(&a, &b, &text)?;
    std::fs::write(out, text).map_err(|e| e.to_string())?;
    println!("compatible: {count} obligations checked, wrote {out}");
    Ok(())
}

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
    elab::elaborate("module", &items, &modules(&[])).map(|_| ())
}

fn write(out: &str, text: Res<String>) -> Res<()> {
    std::fs::write(out, text?).map_err(|e| format!("{out}: {e}"))?;
    println!("wrote {out}");
    Ok(())
}

fn interface(face: &str, out: &str, known: &[&str]) -> Res<()> {
    let items = parsed(face)?;
    let mut old = vec![];
    for path in known {
        old.extend(parsed(path)?);
    }
    typed(&[&old, &items])?;
    write(out, modular::interface(&items, &old))
}

fn leaf(face: &str, source: &str, out: &str, known: &[&str]) -> Res<()> {
    let (face, items) = (parsed(face)?, parsed(source)?);
    let mut old = vec![];
    for path in known {
        old.extend(parsed(path)?);
    }
    typed(&[&old, &items, &face])?;
    write(out, modular::leaf(&face, &items, &old))
}

fn caller(face: &str, source: &str, out: &str, theirs: &[&str]) -> Res<()> {
    let (face, items) = (parsed(face)?, parsed(source)?);
    let theirs: Res<Vec<_>> = theirs.iter().map(|t| parsed(t)).collect();
    let theirs = theirs?;
    let mut sets: Vec<&[syntax::Item]> = theirs.iter().map(|t| t.as_slice()).collect();
    sets.extend([items.as_slice(), face.as_slice()]);
    typed(&sets)?;
    write(out, modular::caller(&face, &theirs, &items))
}

fn direct(kind: &str, face: &str, source: &str, printed: Option<&str>, out: &str, rest: &[&str]) -> Res<()> {
    let (face, items) = (parsed(face)?, parsed(source)?);
    let theirs: Res<Vec<_>> = rest.iter().map(|t| parsed(t)).collect();
    let theirs = theirs?;
    let known: Vec<syntax::Item> = theirs.iter().flatten().cloned().collect();
    let printed = match printed {
        Some(p) => Some(std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?),
        None => None,
    };
    let text = match (kind, printed) {
        ("leaf", None) => pel::direct::code(&face, &items, &known)?,
        ("leaf", Some(p)) => pel::direct::proof(&face, &items, &known, &p)?,
        ("caller", None) => pel::caller::code(&face, &theirs, &items)?,
        ("caller", Some(p)) => pel::caller::proof(&face, &theirs, &items, &known, &p)?,
        _ => return Err("the kind should be leaf or caller".into()),
    };
    write(out, Ok(text))
}

fn lowered(path: &str, out: &str, names: &[&str]) -> Res<()> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let items = syntax::parse(&src)?;
    let stem = Path::new(path).file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?;
    let text = lower::lower(&items, names)?;
    elab::elaborate(stem, &items, &modules(&[]))?;
    std::fs::write(out, &text).map_err(|e| format!("{out}: {e}"))?;
    println!("wrote {out}");
    Ok(())
}

fn build(path: &str, out: &str) -> Res<()> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let items = syntax::parse(&src)?;
    let stem = Path::new(path).file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?;
    let mut packages = vec![];
    for item in &items {
        if let syntax::Item::Import(line, name, _) = item {
            closure(Path::new(out), name, &mut vec![stem.into()], &mut packages)
                .map_err(|e| format!("line {line}: {e}"))?;
        }
    }
    let module = elab::elaborate(stem, &items, &modules(&packages))?;
    let (specs, goals) = obligations(&module)?;
    let start = Instant::now();
    let proofs = prove_all(path, &goals, &specs)?;
    let searched = start.elapsed();
    let package = Package { format: FORMAT.into(), module, proofs };
    let text = package.encode();
    let start = Instant::now();
    let package = Package::decode(&text)?;
    let count = package.verify()?;
    let checked = start.elapsed();
    packages.push(package);
    verify_link(&packages)?;
    let package = &packages[packages.len() - 1];
    let code = emit::rust(&package.module)?;
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let base = Path::new(out).join(stem);
    for (ext, data) in [("pelc", &text), ("rs", &code)] {
        std::fs::write(base.with_extension(ext), data).map_err(|e| e.to_string())?;
    }
    println!("{count} obligations proved in {searched:.1?}, checked in {checked:.1?}");
    println!("wrote {0}.pelc ({1} bytes) and {0}.rs", base.display(), text.len());
    println!("interface: {}", hash(&package.module)?);
    println!("trusted:");
    for line in ledger(&modules(&packages)) {
        println!("  - {line}");
    }
    println!("  - pel front end, for reading the source specification");
    println!("  - pel Rust emitter, rustc and LLVM, for the compiled program");
    println!("  - Rust callers obey requires clauses and pass valid bool values (0 or 1)");
    println!("  - linked Rust code does not break memory safety");
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let run = move || match &args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["build", path] if Path::new(path).is_dir() => pel::project::build(path),
        ["build", path] => build(path, "build"),
        ["build", path, out] => build(path, out),
        ["lower", path, out, names @ ..] if !names.is_empty() => lowered(path, out, names),
        ["interface", face, out, known @ ..] => interface(face, out, known),
        ["leaf", face, source, out, known @ ..] => leaf(face, source, out, known),
        ["caller", face, source, out, theirs @ ..] => caller(face, source, out, theirs),
        ["direct-code", kind, face, source, out, rest @ ..] => direct(kind, face, source, None, out, rest),
        ["direct-proof", kind, face, source, printed, out, rest @ ..] => direct(kind, face, source, Some(printed), out, rest),
        ["link", face, out, label, parts @ ..] => {
            parsed(face).and_then(|items| write(out, modular::link(&items, label, parts)))
        }
        ["compat", old, new, out] => compat(old, new, out),
        ["exe", image, out, mode @ ..] => std::fs::read(image)
            .map_err(|e| format!("{image}: {e}"))
            .and_then(|main| match mode {
                [] => pel::exe::executable(&main, false),
                ["split"] => pel::exe::executable(&main, true),
                _ => Err("the mode should be split or nothing".into()),
            })
            .and_then(|file| {
                std::fs::write(out, file).map_err(|e| format!("{out}: {e}"))?;
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(out, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("{out}: {e}"))
            }),
        _ => Err("usage: pel build <file.pel> [out-dir]\n       pel lower <file.pel> <out.thy> <function>...\n       pel compat <old.pelc> <new.pelc> <out.compat>".into()),
    };
    if let Err(e) = on_big_stack(run) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
