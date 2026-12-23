use pel_core::Goal;
use std::{env, fs, path::Path, process::ExitCode};
fn run() -> Result<(), String> {
    let argv = env::args().collect::<Vec<_>>();
    if let [_, action, level, source, out, rest @ ..] = argv.as_slice() {
        if action == "caller" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let level = level.parse().map_err(|_| "expected a call depth")?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            let save = |name: &str, data: &[u8]| {
                fs::write(out.join(name), data).map_err(|e| e.to_string())
            };
            match rest {
                [saved] => {
                    return save(
                        "policy.thy",
                        pel_core::module::contract(level, &source, saved)?.as_bytes(),
                    )
                }
                [dependency, saved, place] => {
                    let dependency = fs::read_to_string(dependency).map_err(|e| e.to_string())?;
                    let layer = pel_core::module::caller(
                        level,
                        &source,
                        &dependency,
                        saved,
                        place == "outer",
                    )?;
                    save("interface.peli", layer.interface.as_bytes())?;
                    save("saved", layer.saved.to_string().as_bytes())?;
                    save("origins.tsv", layer.origins.as_bytes())?;
                    save("front.bin", &layer.image)?;
                    save("policy.thy", layer.policy.as_bytes())?;
                    save("caller.thy", layer.proof.as_bytes())?;
                    return save("assembly.thy", layer.assembly.as_bytes());
                }
                _ => {
                    return Err("expected an import, its preserved registers and a position".into())
                }
            }
        }
    }
    if let [_, action, relation, out, rest @ ..] = argv.as_slice() {
        if action == "prefix" || action == "fold" {
            let dir = Path::new(out);
            let text = fs::read_to_string(relation).map_err(|e| e.to_string())?;
            let source = match rest {
                [] => None,
                [input] => Some(pel_core::reference(
                    &fs::read_to_string(input).map_err(|e| e.to_string())?,
                )?),
                _ => return Err("expected at most one source for a relation proof".into()),
            };
            let (policy, proof) = if action == "prefix" {
                let rule = pel_core::prefix::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            } else {
                let rule = pel_core::fold::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            };
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            fs::write(dir.join("policy.thy"), policy).map_err(|e| e.to_string())?;
            if let Some(proof) = proof {
                fs::write(dir.join("client.thy"), proof?).map_err(|e| e.to_string())?;
            }
            return Ok(());
        }
    }
    if let [_, action, image, source, out, stored @ ..] = argv.as_slice() {
        let goal = match action.as_str() {
            "prove" => Some(Goal::Proof),
            "split" => Some(Goal::Apart),
            _ => None,
        };
        if let Some(goal) = goal {
            if let [folder, again @ ..] = stored {
                pel_core::flow::cache::open(Path::new(folder), again);
            }
            let bytes = fs::read(image).map_err(|e| e.to_string())?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            if let Ok(pel_core::Route::Graph(unit)) = pel_core::route(&source, goal) {
                if unit.image == bytes {
                    if unit.candidate.is_empty() {
                        return Err(pel_core::OPEN.into());
                    }
                    fs::create_dir_all(out).map_err(|e| e.to_string())?;
                    let out = Path::new(out);
                    fs::write(out.join("search.txt"), pel_core::flow::cache::close())
                        .map_err(|e| e.to_string())?;
                    fs::write(out.join("reasons.txt"), unit.reasons).map_err(|e| e.to_string())?;
                    let rows = unit.files.iter().map(|f| {
                        let (proves, uses) = (f.proves.join(","), f.uses.join(","));
                        format!("{}\t{}\t{proves}\t{uses}\n", f.name, f.text.len())
                    });
                    let rows = rows.collect::<String>();
                    fs::write(out.join("pieces.txt"), rows).map_err(|e| e.to_string())?;
                    let texts = fs::File::create(out.join("pieces.thy"));
                    let mut texts = texts.map_err(|e| e.to_string())?;
                    for file in &unit.files {
                        let bytes = file.text.as_bytes();
                        std::io::Write::write_all(&mut texts, bytes).map_err(|e| e.to_string())?;
                    }
                    return fs::write(out.join("candidate.thy"), unit.candidate)
                        .map_err(|e| e.to_string());
                }
                if pel_core::reference(&source).is_err() {
                    return Err("the image differs from the compiled control graph".into());
                }
            }
            let code = pel_core::arm::inspect(&bytes)?;
            let sig = pel_core::parse::parse(&source)?.signature;
            sig.exported()?;
            let proof = pel_core::evidence::evidence(&code, &sig)?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            for name in ["search.txt", "reasons.txt", "pieces.txt", "pieces.thy"] {
                fs::write(Path::new(out).join(name), "").map_err(|e| e.to_string())?;
            }
            return fs::write(Path::new(out).join("candidate.thy"), proof)
                .map_err(|e| e.to_string());
        }
    }
    if let [_, action, source, name, out, used @ ..] = argv.as_slice() {
        if action == "select" {
            let read = |path: &String| fs::read_to_string(path).map_err(|e| e.to_string());
            let source = read(source)?;
            let used = used.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let used = used.iter().map(String::as_str).collect::<Vec<_>>();
            let chosen = pel_core::parse::module::select(&source, name, &used)?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            return fs::write(Path::new(out).join("chosen.pel"), chosen).map_err(|e| e.to_string());
        }
    }
    let [_, action, input, out, callers @ ..] = argv.as_slice() else {
        return Err("expected a command, source and output directory".into());
    };
    let compile = matches!(action.as_str(), "compile" | "compile-scalar");
    if !callers.is_empty() && !compile {
        return Err("unexpected arguments".into());
    }
    let out = Path::new(out);
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let src = fs::read_to_string(input).map_err(|e| e.to_string())?;
    if matches!(action.as_str(), "interface" | "implement") {
        let declaration = pel_core::declaration(&src)?;
        let (policy, proof) = declaration.interface(action == "implement")?;
        fs::write(out.join("policy.thy"), policy).map_err(|e| e.to_string())?;
        if let Some(proof) = proof {
            fs::write(out.join("client.thy"), proof).map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    if action == "scan" {
        let scanner = pel_core::prefix::scanner(&src)?;
        return fs::write(out.join("scan.pel"), scanner).map_err(|e| e.to_string());
    }
    let goal = match action.as_str() {
        "reference" => Goal::Outline,
        "compile-scalar" => Goal::Scalar,
        _ => Goal::Image,
    };
    if callers.is_empty() && (compile || action == "reference") {
        if let pel_core::Route::Graph(unit) = pel_core::route(&src, goal)? {
            let save = |name: &str, data: &[u8]| {
                fs::write(out.join(name), data).map_err(|e| e.to_string())
            };
            if compile {
                save("body.bin", &unit.image)?;
                return save("body.txt", unit.listing.as_bytes());
            }
            if unit.candidate.is_empty() {
                return Err(pel_core::OPEN.into());
            }
            save("reference.thy", unit.reference.as_bytes())?;
            save("demands.thy", unit.demands.as_bytes())?;
            save("source.thy", unit.source.as_bytes())?;
            return save("origins.tsv", unit.origins.as_bytes());
        }
    }
    if compile {
        let texts = callers
            .iter()
            .map(fs::read_to_string)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let stack = texts.iter().map(String::as_str).collect::<Vec<_>>();
        let program = pel_core::module::Program::parse(&src, &stack)?;
        let code = if action == "compile-scalar" {
            program.scalar()?
        } else {
            program.compile()?
        };
        fs::write(out.join("body.bin"), pel_core::arm::bytes(&code)).map_err(|e| e.to_string())?;
        let listing = code.iter().map(|i| i.term()).collect::<Vec<_>>().join("\n");
        return fs::write(out.join("body.txt"), listing + "\n").map_err(|e| e.to_string());
    }
    let m = pel_core::reference(&src)?;
    match action.as_str() {
        "reference" => {
            let p = m.contract()?;
            for (name, text) in [
                ("reference.thy", p.reference),
                ("demands.thy", p.demands),
                ("source.thy", p.proof),
                ("origins.tsv", p.origins),
            ] {
                fs::write(out.join(name), text).map_err(|e| e.to_string())?;
            }
        }
        _ => return Err(format!("unknown command {action}")),
    }
    println!(
        "{}: {} values, {} stores, {} obligations",
        m.name,
        m.values.len(),
        m.stores.len(),
        m.checks.len()
    );
    Ok(())
}
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
