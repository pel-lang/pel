use std::{env, fs, path::Path, process::ExitCode};
fn run() -> Result<(), String> {
    let argv = env::args().collect::<Vec<_>>();
    if let [_, action, relation, out, rest @ ..] = argv.as_slice() {
        if action == "prefix" {
            let dir = Path::new(out);
            let rule = pel_core::prefix::Rule::parse(
                &fs::read_to_string(relation).map_err(|e| e.to_string())?,
            )?;
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            fs::write(dir.join("policy.thy"), rule.policy()).map_err(|e| e.to_string())?;
            match rest {
                [] => return Ok(()),
                [input] => {
                    let source = fs::read_to_string(input).map_err(|e| e.to_string())?;
                    return fs::write(
                        dir.join("client.thy"),
                        rule.proof(&pel_core::reference(&source)?)?,
                    )
                    .map_err(|e| e.to_string());
                }
                _ => return Err("expected at most one source for a prefix proof".into()),
            }
        }
    }
    if let [_, action, image, source, out] = argv.as_slice() {
        if action == "prove" {
            let bytes = fs::read(image).map_err(|e| e.to_string())?;
            let code = pel_core::arm::inspect(&bytes)?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let sig = pel_core::parse::parse(&source)?.signature;
            sig.validate()?;
            let proof = pel_core::evidence::evidence(&code, &sig)?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            return fs::write(Path::new(out).join("candidate.thy"), proof)
                .map_err(|e| e.to_string());
        }
    }
    let [_, action, input, out] = argv.as_slice() else {
        return Err("expected a command, source and output directory".into());
    };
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
        "compile" => {
            let code = pel_core::arm::compile(&m)?;
            fs::write(out.join("body.bin"), pel_core::arm::bytes(&code))
                .map_err(|e| e.to_string())?;
            let listing = code.iter().map(|i| i.term()).collect::<Vec<_>>().join("\n");
            fs::write(out.join("body.txt"), listing + "\n").map_err(|e| e.to_string())?;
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
