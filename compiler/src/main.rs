mod application;
use pel_compiler::{implement, llvm};
use std::env;
use std::fs;
use std::io::Write;
use std::process::{Command, ExitCode, Stdio};

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let next = |args: &mut std::iter::Skip<std::env::Args>| {
        args.next().ok_or_else(|| String::from("missing argument"))
    };
    let mode = next(&mut args)?;
    if mode == "project" {
        return application::run(args);
    }
    if mode == "serve" {
        if args.next().is_some() {
            return Err("serve takes only standard input".into());
        }
        return pel_compiler::workspace::server::serve(
            std::io::stdin().lock(),
            std::io::stdout().lock(),
        )
        .map_err(|e| e.to_string());
    }
    let mut path = None;
    let mut selection = None;
    let mut entry = None;
    let mut linux = cfg!(target_os = "linux");
    let mut hooks = false;
    let mut assume_inputs = false;
    let mut policy = false;
    let mut ranges = false;
    let mut share_brands = false;
    let mut address = llvm::Address::default();
    let mut abi = llvm::Abi::default();
    let mut stack = None;
    let mut opt = String::from("3");
    let mut files = Vec::new();
    let mut pages = Vec::new();
    let mut claims = Vec::new();
    let mut bindings = std::collections::BTreeMap::new();
    let mut target = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-o" | "--out" => path = Some(next(&mut args)?),
            "--entry" => entry = Some(next(&mut args)?),
            "--select" => selection = Some((next(&mut args)?, next(&mut args)?)),
            "--assume-inputs" => assume_inputs = true,
            "--policy" => policy = true,
            "--contract" => {
                let name = next(&mut args)?;
                claims.push(fs::read_to_string(&name).map_err(|e| format!("{name}: {e}"))?);
            }
            "--bind" => {
                let module = next(&mut args)?;
                let function = next(&mut args)?;
                let name = next(&mut args)?;
                let text = fs::read_to_string(&name).map_err(|e| format!("{name}: {e}"))?;
                if bindings
                    .insert((module.clone(), function.clone()), text)
                    .is_some()
                {
                    return Err(format!("repeated binding for '{module}.{function}'"));
                }
            }
            "--import" => {
                let name = next(&mut args)?;
                let text = fs::read_to_string(&name).map_err(|e| format!("{name}: {e}"))?;
                pages.push((name, text));
            }
            "--hooks" => hooks = true,
            "--stack" => {
                stack = Some(
                    next(&mut args)?
                        .parse::<u64>()
                        .map_err(|_| "invalid stack size")?,
                )
            }
            "--ranges" => ranges = true,
            "--share-brands" => share_brands = true,
            "--abi" => {
                abi = match next(&mut args)?.as_str() {
                    "fields" => llvm::Abi::Fields,
                    "indirect" => llvm::Abi::Indirect,
                    "mixed" => llvm::Abi::Mixed,
                    _ => return Err("invalid private calling convention".into()),
                };
            }
            "--address" => {
                address = match next(&mut args)?.as_str() {
                    "native" => llvm::Address::Native,
                    "load-index" => llvm::Address::LoadIndex,
                    "index" => llvm::Address::Index,
                    "load-offset" => llvm::Address::LoadOffset,
                    "offset" => llvm::Address::Offset,
                    _ => return Err("unknown address selection".into()),
                };
            }
            "--opt" => opt = next(&mut args)?,
            "--target" => {
                let name = next(&mut args)?;
                linux = match name.as_str() {
                    "aarch64-linux-gnu" => true,
                    "arm64-apple-macos" => false,
                    _ => return Err("unsupported ABI".into()),
                };
                target = Some(name);
            }
            _ if arg.starts_with('-') => return Err(format!("unknown flag '{arg}'")),
            _ => files.push(arg),
        }
    }
    if files.is_empty() {
        return Err("expected one or more source files".into());
    }
    if !matches!(opt.as_str(), "0" | "1" | "2" | "3" | "s" | "z") {
        return Err("invalid optimization level".into());
    }
    if !claims.is_empty() && selection.is_some() {
        return Err("use --contract with the ordered source files or --bind MODULE FUNCTION FILE with --select".into());
    }
    if !bindings.is_empty() && selection.is_none() {
        return Err("use --bind with --select".into());
    }
    let many = files.len() > 1;
    let mut source = String::new();
    let mut workspace = pel_compiler::workspace::Workspace::default();
    let mut seen = std::collections::BTreeSet::new();
    let mut add = |file: &str, text: &str, interface: bool| -> Result<(), String> {
        let module = std::path::Path::new(file)
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or("invalid module file")?;
        if !seen.insert(module.to_owned()) {
            return Err(format!("repeated module '{module}'"));
        }
        if interface {
            workspace.policy(workspace.revision(), module, text)?;
        } else {
            workspace.set(workspace.revision(), module, text)?;
        }
        Ok(())
    };
    for file in files {
        let s = fs::read_to_string(&file).map_err(|e| format!("{file}: {e}"))?;
        if selection.is_some() {
            add(&file, &s, false)?;
        } else {
            if many && !policy {
                pel_compiler::parse::complete_file(&s).map_err(|e| format!("{file}: {e}"))?;
            }
            source.push_str(&s);
            source.push('\n');
        }
    }
    if selection.is_some() {
        for (file, text) in &pages {
            add(file, text, true)?;
        }
    }
    let emit = |s: String| {
        if let Some(p) = &path {
            fs::write(p, s).map_err(|e| e.to_string())
        } else {
            print!("{s}");
            Ok(())
        }
    };
    if policy {
        if many
            || mode != "proposal"
            || entry.is_some()
            || selection.is_some()
            || stack.is_some()
            || !pages.is_empty()
            || !claims.is_empty()
        {
            return Err("use proposal --policy with a single receiver declaration".into());
        }
        return emit(pel_compiler::proposal::from_policy(&source)?);
    }
    let graph = if let Some((module, symbol)) = selection {
        if entry.as_ref().is_some_and(|e| e != &symbol) {
            return Err("entry differs from selected function".into());
        }
        for ((owner, name), text) in &bindings {
            workspace.bind(workspace.revision(), owner, name, text)?;
        }
        let request = workspace.snapshot(&module, &symbol)?;
        for contract in request.contracts() {
            let key = (contract.module.clone(), contract.name.clone());
            if bindings.remove(&key).as_deref() != Some(contract.text.as_ref()) {
                return Err(format!("unexpected contract for '{}.{}'", key.0, key.1));
            }
        }
        if let Some((owner, name)) = bindings.keys().next() {
            return Err(format!("unused --bind for '{owner}.{name}'"));
        }
        request.compile(share_brands)?
    } else {
        implement(
            &source,
            &pages.iter().map(|(_, s)| s.as_str()).collect::<Vec<_>>(),
            &claims.iter().map(String::as_str).collect::<Vec<_>>(),
            share_brands,
        )?
    };
    for op in graph.graphs.iter().filter_map(|g| g.interface.as_ref()) {
        eprintln!(
            "open import '{}' requires independent evidence and caller obligations",
            op.name
        );
    }
    if mode == "check" {
        return Ok(());
    }
    if mode == "obligations" {
        return emit(graph.obligations());
    }
    if mode == "dump" {
        return emit(graph.info());
    }
    if mode == "ranges" {
        let report = graph
            .graphs
            .iter()
            .map(|f| pel_compiler::range::plan(f).report(f))
            .collect::<String>();
        return emit(report);
    }
    if mode == "page" {
        let name = entry.as_ref().ok_or("page needs --entry")?;
        let id = graph
            .find(name)
            .ok_or_else(|| format!("unknown public symbol '{name}'"))?;
        if let Some(claim) = &graph.graphs[id].contract.selected {
            graph.graphs[id].require_plain_image()?;
            if stack.is_some() {
                return Err("a selected contract already determines the stack condition".into());
            }
            return emit(claim.text.clone());
        }
        return emit(pel_compiler::contracts::page(
            &graph.graphs[id],
            stack.ok_or("provide --stack BYTES")?,
        )?);
    }
    if stack.is_some() {
        return Err("--stack applies to page export only".into());
    }
    if mode == "proposal" {
        let name = entry.as_ref().ok_or("proposal needs --entry")?;
        let id = graph
            .find(name)
            .ok_or_else(|| format!("unknown public symbol '{name}'"))?;
        return emit(pel_compiler::proposal::synthesize(&graph.graphs[id])?);
    }
    let ir = llvm::emit(
        &graph,
        &llvm::Options {
            entry: entry.as_deref(),
            assume_inputs,
            ranges,
            address,
            abi,
            hooks,
            linux,
        },
    )?;
    if mode == "ir" {
        return emit(ir);
    }
    let mut clang = Command::new("clang");
    match mode.as_str() {
        "object" => {
            clang.arg("-c");
        }
        "asm" => {
            clang.arg("-S");
        }
        "exe" if entry.is_some() => {}
        "exe" => return Err("provide --entry for an executable".into()),
        _ => {
            return Err(
                "expected check, dump, ranges, page, proposal, ir, asm, object or exe".into(),
            )
        }
    }
    if let Some(triple) = target {
        clang.arg("-target").arg(triple);
    }
    let name = path.ok_or_else(|| String::from("provide --out PATH"))?;
    let mut process = clang
        .args(["-x", "ir", "-Wno-override-module"])
        .arg(format!("-O{opt}"))
        .arg("-")
        .arg("-o")
        .arg(name)
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let result = process.stdin.take().unwrap().write_all(ir.as_bytes());
    let status = process.wait().map_err(|e| e.to_string())?;
    if !status.success() {
        return Err(format!("clang failed with {status}"));
    }
    result.map_err(|e| e.to_string())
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
