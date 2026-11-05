#![forbid(unsafe_code)]

use pel_kernel::interface::{hash, interface};
use pel_kernel::package::{ledger, modules, on_big_stack, verify_compat, verify_link, Package};

const USAGE: &str = "usage:
  pel-check <package.pelc> [--expect <interface-hash>]
  pel-check show <package.pelc>
  pel-check link <dependency.pelc>... <root.pelc> [--expect <interface-hash>]
  pel-check compat <proof.compat> <old.pelc>... --to <new.pelc>...

Packages are listed with dependencies first and the root last.";

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

fn load(paths: &[&str]) -> Result<Vec<Package>, String> {
    paths.iter().map(|p| Package::decode(&read(p)?).map_err(|e| format!("{p}: {e}"))).collect()
}

fn verify(paths: &[&str], expect: Option<&str>, link: bool) -> Result<(), String> {
    let start = std::time::Instant::now();
    let packages = load(paths)?;
    let root = packages.last().ok_or(USAGE)?;
    let count = if link { verify_link(&packages)? } else { root.verify()? };
    let spent = start.elapsed();
    let found = hash(&root.module)?;
    if expect.is_some_and(|want| want != found) {
        return Err(format!("interface hash is {found}, which is not the expected one"));
    }
    println!("ok: {count} obligations in {} package(s) checked in {spent:.1?}", packages.len());
    println!("interface: {found}");
    println!("trusted:");
    for line in ledger(&modules(&packages)) {
        println!("  - {line}");
    }
    Ok(())
}

fn run(args: &[&str]) -> Result<(), String> {
    match args {
        ["show", path] => {
            let package = Package::decode(&read(path)?)?;
            package.verify()?;
            print!("{}", interface(&package.module)?);
            Ok(())
        }
        ["compat", proof, rest @ ..] => {
            let at = rest.iter().position(|a| *a == "--to").ok_or(USAGE)?;
            let (old, new) = (load(&rest[..at])?, load(&rest[at + 1..])?);
            let count = verify_compat(&old, &new, &read(proof)?)?;
            println!("compatible: {count} obligations checked");
            for (name, list) in [("old", &old), ("new", &new)] {
                let root = list.last().ok_or(USAGE)?;
                println!("{name} interface: {}", hash(&root.module)?);
            }
            Ok(())
        }
        ["link", paths @ .., "--expect", want] => verify(paths, Some(want), true),
        ["link", paths @ ..] => verify(paths, None, true),
        [path, "--expect", want] => verify(&[path], Some(want), false),
        [path] => verify(&[path], None, false),
        _ => Err(USAGE.into()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = on_big_stack(move || run(&args.iter().map(String::as_str).collect::<Vec<_>>()));
    if let Err(e) = result {
        eprintln!("rejected: {e}");
        std::process::exit(1);
    }
}
