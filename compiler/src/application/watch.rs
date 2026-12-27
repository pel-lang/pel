use super::{argument, inventory, Unit};
use pel_compiler::workspace::{ProjectLoader, SnapshotSession};
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
use std::path::PathBuf;

struct Program {
    entry: PathBuf,
    library: PathBuf,
    links: BTreeMap<String, (PathBuf, PathBuf)>,
    checks: BTreeMap<String, SnapshotSession>,
}

impl Program {
    fn check(&mut self, inputs: &mut ProjectLoader) -> Result<String, String> {
        let project = inputs.program(&self.entry, &self.library, &self.links)?;
        let root = &project.request.entry().module;
        self.checks
            .retain(|name, _| name == root || project.components.contains_key(name));
        inventory(&project, Unit::Program, |request, unit, listing| {
            let graph = self
                .checks
                .entry(request.entry().module.clone())
                .or_default()
                .check(request)
                .map_err(|error| project.diagnostic(request, error))?;
            unit.inspect(graph, listing)?;
            Ok(())
        })
    }

    fn serve(&mut self) -> io::Result<()> {
        let mut out = io::stdout().lock();
        let mut inputs = ProjectLoader::default();
        for byte in io::stdin().lock().bytes() {
            if byte? != b'?' {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "expected a watch request",
                ));
            }
            if inputs.current() {
                writeln!(out, "same 0")?;
            } else {
                let (status, text) = match self.check(&mut inputs) {
                    Ok(listing) => ("units", listing),
                    Err(reason) => ("error", reason),
                };
                writeln!(out, "{status} {}", text.len())?;
                out.write_all(text.as_bytes())?;
            }
            out.flush()?;
        }
        Ok(())
    }
}

pub(crate) fn watch(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let entry = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let mut links = BTreeMap::new();
    while let Some(name) = args.next() {
        let page = PathBuf::from(argument(&mut args)?);
        let object = PathBuf::from(argument(&mut args)?);
        if links.insert(name.clone(), (page, object)).is_some() {
            return Err(format!("repeated import '{name}'"));
        }
    }
    Program {
        entry,
        library,
        links,
        checks: BTreeMap::new(),
    }
    .serve()
    .map_err(|e| e.to_string())
}
