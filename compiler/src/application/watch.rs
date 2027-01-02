use super::{argument, inventory, save_inputs, save_object, target, write, Locals, Unit};
use pel_compiler::{
    arm64::{Cache, Emitted},
    contracts,
    workspace::{ProjectLoader, Snapshot, SnapshotSession},
};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::path::PathBuf;

#[derive(Default)]
struct State {
    session: SnapshotSession,
    code: Cache,
    emitted: Option<(Snapshot, Emitted)>,
}

struct Build {
    linux: bool,
    without_search: bool,
    keep_calls: Vec<String>,
    folder: PathBuf,
    imports: Vec<String>,
    claims: Vec<(String, bool)>,
    specialized: Vec<String>,
    chain: Option<(String, String)>,
    hosts: Vec<PathBuf>,
}

struct Program {
    entry: PathBuf,
    library: PathBuf,
    links: BTreeMap<String, (PathBuf, PathBuf)>,
    checks: BTreeMap<String, State>,
    build: Option<Build>,
}

impl Program {
    fn check(&mut self, inputs: &mut ProjectLoader) -> Result<(&'static str, String), String> {
        let project = inputs.program(&self.entry, &self.library, &self.links)?;
        let root = &project.request.entry().module;
        self.checks
            .retain(|name, _| name == root || project.components.contains_key(name));
        let mut total = 0;
        let mut reused = 0;
        if let Some(build) = &self.build {
            fs::create_dir(&build.folder).map_err(|e| e.to_string())?;
            save_inputs(&project, &build.folder)?;
            for (i, name) in build.imports.iter().enumerate() {
                let (declaration, object) = &self.links[name];
                write(
                    &build.folder.join(format!("import{i}.peli")),
                    inputs.bytes(declaration)?,
                )?;
                write(
                    &build.folder.join(format!("import{i}.o")),
                    inputs.bytes(object)?,
                )?;
            }
        }
        let listing = inventory(&project, Unit::Program, |request, unit, listing| {
            let state = self
                .checks
                .entry(request.entry().module.clone())
                .or_default();
            let graph = state
                .session
                .check(request)
                .map_err(|error| project.diagnostic(request, error))?;
            let host = unit.inspect(graph, listing)?;
            if let Some(build) = &self.build {
                let part = unit.folder(&build.folder, request)?;
                let locals = Locals::select(unit, request, graph);
                if let Some(host) = host {
                    host.save(&project, graph, &part, build.linux)?;
                    for (i, path) in build.hosts.iter().enumerate() {
                        write(&part.join(format!("host{}.c", i + 1)), inputs.bytes(path)?)?;
                    }
                } else if matches!(unit, Unit::Program) && !build.hosts.is_empty() {
                    return Err("--host requires at least one extern fn".into());
                }
                let output = match &state.emitted {
                    Some((old, output)) if old.same_inputs(request) => {
                        reused += output.total;
                        output
                    }
                    _ => {
                        let keep = if matches!(unit, Unit::Program) {
                            locals.calls(graph, &build.keep_calls)?
                        } else {
                            Vec::new()
                        };
                        let options = unit.options(build.linux, &keep);
                        let output = if build.without_search {
                            state.code.emit_without_search(graph, &options)?
                        } else {
                            state.code.emit(graph, &options)?
                        };
                        reused += output.reused;
                        &state.emitted.insert((request.clone(), output)).1
                    }
                };
                if matches!(unit, Unit::Program) {
                    let select = |name: &str, exact: bool| {
                        if let Some((id, label)) = locals.proofs.get(name) {
                            if !exact && graph.graphs[*id].local_entry().is_none() {
                                return Err(format!(
                                    "no independent declaration for local function '{name}'. Try --exact-result"
                                ));
                            }
                            return Ok((*id, label.as_str()));
                        }
                        if name.contains('.') {
                            return Err(locals.missing(name));
                        }
                        let id = graph
                            .find(name)
                            .filter(|&id| graph.graphs[id].interface.is_none())
                            .ok_or_else(|| locals.missing(name))?;
                        let symbol = output
                            .entries
                            .get(name)
                            .map_or(graph.graphs[id].symbol(), String::as_str);
                        Ok((id, symbol))
                    };
                    let save = |key: &str, page: Result<String, String>| {
                        let (suffix, text) = match page {
                            Ok(text) => ("peli", text),
                            Err(error) => ("error", error),
                        };
                        write(&part.join(format!("claim-{key}.{suffix}")), text)
                    };
                    for (index, (name, exact)) in build.claims.iter().enumerate() {
                        let page = select(name, *exact).and_then(|(id, label)| {
                            let g = &graph.graphs[id];
                            if !g.sig.public && g.has_counted_loop() {
                                let ordered = contracts::ordered_entry(graph, id, label, 0).is_ok();
                                let kind = if ordered { "ordered" } else { "counted" };
                                listing.push_str(&format!("loop\t{}\t{kind}\n", g.symbol()));
                            }
                            contracts::entry_proposal(
                                graph,
                                id,
                                label,
                                *exact,
                                unit.options(build.linux, &[]).abi,
                                &build.specialized,
                            )
                        });
                        save(&index.to_string(), page)?;
                    }
                    if let Some((first, second)) = &build.chain {
                        let page = select(first, false).and_then(|(a, _)| {
                            let (b, _) = select(second, false)?;
                            contracts::chain(graph, a, b)
                        });
                        save("chain", page)?;
                    }
                }
                total += output.total;
                save_object(&part, unit, graph, listing, output, &locals)?;
            }
            Ok(())
        })?;
        if self.build.is_some() {
            Ok(("built", format!("{reused} {total}\n{listing}")))
        } else {
            Ok(("units", listing))
        }
    }

    fn serve(&mut self) -> io::Result<()> {
        let mut out = io::stdout().lock();
        let linux = self
            .build
            .as_ref()
            .map_or(cfg!(target_os = "linux"), |build| build.linux);
        let mut inputs = ProjectLoader::for_target(linux);
        let mut pending = true;
        let mut input = io::stdin().lock();
        let mut byte = [0];
        while input.read(&mut byte)? != 0 {
            let [request] = byte;
            if request == b'+' {
                let mut size = [0; 8];
                input.read_exact(&mut size)?;
                let size = u64::from_le_bytes(size);
                let mut policy = String::new();
                let n = input.by_ref().take(size).read_to_string(&mut policy)?;
                if n as u64 != size {
                    return Err(io::ErrorKind::UnexpectedEof.into());
                }
                policy.push('\n');
                let source = pel_compiler::proposal::from_policy(&policy).unwrap_or_default();
                writeln!(out, "proposal {}", source.len())?;
                out.write_all(source.as_bytes())?;
                out.flush()?;
                continue;
            }
            if request == b'%' {
                let mut loaded = Vec::new();
                for (path, data) in inputs.loaded() {
                    loaded.extend_from_slice(path.as_os_str().as_encoded_bytes());
                    loaded.push(0);
                    loaded.extend_from_slice(&pel_digest::sha256(data));
                }
                writeln!(out, "inputs {}", loaded.len())?;
                out.write_all(&loaded)?;
                out.flush()?;
                continue;
            }
            if request == b'@' {
                let mut paths = Vec::new();
                for path in inputs.paths() {
                    paths.extend_from_slice(path.as_os_str().as_encoded_bytes());
                    paths.push(0);
                }
                writeln!(out, "paths {}", paths.len())?;
                out.write_all(&paths)?;
                out.flush()?;
                continue;
            }
            if !matches!(request, b'?' | b'!') {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "expected a watch request",
                ));
            }
            if !pending && inputs.current() {
                writeln!(out, "same 0")?;
            } else if request == b'!' {
                pending = true;
                writeln!(out, "dirty 0")?;
            } else {
                pending = false;
                let (status, text) = self.check(&mut inputs).unwrap_or_else(|e| ("error", e));
                writeln!(out, "{status} {}", text.len())?;
                out.write_all(text.as_bytes())?;
            }
            out.flush()?;
        }
        Ok(())
    }
}

pub(crate) fn watch(
    mut args: impl Iterator<Item = String>,
    executable: bool,
) -> Result<(), String> {
    let entry = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let mut build = if executable {
        Some(Build {
            linux: target(&argument(&mut args)?)?,
            without_search: false,
            keep_calls: Vec::new(),
            folder: PathBuf::from(argument(&mut args)?),
            hosts: Vec::new(),
            imports: Vec::new(),
            claims: Vec::new(),
            specialized: Vec::new(),
            chain: None,
        })
    } else {
        None
    };
    let mut links = BTreeMap::new();
    while let Some(name) = args.next() {
        if name == "--without-search" {
            let job = build
                .as_mut()
                .ok_or("--without-search needs an executable build")?;
            job.without_search = true;
            continue;
        }
        if name == "--claim-chain" {
            let job = build
                .as_mut()
                .ok_or("--claim-chain needs an executable build")?;
            if job.chain.is_some() {
                return Err("repeated --claim-chain".into());
            }
            job.chain = Some((argument(&mut args)?, argument(&mut args)?));
            continue;
        }
        if let Some(job) = &mut build {
            if name == "--specialize" {
                job.specialized.push(argument(&mut args)?);
                continue;
            }
            if name == "--keep-call" {
                job.keep_calls.push(argument(&mut args)?);
                continue;
            }
            if matches!(name.as_str(), "--claim" | "--claim-result") {
                job.claims
                    .push((argument(&mut args)?, name == "--claim-result"));
                continue;
            }
            if name == "--host" {
                job.hosts.push(PathBuf::from(argument(&mut args)?));
                continue;
            }
        }
        let page = PathBuf::from(argument(&mut args)?);
        let object = PathBuf::from(argument(&mut args)?);
        if let Some(job) = &mut build {
            job.imports.push(name.clone());
        }
        if links.insert(name.clone(), (page, object)).is_some() {
            return Err(format!("repeated import '{name}'"));
        }
    }
    if let Some(job) = &build {
        if !job.specialized.is_empty()
            && (job.claims.len() != 1 || !job.claims[0].1 || job.chain.is_some())
        {
            return Err("--specialize expects one --claim-result".into());
        }
    }
    Program {
        entry,
        library,
        links,
        checks: BTreeMap::new(),
        build,
    }
    .serve()
    .map_err(|e| e.to_string())
}
