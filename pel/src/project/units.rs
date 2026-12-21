use super::{
    compile, edit, link_batches, model_parts, modular, proved_bytes, read, require_proof, syntax,
    Model, Prover, Unit,
};
use crate::{approve, digest, evidence, Res};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub(super) struct Claim {
    pub(super) calls: Vec<String>,
    stack: usize,
}

pub(super) struct Plan {
    parts: HashMap<String, Claim>,
    inputs: PathBuf,
}

fn names(row: &str) -> Res<(&str, Vec<&str>)> {
    let mut words = row.split_whitespace();
    let first = words.next().ok_or("empty unit link entry")?;
    let others: Vec<_> = words.collect();
    if !edit::unit_name(first)
        || !others
            .iter()
            .all(|s| edit::unit_name(s) || s.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(format!("invalid unit link entry {first}"));
    }
    Ok((first, others))
}

pub fn assemble(dir: &str, options: &[&str]) -> Res<()> {
    let root = Path::new(dir);
    let inputs = root.join("objects");
    let mut parts = HashMap::new();
    for row in read(&inputs.join("units"))?.lines() {
        let (name, values) = names(row)?;
        let (value, children) = values.split_first().ok_or("missing stack usage")?;
        let stack: usize = value.parse().map_err(|_| "invalid stack usage")?;
        if stack != 0 && (!(96..=(1 << 24)).contains(&stack) || stack % 16 != 0) {
            return Err(format!("invalid stack for {name}"));
        }
        let mut calls = vec![];
        for &child in children {
            if !parts.contains_key(child)
                || calls.last().is_some_and(|n: &String| n.as_str() >= child)
            {
                return Err(format!("missing, repeated or recursive link to {child}"));
            }
            calls.push(child.to_string());
        }
        if parts
            .insert(name.to_string(), Claim { stack, calls })
            .is_some()
        {
            return Err(format!("duplicate unit {name}"));
        }
    }
    let _lock = evidence::lock(root)?;
    let build = root.join("build");
    for entry in std::fs::read_dir(&build).map_err(|e| e.to_string())? {
        if options.is_empty() && entry.map_err(|e| e.to_string())?.file_name() != ".pel-lock" {
            return Err("unit linking requires an empty build directory".into());
        }
    }
    let plan = Plan { parts, inputs };
    let action = match options {
        ["review"] => approve::Decision::Preview(true),
        ["pin", hash] if hash.len() == 64 && hash.bytes().all(|c| c.is_ascii_hexdigit()) => {
            approve::Decision::Record(Some(hash))
        }
        [] => return compile(dir, Some(evidence::begin(root)?), None, None, Some(&plan)),
        _ => return Err("invalid unit link operation".into()),
    };
    compile(dir, None, Some((Some(true), action)), None, Some(&plan))
}

impl Plan {
    pub(super) fn claim(&self, name: &str) -> Res<&Claim> {
        self.parts
            .get(name)
            .ok_or_else(|| format!("missing implementation for {name}"))
    }

    pub(super) fn link(
        &self,
        prover: &Prover,
        lab: &Model,
        requested: &[&str],
        units: &[Unit],
        vocab: &[PathBuf],
        values: &[PathBuf],
        specs: &[syntax::Item],
        build: evidence::Build,
    ) -> Res<()> {
        if units.len() != self.parts.len() {
            return Err("unused units outside the main dependency graph".into());
        }
        let out = &prover.out;
        let mut graph = HashMap::new();
        let mut all = lab.libs(&model_parts(requested));
        all.extend_from_slice(vocab);
        all.extend_from_slice(values);
        let mut bodies = HashMap::new();
        for unit in units {
            let name = &unit.name;
            let public = out.join(format!("{name}_face.lib"));
            require_proof(&public)?;
            all.push(public);
            let shape = out.join(format!("{name}_shape.lib"));
            if shape.is_file() {
                all.push(shape);
            }
            let claim = self.claim(name)?;
            graph.insert(
                name.as_str(),
                modular::Component {
                    eight_args: modular::eight_args(&unit.face),
                    calls: claim.calls.clone(),
                    frame: claim.stack.checked_sub(96),
                    depth: 0,
                    cycle: false,
                    events: false,
                    convention: None,
                },
            );
            bodies.insert(name.clone(), out.join(format!("{name}_body.lib")));
        }
        let mut known = HashMap::new();
        for lib in &all {
            let name = lib
                .file_stem()
                .and_then(|k| k.to_str())
                .ok_or("bad proof name")?;
            if known.insert(name.to_string(), lib.clone()).is_some() {
                return Err(format!("duplicate public definition {name}"));
            }
        }
        for row in read(&self.inputs.join("proofs"))?.lines() {
            let (name, deps) = names(row)?;
            if known.contains_key(name) || name == "program" || name.starts_with("program_link_") {
                return Err(format!("reserved proof name {name}"));
            }
            let src = self.inputs.join(name);
            let dest = out.join(name);
            let mut uses = String::new();
            let mut loaded = Vec::new();
            let mut seen = HashSet::new();
            for dep in &deps {
                if !seen.insert(dep) {
                    return Err(format!("duplicate dependency {dep} of {name}"));
                }
                let lib = known
                    .get(*dep)
                    .ok_or_else(|| format!("{name} requires missing proof {dep}"))?;
                uses.push_str(&format!("{}\n", lib.display()));
                loaded.push((lib.display().to_string(), read(lib)?));
            }
            let used: Vec<_> = loaded
                .iter_mut()
                .map(|(k, v)| (&*k, std::mem::take(v)))
                .collect();
            let keys: Vec<_> = used.iter().map(|(_, s)| digest::library(s)).collect();
            let original = read(&src.with_extension("lib"))?;
            let rebound = digest::reads::still(&original, &used, &keys)
                .map_err(|e| format!("unit {name} cannot be reused: {e}"))?;
            let lib = dest.with_extension("lib");
            std::fs::write(&lib, rebound).map_err(|e| e.to_string())?;
            std::fs::write(dest.with_extension("uses"), uses).map_err(|e| e.to_string())?;
            for suffix in ["holproof", "thy"] {
                std::fs::copy(src.with_extension(suffix), dest.with_extension(suffix))
                    .map_err(|e| format!("missing {name}.{suffix}: {e}"))?;
            }
            require_proof(&lib)?;
            known.insert(name.into(), lib.clone());
            all.push(lib);
        }
        for path in bodies.values() {
            require_proof(path)?;
        }
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        modular::measure(
            out,
            &units.iter().map(|u| u.name.clone()).collect::<Vec<_>>(),
        );
        let modular::Plan { text, batches } = modular::link_project(&main.face, &graph, &[], None, None)?;
        let theory = out.join("program.thy");
        std::fs::write(&theory, text).map_err(|e| e.to_string())?;
        link_batches(prover, lab, &mut all, &bodies, batches, None)?;
        let bytes = proved_bytes(
            "program_machine_code",
            "program_machine",
            &out.join("program.bin"),
        );
        let linked = prover.run("program", &all, &theory, &bytes, "checked unit link")?;
        require_proof(&linked)?;
        std::fs::write(out.join("layout.json"), syntax::shared_layouts())
            .map_err(|e| e.to_string())?;
        let root = out.parent().ok_or("missing project directory")?;
        let mut jobs = vec![];
        for u in units {
            let body = &bodies[&u.name];
            let deps = read(&body.with_extension("uses"))?
                .lines()
                .map(PathBuf::from)
                .collect();
            jobs.push((
                u.name.clone(),
                u.file.clone(),
                HashMap::new(),
                deps,
                body.with_extension("thy"),
                None,
            ));
        }
        let facts = super::freedom(root, prover, units, &jobs, &bodies, specs)?;
        let code = std::fs::read(out.join("program.bin")).map_err(|e| e.to_string())?;
        build.finish(
            root,
            facts,
            evidence::Program {
                code: &code,
                buffer: false,
                stack_arguments: false,
                pair_result: None,
                read_window: None,
                x86: None,
                x86_stack: None,
                shape: crate::exe::Shape::Split,
                events: false,
                traces: false,
                serves: false,
                step_limit: None,
                trusted: vec![],
                given: vec![],
            },
        )
    }
}
