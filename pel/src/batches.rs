use super::{forget, modular, read, Model, Prover, Res};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

fn cleanup(out: &Path, count: usize, image: Option<&crate::x86::calls::Image>) -> Res<()> {
    let objects: HashSet<_> = image.into_iter().flat_map(|p| &p.objects).map(|o| o.name.as_str()).collect();
    for e in std::fs::read_dir(out).map_err(|e| e.to_string())? {
        let path = e.map_err(|e| e.to_string())?.path();
        if path.extension().is_none_or(|ext| ext != "thy" && ext != "holproof") {
            continue;
        }
        let Some(name) = path.file_stem().and_then(|n| n.to_str()) else {
            continue;
        };
        let expired = name
            .strip_prefix("program_pack")
            .and_then(|n| n.parse::<usize>().ok())
            .is_some_and(|i| i >= count);
        let old_object = name.strip_prefix("xunit_").and_then(|n| n.strip_suffix("_x64"))
            .is_some_and(|n| !objects.contains(n));
        if expired || (name == "program_support" && count == 0) || old_object || (name == "xprogram" && image.is_none()) {
            forget(out, name);
            for ext in ["thy", "holproof", "out", "err", "bin"] {
                crate::pool::remove_if_present(&path.with_extension(ext)).map_err(|e| e.to_string())?;
            }
        }
    }
    Ok(())
}

pub(super) fn link_batches(
    prover: &Prover,
    lab: &Model,
    all: &mut Vec<PathBuf>,
    bodies: &HashMap<String, PathBuf>,
    batches: Option<modular::Batches>,
    image: Option<&crate::x86::calls::Image>,
) -> Res<()> {
    let out = &prover.out;
    cleanup(out, batches.as_ref().map_or(0, |b| b.groups.len()), image)?;
    let Some(parts) = batches else { return Ok(()) };
    let write = |name: &str, text: &str, libs: &[PathBuf], what: &str| {
        let path = out.join(format!("{name}.thy"));
        crate::pool::write_generated(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        prover.run(name, libs, &path, &[], what)
    };
    let model: HashSet<_> = lab.0.values().collect();
    let support: Vec<_> = all.iter().filter(|p| model.contains(p)).cloned().collect();
    let common = write(
        "program_support",
        &parts.support,
        &support,
        "the link instructions",
    )?;
    let paths: Vec<_> = all
        .iter()
        .map(|p| {
            p.canonicalize()
                .map_err(|e| format!("{}: {e}", p.display()))
        })
        .collect::<Res<_>>()?;
    let jobs = crate::pool::each(parts.groups.len(), |i, _| -> Res<PathBuf> {
        let group = &parts.groups[i];
        let mut deps = HashSet::new();
        for name in &group.functions {
            let body = bodies
                .get(name)
                .ok_or_else(|| format!("link: missing body of {name}"))?;
            deps.insert(body.canonicalize().map_err(|e| e.to_string())?);
            deps.extend(
                read(&body.with_extension("uses"))?
                    .lines()
                    .filter(|s| !s.is_empty())
                    .map(PathBuf::from),
            );
        }
        let mut libs: Vec<_> = all
            .iter()
            .zip(&paths)
            .filter(|(p, path)| model.contains(p) || deps.contains(*path))
            .map(|(p, _)| p.clone())
            .collect();
        libs.push(common.clone());
        write(
            &format!("program_pack{i}"),
            &group.text,
            &libs,
            &format!("link group {i}"),
        )
    });
    all.push(common);
    all.extend(jobs.into_iter().collect::<Res<Vec<_>>>()?);
    Ok(())
}
