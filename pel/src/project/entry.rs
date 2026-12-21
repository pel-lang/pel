use super::{needs, proved_bytes, Model, Prover, Res};
use crate::exe::Target;
use std::path::PathBuf;

pub(super) struct Entry {
    pub name: &'static str,
    pub label: &'static str,
    model: std::borrow::Cow<'static, str>,
    extension: &'static str,
    description: &'static str,
    source: std::borrow::Cow<'static, str>,
    prefix: usize,
    frame: usize,
}

impl Entry {
    pub fn for_target(target: Target) -> Option<Self> {
        match target {
            Target::Atomic => Some(Self {
                name: "atomic",
                label: "ARM64 LSE atomic update",
                model: concat!(
                    include_str!("../../../prover/theories/svc.thy"),
                    include_str!("../../../prover/theories/atomic.thy"),
                    include_str!("../../../prover/theories/lse.thy"),
                    include_str!("../../../prover/theories/lsestack.thy"),
                    include_str!("../../../prover/theories/lserun.thy"),
                    include_str!("../../../prover/theories/lseupdate.thy"),
                    include_str!("../../../prover/theories/lseproof.thy"),
                ).into(),
                extension: "lse",
                description: "ARM64 LSE and finite interference",
                source: include_str!("../atomicentry.thy").into(),
                prefix: 92,
                frame: 48,
            }),
            _ if target.region() => {
                let words = target.region_words();
                let scoped = target.scoped();
                let base = concat!(
                    include_str!("../../../prover/theories/svc.thy"),
                    include_str!("../../../prover/theories/place.thy"),
                    include_str!("../../../prover/theories/vm.thy"),
                    include_str!("../../../prover/theories/pages.thy"),
                    include_str!("../../../prover/theories/region.thy"),
                    include_str!("../../../prover/theories/regionlink.thy"),
                );
                let name = if scoped { "scope" } else { "region" };
                let label = match (scoped, words) {
                    (true, true) => "Linux ARM64 scoped word region",
                    (true, false) => "Linux ARM64 scoped byte region",
                    (false, true) => "Linux ARM64 word region function",
                    (false, false) => "Linux ARM64 region function",
                };
                let mut model = std::borrow::Cow::Borrowed(base);
                if words {
                    model.to_mut().push_str(include_str!("../../../prover/theories/regionwords.thy"));
                }
                let inner = if words { include_str!("../wordregionentry.thy") } else { include_str!("../regionentry.thy") };
                let mut source = std::borrow::Cow::Borrowed(inner);
                if scoped {
                    model.to_mut().push_str(include_str!("../../../prover/theories/scope.thy"));
                    let effect = if words { "(region_words_post pel_main_ensures)" } else { "pel_main_ensures" };
                    source.to_mut().push_str(&include_str!("../scopeentry.thy").replace("@E@", effect));
                }
                Some(Self {
                    name,
                    label,
                    model,
                    extension: name,
                    description: "the Linux region allocator and callback",
                    source,
                    prefix: (if words { 284 } else { 276 }) + if scoped { 68 } else { 0 },
                    frame: if scoped { 32 } else { 0 },
                })
            }
            _ => None,
        }
    }

    fn deps(&self) -> Vec<&'static str> {
        let mut deps = needs("logic");
        deps.push("logic");
        deps
    }

    pub fn prepare(&self, prover: &Prover, lab: &Model) -> Res<PathBuf> {
        lab.extend(prover, self.extension, &self.deps(), &self.model, self.description)
    }

    pub fn libraries(&self, lab: &Model, extension: PathBuf) -> Vec<PathBuf> {
        let mut libs = lab.libs(&self.deps());
        libs.push(extension);
        libs
    }

    pub fn link(
        &self,
        prover: &Prover,
        mut libs: Vec<PathBuf>,
        extension: Vec<PathBuf>,
        program: PathBuf,
        need: &str,
        code: &[u8],
    ) -> Res<Vec<u8>> {
        let name = self.name;
        for path in extension {
            if !libs.contains(&path) {
                libs.push(path);
            }
        }
        libs.push(program);
        let stack = need
            .parse::<usize>()
            .ok()
            .and_then(|n| n.checked_add(self.frame))
            .ok_or_else(|| format!("invalid {name} stack bound"))?;
        let source = self.source.replace("@NEED@", need).replace("@STACK@", &stack.to_string());
        let module = format!("{name}entry");
        let path = prover.out.join(format!("{module}.thy"));
        crate::pool::write_generated(&path, source).map_err(|e| e.to_string())?;
        let bin = prover.out.join(format!("{name}.bin"));
        let extra = proved_bytes(&format!("{name}_machine_code"), &format!("{name}_machine"), &bin);
        prover.run(&module, &libs, &path, &extra, self.label).map_err(|e| {
            if e.contains("atomic_requires") {
                format!("main.pel: the atomic transition must accept all three word arguments\n{e}")
            } else if e.contains("region_requires") {
                format!("main.pel: the region callback must accept all granted capacities, previous sizes and arguments\n{e}")
            } else if e.contains("region_result") {
                format!("main.pel: the region callback must exclude 18446744073709551615 from its results\n{e}")
            } else {
                format!("main.pel: cannot link the {name} callback\n{e}")
            }
        })?;
        let bytes = std::fs::read(&bin).map_err(|e| e.to_string())?;
        if bytes.get(self.prefix..) != Some(code) {
            return Err(format!("the {name} image does not contain the proved callback"));
        }
        Ok(bytes)
    }
}
