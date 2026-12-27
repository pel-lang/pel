mod watch;
pub(super) use watch::watch;

use pel_compiler::{
    arm64,
    ir::{Graph, Module, Op, WORD},
    tree::{ResultType, Type, Unit as Element},
    workspace::{Project, Snapshot},
};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

fn write(path: &Path, data: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(path, data).map_err(|e| format!("{}: {e}", path.display()))
}

fn header(module: &Module) -> Result<String, String> {
    let mut text = String::from("#ifndef PEL_HOST_H\n#define PEL_HOST_H\n#include <stdint.h>\ntypedef struct { uint64_t value, error; } pel_result;\n");
    for (g, name) in module.host_functions() {
        let result = match g.sig.result {
            ResultType::Value(WORD) | ResultType::Status => "uint64_t",
            ResultType::Fallible(WORD) => "pel_result",
            _ => return Err(format!("unsupported host result for '{name}'")),
        };
        let mut args = Vec::new();
        for ty in &g.sig.inputs {
            args.push(match *ty {
                WORD => "uint64_t",
                Type::View(Element::BYTE, false) => "const uint8_t *, uint64_t",
                Type::View(Element::BYTE, true) => "uint8_t *, uint64_t",
                _ => return Err(format!("unsupported host input for '{name}'")),
            });
        }
        if args.is_empty() {
            args.push("void");
        }
        writeln!(&mut text, "{result} {name}({});", args.join(", ")).unwrap();
    }
    text.push_str("#endif\n");
    Ok(text)
}

fn argument(it: &mut impl Iterator<Item = String>) -> Result<String, String> {
    it.next().ok_or_else(|| "missing project argument".into())
}

pub(super) fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let linux = match argument(&mut args)?.as_str() {
        "linux" => true,
        "macos" => false,
        _ => return Err("expected linux or macos".into()),
    };
    let path = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let folder = PathBuf::from(argument(&mut args)?);
    let mut types = false;
    let mut assume_inputs = false;
    let mut contract = None;
    let mut imports = BTreeMap::new();
    while let Some(option) = args.next() {
        match option.as_str() {
            "--types" => types = true,
            "--assume-inputs" => assume_inputs = true,
            "--contract" if contract.is_none() => {
                let name = argument(&mut args)?;
                let policy = fs::read_to_string(argument(&mut args)?).map_err(|e| e.to_string())?;
                contract = Some((name, policy));
            }
            "--import" => {
                let name = argument(&mut args)?;
                let policy = fs::read_to_string(argument(&mut args)?).map_err(|e| e.to_string())?;
                if imports.insert(name.clone(), policy).is_some() {
                    return Err(format!("repeated import '{name}'"));
                }
            }
            _ => return Err(format!("invalid project option '{option}'")),
        }
    }
    if assume_inputs && contract.is_none() {
        return Err("expected a component declaration".into());
    }
    let mut source = String::new();
    std::io::stdin()
        .read_to_string(&mut source)
        .map_err(|e| e.to_string())?;
    let selected = contract
        .as_ref()
        .map(|(name, text)| (name.as_str(), text.as_str()));
    let project = Project::load(&path, source, &library, imports, selected)?;
    let inputs = folder.join("inputs");
    fs::create_dir(&inputs).map_err(|e| e.to_string())?;
    for (name, _, text) in project.inputs() {
        write(&inputs.join(format!("{name}.pel")), text)?;
    }
    let settings = Settings { types, linux };
    let root = selected.map_or(Unit::Program, |(name, _)| {
        Unit::Library(name, assume_inputs)
    });
    let listing = inventory(&project, root, |request, unit, listing| {
        let mut part = folder.clone();
        if let Unit::Component(module, _) = unit {
            write(
                &inputs.join(format!("{module}.peli")),
                request.contracts()[0].text.as_bytes(),
            )?;
            part = folder.join("parts").join(module);
            fs::create_dir_all(&part).map_err(|e| e.to_string())?;
        }
        settings.emit(&project, request, &part, unit, listing)
    })?;
    write(&folder.join("units"), &listing)
}

fn inventory(
    project: &Project,
    root: Unit<'_>,
    mut visit: impl FnMut(&Snapshot, Unit<'_>, &mut String) -> Result<(), String>,
) -> Result<String, String> {
    let mut bindings = BTreeMap::new();
    for request in std::iter::once(&project.request).chain(project.components.values()) {
        for policy in request.policies() {
            if bindings
                .insert(&policy.name, &policy.module)
                .is_some_and(|m| m != &policy.module)
            {
                return Err(format!("ambiguous component symbol '{}'", policy.name));
            }
        }
    }
    let mut listing = String::new();
    for (name, module) in bindings {
        if !project.components.contains_key(module) {
            writeln!(&mut listing, "import\t{name}").unwrap();
        }
    }
    visit(&project.request, root, &mut listing)?;
    for (module, request) in &project.components {
        let [contract] = request.contracts() else {
            return Err(format!("expected one declaration for '{module}'"));
        };
        visit(
            request,
            Unit::Component(module, &contract.name),
            &mut listing,
        )?;
    }
    Ok(listing)
}

struct Settings {
    types: bool,
    linux: bool,
}

#[derive(Clone, Copy)]
enum Unit<'a> {
    Program,
    Library(&'a str, bool),
    Component(&'a str, &'a str),
}

impl Unit<'_> {
    fn symbol(&self, g: &Graph) -> String {
        if let Some(external) = &g.interface {
            return external.name.clone();
        }
        if let Self::Component(module, name) = self {
            if g.symbol() != *name {
                return format!("{module}::{}", g.symbol());
            }
        }
        g.symbol().to_string()
    }

    fn inspect(&self, graph: &Module, listing: &mut String) -> Result<Option<String>, String> {
        let mut host = None;
        match *self {
            Unit::Program => {
                if graph.entry("main").is_none() {
                    return Err("expected 'fn main() -> error'".into());
                }
                if graph.host_functions().next().is_some() {
                    host = Some(header(graph)?);
                }
            }
            Unit::Library(name, _) | Unit::Component(_, name) => {
                if graph.find(name).is_none()
                    || graph.graphs.iter().filter(|g| g.sig.public).count() != 1
                {
                    return Err(format!("expected one public implementation of '{name}'"));
                }
                if graph.host_functions().next().is_some() {
                    return Err("cannot use a host function in a pure component".into());
                }
            }
        };
        for g in &graph.graphs {
            if g.interface.as_ref().is_some_and(|i| i.policy.is_some()) {
                continue;
            }
            let name = self.symbol(g);
            match *self {
                Unit::Component(module, public) if public == name => {
                    writeln!(listing, "component\t{name}\t{module}").unwrap()
                }
                _ if g.interface.is_some() => writeln!(listing, "host\t{name}").unwrap(),
                _ => writeln!(listing, "body\t{name}").unwrap(),
            }
            for step in g.blocks.iter().flat_map(|b| &b.steps) {
                if let Op::Call(to, _) = step.op {
                    let target = self.symbol(&graph.graphs[to]);
                    writeln!(listing, "call\t{name}\t{target}").unwrap();
                }
            }
        }
        Ok(host)
    }
}

impl Settings {
    fn emit(
        &self,
        project: &Project,
        request: &Snapshot,
        folder: &Path,
        unit: Unit<'_>,
        listing: &mut String,
    ) -> Result<(), String> {
        let graph = request
            .compile(true)
            .map_err(|e| project.diagnostic(request, e))?;
        if let Some(host) = unit.inspect(&graph, listing)? {
            write(&folder.join("pel_host.h"), &host)?;
        }
        if !self.types {
            let entry = matches!(unit, Unit::Program).then_some("main");
            let assume_inputs = matches!(unit, Unit::Library(_, true) | Unit::Component(..));
            let object = arm64::emit(
                &graph,
                &arm64::Options {
                    entry,
                    linux: self.linux,
                    assume_inputs,
                    ranges: true,
                    abi: arm64::Abi::Mixed,
                    ..Default::default()
                },
            )?;
            write(&folder.join("unit.o"), object)?;
        }
        Ok(())
    }
}
