mod watch;
pub(super) use watch::watch;

use pel_compiler::{
    arm64,
    ir::{Graph, Module, Op, WORD},
    tree::{ResultType, Type, Unit as Element},
    workspace::{Project, ProjectLoader, Snapshot},
};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

fn write(path: &Path, data: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(path, data).map_err(|e| format!("{}: {e}", path.display()))
}

struct Host {
    header: String,
    platform: arm64::Platform,
}

impl Host {
    fn save(
        self,
        project: &Project,
        graph: &Module,
        folder: &Path,
        linux: bool,
    ) -> Result<(), String> {
        let exports = graph
            .graphs
            .iter()
            .filter(|g| g.sig.public)
            .map(Graph::symbol);
        let imports = std::iter::once(&project.request)
            .chain(project.components.values())
            .flat_map(|s| s.policies())
            .map(|p| p.name.as_str());
        let code = self.platform.emit(linux, exports.chain(imports))?;
        write(&folder.join("pel_host.h"), &self.header)?;
        write(&folder.join("pel.platform.o"), code)
    }
}

fn header(hosts: &[(&Graph, &str)]) -> Result<Host, String> {
    let mut text = String::from("#ifndef PEL_HOST_H\n#define PEL_HOST_H\n#include <stdint.h>\ntypedef struct { uint64_t value, error; } pel_result;\n");
    for &(g, name) in hosts {
        let result = match g.sig.result {
            ResultType::Void => "void",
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
    Ok(Host {
        header: text,
        platform: arm64::Platform::select(hosts)?,
    })
}

fn argument(it: &mut impl Iterator<Item = String>) -> Result<String, String> {
    it.next().ok_or_else(|| "missing project argument".into())
}

pub(super) fn ordered_guide(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let linux = target(&argument(&mut args)?)?;
    let path = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let name = argument(&mut args)?;
    let folder = PathBuf::from(argument(&mut args)?);
    if args.next().is_some() {
        return Err("expected ordered-guide TARGET MAIN LIB FUNCTION OUT".into());
    }
    let project = ProjectLoader::for_target(linux).program(&path, &library, &BTreeMap::new())?;
    let request = &project.request;
    let graph = request
        .compile(true)
        .map_err(|e| project.diagnostic(request, e))?;
    let locals = Locals::select(Unit::Program, request, &graph);
    let (id, symbol) = match locals.proofs.get(&name) {
        Some((id, label)) => (*id, label.as_str()),
        None => (
            graph.find(&name).ok_or_else(|| locals.missing(&name))?,
            name.as_str(),
        ),
    };
    let propose = |start| {
        pel_compiler::contracts::ordered_entry(&graph, id, symbol, start).map_err(|reason| {
            format!(
                "{reason}. To check a separate entry, use --keep-call {name} in both pel build \
                 and pel check --exact-result. To search the existing executable with a declaration, \
                 use pel sites FILE.peli --loops --program PATH"
            )
        })
    };
    let guide = propose(0)?;
    let tail = propose(1)?;
    fs::create_dir(&folder).map_err(|e| format!("{}: {e}", folder.display()))?;
    write(&folder.join("guide.pel"), guide.source)?;
    write(&folder.join("guide.peli"), guide.declaration)?;
    write(&folder.join("tail.pel"), tail.source)?;
    write(&folder.join("tail.peli"), tail.declaration)
}

pub(super) fn static_linux(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let path = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let folder = PathBuf::from(argument(&mut args)?);
    if args.next().is_some() {
        return Err("expected static-linux MAIN LIB OUT".into());
    }
    let source = std::io::read_to_string(std::io::stdin().lock()).map_err(|e| e.to_string())?;
    let project =
        ProjectLoader::for_target(true).load(&path, source, &library, BTreeMap::new(), None)?;
    if !project.components.is_empty() {
        return Err("static Linux programs need Pel module implementations".into());
    }
    let request = &project.request;
    let (size, model) = request
        .compile(true)
        .and_then(|m| pel_compiler::linux::lower(&m))
        .map_err(|e| project.diagnostic(request, e))?;
    save_inputs(&project, &folder)?;
    write(&folder.join("events.pel"), model)?;
    write(&folder.join("size"), size.to_string())
}

pub(super) fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let linux = target(&argument(&mut args)?)?;
    let path = PathBuf::from(argument(&mut args)?);
    let library = PathBuf::from(argument(&mut args)?);
    let folder = PathBuf::from(argument(&mut args)?);
    let mut types = false;
    let mut without_search = false;
    let mut keep_calls = Vec::new();
    let mut assume_inputs = false;
    let mut contract = None;
    let mut imports = BTreeMap::new();
    while let Some(option) = args.next() {
        match option.as_str() {
            "--types" => types = true,
            "--without-search" => without_search = true,
            "--keep-call" => keep_calls.push(argument(&mut args)?),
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
    if !keep_calls.is_empty() && (types || contract.is_some()) {
        return Err("--keep-call needs an executable build".into());
    }
    if without_search && (types || contract.is_some()) {
        return Err("--without-search needs an executable build".into());
    }
    let mut source = String::new();
    std::io::stdin()
        .read_to_string(&mut source)
        .map_err(|e| e.to_string())?;
    let selected = contract
        .as_ref()
        .map(|(name, text)| (name.as_str(), text.as_str()));
    let project =
        ProjectLoader::for_target(linux).load(&path, source, &library, imports, selected)?;
    save_inputs(&project, &folder)?;
    let settings = Settings {
        types,
        linux,
        without_search,
        keep_calls,
    };
    let root = selected.map_or(Unit::Program, |(name, _)| {
        Unit::Library(name, assume_inputs)
    });
    let listing = inventory(&project, root, |request, unit, listing| {
        let part = unit.folder(&folder, request)?;
        settings.emit(&project, request, &part, unit, listing)
    })?;
    write(&folder.join("units"), &listing)
}

fn target(name: &str) -> Result<bool, String> {
    match name {
        "linux" => Ok(true),
        "macos" => Ok(false),
        _ => Err("expected linux or macos".into()),
    }
}

#[derive(Default)]
struct Locals {
    proofs: BTreeMap<String, (usize, String)>,
    targets: BTreeMap<String, usize>,
}

impl Locals {
    fn select(unit: Unit, request: &Snapshot, graph: &Module) -> Self {
        if !matches!(unit, Unit::Program) {
            return Self::default();
        }
        let live = graph.reachable(graph.entry("main"));
        let bindings = request
            .declarations()
            .iter()
            .filter(|b| !b.record && !b.signature && !b.constant)
            .map(|b| (b.resolved.as_str(), b))
            .collect::<BTreeMap<_, _>>();
        let mut locals = Self::default();
        for (id, g) in graph.graphs.iter().enumerate() {
            if !live[id] || g.local_label().is_none() {
                continue;
            }
            let Some((name, arguments)) = graph.local_instance(id) else {
                continue;
            };
            let Some(b) = bindings.get(name) else {
                continue;
            };
            let source = format!("{}.{}{arguments}", b.module, b.name);
            if let Some(label) = g.retained_entry() {
                locals.proofs.insert(source.clone(), (id, label));
            }
            locals.targets.insert(source, id);
        }
        locals
    }

    fn missing(&self, name: &str) -> String {
        if self.targets.contains_key(name) && !self.proofs.contains_key(name) {
            return format!("no independent declaration for local function '{name}'");
        }
        fn base(name: &str) -> &str {
            name.split_once('[').map_or(name, |(short, _)| short)
        }
        let requested = base(name);
        let (kind, short) = match requested.rsplit_once('.') {
            Some((_, short)) => ("eligible local", short),
            None => ("public", requested),
        };
        let mut choices: Vec<_> = self
            .targets
            .keys()
            .filter(|s| base(s).rsplit_once('.').is_some_and(|(_, n)| n == short))
            .map(String::as_str)
            .collect();
        if choices.iter().any(|s| base(s) == requested) {
            choices.retain(|s| base(s) == requested);
        }
        let mut message = format!("no {kind} function '{name}' in the program object");
        if !choices.is_empty() {
            message.push_str(". For a local function use ");
            message.push_str(&choices.join(" or "));
        } else if name.contains('[') {
            message
                .push_str(". Use the defining module and function name, even for a renamed import");
        }
        message
    }

    fn calls(&self, graph: &Module, names: &[String]) -> Result<Vec<String>, String> {
        names
            .iter()
            .map(|name| {
                if !name.contains('.') {
                    if graph.find(name).is_none() {
                        return Err(format!(
                            "--keep-call needs a public function or module.name. {}",
                            self.missing(name)
                        ));
                    }
                    return Ok(name.clone());
                }
                let id = self.targets.get(name).ok_or_else(|| self.missing(name))?;
                Ok(graph.graphs[*id].symbol().to_owned())
            })
            .collect()
    }
}

fn save_object(
    folder: &Path,
    unit: Unit<'_>,
    graph: &Module,
    listing: &mut String,
    output: &arm64::Emitted,
    locals: &Locals,
) -> Result<(), String> {
    if matches!(unit, Unit::Program) {
        let mut describe = |symbol: &str, local: Option<(&str, &str)>| {
            if let Some((source, label)) = local {
                writeln!(listing, "local\t{symbol}\t{source}\t{label}").unwrap();
            }
            let target = output.entries.get(symbol).map_or(symbol, String::as_str);
            if target != symbol {
                writeln!(listing, "entry\t{symbol}\t{target}").unwrap();
            }
            let count = output.direct.get(target).copied().unwrap_or(0);
            writeln!(listing, "branches\t{symbol}\t{count}").unwrap();
            if output.inlined.contains(symbol) {
                writeln!(listing, "inline\t{symbol}").unwrap();
            }
        };
        for g in &graph.graphs {
            if g.sig.public && g.interface.is_none() {
                describe(g.symbol(), None);
            }
        }
        for (source, (id, label)) in &locals.proofs {
            describe(graph.graphs[*id].symbol(), Some((source, label)));
        }
    }
    for call in &output.compositions {
        writeln!(
            listing,
            "compose\t{}\t{}\t{}\t{}",
            call.caller, call.symbol, call.first, call.second
        )
        .unwrap();
    }
    write(&folder.join("unit.o"), &output.object)
}

fn save_inputs(project: &Project, folder: &Path) -> Result<(), String> {
    let inputs = folder.join("inputs");
    fs::create_dir(&inputs).map_err(|e| e.to_string())?;
    if let Some(paths) = &project.module_paths {
        write(&inputs.join("pel.paths"), &paths.text)?;
        let mut roots = Vec::new();
        for path in &paths.directories {
            roots.extend_from_slice(path.as_os_str().as_encoded_bytes());
            roots.push(0);
        }
        write(&folder.join("module-roots"), roots)?;
    }
    for (name, path, text) in project.inputs() {
        let file = path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| s.starts_with(name) && s.ends_with(".pel"));
        write(
            &inputs.join(file.map_or_else(|| format!("{name}.pel"), str::to_owned)),
            text,
        )?;
    }
    Ok(())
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
    without_search: bool,
    keep_calls: Vec<String>,
}

#[derive(Clone, Copy)]
enum Unit<'a> {
    Program,
    Library(&'a str, bool),
    Component(&'a str, &'a str),
}

impl Unit<'_> {
    fn folder(self, root: &Path, request: &Snapshot) -> Result<PathBuf, String> {
        let Unit::Component(module, _) = self else {
            return Ok(root.into());
        };
        write(
            &root.join("inputs").join(format!("{module}.peli")),
            request.contracts()[0].text.as_bytes(),
        )?;
        let part = root.join("parts").join(module);
        fs::create_dir_all(&part).map_err(|e| e.to_string())?;
        Ok(part)
    }

    fn options(self, linux: bool, keep_calls: &[String]) -> arm64::Options<'_> {
        arm64::Options {
            entry: matches!(self, Unit::Program).then_some("main"),
            keep_calls: if matches!(self, Unit::Program) {
                keep_calls
            } else {
                &[]
            },
            linux,
            assume_inputs: matches!(self, Unit::Library(_, true) | Unit::Component(..)),
            ranges: true,
            abi: arm64::Abi::Mixed,
            ..Default::default()
        }
    }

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

    fn inspect(&self, graph: &Module, listing: &mut String) -> Result<Option<Host>, String> {
        let entry = match *self {
            Unit::Program => Some(graph.entry("main").ok_or("expected a main function")?),
            Unit::Library(name, _) | Unit::Component(_, name) => {
                if graph.find(name).is_none()
                    || graph.graphs.iter().filter(|g| g.sig.public).count() != 1
                {
                    return Err(format!("expected one public implementation of '{name}'"));
                }
                if graph.foreign_functions().next().is_some() {
                    return Err("cannot use a host function in a pure component".into());
                }
                None
            }
        };
        let mut adapters = Vec::new();
        let mut native = std::collections::BTreeSet::new();
        let live = graph.reachable(entry);
        for (g, included) in graph.graphs.iter().zip(live) {
            if !included {
                continue;
            }
            if let Some(name) = g.adapter() {
                adapters.push((g, name));
            }
            if g.interface.as_ref().is_some_and(|i| i.policy.is_some()) {
                continue;
            }
            let name = self.symbol(g);
            match *self {
                Unit::Component(module, public) if public == name => {
                    writeln!(listing, "component\t{name}\t{module}").unwrap()
                }
                _ if g.interface.is_some() => {
                    let intf = g.interface.as_ref().unwrap();
                    if let Some(abi) = intf.abi.native() {
                        if !native.insert(&intf.name) {
                            continue;
                        }
                        writeln!(
                            listing,
                            "host\t{name}\t{abi}\t{}\t{}",
                            intf.args.pointers,
                            intf.args.variadic.unwrap_or(0)
                        )
                        .unwrap();
                    } else {
                        writeln!(listing, "host\t{name}").unwrap();
                    }
                }
                _ => writeln!(listing, "body\t{name}").unwrap(),
            }
            if let Some([left, right]) = g.parallel_workers() {
                let a = self.symbol(&graph.graphs[left]);
                let b = self.symbol(&graph.graphs[right]);
                let kind = if g.parallel_io() {
                    "parallel_io"
                } else {
                    "parallel"
                };
                writeln!(listing, "{kind}\t{name}\t{a}\t{b}").unwrap();
            }
            for step in g.blocks.iter().flat_map(|b| &b.steps) {
                if let Op::Call(to, _) = step.op {
                    let target = self.symbol(&graph.graphs[to]);
                    writeln!(listing, "call\t{name}\t{target}").unwrap();
                }
            }
        }
        (!adapters.is_empty())
            .then(|| header(&adapters))
            .transpose()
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
        let host = unit.inspect(&graph, listing)?;
        if !self.types {
            if let Some(host) = host {
                host.save(project, &graph, folder, self.linux)?;
            }
            let locals = Locals::select(unit, request, &graph);
            let keep = if matches!(unit, Unit::Program) {
                locals.calls(&graph, &self.keep_calls)?
            } else {
                Vec::new()
            };
            let options = unit.options(self.linux, &keep);
            let output = arm64::program(&graph, &options, self.without_search)?;
            save_object(folder, unit, &graph, listing, &output, &locals)?;
        }
        Ok(())
    }
}
