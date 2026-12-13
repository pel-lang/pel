use crate::approve::{self, LOCK, TEXT};
use crate::exe::{self, Shape, Target};
use crate::freedom::{self, Pins, Report};
use crate::project::quoted as q;
use crate::Res;
use std::fs::{self, File};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

const JSON: &str = "report.json";
const HUMAN: &str = "report.txt";
const STAMP: &str = "report.sha256";

fn digest(data: &[u8]) -> String {
    exe::sha256(data)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}

fn bytes(path: &Path) -> Res<Vec<u8>> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn project_name(root: &Path) -> Res<String> {
    let path = root.canonicalize().map_err(|e| e.to_string())?;
    let name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("expected a project directory with a UTF-8 name")?;
    if [JSON, HUMAN, STAMP, ".pel-lock", STAGE].contains(&name) {
        return Err(format!("{name} is reserved for build output"));
    }
    Ok(name.to_owned())
}

fn inputs(root: &Path) -> Res<String> {
    input_id(root, &[])
}

fn input_id(root: &Path, changes: &[Output]) -> Res<String> {
    let mut hashes = vec![];
    let mut referenced = std::collections::BTreeSet::new();
    for entry in fs::read_dir(root).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        if [LOCK, TEXT, "pel.toml", "main.law"].contains(&name)
            || matches!(
                path.extension().and_then(|s| s.to_str()),
                Some("pel" | "peli" | "labels" | "hints" | "tests" | "steps")
            )
        {
            let data = bytes(&path)?;
            if name.ends_with(".pel") && data.contains(&b'"') {
                let text = String::from_utf8_lossy(&data);
                referenced.extend(
                    crate::syntax::given_files(&text)
                        .into_iter()
                        .map(|p| root.join(p)),
                );
            }
            if let Some(unit) = name.strip_suffix(".labels") {
                for (_, _, proof, goal) in crate::label::entries(root, unit).unwrap_or_default() {
                    referenced.extend([proof, goal]);
                }
            }
            let contents = changes
                .iter()
                .find(|f| f.path == path)
                .and_then(|f| f.data.as_deref())
                .unwrap_or(&data);
            hashes.push(format!("{} {}", q(name), digest(contents)));
        }
    }
    for path in referenced {
        let name = path.strip_prefix(root).unwrap_or(&path).to_string_lossy();
        let hash = match fs::read(&path) {
            Ok(data) => digest(&data),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => "-".into(),
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        hashes.push(format!("file {} {}", q(&name), hash));
    }
    hashes.sort();
    Ok(digest(hashes.join("\n").as_bytes()))
}

pub(crate) fn lock(root: &Path) -> Res<File> {
    if !root.is_dir() {
        return Err(format!(
            "expected a project directory at {}",
            root.display()
        ));
    }
    let out = root.join("build");
    fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let f = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(out.join(".pel-lock"))
        .map_err(|e| e.to_string())?;
    f.try_lock().map_err(|e| {
        format!(
            "{}: cannot lock project build directory: {e}",
            root.display()
        )
    })?;
    if out.join(STAGE).try_exists().map_err(|e| e.to_string())? {
        Publication::new(root)?.recover()?;
    }
    Ok(f)
}

pub(crate) struct Build {
    pub target: Target,
    original: String,
    timing: Option<PathBuf>,
    loose: Option<String>,
}

pub(crate) struct Facts {
    pub reports: Vec<Report>,
    pub pins: Pins,
}

pub(crate) struct Program<'a> {
    pub code: &'a [u8],
    pub x86: Option<Vec<u8>>,
    pub x86_stack: Option<usize>,
    pub shape: Shape,
    pub events: bool,
    pub traces: bool,
    pub serves: bool,
    pub step_limit: Option<[u32; 2]>,
    pub trusted: Vec<String>,
    pub given: Vec<String>,
}

pub fn supervised(dir: &str, options: &[&str]) -> Res<()> {
    use std::os::unix::process::CommandExt;
    let script = exe::resource("hol/build.py")?;
    if !script.is_file() {
        return Err(format!(
            "{} is missing. Install the full tools for build options",
            script.display()
        ));
    }
    let pel = std::env::current_exe().map_err(|e| e.to_string())?;
    let error = std::process::Command::new("python3")
        .args(["-I", "-B"])
        .arg(script)
        .arg(pel)
        .arg(dir)
        .args(options)
        .exec();
    Err(format!(
        "build options require Python 3.10 or later: {error}"
    ))
}

pub fn component(action: &str, kind: &str, args: &[&str]) -> Res<()> {
    use std::os::unix::process::CommandExt;
    let script = exe::resource(if kind == "--app" { "hol/application.py" } else { "hol/library.py" })?;
    if !script.is_file() {
        return Err(format!("install the full Pel tools to use {kind}"));
    }
    let pel = std::env::current_exe().map_err(|e| e.to_string())?;
    let error = std::process::Command::new("python3")
        .args(["-I", "-B"])
        .arg(&script)
        .arg(pel)
        .arg(action)
        .args(args)
        .exec();
    Err(format!("python3 {}: {error}", script.display()))
}

pub(crate) fn build_id() -> String {
    opt(std::env::var("PEL_BUILD_ID").ok().as_deref())
}

pub(crate) fn begin(root: &Path) -> Res<Build> {
    for name in [STAMP, JSON, HUMAN] {
        let path = root.join("build").join(name);
        match fs::remove_file(&path) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("{}: {e}", path.display()))
            }
            _ => {}
        }
    }
    project_name(root)?;
    exe::settings(root)?;
    let original = inputs(root)?;
    let timing = exe::timing_requested(root)?
        .then(exe::timing_tools)
        .transpose()?;
    Ok(Build {
        target: exe::target(root)?,
        original,
        timing,
        loose: freedom::exact_mode(root)?,
    })
}

fn opt(v: Option<&str>) -> String {
    v.map(q).unwrap_or_else(|| "null".into())
}

fn array(items: &[String]) -> String {
    format!(
        "[{}]",
        items.iter().map(|s| q(s)).collect::<Vec<_>>().join(", ")
    )
}

struct Output {
    path: PathBuf,
    data: Option<Vec<u8>>,
    executable: bool,
}

impl Output {
    fn text(path: PathBuf, contents: String) -> Self {
        Self {
            path,
            data: Some(contents.into_bytes()),
            executable: false,
        }
    }
}

pub(crate) fn write_approval(root: &Path, lock: String, text: String) -> Res<()> {
    let files = [
        Output::text(root.join(LOCK), lock),
        Output::text(root.join(TEXT), text),
    ];
    publish(root, &files)
}

const STAGE: &str = ".pel-stage-1";

fn fingerprint(path: &Path) -> Res<String> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.is_file() => Ok(digest(&bytes(path)?)),
        Ok(_) => Err(format!("{} is not a regular file", path.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok("-".to_owned()),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

struct Publication {
    stage: PathBuf,
    slots: [PathBuf; 9],
}

impl Publication {
    fn new(root: &Path) -> Res<Self> {
        let out = root.join("build");
        let [mac, linux, serve, x86] = paths(root)?;
        Ok(Self {
            stage: out.join(STAGE),
            slots: [
                root.join(LOCK),
                root.join(TEXT),
                mac,
                linux,
                serve,
                out.join(JSON),
                out.join(HUMAN),
                out.join(STAMP),
                x86,
            ],
        })
    }

    fn prepare(&self, files: &[Output]) -> Res<()> {
        File::create_new(self.marker()).map_err(|e| e.to_string())?;
        let mut journal = String::new();
        for f in files {
            let id = self
                .slots
                .iter()
                .position(|p| p == &f.path)
                .ok_or("unknown output slot")?;
            let before = fingerprint(&f.path)?;
            if before != "-" {
                fs::hard_link(&f.path, self.stage.join(format!("{id}.old")))
                    .map_err(|e| e.to_string())?;
            }
            let after = if let Some(data) = &f.data {
                let path = self.stage.join(format!("{id}.new"));
                fs::write(&path, data).map_err(|e| e.to_string())?;
                if f.executable {
                    fs::set_permissions(path, fs::Permissions::from_mode(0o755))
                        .map_err(|e| e.to_string())?;
                }
                digest(data)
            } else {
                "-".to_owned()
            };
            journal += &format!("{id} {before} {after}\n");
        }
        fs::write(self.stage.join("preparing"), journal).map_err(|e| e.to_string())?;
        fs::rename(self.stage.join("preparing"), self.stage.join("pending"))
            .map_err(|e| e.to_string())
    }

    fn replace(&self, file: &Output) -> Res<()> {
        let id = self
            .slots
            .iter()
            .position(|p| p == &file.path)
            .ok_or("unknown output slot")?;
        if file.data.is_some() {
            fs::rename(self.stage.join(format!("{id}.new")), &file.path).map_err(|e| e.to_string())
        } else {
            remove_if_present(&file.path)
        }
    }

    fn marker(&self) -> PathBuf {
        let name = self.slots[2].file_name().unwrap().as_encoded_bytes();
        self.stage.join(format!("pel-outputs-{}", digest(name)))
    }

    fn recover(&self) -> Res<()> {
        if !self.stage.symlink_metadata().is_ok_and(|m| m.is_dir()) {
            return Err(format!(
                "expected a staging directory at {}",
                self.stage.display()
            ));
        }
        if !self.marker().is_file() {
            return fs::remove_dir(&self.stage).map_err(|_| {
                format!("unrecognized staging directory at {}", self.stage.display())
            });
        }
        let pending = self.stage.join("pending");
        if pending.try_exists().map_err(|e| e.to_string())? {
            let journal = fs::read_to_string(&pending).map_err(|e| e.to_string())?;
            let mut rollback = vec![];
            let mut seen = vec![false; self.slots.len()];
            for line in journal.lines() {
                let parts: Vec<_> = line.split_whitespace().collect();
                let [index, before, after] = parts.as_slice() else {
                    return Err("invalid pending publication".into());
                };
                let id = index.parse::<usize>().map_err(|e| e.to_string())?;
                let path = self.slots.get(id).ok_or("invalid pending output")?;
                if std::mem::replace(&mut seen[id], true) {
                    return Err("duplicate pending output".into());
                }
                let current = fingerprint(path)?;
                if current == *before {
                    continue;
                }
                let old = self.stage.join(format!("{id}.old"));
                if current != *after || fingerprint(&old)? != *before {
                    return Err(format!(
                        "{} changed during publication. Previous files remain in {}",
                        path.display(),
                        self.stage.display()
                    ));
                }
                rollback.push((path, (*before != "-").then_some(old)));
            }
            for (path, old) in rollback.into_iter().rev() {
                if let Some(file) = old {
                    fs::rename(file, path).map_err(|e| e.to_string())?;
                } else {
                    remove_if_present(path)?;
                }
            }
            fs::remove_file(pending).map_err(|e| e.to_string())?;
        }
        self.cleanup()
    }

    fn cleanup(&self) -> Res<()> {
        for i in 0..self.slots.len() {
            for suffix in ["old", "new"] {
                remove_if_present(&self.stage.join(format!("{i}.{suffix}")))?;
            }
        }
        remove_if_present(&self.stage.join("preparing"))?;
        remove_if_present(&self.marker())?;
        fs::remove_dir(&self.stage).map_err(|e| format!("{}: {e}", self.stage.display()))
    }
}

fn remove_if_present(path: &Path) -> Res<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            Err(format!("{}: {e}", path.display()))
        }
        _ => Ok(()),
    }
}

fn publish(root: &Path, files: &[Output]) -> Res<()> {
    let tx = Publication::new(root)?;
    fs::create_dir(&tx.stage).map_err(|e| format!("{}: {e}", tx.stage.display()))?;
    let result = (|| {
        tx.prepare(files)?;
        for file in files {
            tx.replace(file)?;
        }
        fs::remove_file(tx.stage.join("pending")).map_err(|e| e.to_string())
    })();
    if let Err(e) = result {
        tx.recover()
            .map_err(|undo| format!("could not publish: {e}; rollback: {undo}"))?;
        return Err(format!("could not publish build outputs: {e}"));
    }
    let _ = tx.cleanup();
    Ok(())
}

fn seal(id: &str, artifacts: &[Option<Vec<u8>>], json: &[u8], text: &[u8]) -> String {
    let mut s = format!("pel-report-1\n{id}\n{}\n{}\n", digest(json), digest(text));
    for (i, file) in artifacts.iter().enumerate() {
        if i == 3 && file.is_none() {
            continue;
        }
        s += &file.as_deref().map(digest).unwrap_or_else(|| "-".into());
        s.push('\n');
    }
    digest(s.as_bytes()) + "\n"
}

pub(crate) fn paths(root: &Path) -> Res<[PathBuf; 4]> {
    let name = project_name(root)?;
    let out = root.join("build");
    Ok([
        out.join(&name),
        out.join(format!("{name}.linux")),
        out.join(format!("{name}.serve")),
        out.join(format!("{name}.x86_64")),
    ])
}

impl Build {
    pub fn finish(self, root: &Path, facts: Facts, program: Program<'_>) -> Res<()> {
        let out = root.join("build");
        let Facts { reports, pins } = facts;
        let Program {
            code,
            x86,
            x86_stack,
            shape,
            events,
            traces,
            serves,
            step_limit,
            trusted,
            given,
        } = program;
        if let Some(script) = &self.timing {
            exe::constant_time(
                &out,
                script,
                &reports.iter().map(|r| r.name.clone()).collect::<Vec<_>>(),
            )?;
        }
        if inputs(root)? != self.original {
            return Err(
                "project inputs changed during the build; rebuild before using the result".into(),
            );
        }
        let approval = approve::mode(root)?;
        let mut files = vec![];
        if !pins.changes.is_empty() {
            let (lock, text) = approve::updated(root, &pins.changes)?;
            files.push(Output::text(root.join(LOCK), lock));
            files.push(Output::text(root.join(TEXT), text));
        }
        let mode = match approval {
            None => "none",
            Some(false) => "main-and-trusted",
            Some(true) => "all",
        };
        let lock = match files.first() {
            Some(f) => f.data.as_deref().map(digest),
            None if approval.is_some() => Some(digest(&bytes(&root.join(LOCK))?)),
            None => None,
        };
        let region = self.target == Target::Region;
        let atomic = self.target == Target::Atomic;
        let function = self.target == Target::Function || region || atomic;
        let file = self.target == Target::File;
        let kind = match shape {
            _ if file => "file",
            _ if region => "region",
            _ if atomic => "atomic",
            _ if function => "function",
            Shape::Stream => "stream",
            _ if events => "events",
            Shape::Split => "split",
            Shape::Whole => "whole",
            Shape::Words => "words",
            Shape::Arena => "arena",
        };
        let mut entry = if atomic {
            "atomic_machine_code"
        } else if region {
            "region_machine_code"
        } else if events {
            "program_contract"
        } else {
            "program_machine_code"
        }
        .to_owned();
        if !trusted.is_empty() {
            entry += " (conditional)";
        }
        let timing = self.timing.is_some();
        let names = paths(root)?;
        let artifacts = if function {
            [Some(code.to_vec()), None, None, x86]
        } else if file {
            [None, Some(exe::file_elf(code)?), None, None]
        } else {
            [
                (!events)
                    .then(|| exe::executable(code, shape))
                    .transpose()?,
                Some(exe::elf(code, shape)?),
                serves.then(|| exe::serve_elf(code, shape)).transpose()?,
                None,
            ]
        };
        let mut targets = vec![];
        let mut text = format!(
            "Pel {}   {}   ARM64   {} linked bytes\nApproval   {mode}\nContract   {entry}\n",
            env!("CARGO_PKG_VERSION"),
            kind,
            code.len()
        );
        let scopes = [
            if atomic {
                ("arm64-lse-atomic", Some("atomic_machine_code"))
            } else if region {
                ("linux-arm64-region", Some("region_machine_code"))
            } else if function {
                ("arm64-function", Some("program_machine_code"))
            } else {
                ("macos-arm64", None)
            },
            if file {
                ("linux-arm64-file", Some("program_file"))
            } else if shape == Shape::Stream {
                ("linux-arm64-stream", Some("program_traces"))
            } else {
                ("linux-arm64", traces.then_some("program_traces"))
            },
            ("linux-arm64-serve", Some("program_serves")),
            ("x86_64-function", Some("xprogram_machine_code")),
        ];
        for ((path, artifact), (label, theorem)) in names.iter().zip(&artifacts).zip(scopes) {
            if let Some(data) = artifact {
                let name = path.file_name().unwrap().to_string_lossy();
                targets.push(format!(
                    r#"{{"target": {}, "file": {}, "sha256": {}, "entry_theorem": {}}}"#,
                    q(label),
                    q(&name),
                    q(&digest(data)),
                    opt(theorem)
                ));
                text += &format!(
                    "{label}   {name}   {}\n",
                    theorem.unwrap_or("start code outside the proof")
                );
            }
        }
        let main = reports.iter().find(|r| r.name == "main");
        let steps = main.and_then(|r| r.steps.as_deref());
        let stack = main.and_then(|r| r.stack);
        let stack = if atomic {
            Some(stack.and_then(|n| n.checked_add(48)).ok_or("missing atomic stack bound")?)
        } else {
            stack
        };
        let exact = self.loose.is_none();
        let marked: Vec<_> = reports
            .iter()
            .filter_map(|r| r.free.as_ref().map(|v| format!("{}: {v}", r.name)))
            .collect();
        let open: Vec<_> = reports
            .iter()
            .filter(|r| !r.missing.is_empty())
            .map(|r| r.name.clone())
            .collect();
        let result_fixed = main.and_then(|r| r.row[0]) == Some(true);
        let bytes_fixed = main.is_some_and(|r| r.row[1].unwrap_or(function));
        let fixed = result_fixed && bytes_fixed && main.is_some_and(|r| r.free.is_none());
        let ranges = main.map(|r| r.changed.as_slice()).unwrap_or_default();
        let improvements: Vec<_> = pins.changes.iter().map(|(k, _)| k.clone()).collect();
        if !improvements.is_empty() {
            text += &format!("Updated proof facts   {}\n", array(&improvements));
        }
        if file {
            text += "Linux descriptors   stdin 0   stdout 1   file 3   one byte per transfer   state 1048576 bytes\n";
        }
        if shape == Shape::Split && !events && !function {
            text += "Batch input   < 1048576 bytes   output buffer   1048576 bytes\n";
        }
        if atomic {
            text += "Atomic entry   ARM64 LSE   aligned live u64   acquire read and acquire-release compare exchange\n";
            text += "Fixed result refers to the transition. Returns the word before the successful update. Termination requires finite interference.\n";
        }
        if region {
            text += "Region entry   Linux ARM64   16-byte owner   65536-byte blocks   failure = 18446744073709551615\n";
            text += "Fixed results refer to the Pel callback. The OS chooses addresses and can refuse requests.\n";
        }
        text += &format!("Main result fixed   {result_fixed}   output fixed   {bytes_fixed}\n");
        if !ranges.is_empty() {
            text += &format!("Proved change limits   {}\n", array(ranges));
        }
        text += &format!(
            "Assumed contracts   {}\nGiven code with proofs   {}\n",
            array(&trusted),
            array(&given)
        );
        text += &format!(
            "Exact mode   {}\nFree   {}   Missing uniqueness   {}\n",
            self.loose.as_deref().unwrap_or("on"),
            array(&marked),
            array(&open)
        );
        text += &format!(
            "Main stack   {}\nMain steps   {}\n",
            stack
                .map(|s| format!("<= {s} bytes"))
                .unwrap_or("no bound proved".into()),
            steps.unwrap_or("no bound proved")
        );
        if let Some(bound) = x86_stack {
            text += &format!("x86-64 stack   <= {bound} bytes below the entry stack pointer\n");
        }
        text += &format!(
            "Timing   {}\nIndependent replay   pending\n",
            if timing {
                "program_ct (model observations of linked code)"
            } else {
                "not requested"
            }
        );
        if let Some([base, rate]) = step_limit {
            text += &format!(
                "Required main steps   <= {base} + {rate} * input.len() (program_step_limit)\n"
            );
        }
        let law = root.join("main.law").is_file();
        if law {
            text += "Public law   pel_public_law\n";
        }
        let json = format!(
            concat!(
                "{{\n  \"schema\": \"pel-report-1\", \"version\": {}, \"shape\": {}, \"linked_bytes\": {},\n",
                "  \"build_id\": {},\n",
                "  \"approval\": {}, \"lock_sha256\": {}, \"contract_theorem\": {},\n",
                "  \"assumptions\": {}, \"given\": {}, \"targets\": [{}],\n",
                "  \"exact\": {}, \"loose_reason\": {}, \"free\": {}, \"open\": {},\n",
                "  \"updated_facts\": {}, \"result_fixed\": {}, \"bytes_fixed\": {}, \"change_limits\": {},\n",
                "  \"main_fixed\": {}, \"stack_bytes\": {}, \"steps_bound\": {},\n",
                "{}  \"step_limit\": {},\n{}",
                "  \"timing_theorem\": {}, \"independently_verified\": false\n}}\n"
            ),
            q(env!("CARGO_PKG_VERSION")),
            q(kind),
            code.len(),
            build_id(),
            q(mode),
            opt(lock.as_deref()),
            q(entry.split_whitespace().next().unwrap()),
            array(&trusted),
            array(&given),
            targets.join(", "),
            exact,
            opt(self.loose.as_deref()),
            array(&marked),
            array(&open),
            array(&improvements),
            result_fixed,
            bytes_fixed,
            array(ranges),
            fixed,
            stack.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
            opt(steps),
            x86_stack.map(|n| format!("  \"x86_64_stack_bytes\": {n},\n")).unwrap_or_default(),
            step_limit.map(|n| format!("{n:?}")).unwrap_or_else(|| "null".into()),
            if law { "  \"law\": \"pel_public_law\",\n" } else { "" },
            opt(timing.then_some("program_ct"))
        );
        let id = input_id(root, &files)?;
        let stamp = seal(&id, &artifacts, json.as_bytes(), text.as_bytes());
        for (path, data) in names.into_iter().zip(artifacts) {
            files.push(Output {
                path,
                data,
                executable: !function,
            });
        }
        files.push(Output::text(out.join(JSON), json));
        files.push(Output::text(out.join(HUMAN), text));
        files.push(Output::text(out.join(STAMP), stamp));
        if let Some(control) = std::env::var_os("PEL_BUILD_CONTROL") {
            File::create_new(control).map_err(|e| format!("cannot start publication: {e}"))?;
        }
        publish(root, &files)?;
        for note in pins.notes {
            println!("  {note}");
        }
        println!("build evidence: pel report {}", root.display());
        Ok(())
    }
}

pub(crate) fn checked(root: &Path, json: bool) -> Res<Vec<u8>> {
    let out = root.join("build");
    let stamp = fs::read_to_string(out.join(STAMP))
        .map_err(|_| "no successful build receipt; run pel build first".to_string())?;
    let data = bytes(&out.join(JSON))?;
    let text = bytes(&out.join(HUMAN))?;
    let files = paths(root)?.map(|p| fs::read(p).ok());
    if stamp != seal(&inputs(root)?, &files, &data, &text) {
        return Err("stale build receipt: inputs or outputs changed; run pel build again".into());
    }
    Ok(if json { data } else { text })
}

pub fn report(root: &Path, json: bool) -> Res<()> {
    let _lock = lock(root)?;
    let data = checked(root, json)?;
    print!("{}", String::from_utf8(data).map_err(|e| e.to_string())?);
    Ok(())
}

fn verifier(args: &[&str]) -> Res<()> {
    let program = std::env::current_exe()
        .map_err(|e| e.to_string())?
        .with_file_name("pel-verify");
    let status = std::process::Command::new(&program)
        .args(args)
        .status()
        .map_err(|e| format!("{}: {e}. Install pel-verify next to pel", program.display()))?;
    if status.success() {
        Ok(())
    } else {
        Err("pel-verify rejected the request".into())
    }
}

pub fn verify(args: &[&str]) -> Res<()> {
    if args.iter().any(|s| {
        matches!(
            *s,
            "--write-policy" | "--pack" | "--model-only" | "--library-proofs" | "--assemble-library" | "--inspect-links" | "--draft-library" | "--draft-abstract"
        )
    }) {
        return Err("use pel policy or pel pack with a local project".into());
    }
    verifier(args)
}

pub fn package(action: &str, path: &str, output: &str, extra: &[&str]) -> Res<()> {
    let (serve, extra) = match extra {
        ["--serve", rest @ ..] | [rest @ .., "--serve"] => (true, rest),
        _ => (false, extra),
    };
    let command = match (action, extra) {
        ("policy", [] | ["--pin-steps"]) => "--write-policy",
        ("pack", [] | ["--model", _]) => "--pack",
        ("model", []) => "--model-only",
        _ => return Err(format!("invalid pel {action} arguments. See pel --help")),
    };
    let root = Path::new(path);
    let _lock = lock(root)?;
    checked(root, true)?;
    if action == "policy" {
        let script = exe::resource("hol/roundtrip.py")?;
        let status = std::process::Command::new("python3")
            .args(["-I", "-B"])
            .arg(&script)
            .arg(root)
            .arg(root.join("build"))
            .status()
            .map_err(|e| format!("python3 {}: {e}", script.display()))?;
        if !status.success() {
            return Err("the independent source contract comparison failed".into());
        }
        checked(root, true)?;
    }
    let mut args = vec![command, path, "-o", output];
    if serve {
        args.push("--serve");
    }
    args.extend_from_slice(extra);
    verifier(&args)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(tag: &str, test: impl FnOnce(&Path, &Publication, &[Output])) {
        let dir = std::env::temp_dir().join(format!("pel-output-{}-{tag}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let project = dir.join("hello");
        fs::create_dir_all(project.join("build")).unwrap();
        let tx = Publication::new(&project).unwrap();
        let mut files = Vec::new();
        for (id, path) in tx.slots.iter().enumerate() {
            if id != 2 {
                fs::write(path, format!("old-{id}")).unwrap();
            }
            files.push(Output {
                path: path.clone(),
                data: (id != 4).then(|| format!("new-{id}").into_bytes()),
                executable: (2..5).contains(&id),
            });
        }
        test(&project, &tx, &files);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn interruption_at_each_publication_boundary() {
        fixture("interrupt", |root, tx, files| {
            for cut in 0..=files.len() {
                fs::create_dir(&tx.stage).unwrap();
                tx.prepare(files).unwrap();
                for file in &files[..cut] {
                    tx.replace(file).unwrap();
                }
                let _guard = lock(root).unwrap();
                assert!(!tx.stage.exists());
                for (id, path) in tx.slots.iter().enumerate() {
                    if id == 2 {
                        assert!(!path.exists());
                    } else {
                        assert_eq!(fs::read_to_string(path).unwrap(), format!("old-{id}"));
                    }
                }
            }
        });
    }

    #[test]
    fn cleanup_after_the_last_rename_keeps_the_new_generation() {
        fixture("commit", |root, tx, files| {
            fs::create_dir(&tx.stage).unwrap();
            tx.prepare(files).unwrap();
            for file in files {
                tx.replace(file).unwrap();
            }
            fs::remove_file(tx.stage.join("pending")).unwrap();
            let _guard = lock(root).unwrap();
            assert!(!tx.stage.exists());
            for file in files {
                assert_eq!(fs::read(&file.path).ok(), file.data);
            }
        });
    }

    #[test]
    fn interrupted_replacement_cannot_overwrite_a_later_edit() {
        fixture("conflict", |root, tx, files| {
            fs::create_dir(&tx.stage).unwrap();
            tx.prepare(files).unwrap();
            tx.replace(&files[0]).unwrap();
            tx.replace(&files[1]).unwrap();
            fs::write(&files[1].path, "edited").unwrap();
            assert!(lock(root)
                .unwrap_err()
                .contains("changed during publication"));
            assert_eq!(fs::read_to_string(&files[0].path).unwrap(), "new-0");
            assert_eq!(fs::read_to_string(&files[1].path).unwrap(), "edited");
            assert_eq!(fs::read_to_string(tx.stage.join("1.old")).unwrap(), "old-1");
        });
    }

    #[test]
    fn staging_error_cannot_replace_an_approval() {
        fixture("failed", |root, tx, files| {
            fs::remove_file(&files[3].path).unwrap();
            fs::create_dir(&files[3].path).unwrap();
            assert!(publish(root, files)
                .unwrap_err()
                .contains("not a regular file"));
            assert_eq!(fs::read_to_string(&files[0].path).unwrap(), "old-0");
            assert!(!tx.stage.exists());
            fs::create_dir(&tx.stage).unwrap();
            fs::write(tx.stage.join("1.old"), "unrelated").unwrap();
            assert!(lock(root).is_err());
            assert_eq!(
                fs::read_to_string(tx.stage.join("1.old")).unwrap(),
                "unrelated"
            );
        });
    }
}
