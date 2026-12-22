use crate::evidence::{self, Facts, Program};
use crate::modular;
use crate::proof_cache::{Key, Products};
use crate::syntax::{self, Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "batches.rs"]
mod batches;
mod arguments;
mod results;
pub(crate) use arguments::WORDS as ARGUMENT_WORDS;
mod callgraph;
mod guidance;
mod mapmodel;
pub(crate) mod reading;
mod entry;
mod inline;
pub mod edit;
mod worker;
pub mod units;
#[path = "warm.rs"]
mod warm;
use batches::link_batches;

const MODEL: [(&str, &str); 34] = [
    ("bool", include_str!("../../prover/theories/bool.thy")),
    ("num", include_str!("../../prover/theories/num.thy")),
    ("tree", include_str!("../../prover/theories/tree.thy")),
    ("arith", include_str!("../../prover/theories/arith.thy")),
    ("pel", include_str!("../../prover/theories/pel.thy")),
    ("borrow", include_str!("../../prover/theories/borrow.thy")),
    ("seq", include_str!("../../prover/theories/seq.thy")),
    ("specs", include_str!("../../prover/theories/specs.thy")),
    ("arm", include_str!("../../prover/theories/arm.thy")),
    ("machine", include_str!("../../prover/theories/machine.thy")),
    ("decoding", include_str!("../../prover/theories/decoding.thy")),
    ("link", include_str!("../../prover/theories/link.thy")),
    ("modular", include_str!("../../prover/theories/modular.thy")),
    ("calls", include_str!("../../prover/theories/calls.thy")),
    ("program", include_str!("../../prover/theories/program.thy")),
    ("function", include_str!("../../prover/theories/function.thy")),
    ("image", include_str!("../../prover/theories/image.thy")),
    ("direct", include_str!("../../prover/theories/direct.thy")),
    ("trace", concat!(include_str!("../../prover/theories/svc.thy"), include_str!("../../prover/theories/trace.thy"))),
    ("count", include_str!("../../prover/theories/count.thy")),
    ("sep", include_str!("../../prover/theories/sep.thy")),
    ("layout", include_str!("../../prover/theories/layout.thy")),
    ("ends", include_str!("../../prover/theories/ends.thy")),
    ("conv", include_str!("../../prover/theories/conv.thy")),
    ("meets2", include_str!("../../prover/theories/meets2.thy")),
    ("logic", include_str!("../../prover/theories/logic.thy")),
    ("pieces", include_str!("../../prover/theories/pieces.thy")),
    ("reflect", include_str!("../../prover/theories/reflect.thy")),
    ("closing", include_str!("../../prover/theories/closing.thy")),
    ("links", include_str!("../../prover/theories/links.thy")),
    ("grow", include_str!("../../prover/theories/grow.thy")),
    ("events", include_str!("../../prover/theories/events.thy")),
    ("evtrace", concat!(include_str!("../../prover/theories/place.thy"), include_str!("../../prover/theories/evtrace.thy"))),
    ("evlogic", include_str!("../../prover/theories/evlogic.thy")),
];

const PRELUDE: &str = "digits.peli";
const STD: [(&str, &str); 53] = [
    ("args.peli", include_str!("../../lib/args.peli")),
    ("copy_within.pel", include_str!("../../lib/copy_within.pel")),
    ("copy_from.pel", include_str!("../../lib/copy_from.pel")),
    ("fill_range.pel", include_str!("../../lib/fill_range.pel")),
    ("stdin_read.pel", include_str!("../../lib/stdin_read.pel")),
    ("stdout_write.pel", include_str!("../../lib/stdout_write.pel")),
    ("stderr_write.pel", include_str!("../../lib/stderr_write.pel")),
    ("fd_read.pel", include_str!("../../lib/fd_read.pel")),
    ("fd_write.pel", include_str!("../../lib/fd_write.pel")),
    ("fd_read_once.pel", include_str!("../../lib/fd_read_once.pel")),
    ("fd_write_once.pel", include_str!("../../lib/fd_write_once.pel")),
    ("fd_flush.pel", include_str!("../../lib/fd_flush.pel")),
    ("poll.peli", include_str!("../../lib/poll.peli")),
    ("poll_word.pel", include_str!("../../lib/poll_word.pel")),
    ("poll_hint.pel", include_str!("../../lib/poll_hint.pel")),
    ("poll_one.pel", include_str!("../../lib/poll_one.pel")),
    ("poll_fd.pel", include_str!("../../lib/poll_fd.pel")),
    ("poll_pair.pel", include_str!("../../lib/poll_pair.pel")),
    ("poll_choice.peli", include_str!("../../lib/poll_choice.peli")),
    ("poll_cancel.pel", include_str!("../../lib/poll_cancel.pel")),
    ("poll_once.pel", include_str!("../../lib/poll_once.pel")),
    ("fd_open.pel", include_str!("../../lib/fd_open.pel")),
    ("fd_close.pel", include_str!("../../lib/fd_close.pel")),
    ("fd_truncate.pel", include_str!("../../lib/fd_truncate.pel")),
    ("fd_stat.pel", include_str!("../../lib/fd_stat.pel")),
    ("fd_write_all.pel", include_str!("../../lib/fd_write_all.pel")),
    ("fd_pump.pel", include_str!("../../lib/fd_pump.pel")),
    ("fd_copy.pel", include_str!("../../lib/fd_copy.pel")),
    ("stdout_write_all.pel", include_str!("../../lib/stdout_write_all.pel")),
    ("stderr_write_all.pel", include_str!("../../lib/stderr_write_all.pel")),
    ("stderr_write3.pel", include_str!("../../lib/stderr_write3.pel")),
    ("fd_pump_out.pel", include_str!("../../lib/fd_pump_out.pel")),
    ("fd_copy_out.pel", include_str!("../../lib/fd_copy_out.pel")),
    ("fd_count.pel", include_str!("../../lib/fd_count.pel")),
    ("path_copy_out.pel", include_str!("../../lib/path_copy_out.pel")),
    ("path_count.pel", include_str!("../../lib/path_count.pel")),
    ("args_load.pel", include_str!("../../lib/args_load.pel")),
    ("arg_end.pel", include_str!("../../lib/arg_end.pel")),
    ("arg_next.pel", include_str!("../../lib/arg_next.pel")),
    ("bytes_same.pel", include_str!("../../lib/bytes_same.pel")),
    ("stdout_dec_line.pel", include_str!("../../lib/stdout_dec_line.pel")),
    ("same.peli", include_str!("../../lib/same.peli")),
    (PRELUDE, include_str!("../../lib/digits.peli")),
    ("decimal_width.peli", include_str!("../../lib/decimal_width.peli")),
    ("span_digits.peli", include_str!("../../lib/span_digits.peli")),
    ("span_digits.pel", include_str!("../../lib/span_digits.pel")),
    ("parse_dec.peli", include_str!("../../lib/parse_dec.peli")),
    ("parse_dec.pel", include_str!("../../lib/parse_dec.pel")),
    ("put_dec.peli", include_str!("../../lib/put_dec.peli")),
    ("put_dec.pel", include_str!("../../lib/put_dec.pel")),
    ("put_dec.steps", include_str!("../../lib/put_dec.steps")),
    ("parse_dec.steps", include_str!("../../lib/parse_dec.steps")),
    ("span_digits.steps", include_str!("../../lib/span_digits.steps")),
];

fn standard_theory(source: &str, file: &str) -> Option<&'static str> {
    Some(match (source, file) {
        ("std/stdin_read.pel", "stdin_read.thy") => include_str!("../../lib/stdin_read.thy"),
        ("std/stdout_write.pel", "stdout_write.thy") => include_str!("../../lib/stdout_write.thy"),
        ("std/stderr_write.pel", "stderr_write.thy") => include_str!("../../lib/stderr_write.thy"),
        ("std/fd_read.pel", "fd_read.thy") => include_str!("../../lib/fd_read.thy"),
        ("std/fd_write.pel", "fd_write.thy") => include_str!("../../lib/fd_write.thy"),
        ("std/fd_read_once.pel", "fd_read_once.thy") => include_str!("../../lib/fd_read_once.thy"),
        ("std/fd_write_once.pel", "fd_write_once.thy") => include_str!("../../lib/fd_write_once.thy"),
        ("std/poll_once.pel", "poll_once.thy") => include_str!("../../lib/poll_once.thy"),
        ("std/fd_open.pel", "fd_open.thy") => include_str!("../../lib/fd_open.thy"),
        ("std/fd_close.pel", "fd_close.thy") => include_str!("../../lib/fd_close.thy"),
        ("std/fd_truncate.pel", "fd_truncate.thy") => include_str!("../../lib/fd_truncate.thy"),
        ("std/fd_stat.pel", "fd_stat.thy") => include_str!("../../lib/fd_stat.thy"),
        _ => return None,
    })
}

fn proof_references(root: &Path, law: Option<&str>) -> Option<String> {
    let mut proofs = String::new();
    let mut add = |theory: &str| {
        if !crate::vocab::independent(theory) {
            proofs.push_str(theory);
            proofs.push('\n');
        }
    };
    if let Some(text) = law {
        add(text);
    }
    for entry in std::fs::read_dir(root).ok()? {
        let entry = entry.ok()?;
        let file = entry.file_name();
        let Some(unit) = file.to_str()?.strip_suffix(".labels") else { continue };
        let labels = crate::label::entries(root, unit).ok()?;
        if labels.is_empty() {
            std::fs::read_to_string(entry.path()).ok()?;
        }
        for (_, _, proof, goal) in labels {
            add(&std::fs::read_to_string(proof).ok()?);
            add(&std::fs::read_to_string(goal).ok()?);
        }
    }
    Some(proofs)
}

fn select_standard(sources: &mut evidence::Sources, proofs: &str) {
    let unused = syntax::inputs::unused_standard(sources, PRELUDE, proofs, |source, text| {
        let files = syntax::given_files(text);
        !files.is_empty() && files.iter().all(|file| {
            if source.starts_with("std/") {
                return standard_theory(source, file).is_some_and(crate::vocab::independent);
            }
            Path::new(source).parent().and_then(|p| std::fs::read_to_string(p.join(file)).ok())
                .is_some_and(|text| crate::vocab::independent(&text))
        })
    });
    for name in unused {
        sources.remove(&format!("{name}.peli"));
    }
}

#[derive(Clone)]
struct Unit {
    name: String,
    generated: bool,
    file: String,
    contract: String,
    face: Vec<Item>,
    items: Vec<Item>,
    calls: Vec<String>,
    area: usize,
    trusted: bool,
    given: Option<String>,
    again: bool,
    cycle: Vec<String>,
    back: Option<String>,
}

enum Fallback {
    Ready(String),
    Caller { printed: String, tail: String },
}

impl Fallback {
    fn append(&mut self, tail: &str) {
        match self {
            Self::Ready(t) => *t = format!("{}\n\n{tail}", t.trim_end()),
            Self::Caller { tail: t, .. } => t.push_str(tail),
        }
    }

    fn write(&self, thy: &Path, name: &str, units: &[Unit], vocab: &[Item]) -> Res<()> {
        let script = match self {
            Self::Ready(t) => return crate::pool::write_generated(thy, t).map_err(|e| e.to_string()),
            Self::Caller { printed, tail } => std::thread::scope(|scope| {
                std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(scope, || {
                    let u = units.iter().find(|u| u.name == name).ok_or("missing caller")?;
                    crate::lower::set_vocab(vocab);
                    crate::lower::set_framed(&units.iter().map(|u| u.items.as_slice()).collect::<Vec<_>>());
                    crate::caller::set_cycle((u.again || !u.cycle.is_empty()).then(|| u.cycle.clone()));
                    let mut theirs = vec![vocab.to_vec()];
                    theirs.extend(u.calls.iter().filter_map(|c| units.iter().find(|x| x.name == *c)).map(|x| x.face.clone()));
                    if u.again {
                        theirs.push(u.face.clone());
                    }
                    let text = crate::steer::scripts(&crate::caller::proof(&u.face, &theirs, &u.items, vocab, printed)?);
                    Ok::<_, String>(if tail.is_empty() { text } else { format!("{}\n\n{tail}", text.trim_end()) })
                }).map_err(|e| e.to_string())?.join().map_err(|_| format!("could not generate the alternative proof for {name}"))?
            })?,
        };
        crate::pool::write_generated(thy, script).map_err(|e| e.to_string())
    }
}

fn counterexample(out: &Path, body: &str, units: &[Unit]) -> Option<String> {
    let find = |name: &str| units.iter().find(|u| u.name == name && !u.trusted && u.given.is_none() && !u.again);
    let unit = find(body.strip_suffix("_body")?)?;
    let [target] = unit.calls.as_slice() else { return None };
    let callee = find(target)?;
    if !callee.calls.is_empty() {
        return None;
    }
    let f = public(&unit.items).into_iter().find(|f| f.name == unit.name && !f.ghost)?;
    let instructions = |u: &Unit| {
        let printed = std::fs::read_to_string(out.join(format!("{}_code.out", u.name))).ok()?;
        let start = format!("print pel_{}_code = ", u.name);
        let text = printed.lines().find_map(|l| l.strip_prefix(&start))?;
        if text.len() > 1 << 18 || text.matches("Cons ").take(2049).count() > 2048 {
            return None;
        }
        let code = crate::caller::instrs(text);
        (crate::opt::term(&code).replace("(Nil)", "Nil") == text).then_some(code)
    };
    crate::contract::witness::search(f, &instructions(unit)?, &instructions(callee)?)
}

enum Specialize<'a> {
    Check(&'a [Unit]),
    Operand(&'a edit::operands::Instance),
    Loading(&'a str, &'a mut Option<PathBuf>, &'a mut Option<PendingImage>),
}

struct PendingImage {
    name: String,
    source: PathBuf,
    deps: Vec<PathBuf>,
    printed: String,
    purpose: String,
}

struct MachineCode {
    homes: pel_optimizer::Homes,
    pending: Option<PendingImage>,
    lib: PathBuf,
    printed: String,
    loading: Option<PathBuf>,
}

#[derive(Clone)]
struct Prover {
    overlap: bool,
    worker: worker::Service,
    deferred: Option<edit::Deferred>,
    checked: std::collections::HashSet<String>,
    scopes: HashMap<String, String>,
    vocabulary: std::collections::HashSet<PathBuf>,
    readers: std::sync::Arc<std::sync::OnceLock<HashMap<String, Vec<String>>>>,
    project: bool,
    timing: bool,
    exe: PathBuf,
    out: PathBuf,
    quiet: bool,
}

fn reset_proof(lib: &Path) -> Res<()> {
    for ext in ["own", "lib", "holproof"] {
        let path = lib.with_extension(ext);
        if let Err(e) = std::fs::remove_file(&path) {
            if e.kind() != std::io::ErrorKind::NotFound {
                return Err(format!("{}: {e}", path.display()));
            }
        }
    }
    Ok(())
}

fn proved_bytes(theorem: &str, symbol: &str, path: &Path) -> Vec<String> {
    vec!["--require".into(), theorem.into(), "--bytes".into(), symbol.into(), path.display().to_string()]
}

fn require_proof(lib: &Path) -> Res<()> {
    for path in [lib.to_path_buf(), lib.with_extension("holproof")] {
        if !path.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) {
            return Err(format!("pel-prover did not produce {}", path.display()));
        }
    }
    Ok(())
}

fn statements(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for line in text.lines() {
        let mut rest = line;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("--") {
                break;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            let (tok, after) = if end > 0 {
                (&rest[..end], &rest[end..])
            } else if let Some(tail) = rest.strip_prefix('"') {
                let end = tail.find('"').map_or(rest.len(), |e| e + 2);
                (&rest[..end], &rest[end..])
            } else {
                let n = rest.chars().next().map_or(1, |c| c.len_utf8());
                (&rest[..n], &rest[n..])
            };
            rest = after;
            match tok {
                "proof" if !inside => inside = true,
                "qed" if inside => {
                    inside = false;
                    out += "proof qed ";
                }
                _ if inside => {}
                _ => {
                    out += tok;
                    out.push(' ');
                }
            }
        }
        if !inside {
            out.push('\n');
        }
    }
    out
}

impl Prover {
    fn new(exe: PathBuf, out: PathBuf, quiet: bool) -> Self {
        Self {
            exe, out, quiet, overlap: false, deferred: None, worker: worker::Service::default(),
            checked: Default::default(), scopes: Default::default(), vocabulary: Default::default(),
            readers: Default::default(), project: false, timing: false,
        }
    }

    fn track_checks(&mut self, units: &[Unit], vocab: &[Item], xcalls: bool) -> Res<()> {
        for u in units {
            let f = public(&u.items)[0];
            if let Some(names) = &f.proof_scope {
                let inputs = crate::vocab::proof_inputs(vocab, names).map_err(|e| format!("{}: {e}", u.file))?;
                if xcalls {
                    self.scopes.insert(format!("xunit_{}_x64", u.name), inputs.clone());
                }
                self.scopes.insert(format!("{}_body", u.name), inputs);
            }
            let asserts = f.body.as_deref().is_some_and(|body| crate::flow::has(body, &|s| matches!(s.kind, StmtKind::Assert(_))));
            if f.proof_scope.is_some() || !f.checks.is_empty() || asserts {
                self.checked.insert(format!("{}_body", u.name));
                if xcalls {
                    self.checked.insert(format!("xunit_{}_x64", u.name));
                } else {
                    self.checked.insert("xprogram".into());
                }
            }
        }
        if !xcalls {
            if let Some(names) = inline::common_scope(units) {
                self.scopes.insert("xprogram".into(), crate::vocab::proof_inputs(vocab, &names)?);
            }
        }
        Ok(())
    }

    fn run(&self, name: &str, uses: &[PathBuf], thy: &Path, extra: &[String], what: &str) -> Res<PathBuf> {
        self.run_limited(name, uses, thy, extra, what, None)
    }

    fn loading(&self, name: &str, deps: &[PathBuf], offered: &str) -> Option<(Vec<PathBuf>, String)> {
        if !self.worker.enabled("PEL_EDIT_LOADING") || crate::proof_cache::isolated()
            || std::env::var("PEL_FRESH").as_deref() == Ok("1") || std::env::var("PEL_EDIT_GOALS").as_deref() == Ok("1") {
            return None;
        }
        let kind = format!("{name}_loading");
        for stamp in [&kind, &format!("{name}_code")] {
            if self.out.join(format!("{stamp}.given")).try_exists().ok()? {
                return None;
            }
        }
        let previous = self.out.join(format!("{name}_code.out"));
        let meta = previous.symlink_metadata().ok()?;
        if !meta.is_file() || meta.len() > 4 << 20 {
            return None;
        }
        let printed = std::fs::read_to_string(previous).ok()?;
        let (lemma, proof) = crate::opt::image::loading(name, offered, &printed)?;
        let source = self.out.join(format!("{kind}.thy"));
        crate::pool::write_generated(&source, lemma).ok()?;
        let lib = self.run_limited(&kind, deps, &source, &[], &format!("loading instructions of {name}"), Some(3)).ok()?;
        let mut uses = deps.to_vec();
        uses.push(lib);
        Some((uses, proof))
    }

    fn machine_code(&self, name: &str, code: &str, deps: &[PathBuf], hints: &crate::opt::Hints) -> Res<MachineCode> {
        let what = format!("the machine code of {name}");
        let preview = crate::opt::preview(code, name);
        let mode = std::env::var("PEL_PREVIEW").ok();
        let compare = mode.as_deref() == Some("compare");
        let native = matches!(mode.as_deref(), None | Some("native" | "compare"));
        let proposal = if native && preview.is_some() {
            modular::draft(code, name)
        } else {
            None
        };
        let selection = match (proposal.is_some(), compare) {
            (false, _) => "theory",
            (true, true) => "matched",
            (true, false) => "native",
        };
        let mut draft_files = None;
        let input = match proposal {
            Some(list) if !compare => list,
            _ => {
                let key = format!("{name}_draft");
                let draft = self.out.join(format!("{key}.thy"));
                crate::pool::write_generated(&draft, preview.as_deref().unwrap_or(code)).map_err(|e| e.to_string())?;
                let lib = self.run_saved(&key, deps, &draft, &[], &what, None, false, None)?;
                let printed = read(&lib.with_extension("out"))?;
                let list = crate::opt::instructions(name, &printed);
                if proposal.as_ref().is_some_and(|proposed| *proposed != list) {
                    return Err(format!("the instruction proposal for {name} differs from the theory"));
                }
                draft_files = Some((key, draft, lib, printed));
                list
            }
        };
        crate::profile::proposal(name, selection, input.len());
        let (optimized, homes) = match crate::opt::shorter(code, name, &input, hints, self.timing) {
            Some((text, homes)) => (Some(text), homes),
            None if !hints.selectors.is_empty() => return Err(format!("{name}: cannot lower the eight-register call sequence")),
            None => (None, pel_optimizer::Homes::default()),
        };
        if let Some(text) = optimized.as_deref().or_else(|| preview.as_ref().map(|_| code)) {
            let thy = self.out.join(format!("{name}_code.thy"));
            let offered = if self.worker.handles(&format!("{name}_code")) && self.worker.enabled("PEL_EDIT_IMAGE") {
                crate::opt::image::propose(name, text)
            } else {
                None
            };
            crate::pool::write_generated(&thy, offered.as_deref().unwrap_or(text)).map_err(|e| e.to_string())?;
            let purpose = match optimized {
                Some(_) => format!("the optimized machine code of {name}"),
                None => format!("the final machine code of {name}"),
            };
            let mut pending = None;
            let mut auxiliary = None;
            let attempt = offered.as_deref().map(|source| Specialize::Loading(source, &mut auxiliary, &mut pending));
            let kind = format!("{name}_code");
            let shorter = match self.run_saved(&kind, deps, &thy, &[], &purpose, None, true, attempt) {
                Err(_) if offered.is_some() => {
                    auxiliary = None;
                    crate::pool::write_generated(&thy, text).map_err(|e| e.to_string())?;
                    self.run(&kind, deps, &thy, &[], &purpose)?
                }
                other => other?,
            };
            let printed = match &pending {
                Some(image) => image.printed.clone(),
                None => read(&shorter.with_extension("out"))?,
            };
            if let Some((_, _, lib, _)) = draft_files {
                let _ = crate::pool::remove_if_present(&lib.with_extension("holproof"));
            }
            return Ok(MachineCode { homes, pending, lib: shorter, printed, loading: auxiliary });
        }
        let (key, draft, lib, printed) = draft_files.ok_or("missing original machine code")?;
        if !lib.with_extension("holproof").metadata().is_ok_and(|m| m.len() > 0) {
            self.run(&key, deps, &draft, &[], &what)?;
        }
        Ok(MachineCode { homes, pending: None, lib, printed, loading: None })
    }

    fn run_limited(&self, name: &str, uses: &[PathBuf], thy: &Path, extra: &[String], what: &str, limit: Option<u64>) -> Res<PathBuf> {
        self.run_saved(name, uses, thy, extra, what, limit, true, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_saved(&self, name: &str, uses: &[PathBuf], thy: &Path, extra: &[String], what: &str, limit: Option<u64>, export: bool, attempt: Option<Specialize<'_>>) -> Res<PathBuf> {
        let begun = std::time::Instant::now();
        let lib = self.out.join(format!("{name}.lib"));
        let text = std::fs::read_to_string(thy).map_err(|e| format!("{}: {e}", thy.display()))?;
        let uses = &crate::trimuse::trim(uses, &text);
        let checked = self.checked.contains(name);
        let full = checked || name.starts_with("vocab_") || name == "xprogram"
            || ["_body", "_rules", "_operand", "_loading", "_x64"].iter().any(|suffix| name.ends_with(suffix))
            || std::env::var_os("PEL_KEY_PROOFS").is_some();
        let script = if full { text } else { statements(&text) };
        let given = self.out.join(format!("{name}.given"));
        let supplied = match std::fs::read(&given) {
            Ok(data) => Some(data),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("{}: {e}", given.display())),
        };
        let places = name.strip_suffix("_body").map(crate::sepgen::place_list).unwrap_or_default();
        let body = name.ends_with("_body");
        let reflect = body && script.contains("reflect [");
        let scope = self.scopes.get(name);
        let (products, mut flags) = Products::theory(name, extra, export, reflect)?;
        let import = |u: &PathBuf| if scope.is_some() && self.vocabulary.contains(u) { "--vocab" } else { "--use" };
        if let Some(scope) = scope {
            flags.push_str(&format!("--scope\t{scope}\n"));
            for u in uses {
                flags.push_str(import(u));
            }
        }
        let worker = scope.is_none() && self.worker.handles(name);
        let operand = name.ends_with("_operand") && self.worker.enabled("PEL_EDIT_CHAIN");
        let compact = (body || operand) && worker && supplied.is_none() && !crate::proof_cache::isolated()
            && std::env::var("PEL_FRESH").as_deref() != Ok("1") && std::env::var("PEL_EDIT_GOALS").as_deref() != Ok("1");
        let search = worker::Search::read(|key| std::env::var_os(key).map_or(compact && self.worker.snapshot, |v| v == "1"));
        let kind = [full as u8, checked as u8, search.kind(compact, supplied.is_some())];
        let identity = Key::new(&self.exe, name, &[b"theory", &kind, script.as_bytes(), flags.as_bytes(), places.as_bytes(), supplied.as_deref().unwrap_or_default()], uses)?;
        let (key, own) = (&identity.full, &identity.own);
        if let Some(deferred) = &self.deferred {
            deferred.offer(&self.out, name, own);
        }
        let own_stamp = self.out.join(format!("{name}.own"));
        let stamp = self.out.join(format!("{name}.key"));
        let outputs_exist = (!export || lib.with_extension("holproof").metadata().is_ok_and(|m| m.len() > 0))
            && (!(reflect || name.ends_with("_code") || name.ends_with("_draft")) || lib.with_extension("out").is_file())
            && extra.windows(3).all(|w| w[0] != "--bytes" || Path::new(&w[2]).exists());
        if outputs_exist && lib.exists() && crate::pool::made(&lib, key) {
            return Ok(lib);
        }
        let fresh = std::env::var("PEL_FRESH").is_ok_and(|v| v == "1") || (body && crate::proof_cache::isolated());
        let share = self.project && !fresh && supplied.is_none();
        if !fresh && lib.exists() && outputs_exist && std::fs::read_to_string(&stamp).is_ok_and(|k| k == *key) && products.valid(&self.out, &identity, true) {
            if !self.quiet {
                println!("  {what} (unchanged)");
            }
            crate::profile::run(name, begun, "unchanged");
            record_uses(&self.out, name, uses)?;
            crate::pool::make(&lib, key);
            return Ok(lib);
        }
        if share {
            if let Some(saved) = products.find(&identity) {
                self.forget_users(name);
                saved.restore(&self.out, &products).map_err(|e| format!("restoring {name}: {e}"))?;
                if let Some(unit) = name.strip_suffix("_body") {
                    std::fs::write(self.out.join(format!("{unit}.places")), &places).map_err(|e| e.to_string())?;
                }
                record_uses(&self.out, name, uses)?;
                products.seal(&self.out, &identity)?;
                std::fs::write(&own_stamp, own).map_err(|e| e.to_string())?;
                std::fs::write(&stamp, key).map_err(|e| e.to_string())?;
                crate::pool::make(&lib, key);
                if !self.quiet {
                    println!("  {what} (unchanged) [shared]");
                }
                crate::profile::run(name, begun, "shared");
                return Ok(lib);
            }
        }
        if (!checked || scope.is_some()) && still() && !fresh && lib.exists() && outputs_exist && std::fs::read_to_string(&own_stamp).is_ok_and(|k| k == *own) && products.valid(&self.out, &identity, false) {
            let kept = if self.worker.handles(name) {
                let mut cmd = Command::new(&self.exe);
                for u in uses {
                    cmd.arg("--use").arg(u);
                }
                cmd.arg("--still").arg(&lib);
                self.worker.call(&cmd, begun, None, None)?.is_some_and(|r| r.ok)
            } else {
                crate::proof_cache::rebind(name, &lib, uses)
            };
            if kept {
                if !self.quiet {
                    println!("  {what} (kept: what it reads is unchanged)");
                }
                crate::profile::run(name, begun, "kept");
                record_uses(&self.out, name, uses)?;
                products.seal(&self.out, &identity)?;
                std::fs::write(&stamp, key).map_err(|e| e.to_string())?;
                crate::pool::make(&lib, key);
                return Ok(lib);
            }
        }
        if std::env::var_os("PEL_NO_SEARCH").is_some() {
            return Err(format!("{what}: there is no kept proof of these statements, and PEL_NO_SEARCH is set"));
        }
        let candidates = match &attempt {
            Some(Specialize::Check(units)) if supplied.is_none() => Some(*units),
            _ => None,
        };
        if let Some(Specialize::Loading(source, dependency, pending)) = attempt {
            if let Some(unit) = name.strip_suffix("_code").filter(|_| self.overlap) {
                let eligible = !fresh && supplied.is_none() && !self.checked.contains(&format!("{unit}_body"))
                    && ["code", "body", "loading", "operand"].iter().all(|role| {
                        matches!(self.out.join(format!("{unit}_{role}.given")).try_exists(), Ok(false))
                    });
                if let Some(printed) = edit::operands::preview(unit, source).filter(|_| eligible && outputs_exist) {
                    *pending = Some(PendingImage {
                        name: unit.into(), source: thy.to_path_buf(), deps: uses.clone(),
                        printed, purpose: what.to_string(),
                    });
                    return Ok(lib);
                }
            }
            if let Some((deps, proof)) = name.strip_suffix("_code").and_then(|u| self.loading(u, uses, source)) {
                crate::pool::write_generated(thy, proof).map_err(|e| e.to_string())?;
                match self.run(name, &deps, thy, extra, what) {
                    Ok(lib) => {
                        *dependency = deps.last().cloned();
                        return Ok(lib);
                    }
                    Err(reason) => {
                        if std::env::var_os("PEL_TRACE").is_some() {
                            eprintln!("loading instructions: {}", reason.lines().next().unwrap_or_default());
                        }
                        crate::pool::write_generated(thy, source).map_err(|e| e.to_string())?;
                    }
                }
            }
        } else if let Some(Specialize::Operand(instance)) = attempt.filter(|_| compact && !checked) {
            match instance.attempt(self, uses, thy, limit, what) {
                Ok(proof) => return Ok(proof),
                Err(reason) => {
                    instance.reject();
                    if std::env::var_os("PEL_TRACE").is_some() {
                        eprintln!("instruction argument proof: {}", reason.lines().next().unwrap_or_default());
                    }
                    crate::pool::write_generated(thy, &script).map_err(|e| e.to_string())?;
                }
            }
        }
        let _ = std::fs::remove_file(&stamp);
        self.forget_users(name);
        let record = self.out.join(name);
        let _ = std::fs::remove_file(record.with_extension("labels.tsv"));
        let _ = std::fs::remove_dir_all(record.with_extension("goals"));
        record_uses(&self.out, name, uses)?;
        let mut cmd = crate::proof_cache::prover(&self.exe, body);
        cmd.env("PEL_LABEL_RECORD", &record).env_remove("PEL_FOCUS");
        if compact {
            search.set(&mut cmd);
            cmd.env("PEL_LABEL_COMPACT", "1");
            if operand {
                cmd.env("PEL_LABEL_CERT", record.with_extension("cert"));
                let _ = std::fs::remove_file(record.with_extension("cert.run"));
            }
        }
        let brief = self.out.join(format!("{name}.brief"));
        let _ = std::fs::remove_file(&brief);
        let clause = self.out.join(format!("{name}.clause"));
        let late = |limit: Option<u64>| {
            let at = std::fs::read_to_string(&clause).unwrap_or_default();
            match at.trim().is_empty() {
                true => format!("the proof took longer than {} seconds", limit.unwrap_or(0)),
                false => format!("the proof took longer than {} seconds\n  it was showing {}", limit.unwrap_or(0), at.trim()),
            }
        };
        let each = worker::clause_budget(body, limit, std::env::var("PEL_CLAUSE_SECS").ok().as_deref());
        if limit.is_some() || each.is_some() {
            cmd.env("PEL_CLAUSE_LOG", &clause);
        }
        if limit.is_some() {
            cmd.env("PEL_BRIEF_LOG", &brief);
            if std::env::var("PEL_LABEL_STEPS").is_err() {
                cmd.env("PEL_LABEL_STEPS", crate::sepgen::flowgen::steps());
            }
        }
        if let Some(unit) = name.strip_suffix("_body") {
            cmd.env("PEL_LABEL_CERT", self.out.join(format!("{unit}.cert")));
            let _ = std::fs::remove_file(self.out.join(format!("{unit}.cert.run")));
            let path = self.out.join(format!("{unit}.places"));
            std::fs::write(&path, &places).map_err(|e| e.to_string())?;
            cmd.env("PEL_PLACES", &path);
        }
        if given.exists() {
            cmd.env("PEL_LABEL_GIVEN", &given);
        }
        if let Some(scope) = scope {
            cmd.arg("--scope").arg(scope);
        }
        for u in uses {
            cmd.arg(import(u)).arg(u);
        }
        cmd.arg("--save").arg(&lib).arg(thy).args(extra);
        cmd.arg("--export").arg(self.out.join(format!("{name}.holproof")));
        if !self.quiet {
            println!("  proving {what}");
        }
        let (out_path, err_path) = (self.out.join(format!("{name}.out")), self.out.join(format!("{name}.err")));
        let start = std::time::Instant::now();
        let mut again = true;
        let (ok, status, stdout, stderr) = loop {
            reset_proof(&lib)?;
            let _ = std::fs::remove_file(&clause);
            if let Some(error) = candidates.and_then(|units| counterexample(&self.out, name, units)) {
                std::fs::write(&out_path, "").map_err(|e| e.to_string())?;
                std::fs::write(&err_path, &error).map_err(|e| e.to_string())?;
                crate::profile::run(name, begun, "failed");
                return Err(error);
            }
            let (ok, status) = if worker {
                if self.worker.on_code {
                    if let Some(unit) = name.strip_suffix("_code") {
                        self.worker.prepare(unit, 1)?;
                    }
                }
                let Some(reply) = self.worker.call(&cmd, start, limit, each.map(|n| (clause.as_path(), n)))? else {
                    crate::profile::run(name, begun, "timeout");
                    crate::sepgen::flowgen::ran_out(name, &brief);
                    return Err(late(limit));
                };
                std::fs::write(&out_path, reply.stdout).map_err(|e| e.to_string())?;
                std::fs::write(&err_path, reply.stderr).map_err(|e| e.to_string())?;
                (reply.ok, "worker failure".to_string())
            } else {
                let out_file = std::fs::File::create(&out_path).map_err(|e| e.to_string())?;
                let err_file = std::fs::File::create(&err_path).map_err(|e| e.to_string())?;
                cmd.stdout(out_file).stderr(err_file);
                let mut child = cmd.spawn().map_err(|e| format!("cannot run {}: {e}", self.exe.display()))?;
                let mut watch = each.map(worker::ClauseWatch::new);
                let status = loop {
                    if limit.is_none() && watch.is_none() {
                        break child.wait().map_err(|e| e.to_string())?;
                    }
                    if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                        break status;
                    }
                    if FAILED.load(std::sync::atomic::Ordering::Relaxed) {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err("stopped: another function failed first (PEL_FAST=1)".to_string());
                    }
                    if limit.is_some_and(|l| start.elapsed().as_secs() >= l) {
                        let _ = child.kill();
                        let _ = child.wait();
                        crate::profile::run(name, begun, "timeout");
                        crate::sepgen::flowgen::ran_out(name, &brief);
                        return Err(late(limit));
                    }
                    if let Some(clock) = &mut watch {
                        if let Err(reason) = clock.check(&clause) {
                            let _ = child.kill();
                            let _ = child.wait();
                            crate::profile::run(name, begun, "timeout");
                            return Err(reason);
                        }
                    }
                    let interval = if start.elapsed().as_secs() < 1 { 5 } else { 50 };
                    std::thread::sleep(std::time::Duration::from_millis(interval));
                };
                (status.success(), status.to_string())
            };
            let stdout = std::fs::read(&out_path).unwrap_or_default();
            let stderr = std::fs::read(&err_path).unwrap_or_default();
            let rerun = [&stdout, &stderr].iter().any(|t| String::from_utf8_lossy(t).contains("[certificate: rerun]"));
            if ok || !rerun || !std::mem::replace(&mut again, false) {
                break (ok, status, stdout, stderr);
            }
            let _ = std::fs::remove_file(record.with_extension("labels.tsv"));
            let _ = std::fs::remove_dir_all(record.with_extension("goals"));
            cmd.env("PEL_CERT_TOP", "off");
        };
        crate::profile::run(name, begun, if ok { "proved" } else { "failed" });
        if !ok {
            crate::sepgen::flowgen::ran_out(name, &brief);
            let text = String::from_utf8_lossy(&stderr).to_string() + &String::from_utf8_lossy(&stdout);
            return Err(if text.is_empty() { format!("{what}: pel-prover stopped with {status}") } else { text });
        }
        require_proof(&lib)?;
        if std::env::var("PEL_TRACE").is_err() {
            let _ = std::fs::remove_file(&err_path);
        }
        products.seal(&self.out, &identity)?;
        std::fs::write(&own_stamp, own).map_err(|e| e.to_string())?;
        std::fs::write(&stamp, key).map_err(|e| e.to_string())?;
        crate::pool::make(&lib, key);
        if share {
            products.publish(&self.out, &identity);
        }
        if let (false, Some(s)) = (self.quiet, crate::label::summary(&self.out, name)) {
            println!("  {what}: {s} ({:.0} s)", start.elapsed().as_secs_f64());
        }
        Ok(lib)
    }
}

fn still() -> bool {
    !std::env::var("PEL_STILL").is_ok_and(|v| v == "0")
}

pub(crate) fn record_uses(out: &Path, name: &str, uses: &[PathBuf]) -> Res<()> {
    let path = out.join(format!("{name}.uses"));
    let mut text = String::new();
    for u in uses {
        let full = crate::pool::canonical(u).map_err(|e| format!("{}: {e}", u.display()))?;
        text.push_str(&full.to_string_lossy());
        text.push('\n');
    }
    if std::fs::read_to_string(&path).as_deref().ok() != Some(text.as_str()) {
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    let stale = out.join(format!("{name}.stale"));
    crate::pool::remove_if_present(&stale).map_err(|e| format!("{}: {e}", stale.display()))
}

fn forget(dir: &Path, user: &str) {
    for ext in ["holproof", "key", "lib", "uses", "labels.tsv", "own", "seal", "stale"] {
        let _ = std::fs::remove_file(dir.join(format!("{user}.{ext}")));
    }
    let _ = std::fs::remove_dir_all(dir.join(format!("{user}.goals")));
}

fn sweep(out: &Path) {
    let used = std::cell::OnceCell::new();
    let Ok(entries) = std::fs::read_dir(out) else { return };
    for e in entries.flatten() {
        let path = e.path();
        if path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.ends_with("_ranges.thy") || n.ends_with("_result.thy")) {
            guidance::sweep(&path, &used);
        }
        if path.extension().is_some_and(|x| x == "stale") {
            if let Some(user) = path.file_stem().map(|s| s.to_string_lossy().to_string()) {
                forget(out, &user);
            }
        }
    }
}

fn readers(out: &Path) -> HashMap<String, Vec<String>> {
    let mut users = HashMap::<String, Vec<String>>::new();
    let Ok(dir) = out.canonicalize() else { return users };
    let Ok(entries) = std::fs::read_dir(&dir) else { return users };
    for e in entries.flatten() {
        let path = e.path();
        if path.extension().is_none_or(|x| x != "uses") {
            continue;
        }
        let Some(user) = path.file_stem().and_then(|s| s.to_str()) else { continue };
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        for line in text.lines() {
            let dep = Path::new(line);
            if dep.parent() == Some(dir.as_path()) && dep.extension().is_some_and(|s| s == "lib") {
                if let Some(name) = dep.file_stem().and_then(|s| s.to_str()) {
                    users.entry(name.to_string()).or_default().push(user.to_string());
                }
            }
        }
    }
    users
}

impl Prover {
    fn discard_standard(&self, sources: &evidence::Sources) -> Res<()> {
        for (key, _) in STD {
            let Some(name) = key.strip_suffix(".peli") else { continue };
            if sources.contains_key(key) { continue; }
            let unit = format!("vocab_{name}");
            let lib = self.out.join(format!("{unit}.lib"));
            if lib.try_exists().unwrap_or(true) {
                self.forget_users(&unit);
                forget(&self.out, &unit);
            }
            for ext in ["lib", "holproof", "thy"] {
                let path = lib.with_extension(ext);
                crate::pool::remove_if_present(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
        Ok(())
    }

    fn forget_users(&self, name: &str) {
        crate::pool::unmake(&self.out.join(format!("{name}.lib")));
        if !self.project {
            return;
        }
        let graph = self.readers.get_or_init(|| readers(&self.out));
        let mut todo = vec![name];
        let mut visited = std::collections::HashSet::from([name]);
        while let Some(unit) = todo.pop() {
            for user in graph.get(unit).into_iter().flatten() {
                if visited.contains(user.as_str()) || self.out.join(format!("{user}.stale")).exists() {
                    continue;
                }
                let next = self.out.join(format!("{user}.lib"));
                if crate::pool::current(&next) && std::fs::read_to_string(next.with_extension("uses")).is_ok_and(|text| {
                    !text.lines().any(|line| Path::new(line).file_stem().is_some_and(|name| name == unit))
                }) {
                    continue;
                }
                visited.insert(user);
                crate::pool::unmake(&next);
                if still() && std::fs::read_to_string(&next).is_ok_and(|t| t.lines().any(|l| l.starts_with("reads "))) {
                    if std::fs::write(next.with_extension("stale"), "").is_err() {
                        forget(&self.out, user);
                    } else if let Some(deferred) = &self.deferred {
                        deferred.mark(user);
                    }
                } else {
                    forget(&self.out, user);
                }
                todo.push(user);
            }
        }
    }
}

fn read(path: &Path) -> Res<String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn parse(file: &str, text: &str) -> Res<Vec<Item>> {
    syntax::parse(text).map_err(|e| format!("{file}: {e}"))
}

fn unproved(text: &str, name: &str) -> Res<(String, String)> {
    let mut blocks: Vec<String> = vec![String::new()];
    for line in text.lines() {
        if ["theorem ", "define ", "evaluate ", "compute "].iter().any(|k| line.starts_with(k)) {
            blocks.push(String::new());
        }
        if let Some(b) = blocks.last_mut() {
            *b += line;
            *b += "\n";
        }
    }
    let (mut kept, mut claim) = (String::new(), None);
    for b in &blocks {
        let Some(rest) = b.strip_prefix("theorem ") else {
            kept += b;
            continue;
        };
        let (title, body) = rest.split_once(':').unwrap_or((rest, ""));
        if title == format!("{name}_accepted") {
            claim = body.split_once("\nproof").map(|p| p.0.split_whitespace().collect::<Vec<_>>().join(" "));
        }
        if ["_bytes", "_shape", "_inner_size"].iter().any(|k| title == format!("{name}{k}")) {
            kept += b;
        }
    }
    Ok((kept, claim.ok_or("the contract of a trust fn could not be read (this is a bug in pel)")?))
}

fn values(u: &Unit) -> Res<String> {
    match public(&u.face).first() {
        Some(f) => Ok(crate::value::face(&u.name, f).map_err(|e| format!("{}: {e}", u.file))?.unwrap_or_default()),
        None => Ok(String::new()),
    }
}

fn public(items: &[Item]) -> Vec<&FnDef> {
    items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None }).collect()
}

fn walk_expr(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Call(f, args) => {
            if !f.starts_with('#') {
                out.push(f.clone());
            }
            args.iter().for_each(|a| walk_expr(a, out));
        }
        ExprKind::Len(x) | ExprKind::Not(x) | ExprKind::Neg(x) | ExprKind::Cast(x, _) => walk_expr(x, out),
        ExprKind::Index(x, i) | ExprKind::Bin(_, x, i) => {
            walk_expr(x, out);
            walk_expr(i, out);
        }
        _ => {}
    }
}

fn walk_body(body: &[Stmt], out: &mut Vec<String>) {
    for s in body {
        match &s.kind {
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) => walk_expr(e, out),
            StmtKind::If(c, a, b) => {
                walk_expr(c, out);
                walk_body(a, out);
                walk_body(b, out);
            }
            StmtKind::While(c, _, _, b) => {
                walk_expr(c, out);
                walk_body(b, out);
            }
            StmtKind::Call(f, args) => {
                out.push(f.clone());
                args.iter().for_each(|a| walk_expr(a, out));
            }
            StmtKind::Store(_, i, e) => {
                walk_expr(i, out);
                walk_expr(e, out);
            }
            _ => {}
        }
    }
}

fn header(items: &[Item], f: &FnDef) -> Vec<Item> {
    let mut face: Vec<Item> = items.iter().filter(|i| matches!(i, Item::Spec(_) | Item::Type(_))).cloned().collect();
    face.push(Item::Fn(FnDef { body: None, measure: None, ..f.clone() }));
    face
}

fn checked_contract(u: &Unit) -> FnDef {
    let mut f = public(&u.face)[0].clone();
    if f.free.is_empty() {
        f.free.clone_from(&public(&u.items)[0].free);
    }
    f
}

fn unit(
    name: &str,
    file: &str,
    text: &str,
    face_text: Option<(&str, &str)>,
    hints: Option<(&str, &str)>,
    specs: &[String],
    lemmas: &[syntax::FnDef],
) -> Res<Unit> {
    let instantiate = |file: &str, text: &str| syntax::parse_as(text, name).map_err(|e| format!("{file}: {e}"));
    let mut items = instantiate(file, text)?;
    crate::lower::lemma_calls(&mut items, lemmas).map_err(|e| format!("{file}: {e}"))?;
    crate::lower::guard_arm_ends(&mut items);
    let found = match hints {
        Some((path, text)) => syntax::hints(text).map_err(|e| format!("{path}: {e}"))?,
        None => vec![],
    };
    let where_ = hints.map(|(p, _)| p).unwrap_or(file);
    syntax::with_hints(&mut items, &found).map_err(|e| format!("{where_}: {e}"))?;
    let fns = public(&items);
    let f = match fns.as_slice() {
        [f] if f.name == name && f.body.is_some() => *f,
        _ => return Err(format!("{file}: the file should hold exactly one fn, named {name}, with a body")),
    };
    let face = match face_text {
        Some((path, text)) => instantiate(path, text)?,
        None => header(&items, f),
    };
    let mut calls = vec![];
    walk_body(f.body.as_deref().unwrap_or_default(), &mut calls);
    calls.retain(|c| {
        !specs.contains(c)
            && !items.iter().chain(&face).any(|i| matches!(i, Item::Spec(d) if d.name == *c))
            && !crate::lower::FLOATS.iter().any(|n| n.0 == c)
    });
    calls.extend(f.uses.iter().cloned());
    calls.sort();
    calls.dedup();
    let again = calls.iter().any(|c| c == name);
    calls.retain(|c| c != name);
    let contract = face_text.map(|(p, _)| p).unwrap_or(file).to_string();
    let trusted = f.trusted;
    let given = f.given.clone();
    if face_text.is_some() {
        let imported: Vec<_> = face.iter().filter(|i| match i {
            Item::Spec(d) => !items.iter().any(|x| matches!(x, Item::Spec(s) if s.name == d.name)),
            Item::Type(d) => !items.iter().any(|x| matches!(x, Item::Type(t) if t.name == d.name)),
            _ => false,
        }).cloned().collect();
        items.splice(..0, imported);
    }
    Ok(Unit { name: name.into(), generated: false, file: file.into(), contract, face, items, calls, area: 0, trusted, given, again, cycle: vec![], back: None })
}

fn named_item(item: &Item) -> Option<(std::mem::Discriminant<Item>, &str)> {
    let name = match item {
        Item::Spec(d) => &d.name,
        Item::Fn(f) => &f.name,
        Item::Type(d) => &d.name,
        _ => return None,
    };
    Some((std::mem::discriminant(item), name))
}

struct Interfaces {
    common: Vec<Item>,
    needed: bool,
    simple: Option<crate::elab::Prefix>,
    typed: Option<crate::elab::Prefix>,
}

impl Interfaces {
    fn new(vocab: &[Item]) -> Self {
        let mut names = std::collections::HashSet::new();
        let common: Vec<_> = vocab.iter().filter(|i| named_item(i).is_none_or(|n| names.insert(n))).map(strip_event).collect();
        let needed = common.iter().any(crate::spectype::wanted);
        Self { common, needed, simple: None, typed: None }
    }

    fn check(&mut self, callees: &[&Unit], own: &[Item]) -> Res<()> {
        let mut names: std::collections::HashSet<_> = self.common.iter().filter_map(named_item).collect();
        let mut items = vec![];
        for c in callees {
            let face = c.face.iter().filter(|i| named_item(i).is_none_or(|n| names.insert(n)));
            items.extend(face.map(strip_event));
        }
        for item in own.iter().filter(|i| named_item(i).is_none_or(|n| names.insert(n))) {
            let mut item = item.clone();
            if let Item::Fn(f) = &mut item {
                if f.reads.is_some() {
                    f.params.push(("read".into(), Type::Slice(false, "u8".into(), None)));
                    if crate::observation::Observation::of(f).counted() {
                        f.params.push((crate::observation::COUNT.into(), Type::Name("usize".into(), None)));
                    }
                    if f.writes {
                        f.params.push(("write".into(), Type::Slice(false, "u8".into(), None)));
                        f.params.push((crate::observation::WCOUNT.into(), Type::Name("usize".into(), None)));
                    }
                    if f.sys {
                        if f.ensures.iter().any(crate::observation::asks_open) {
                            f.params.push((crate::observation::OPENED.into(), Type::Slice(false, "usize".into(), None)));
                            f.ensures = f.ensures.iter().map(crate::observation::plain_open).collect();
                        }
                        f.params.push(("stderr".into(), Type::Slice(false, "u8".into(), None)));
                        f.params.push((crate::observation::ECOUNT.into(), Type::Name("usize".into(), None)));
                        for x in crate::observation::ghosts(f) {
                            f.params.push((x, Type::Name("usize".into(), None)));
                        }
                        let mut seen: Vec<String> = f.views.iter().map(|v| v.0.clone()).collect();
                        seen.push("read".into());
                        seen.push("write".into());
                        for a in &seen {
                            for b in &seen {
                                f.params.push((format!("{a}.before({b})"), Type::Name("usize".into(), None)));
                            }
                        }
                        for (name, off, _) in f.views.clone() {
                            f.params.push((format!("{name}.count()"), Type::Name("usize".into(), None)));
                            let element = match off {
                                5 | 8 => "usize",
                                9 => "u64",
                                _ => "u8",
                            };
                            f.params.push((name, Type::Slice(false, element.into(), None)));
                        }
                    }
                }
            }
            items.push(item);
        }
        let typed = self.needed || items.iter().any(crate::spectype::wanted);
        let slot = if typed { &mut self.typed } else { &mut self.simple };
        let prefix = match slot {
            Some(prefix) => prefix,
            None if typed => slot.insert(crate::elab::Prefix::new(&crate::spectype::normalize(&[], &self.common)?)?),
            None => slot.insert(crate::elab::Prefix::new(&self.common)?),
        };
        if typed {
            items = crate::spectype::normalize(&self.common, &items)?;
        }
        prefix.check(&items)
    }
}

pub(crate) fn cache_root() -> PathBuf {
    if let Ok(dir) = std::env::var("PEL_CACHE") {
        return PathBuf::from(dir);
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| ".".into());
    Path::new(&home).join(".cache").join("pel")
}

const MACHINE: [&str; 17] = [
    "base", "arm", "machine", "decoding", "link", "modular", "calls", "program", "sep", "layout", "trace", "count", "ends", "conv", "meets2", "grow", "events",
];

const COMPILER: [&str; 10] = ["function", "image", "direct", "links", "logic", "pieces", "reflect", "closing", "evtrace", "evlogic"];

fn names() -> Vec<&'static str> {
    MACHINE.iter().chain(COMPILER.iter()).copied().collect()
}

fn needs(name: &str) -> Vec<&'static str> {
    let upto: Vec<&str> = names().into_iter().take_while(|n| *n != name).collect();
    let core = |n: &&str| MACHINE[..8].contains(n) || COMPILER[..3].contains(n);
    match name {
        "sep" | "trace" | "count" | "function" | "image" | "direct" => upto.into_iter().filter(core).collect(),
        "events" | "evtrace" | "evlogic" => upto.into_iter().filter(|n| *n != "reflect").collect(),
        "closing" => upto.into_iter().filter(|n| !matches!(*n, "trace" | "grow" | "events" | "reflect")).collect(),
        _ => upto.into_iter().filter(|n| !matches!(*n, "trace" | "grow" | "events")).collect(),
    }
}

fn quiet() -> Vec<&'static str> {
    names().into_iter().filter(|n| MACHINE[..8].contains(n) || COMPILER[..3].contains(n)).collect()
}

struct Model(HashMap<&'static str, PathBuf>);

impl Model {
    fn libs(&self, names: &[&str]) -> Vec<PathBuf> {
        names.iter().map(|n| self.0[n].clone()).collect()
    }
    fn one(&self, name: &str) -> PathBuf {
        self.0[name].clone()
    }

    fn extend(&self, prover: &Prover, name: &str, before: &[&str], source: &str, what: &str) -> Res<PathBuf> {
        self.extend_with(prover, name, self.libs(before), source, what)
    }

    fn extend_with(&self, prover: &Prover, name: &str, uses: Vec<PathBuf>, source: &str, what: &str) -> Res<PathBuf> {
        let key = Key::new(&prover.exe, name, &[b"extension", source.as_bytes()], &uses)?;
        let dir = cache_root().join(format!("extension-{name}-{}", key.full));
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let dir = dir.canonicalize().map_err(|e| e.to_string())?;
        let guard = std::fs::File::options().create(true).truncate(false).write(true).open(dir.join(".building"))
            .map_err(|e| format!("{}: {e}", dir.display()))?;
        guard.lock().map_err(|e| format!("{}: cannot lock the model cache: {e}", dir.display()))?;
        let thy = dir.join(format!("{name}.thy"));
        let lib = thy.with_extension("lib");
        let products = Products::group(".extension".into(), model_files(&[name]));
        let expected: String = uses.iter().map(|p| format!("{}\n", p.display())).collect();
        if products.valid(&dir, &key, true) && std::fs::read_to_string(thy.with_extension("uses")).is_ok_and(|s| s == expected) {
            return Ok(lib);
        }
        crate::pool::write_generated(&thy, source).map_err(|e| e.to_string())?;
        let p = Prover::new(prover.exe.clone(), dir.clone(), prover.quiet);
        p.run(name, &uses, &thy, &[], what)?;
        require_proof(&lib)?;
        products.seal(&dir, &key)?;
        Ok(lib)
    }
}

#[derive(Default)]
struct InstructionRules {
    instructions: std::collections::BTreeMap<&'static str, Vec<PathBuf>>,
    written: Option<PathBuf>,
    stores: Option<PathBuf>,
}

fn narrow_instructions(code: &str) -> bool {
    code.contains("Ext (Bfm 0 0 ") || code.contains("Ext (AddI 0 ")
}

impl InstructionRules {
    fn read_steps(&mut self, lab: &Model, prover: &Prover, guards: &Path) -> Res<PathBuf> {
        if !self.instructions.contains_key("windowsteps") {
            let mut uses = lab.libs(&needs("closing"));
            uses.push(lab.one("closing"));
            uses.push(guards.to_owned());
            uses.extend(self.instructions["packed"].iter().cloned());
            let file = lab.extend_with(prover, "windowsteps", uses, include_str!("../../prover/theories/windowsteps.thy"), "ARM64 reads within a proved interval")?;
            self.instructions.insert("windowsteps", vec![file]);
        }
        Ok(self.instructions["windowsteps"][0].clone())
    }

    fn write_deps(&self, lab: &Model, guards: &Path) -> Vec<PathBuf> {
        let mut uses = lab.libs(&needs("closing"));
        uses.push(lab.one("closing"));
        uses.push(guards.to_owned());
        uses.extend(self.written.iter().cloned());
        uses.extend(self.instructions["packed"].iter().cloned());
        uses.extend(self.stores.iter().cloned());
        uses.extend(self.instructions["packedsteps"].iter().cloned());
        uses
    }

    fn write_steps(&mut self, lab: &Model, prover: &Prover, guards: &Path) -> Res<PathBuf> {
        if !self.instructions.contains_key("writesteps") {
            let uses = self.write_deps(lab, guards);
            let file = lab.extend_with(prover, "writesteps", uses, include_str!("../../prover/theories/writesteps.thy"), "ARM64 writes to a proved mutable region")?;
            self.instructions.insert("writesteps", vec![file]);
        }
        Ok(self.instructions["writesteps"][0].clone())
    }

    fn grouped_load(printed: &str) -> bool {
        ["Ext (Ldsr 1 1 ", "Ext (Ldsr 2 1 ", "Ext (Ldsr 3 1 ",
         "Ext (Ldst 1 1 ", "Ext (Ldst 2 1 ", "Ext (Ldst 3 1 "].iter().any(|op| printed.contains(op))
    }

    fn packed_store(printed: &str) -> bool {
        ["Ext (Ldsr 1 0 ", "Ext (Ldsr 2 0 ", "Ext (Ldsr 3 0 ",
         "Ext (Ldst 1 0 ", "Ext (Ldst 2 0 ", "Ext (Ldst 3 0 "].iter().any(|op| printed.contains(op))
    }

    fn loads(&mut self, lab: &Model, prover: &Prover) -> Res<Vec<PathBuf>> {
        if !self.instructions.contains_key("loadsteps") {
            let mut before = needs("closing");
            before.push("closing");
            let guards = lab.extend(prover, "guards", &before, include_str!("../../prover/theories/guards.thy"), "ARM64 read permissions")?;
            let load = self.read_steps(lab, prover, &guards)?;
            let mut uses = lab.libs(&before);
            uses.push(guards.clone());
            uses.extend(self.instructions["packed"].iter().cloned());
            uses.push(load.clone());
            let file = lab.extend_with(prover, "loadsteps", uses, include_str!("../../prover/theories/loadsteps.thy"), "ARM64 reads within owned slices")?;
            self.instructions.insert("loadsteps", vec![guards, load, file]);
        }
        Ok(self.instructions["loadsteps"].clone())
    }

    fn transfers(&mut self, lab: &Model, prover: &Prover, deps: &mut Vec<PathBuf>) -> Res<()> {
        if !self.instructions.contains_key("transfersteps") {
            if !self.instructions.contains_key("packedsteps") {
                return Err("missing byte transfer dependencies".into());
            }
            let mut reads = self.loads(lab, prover)?;
            let guards = &reads[0];
            let store = self.write_steps(lab, prover, guards)?;
            let mut uses = self.write_deps(lab, guards);
            uses.extend(self.instructions.get("withinsteps").ok_or("missing conditional transfer rules")?.iter().cloned());
            uses.extend_from_slice(&reads[1..]);
            uses.push(store.clone());
            let file = lab.extend_with(prover, "transfersteps", uses, include_str!("../../prover/theories/transfersteps.thy"), "ARM64 block transfers")?;
            reads.extend([store, file]);
            self.instructions.insert("transfersteps", reads);
        }
        deps.extend(self.instructions["transfersteps"].iter().cloned());
        Ok(())
    }

    fn include(&mut self, lab: &Model, prover: &Prover, printed: &str, updates: bool, region: bool, groups: bool, deps: &mut Vec<PathBuf>) -> Res<()> {
        let store = printed.contains("Vstore ") || Self::packed_store(printed);
        if updates || store {
            if self.written.is_none() {
                let mut uses = quiet();
                uses.push("sep");
                self.written = Some(lab.extend(prover, "written", &uses, include_str!("../../prover/theories/written.thy"), "slice updates")?);
            }
            deps.extend(self.written.iter().cloned());
        }
        for (needed, value, step) in [
            (
                crate::direct::repeated_byte(printed),
                ("repeat_byte", include_str!("../../prover/theories/repeat_byte.thy")),
                None,
            ),
            (
                crate::direct::range_update(printed),
                ("ranges", include_str!("../../prover/theories/ranges.thy")),
                None,
            ),
            (
                narrow_instructions(printed),
                ("narrowops", include_str!("../../prover/theories/narrowops.thy")),
                Some(("narrowsteps", include_str!("../../prover/theories/narrowsteps.thy"))),
            ),
            (
                printed.contains("Ext (Movw 0 0 ") || printed.contains("Ext (Movw 1 0 "),
                ("maskops", include_str!("../../prover/theories/maskops.thy")),
                Some(("masksteps", include_str!("../../prover/theories/masksteps.thy"))),
            ),
            (
                printed.contains("Ext (Dp3 ") || printed.contains("Ext (Movw 1 2 "),
                ("integerops", include_str!("../../prover/theories/integerops.thy")),
                Some(("integersteps", include_str!("../../prover/theories/integersteps.thy"))),
            ),
            (
                printed.contains("Ext (Bcond 0 "),
                ("branchops", include_str!("../../prover/theories/branchops.thy")),
                Some(("branchsteps", include_str!("../../prover/theories/branchsteps.thy"))),
            ),
            (
                printed.contains("Ext (Csel "),
                ("choices", include_str!("../../prover/theories/choices.thy")),
                Some(("choicesteps", include_str!("../../prover/theories/choicesteps.thy"))),
            ),
            (
                printed.contains("Vstore ") || printed.contains("Ext (Ldsr ") || printed.contains("Ext (Ldst ") || printed.contains("Ext (Dp1 "),
                ("packed", include_str!("../../prover/theories/packed.thy")),
                None,
            ),
        ] {
            if !needed {
                continue;
            }
            let files = self.instructions.entry(value.0).or_default();
            if files.is_empty() {
                files.push(lab.extend(prover, value.0, &quiet(), value.1, "ARM64 integer operations")?);
                if let Some(step) = step.filter(|_| crate::sepgen::chosen()) {
                    let mut uses = lab.libs(&needs("pieces"));
                    uses.extend(files.iter().cloned());
                    files.push(lab.extend_with(prover, step.0, uses, step.1, "ARM64 integer separation rules")?);
                }
            }
            deps.extend(files.iter().cloned());
        }
        if store {
            if self.stores.is_none() {
                let mut uses = lab.libs(&quiet());
                uses.push(lab.one("sep"));
                uses.extend(self.written.iter().cloned());
                uses.extend(self.instructions.get("packed").ok_or("missing packed access rules")?.iter().cloned());
                self.stores = Some(lab.extend_with(prover, "stores", uses, include_str!("../../prover/theories/stores.thy"), "wide byte stores")?);
            }
            deps.extend(self.stores.iter().cloned());
            if crate::sepgen::chosen() && crate::opt::sep_bulk() {
                if !self.instructions.contains_key("packedsteps") {
                    let mut uses = lab.libs(&needs("pieces"));
                    uses.extend(self.written.iter().cloned());
                    uses.extend(self.instructions.get("packed").ok_or("missing packed access rules")?.iter().cloned());
                    uses.extend(self.stores.iter().cloned());
                    let file = lab.extend_with(prover, "packedsteps", uses, include_str!("../../prover/theories/packedsteps.thy"), "ARM64 wide byte separation rules")?;
                    self.instructions.insert("packedsteps", vec![file]);
                }
                deps.extend(self.instructions["packedsteps"].iter().cloned());
                if !region && crate::opt::sep_within() {
                    if !self.instructions.contains_key("withinsteps") {
                        let uses = lab.libs(&needs("pieces"));
                        let file = lab.extend_with(prover, "withinsteps", uses, include_str!("../../prover/theories/withinsteps.thy"), "overlapping byte copy rules")?;
                        self.instructions.insert("withinsteps", vec![file]);
                    }
                    deps.extend(self.instructions["withinsteps"].iter().cloned());
                }
            }
        }
        if crate::opt::sep_pairs() && (printed.contains("Ext (Ldp ") || printed.contains("Ext (AddR ")) {
            if !self.instructions.contains_key("pairsteps") {
                let file = lab.extend_with(prover, "pairsteps", lab.libs(&needs("pieces")), include_str!("../../prover/theories/pairsteps.thy"), "ARM64 paired word separation rules")?;
                self.instructions.insert("pairsteps", vec![file]);
            }
            deps.extend(self.instructions["pairsteps"].iter().cloned());
        }
        if crate::direct::bulk_update(printed) {
            let mut uses = lab.libs(&quiet());
            uses.push(lab.one("sep"));
            uses.extend(self.written.iter().cloned());
            for name in ["packed", "ranges"] {
                uses.extend(self.instructions.get(name).ok_or("missing byte range rules")?.iter().cloned());
            }
            uses.extend(self.stores.iter().cloned());
            let files = self.instructions.entry("bulk").or_default();
            if files.is_empty() {
                files.push(lab.extend_with(prover, "bulk", uses.clone(), include_str!("../../prover/theories/bulk.thy"), "byte range loops")?);
            }
            deps.extend(files.iter().cloned());
            if crate::direct::bulk_suffix(printed) {
                uses.extend(files.iter().cloned());
                let reverse = self.instructions.entry("bulk_suffix").or_default();
                if reverse.is_empty() {
                    reverse.push(lab.extend_with(prover, "bulk_suffix", uses, include_str!("../../prover/theories/bulk_suffix.thy"), "backward byte range loops")?);
                }
                deps.extend(reverse.iter().cloned());
            }
        }
        if groups {
            deps.extend(self.loads(lab, prover)?);
            if printed.contains("Ext (Dp1 ") {
                if !self.instructions.contains_key("flipsteps") {
                    let mut uses = lab.libs(&needs("closing"));
                    uses.push(lab.one("closing"));
                    uses.extend(self.instructions["packed"].iter().cloned());
                    let file = lab.extend_with(prover, "flipsteps", uses, include_str!("../../prover/theories/flipsteps.thy"), "ARM64 byte reversal")?;
                    self.instructions.insert("flipsteps", vec![file]);
                }
                deps.extend(self.instructions["flipsteps"].iter().cloned());
            }
        }
        Ok(())
    }
}

fn model_parts(requested: &[&str]) -> Vec<&'static str> {
    let all = names();
    let mut required: std::collections::HashSet<_> = requested.iter().copied().collect();
    for part in all.iter().rev() {
        if required.contains(part) {
            required.extend(needs(part));
        }
    }
    all.into_iter().filter(|n| required.contains(n)).collect()
}

fn model_files(parts: &[&str]) -> Vec<String> {
    let mut files = Vec::new();
    for name in parts {
        for ext in ["lib", "holproof", "seal", "uses", "key", "own", "thy"] {
            if *name != "base" || matches!(ext, "lib" | "holproof" | "seal") {
                files.push(format!("{name}.{ext}"));
            }
        }
    }
    files
}

fn model(prover: &Prover, requested: &[&str], theories: &mapmodel::Theories) -> Res<Model> {
    let all = names();
    let done = |dir: &Path| Model(all.iter().map(|n| (*n, dir.join(format!("{n}.lib")))).collect());
    if let Ok(dir) = std::env::var("PEL_MODEL") {
        if all.iter().all(|n| Path::new(&dir).join(format!("{n}.lib")).exists()) {
            return Ok(done(Path::new(&dir)));
        }
    }
    let names = model_parts(requested);
    let key = Key::new(&prover.exe, "model", &[b"library format 3", &theories.digest], &[])?;
    let dir = cache_root().join(format!("model-{}", key.full));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let dir = dir.canonicalize().map_err(|e| e.to_string())?;
    let guard = std::fs::File::options().create(true).truncate(false).write(true).open(dir.join(".building"))
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    guard.lock().map_err(|e| format!("{}: cannot lock the model cache: {e}", dir.display()))?;
    let products = Products::group(format!(".model-{}", names.join("-")), model_files(&names));
    let ready = |d: &Path, n: &str| {
        let present = |ext: &str| d.join(format!("{n}.{ext}")).metadata().is_ok_and(|m| m.is_file() && m.len() > 0);
        present("lib") && present("holproof") && match n {
            "base" => !d.join("base.pending").exists(),
            _ => present("key") && present("uses") && !d.join(format!("{n}.stale")).exists(),
        }
    };
    let same_location = std::fs::read_to_string(dir.join("arm.uses"))
        .is_ok_and(|text| text.trim_end() == dir.join("base.lib").to_string_lossy());
    if same_location && names.iter().all(|n| ready(&dir, n)) && products.valid(&dir, &key, true) {
        return Ok(done(&dir));
    }
    println!("building the machine model once (a few minutes) in {}", dir.display());
    for (name, text) in &theories.texts {
        std::fs::write(dir.join(format!("{name}.thy")), text.as_bytes()).map_err(|e| e.to_string())?;
    }
    let p = Prover::new(prover.exe.clone(), dir.clone(), false);
    let first = ["bool", "num", "tree", "arith", "pel", "borrow", "seq", "specs"];
    let base: Vec<String> = first.iter().map(|n| format!("{n}.thy")).collect();
    let base_text: Vec<_> = theories.texts[..first.len()].iter().map(|(_, t)| t.as_bytes()).collect();
    let base_key = Key::new(&prover.exe, "base", &base_text, &[])?;
    let base_files = Products::new("base", vec![], true);
    let mut older: Vec<(std::time::SystemTime, PathBuf)> = std::fs::read_dir(cache_root())
        .map(|d| d.flatten().map(|e| e.path()).collect::<Vec<_>>())
        .unwrap_or_default()
        .into_iter()
        .filter(|d| *d != dir && d.file_name().is_some_and(|n| n.to_string_lossy().starts_with("model-")))
        .filter_map(|d| std::fs::metadata(d.join("base.lib")).and_then(|m| m.modified()).ok().map(|t| (t, d)))
        .collect();
    older.sort();
    older.reverse();
    if !still() {
        older.clear();
    }
    let same = |d: &Path, n: &str| std::fs::read(d.join(format!("{n}.thy"))).ok() == std::fs::read(dir.join(format!("{n}.thy"))).ok();
    if !ready(&dir, "base") || !base_files.valid(&dir, &base_key, true) {
        let pending = dir.join("base.pending");
        std::fs::write(&pending, "").map_err(|e| e.to_string())?;
        if let Some((_, d)) = older.iter().find(|(_, d)| ready(d, "base") && first.iter().all(|n| same(d, n)) && base_files.valid(d, &base_key, true)) {
            for f in ["base.lib", "base.holproof"] {
                std::fs::copy(d.join(f), dir.join(f)).map_err(|e| format!("{}: {e}", d.join(f).display()))?;
            }
            println!("  the base logic (kept: its theories are unchanged)");
        } else {
            if std::env::var_os("PEL_NO_SEARCH").is_some() {
                return Err("no kept proof of the base logic and PEL_NO_SEARCH is set".into());
            }
            reset_proof(&dir.join("base.lib"))?;
            let mut cmd = crate::proof_cache::prover(&p.exe, false);
            cmd.current_dir(&dir).arg("--save").arg("base.lib").args(&base).arg("--export").arg("base.holproof");
            println!("  proving the base logic");
            let got = cmd.output().map_err(|e| e.to_string())?;
            if !got.status.success() {
                let reason = String::from_utf8_lossy(&got.stderr);
                return Err(format!("the base logic: pel-prover stopped with {}: {reason}", got.status));
            }
        }
        require_proof(&dir.join("base.lib"))?;
        base_files.seal(&dir, &base_key)?;
        std::fs::remove_file(pending).map_err(|e| e.to_string())?;
    }
    for name in &names[1..] {
        if !ready(&dir, name) {
            for ext in ["key", "own"] {
                let _ = std::fs::remove_file(dir.join(format!("{name}.{ext}")));
            }
            if let Some((_, d)) = older.iter().find(|(_, d)| ready(d, name) && same(d, name) && d.join(format!("{name}.own")).exists() && d.join(format!("{name}.seal")).is_file()) {
                for ext in ["lib", "holproof", "own", "key", "seal"] {
                    let file = format!("{name}.{ext}");
                    std::fs::copy(d.join(&file), dir.join(&file)).map_err(|e| format!("{file}: {e}"))?;
                }
            }
        }
        let before: Vec<PathBuf> = needs(name).iter().map(|n| dir.join(format!("{n}.lib"))).collect();
        p.run(name, &before, &dir.join(format!("{name}.thy")), &[], &format!("the {name} theory"))?;
    }
    products.seal(&dir, &key)?;
    Ok(done(&dir))
}

fn rename(text: &str, names: &HashMap<usize, String>) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find('%') {
        out += &rest[..i];
        let tail = &rest[i + 1..];
        let digits = tail.find(|c: char| !c.is_ascii_digit()).unwrap_or(tail.len());
        rest = &tail[digits..];
    }
    out += rest;
    let mut fixed = String::new();
    let words: Vec<&str> = out.split(' ').collect();
    let mut i = 0;
    while i < words.len() {
        let w = words[i];
        let (open, core) = w.split_at(w.len() - w.trim_start_matches(['(', '~']).len());
        if matches!(core, "s" | "a" | "l") && i + 1 < words.len() {
            let n = words[i + 1];
            let k = n.trim_end_matches(')');
            if let Some(name) = k.parse::<usize>().ok().and_then(|k| names.get(&k)) {
                let shown = match core {
                    "s" => name.clone(),
                    "a" => name.trim_end_matches(".ptr").to_string(),
                    _ => format!("{}.len()", name.trim_end_matches(".ptr")),
                };
                fixed += &format!("{open}{shown}{} ", &n[k.len()..]);
                i += 2;
                continue;
            }
        }
        if matches!(core, "sq_len" | "sq_at") && i + 1 < words.len() {
            if let Some(x) = words[i + 1].strip_prefix("s_") {
                let name = x.trim_end_matches(')');
                let shown = match core {
                    "sq_len" => format!("{name}.len()"),
                    _ => name.to_string(),
                };
                fixed += &format!("{open}{shown}{} ", &x[name.len()..]);
                i += 2;
                continue;
            }
        }
        let core = if let Some(x) = core.strip_prefix("v_") {
            x.to_string()
        } else {
            core.to_string()
        };
        fixed += &format!("{open}{core} ");
        i += 1;
    }
    fixed.trim_end().to_string()
}

fn machine(text: &str, names: &HashMap<usize, String>) -> String {
    let words: Vec<&str> = text.split(' ').collect();
    let mut out: Vec<String> = vec![];
    let mut i = 0;
    while i < words.len() {
        let w = words[i];
        let (open, core) = w.split_at(w.len() - w.trim_start_matches(['(', '~']).len());
        let cut = core.strip_prefix("rg").is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
        let reg = core == "r" || cut || core.strip_prefix('k').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
        if reg && i + 1 < words.len() {
            let n = words[i + 1];
            let k = n.trim_end_matches(')');
            if let (Some(call), Ok(x)) = (core.strip_prefix('k'), k.parse::<usize>()) {
                let what = match x {
                    0 => format!("result{call}"),
                    x => format!("scratch{call}_{x}"),
                };
                out.push(format!("{open}{what}{}", &n[k.len()..]));
                i += 2;
                continue;
            }
            if let Some(name) = k.parse::<usize>().ok().and_then(|k| names.get(&k)) {
                out.push(format!("{open}{name}{}", &n[k.len()..]));
                i += 2;
                continue;
            }
        }
        out.push(w.to_string());
        i += 1;
    }
    let mut text = String::new();
    let joined = out.join(" ");
    let mut rest = joined.as_str();
    while let Some(i) = rest.find('%') {
        text += &rest[..i];
        let tail = &rest[i + 1..];
        rest = &tail[tail.find(|c: char| !c.is_ascii_digit()).unwrap_or(tail.len())..];
    }
    text += rest;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut clean = String::new();
    let mut rest = text.as_str();
    while let Some(i) = rest.find("v_") {
        clean += &rest[..i];
        if !rest[..i].chars().last().is_some_and(word) {
            rest = &rest[i + 2..];
        } else {
            clean += "v_";
            rest = &rest[i + 2..];
        }
    }
    let mut text = clean + rest;
    for name in names.values() {
        let Some(x) = name.strip_suffix(".ptr") else { continue };
        let key = format!("({name} + ");
        while let Some(at) = text.find(&key) {
            let head = text[..at].trim_end();
            let start = head.rfind(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(0, |p| p + 1);
            let h = &head[start..];
            let heap = h.starts_with('h') && h[1..].chars().all(|c| c.is_ascii_digit());
            let inner = &text[at + key.len()..];
            let mut depth = 0usize;
            let end = inner.char_indices().find_map(|(j, c)| match c {
                '(' => {
                    depth += 1;
                    None
                }
                ')' if depth == 0 => Some(j),
                ')' => {
                    depth -= 1;
                    None
                }
                _ => None,
            });
            let Some(end) = end else { break };
            let index = &inner[..end];
            let rest = &inner[end + 1..];
            text = match heap {
                true => format!("{}{x}[{index}]{rest}", &text[..start]),
                false => format!("{}({x}.at + {index}){rest}", &text[..at]),
            };
        }
    }
    text
}

fn words(text: &str) -> Vec<(String, usize)> {
    let mut out = vec![];
    for (n, line) in text.lines().enumerate() {
        let mut rest = line;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("--") {
                break;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            let (tok, after) = if end > 0 {
                (&rest[..end], &rest[end..])
            } else if let Some(tail) = rest.strip_prefix('"') {
                let end = tail.find('"').map_or(rest.len(), |e| e + 2);
                ("\"", &rest[end..])
            } else {
                let k = rest.chars().next().map_or(1, |c| c.len_utf8());
                (&rest[..k], &rest[k..])
            };
            out.push((tok.to_string(), n + 1));
            rest = after;
        }
    }
    out
}

fn listing(text: &str, head: &str) -> Res<String> {
    let t = text.trim();
    let t = t.strip_prefix(head).unwrap_or(t).trim().trim_end_matches(';').trim();
    if !(t.starts_with("Cons") || t == "Nil") {
        return Err("the file should hold the list of instructions only: Cons (I1) (Cons ... Nil)".into());
    }
    if let Some((_, n)) = words(t).iter().find(|w| w.0 == ";" || w.0 == "\"") {
        return Err(format!("line {n}: the file should hold the list of instructions only, without `;`"));
    }
    Ok(t.to_string())
}

fn closed(text: &str) -> Res<()> {
    match words(text).iter().find(|w| ["proof", "qed"].contains(&w.0.as_str())) {
        Some((w, n)) => Err(format!("line {n}: `{w}` may not stand in the proof body; the build writes `proof` and `qed` around it")),
        None => Ok(()),
    }
}

fn theorems(text: &str) -> Res<()> {
    let list = words(text);
    let mut i = 0;
    while i < list.len() {
        let (w, n) = &list[i];
        if w != "theorem" {
            return Err(format!(
                "line {n}: only theorems may stand here, and `{w}` begins something else; a definition (define, datatype, primrec, specify, inductive, typedef, evaluate) cannot be given with a proof"
            ));
        }
        if let Some((x, _)) = list.get(i + 1).filter(|x| x.0.starts_with("pel_")) {
            return Err(format!("line {n}: the name {x} begins with pel_, which is kept for the names the build gives"));
        }
        let open = list[i..].iter().position(|w| w.0 == "proof").ok_or(format!("line {n}: the theorem has no `proof`"))? + i;
        let shut = list[open..].iter().position(|w| w.0 == "qed").ok_or(format!("line {n}: the proof has no `qed`"))? + open;
        if let Some((w, m)) = list[open + 1..shut].iter().find(|w| w.0 == "proof") {
            return Err(format!("line {m}: `{w}` inside a proof"));
        }
        i = shut + 1;
    }
    Ok(())
}

fn blame(unit: &str, file: &str, text: &str, map: &[(String, usize, usize)]) -> String {
    let mut out = String::new();
    let mut rest = text;
    let mut found = false;
    while let Some(i) = rest.find("line ") {
        out += &rest[..i];
        let after = &rest[i + 5..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        let at = digits.parse::<usize>().ok().and_then(|n| map.iter().find(|(_, a, k)| n >= *a && n < a + k).map(|(p, a, _)| format!("{p} line {}", n - a + 1)));
        match at {
            Some(t) => {
                out += &t;
                found = true;
            }
            None => out += &format!("line {digits}"),
        }
        rest = &after[digits.len()..];
    }
    out += rest;
    let mut lines = vec![format!("{file}: the given proof of {unit} does not pass")];
    lines.extend(out.lines().filter(|l| !l.trim().is_empty()).take(40).map(|l| format!("  {}", l.chars().take(1500).collect::<String>())));
    if !found {
        lines.push(format!("  (line numbers are those of build/{unit}_body.thy)"));
    }
    lines.join("\n")
}

fn explain(unit: &str, file: &str, step: &str, text: &str, names: &HashMap<usize, String>) -> String {
    let what = match step {
        "face" => format!("{file}: the interface of {unit} could not be set up"),
        "direct" => format!("{file}: pel could not prove that {unit} meets its contract"),
        "code" => format!("{file}: the machine code of {unit} could not be set up (this is a bug in pel)"),
        "shape" => format!("{file}: the product form of the contract of {unit} could not be proved (this is a bug in pel)"),
        _ => format!("{file}: linking failed (this is a bug in pel)"),
    };
    if step == "direct" {
        if text.starts_with("the proof took longer than ") {
            return format!("{what}\n  reason: {text}\n  body_seconds in pel.toml controls the time available for each attempt.");
        }
        if let Some((_, tail)) = text.split_once("[source: ") {
            let label = tail.split(']').next().unwrap_or("");
            let mut lines = vec![what, format!("  where: {label}")];
            if let Some((_, goal)) = tail.split_once("while proving ") {
                lines.push(format!("  could not show: {}", tidy(&machine(goal.lines().next().unwrap_or("").trim(), names))));
            } else if let Some(goal) = tail.lines().rev().find_map(|l| l.trim().strip_prefix("|- ")) {
                lines.push(format!("  could not show: {}", tidy(&machine(goal, names))));
            }
            if let Some(why) = crate::sepgen::refused_why(unit).filter(|_| crate::sepgen::old_off()) {
                let first = why.lines().next().unwrap_or("").trim();
                let shown = why.lines().find_map(|l| l.trim().strip_prefix("could not show: ").map(String::from));
                let placed = first.starts_with("line ") || first.starts_with("after line ");
                if placed {
                    let mut text = first.to_string();
                    for key in [": at q + ", ": at the loop head q + "] {
                        if let Some(k) = text.find(key) {
                            if let Some(m) = text[k + 2..].find(": ") {
                                text = format!("{}{}", &text[..k + 2], &text[k + 2 + m + 2..]);
                            }
                        }
                    }
                    lines[1] = format!("  where: {text}");
                }
                let raw = |c: &str| c.contains("fpost ") || c.contains("UPDATE (") || c.contains("kregs ");
                match shown {
                    Some(c) if !raw(&c) => {
                        lines.retain(|l| !l.starts_with("  could not show: "));
                        lines.insert(2, format!("  could not show: {c}"));
                        lines.retain(|l| !l.starts_with("  for example when: "));
                    }
                    _ if placed => lines.retain(|l| !(l.starts_with("  could not show: ") && raw(l))),
                    _ => {}
                }
            }
            if let Some((_, eg)) = tail.split_once("\n  example: ") {
                lines.push(format!("  for example when: {}", machine(eg.lines().next().unwrap_or("").trim(), names)));
            }
            if lines.iter().any(|l| ["WADD", "WSUB", "WMUL"].iter().any(|w| l.contains(w))) {
                lines.push("  note: WADD, WSUB and WMUL are + - * on 64 bits; they wrap around when the result does not fit, and pel could not show that it fits here".into());
                if lines.iter().any(|l| l.contains(".len()") || l.contains("sq_len")) {
                    lines.push("  note: pel knows that a slice holds at most 2^63 - 1 bytes (Rust's rule), so a length plus a number below 2^63 fits in 64 bits, and twice a length fits, but three times a length or a length times a variable may not".into());
                }
            }
            if lines.iter().any(|l| l.starts_with("  for example when") && product(l)) {
                lines.push("  note: the example takes a product of two unknowns as one more unknown; pel knows only bounds of such products (from the bounds of their factors), so it may not be a real counterexample".into());
            }
            if label.ends_with("the loop invariant on entry") {
                lines.push("  note: for a loop `while i < n` whose body steps `i = i + 1` once, pel adds the invariant i <= n by itself, and it must hold when the loop starts".into());
            }
            let odd = unknowns(&lines.join(" "));
            if !odd.is_empty() {
                lines.push(match lines.iter().any(|l| l.starts_with("  for example when")) {
                    true => format!("  note: the example gives numbers only and takes {} as unknown values, so it may not be a real counterexample", odd.join(", ")),
                    false => format!("  note: no example is shown: the search for one works with numbers and cannot build a set, a map, a sequence or a spec type value ({})", odd.join(", ")),
                });
            }
            lines.push("  hint: add a requires clause or a loop invariant that states the missing fact, or an assert to find where the proof breaks".into());
            return lines.join("\n");
        }
    }
    if step == "direct" {
        if let Some((kind, rest)) = text.split_once("the next state needs R (").map(|p| ("reads", p.1)).or_else(|| text.split_once("the next state needs W (").map(|p| ("writes", p.1))) {
            let place = machine(rest.lines().next().unwrap_or("").trim_end().strip_suffix(')').unwrap_or(""), names);
            let place = match place.strip_prefix("WADD (").and_then(|p| p.split_once(".ptr) ")) {
                Some((x, i)) if !x.contains(' ') => format!("{x}.ptr + {i}"),
                _ => place,
            };
            let place = match place.split_once(".ptr") {
                Some((x, "")) if !x.contains(' ') => format!("{x}[0]"),
                Some((x, i)) if !x.contains(' ') && i.starts_with(" + ") => format!("{x}[{}]", &i[3..]),
                _ => place,
            };
            return [
                what,
                format!("  reason: the code {kind} {place}, and the contract does not show that it lies inside the slice"),
                "  this happens when an index may be outside its slice, for example when the slice may be empty or shorter than the code assumes".into(),
                format!("  hint: add a requires clause on the length of the slice (for {place}: that the index is below .len()), or check the index before the access"),
            ]
            .join("\n");
        }
    }
    let mut lines = vec![what];
    let mut shown = 0;
    let mut case = false;
    for line in text.lines() {
        let t = line.trim_start();
        if t == "in the case" {
            case = true;
            lines.push("  in the case:".into());
            continue;
        }
        if t.starts_with("most used facts:") || t.starts_with("facts never used:") {
            lines.push(format!("  {}", rename(t, names)));
            continue;
        }
        if t.starts_with("unused: ") {
            lines.push(format!("    {}", rename(t, names)));
            continue;
        }
        if t.contains(" times: ") && t.split(' ').next().is_some_and(|n| n.chars().all(|c| c.is_ascii_digit())) {
            lines.push(format!("    {}", rename(t, names)));
            continue;
        }
        let hyp = t.starts_with("h") && t.contains(": ") && t.split(':').next().is_some_and(|h| h[1..].chars().all(|c| c.is_ascii_digit()));
        if hyp && case {
            if shown < 30 {
                lines.push(format!("    known: {}", rename(t.split_once(": ").map_or(t, |p| p.1), names)));
                shown += 1;
            }
            continue;
        }
        if hyp {
            continue;
        }
        if t.starts_with("|-") && case {
            lines.push(format!("  goal: {}", rename(t.trim_start_matches("|- "), names)));
            case = false;
            continue;
        }
        if t.starts_with("|-") {
            break;
        }
        if line.contains(".thy: line") {
            let parts: Vec<&str> = line.split(": ").collect();
            let reason = parts.iter().skip(3).filter(|p| !p.starts_with("line ")).cloned().collect::<Vec<_>>().join(": ");
            let reason = match reason.is_empty() {
                true => format!("the proof text could not be read: {} (when the line is the start of the next theorem, a `}}` is missing before it)", line.trim()),
                false => reason,
            };
            lines.push(format!("  reason: {}", rename(&reason, names)));
            continue;
        }
        if t.starts_with("while proving") {
            lines.push(format!("  goal: {}", rename(t.trim_start_matches("while proving "), names)));
            continue;
        }
        if shown < 30 && !t.is_empty() && !t.starts_with("guard") {
            lines.push(format!("    known: {}", rename(t, names)));
            shown += 1;
        }
    }
    lines.push("  hint: add a requires clause or a loop invariant that states the missing fact, or an assert to find where the proof breaks".into());
    lines.join("\n")
}

fn function_abi(f: &FnDef) -> Res<String> {
    if f.conv.is_some() || !matches!(&f.result, Some((_, Type::Name(t, None))) if t == "usize" || t == "u64") {
        return Err("the ARM64 function target needs a usize, u64 or i32 result and the standard convention".into());
    }
    if f.signed_abi.as_ref().is_some_and(|s| s.args.len() != f.params.len()) {
        return Err("i32 entry points need scalar or slice parameters".into());
    }
    let mut args = vec![];
    for (i, (_, ty)) in f.params.iter().enumerate() {
        args.push(match ty {
            Type::Slice(write, t, _) if t == "u8" || t == "u64" => format!("&{}[{t}]", if *write { "mut " } else { "" }),
            Type::Name(t, None) if t == "usize" && f.signed_abi.as_ref().is_some_and(|s| s.args[i]) => "i32".into(),
            Type::Name(t, None) if t == "usize" => t.clone(),
            _ => return Err("the ARM64 function target takes usize or i32 values and slices of u8 or u64".into()),
        });
    }
    let g = crate::lower::signature(f)?;
    if g.next > 8 {
        return Err("the ARM64 function target allows up to eight argument registers and four mutable slices".into());
    }
    let result = if f.signed_abi.as_ref().is_some_and(|s| s.returns) { "i32" } else { "usize" };
    let records = crate::syntax::descriptor::tag(&f.params);
    Ok(format!("ARM64 function ({}) -> {result}{records}", args.join(", ")))
}

fn registers(f: &FnDef) -> HashMap<usize, String> {
    let mut names = HashMap::new();
    let mut n = 0;
    for (x, ty) in &f.params {
        match ty {
            Type::Slice(..) => {
                names.insert(n, format!("{x}.ptr"));
                names.insert(n + 1, format!("{x}.len()"));
                n += 2;
            }
            _ => {
                names.insert(n, x.clone());
                n += 1;
            }
        }
    }
    if let Some((r, _)) = &f.result {
        names.insert(n, r.clone());
    }
    for (k, x) in crate::lower::take_names() {
        names.insert(k, x);
    }
    names
}

static GOAL: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
static FOCUS: std::sync::Mutex<Option<(String, String)>> = std::sync::Mutex::new(None);
static FAILED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn fast() -> bool {
    std::env::var("PEL_FAST").is_ok_and(|v| v == "1")
}

pub fn focus(dir: &str, name: &str, label: &str) -> Res<()> {
    *FOCUS.lock().map_err(|e| e.to_string())? = Some((name.to_string(), label.to_string()));
    let _lock = evidence::lock(Path::new(dir))?;
    make(dir, None, None)?;
    match FOCUS.lock().map_err(|e| e.to_string())?.take() {
        Some(_) => Err(format!("{dir}: {name} has no body proof to focus on (a leaf on the old path, trusted, or given)")),
        None => Ok(()),
    }
}
static SIGNED: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

pub fn approve(dir: &str, all: Option<bool>) -> Res<()> {
    let _lock = evidence::lock(Path::new(dir))?;
    make(dir, None, Some((all, crate::approve::Decision::Record(None))))
}

pub fn approval(dir: &str, action: &str, options: &[&str]) -> Res<()> {
    use crate::approve::Decision;
    let (all, suffix) = match options {
        ["--all", rest @ ..] => (Some(true), rest),
        ["--main", rest @ ..] => (Some(false), rest),
        _ => (None, options),
    };
    let decision = match (action, suffix) {
        ("approve", []) => return approve(dir, all),
        ("approve", ["--expect", hash]) if hash.len() == 64 && hash.bytes().all(|c| c.is_ascii_hexdigit()) => Decision::Record(Some(hash)),
        ("review", [] | ["--json"]) => Decision::Preview(!suffix.is_empty()),
        _ => return Err(format!("invalid pel {action} arguments. See pel --help")),
    };
    let _lock = evidence::lock(Path::new(dir))?;
    make(dir, None, Some((all, decision)))
}

fn sep_secs() -> u64 {
    std::env::var("PEL_SEP_SECS").ok().and_then(|v| v.parse().ok()).unwrap_or(120)
}

pub fn build(dir: &str) -> Res<()> {
    crate::profile::mark("start");
    let root = Path::new(dir);
    let _lock = evidence::lock(root)?;
    let build = if GOAL.lock().map_err(|e| e.to_string())?.is_none() { Some(evidence::begin(root)?) } else { None };
    crate::proof_cache::enforce_budget();
    let made = make(dir, build, None);
    crate::profile::mark("end");
    sweep(&Path::new(dir).join("build"));
    made?;
    if let Some(line) = SIGNED.lock().map_err(|e| e.to_string())?.take() {
        println!("{line}");
    }
    Ok(())
}

pub fn door(dir: &str, name: &str) -> Res<()> {
    *GOAL.lock().map_err(|e| e.to_string())? = Some(name.to_string());
    build(dir)?;
    match GOAL.lock().map_err(|e| e.to_string())?.take() {
        Some(_) => Err(format!("{dir} has no function {name}")),
        None => Ok(()),
    }
}

fn goal(dir: &str, out: &Path, u: &Unit, vocab: &[Item], thm: Option<&str>) -> Res<()> {
    let f = public(&u.items)[0];
    let accepted = match thm {
        Some(t) => format!("\n\n-- The theorem the linker takes for {}, proved by the build from the one above:\n{t}", u.name),
        None => format!("\n\n-- {} is part of a recursion; the linker uses the generator's own pel_{}_contract\n", u.name, u.name),
    };
    if !u.calls.is_empty() || u.again || !crate::direct::supported(&u.face, &u.items, vocab) {
        let path = Path::new(dir).join(format!("{}.goal.thy", u.name));
        std::fs::write(&path, accepted.trim_start()).map_err(|e| format!("{}: {e}", path.display()))?;
        println!("wrote {}", path.display());
        return Ok(());
    }
    let here = Path::new(&u.file).parent().unwrap_or(Path::new("."));
    let head = format!("define pel_{}_code =", u.name);
    let code = match (&f.given, &f.door) {
        (Some(c), Some(_)) => std::fs::read_to_string(here.join(c)).ok().and_then(|t| listing(&t, &head).ok()),
        (Some(c), None) => std::fs::read_to_string(here.join(c)).ok().and_then(|t| t.trim_start().split_once("\n\n").and_then(|(a, _)| listing(a, &head).ok())),
        _ => None,
    };
    let face = read(&out.join(format!("{}_face.thy", u.name)))?;
    let limit = match &f.within {
        Some(e) => Some(bound(&face, &u.name, e).map_err(|e| format!("{}: {e}", u.file))?),
        None => None,
    };
    let door = crate::direct::Door::Goal(limit.as_deref());
    let mut text = crate::direct::door(&u.face, &u.items, vocab, code.as_deref().unwrap_or(""), door).map_err(|e| format!("{}: {e}", u.file))?;
    let shape = std::fs::read_to_string(out.join(format!("{}_shape.thy", u.name))).unwrap_or_default();
    let vgoal = crate::value::vgoal(&u.name, &shape).filter(|_| limit.is_none());
    if let Some((thm, _)) = &vgoal {
        let regs = text.split_once("\n\n").map(|p| p.0.to_string()).unwrap_or_default();
        let size = code.as_ref().map(|c| 4 * c.matches("Cons").count()).unwrap_or(0);
        text = format!("{regs}\n\ntheorem pel_{}_vpro: {}\nproof\n  ...\nqed\n", u.name, thm.trim_start_matches(&format!("theorem pel_{}_vpro: ", u.name)));
        let _ = size;
    }
    let size = match &code {
        Some(c) => format!("{} bytes: 4 for each of the {} instructions in the code file", 4 * c.matches("Cons").count(), c.matches("Cons").count()),
        None => {
            text = text.replacen("q + 0 < WORD", "q + SIZE < WORD", 1);
            "SIZE is 4 times the number of instructions; the build puts the number there".to_string()
        }
    };
    let (regs, thm) = text.split_once("\n\n").unwrap_or(("", &text));
    let hyps: Vec<&str> = thm
        .lines()
        .skip(1)
        .take_while(|l| !l.trim_start().starts_with("?u."))
        .map(|l| l.trim().trim_end_matches("/\\").trim_end_matches("==>").trim())
        .collect();
    let what = match (&limit, &vgoal) {
        (Some(_), _) => "pel_NAME_steps",
        (None, Some(_)) => "pel_NAME_vpro (over values; pel_NAME_size is the size of the code)",
        (None, None) => "pel_NAME_pro",
    }
    .replace("NAME", &u.name);
    let defs: Vec<String> = face
        .split("\n\n")
        .filter(|b| [format!("define pel_{}_requires ", u.name), format!("define pel_{}_ensures ", u.name)].iter().any(|h| b.trim_start().starts_with(h.as_str())))
        .flat_map(|b| b.trim().lines().map(|l| format!("--   {l}")).collect::<Vec<_>>())
        .collect();
    let mut doc = format!(
        "-- The theorem the build states for {n}: {what}.\n\
         -- Write its proof in {n}.proof: the text between `proof` and `qed`, without them.\n\
         -- The code goes in {n}.code: Cons (I1) (Cons ... Nil). Lemmas (theorems only) may go in a third file.\n\
         -- In the header: = \"{n}.code\" by \"{n}.proof\";  or  = \"{n}.code\" by \"{n}.proof\" with \"{n}.lemmas\";\n\
         -- Code size: {size}.\n\
         -- Parameters:\n{regs}\n\
         -- Hypotheses, in order:\n",
        n = u.name
    );
    for (i, h) in hyps.iter().enumerate() {
        doc += &format!("--   {}. {h}\n", i + 1);
    }
    if let Some(b) = &limit {
        doc += &format!("-- The bound in steps: {b}\n");
    }
    doc += &format!("-- The contract, from build/{}_face.thy:\n{}\n\n", u.name, defs.join("\n"));
    doc += &crate::value::shown(&u.name, &std::fs::read_to_string(out.join(format!("{}_shape.thy", u.name))).unwrap_or_default(), &accepted);
    doc += &format!("{thm}{accepted}");
    let path = Path::new(dir).join(format!("{}.goal.thy", u.name));
    std::fs::write(&path, doc).map_err(|e| format!("{}: {e}", path.display()))?;
    println!("wrote {}", path.display());
    Ok(())
}

fn make(dir: &str, build: Option<evidence::Build>, approving: Option<(Option<bool>, crate::approve::Decision<'_>)>) -> Res<()> {
    compile(dir, build, approving, None, None)
}

fn compile(
    dir: &str,
    build: Option<evidence::Build>,
    approving: Option<(Option<bool>, crate::approve::Decision<'_>)>,
    request: Option<edit::Request<'_>>,
    assembly: Option<&units::Plan>,
) -> Res<()> {
    let guided = assembly.is_none() && crate::opt::facts::Facts::read()? != crate::opt::facts::Facts::Off;
    let retry = guided && !fast() && request.is_none() && build.is_some() && std::env::var_os("PEL_NO_SEARCH").is_none();
    let original = if retry { build.clone() } else { None };
    let mut fallback = false;
    let result = compile_pass(dir, build, approving, request, assembly, guided, retry.then_some(&mut fallback));
    if fallback && result.is_err() {
        println!("  could not prove the optimized body, trying again without input bounds");
        return compile_pass(dir, original, approving, None, None, false, None);
    }
    result
}

fn compile_pass(
    dir: &str,
    build: Option<evidence::Build>,
    approving: Option<(Option<bool>, crate::approve::Decision<'_>)>,
    mut request: Option<edit::Request<'_>>,
    assembly: Option<&units::Plan>,
    guided: bool,
    fallback: Option<&mut bool>,
) -> Res<()> {
    let selected = request.as_ref().map(|r| r.name);
    let detached = assembly.is_some() || request.as_ref().is_some_and(|r| r.detached);
    crate::signed::reset();
    syntax::reset_shared();
    let root = Path::new(dir);
    let target = match &build {
        Some(b) => b.target,
        None => crate::exe::target(root)?,
    };
    let function = target == crate::exe::Target::Function;
    let file_target = target == crate::exe::Target::File;
    let command = target == crate::exe::Target::Command;
    let stream = target == crate::exe::Target::Stream || command;
    let region_words = target.region_words();
    let region = target.region();
    let atomic = target == crate::exe::Target::Atomic;
    let (x86, xcalls) = crate::x86::requested(root)?;
    if x86 && !function {
        return Err("pel.toml: x86_64 = true requires target = \"function\"".into());
    }
    let law = root.join("main.law");
    let law = if law.try_exists().map_err(|e| e.to_string())? {
        let text = read(&law)?;
        if !text.lines().any(|l| l.trim_start().starts_with("theorem pel_public_law:")) {
            return Err("main.law requires a theorem named pel_public_law".into());
        }
        Some(text)
    } else {
        None
    };
    let compact = function || file_target || stream || region || atomic || law.is_some();
    crate::lower::COMPACT_UPDATES.store(compact, std::sync::atomic::Ordering::Relaxed);
    crate::freedom::exact_mode(root)?;
    crate::exe::set_heap(root)?;
    let out = request.as_ref().map_or_else(|| root.join("build"), |r| r.out.to_path_buf());
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let exe = me.with_file_name("pel-prover");
    if !exe.exists() {
        return Err(format!("pel-prover should sit next to pel at {}", exe.display()));
    }
    let mut prover = Prover::new(exe, out.clone(), false);
    if let Some(req) = &request {
        prover.worker = req.worker.clone();
        prover.overlap = req.project.is_some() && !req.expanded && crate::pool::jobs() > 1 && prover.worker.snapshot
            && prover.worker.enabled("PEL_EDIT_OPERANDS") && prover.worker.enabled("PEL_EDIT_CHAIN")
            && prover.worker.enabled("PEL_EDIT_OVERLAP") && std::env::var_os("PEL_NO_SEARCH").is_none();
        prover.deferred = req.deferred.clone();
    }
    prover.project = true;
    prover.timing = crate::exe::timing_requested(root)?;
    let approval = selected.is_none() || std::env::var_os("PEL_APPROVED").is_some()
        || root.join(crate::approve::LOCK).try_exists().map_err(|e| e.to_string())?;
    let (read_windows, maps) = match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(t) => (reading::config(&t)?, mapmodel::requested(&t)?),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (None, false),
        Err(e) => return Err(format!("pel.toml: {e}")),
    };
    if read_windows.is_some() && (!function || detached || assembly.is_some() || x86 || prover.timing || law.is_some()
        || crate::counted::step_limit(root)?.is_some() || !crate::sepgen::chosen() || std::env::var("PEL_LEAF").as_deref() != Ok("drive")
        || std::env::var_os("PEL_LINK").is_some() || std::env::var_os("PEL_LOGIC_ONLY").is_some() || GOAL.lock().map_err(|e| e.to_string())?.is_some()) {
        return Err("pel.toml: read_windows requires path = \"driver\" and a concrete ARM64 function without a timing claim".into());
    }
    let complete = read_windows.is_some() || approval || x86 || region || atomic || file_target || stream || crate::counted::step_limit(root)?.is_some();
    let start = if complete { "main" } else { selected.unwrap_or("main") };
    let scope = std::env::var("PEL_EDIT_SCOPE").unwrap_or_default();
    let local = !complete && scope != "all";
    let needs_main = !detached && (!local || start == "main" || law.is_some() || prover.timing);
    if detached && ((!local && assembly.is_none()) || !function || x86 || prover.timing || law.is_some() || crate::counted::step_limit(root)?.is_some()) {
        return Err("a separate unit requires a local ARM64 function project without an approval or timing claim".into());
    }
    let mut resumed = None;
    let mut sources = if let Some((req,project))=request.as_mut().and_then(|r| r.project.map(|p| (r,p))) {
        if needs_main && !project.has_main() {
            return Err(format!("{dir} has no main.pel"));
        }
        resumed = req.boundary.take().filter(|_| local && !matches!(scope.as_str(), "interfaces" | "transitive"));
        if let Some(files) = resumed.as_ref().and_then(|b| b.sources(project, start)) {
            *req.retry = true;
            crate::profile::mark("boundary");
            files
        } else {
            resumed = None;
            let (files, dependencies) = project.select(local.then_some(start));
            req.dependencies = dependencies;
            files
        }
    } else {
        let mut sources: HashMap<String, (String, String)> = HashMap::new();
        for (name, text) in STD {
            sources.insert(name.to_string(), (format!("std/{name}"), text.to_string()));
        }
        if let Some(r) = request.as_mut() {
            sources.extend(std::mem::take(&mut r.sources));
        } else {
            let entries = std::fs::read_dir(root).map_err(|e| format!("{dir}: {e}"))?;
            for entry in entries {
                let path = entry.map_err(|e| format!("{dir}: {e}"))?.path();
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default().to_string();
                if evidence::source_name(&name) {
                    sources.insert(name, (path.display().to_string(), read(&path)?));
                }
            }
        }
        let mut files: Vec<String> = sources.keys().filter(|k| k.ends_with(".pel")).cloned().collect();
        files.sort();
        for key in files {
            let (path, text) = sources[&key].clone();
            if path.starts_with("std/") {
                continue;
            }
            let parts = syntax::split_units(&text).map_err(|e| format!("{path}: {e}"))?;
            if parts.is_empty() {
                continue;
            }
            sources.remove(&key);
            for (name, part) in parts {
                if sources.insert(format!("{name}.pel"), (path.clone(), part)).is_some() {
                    return Err(format!("{path}: the function {name} also has its own file"));
                }
            }
        }
        let own: Vec<String> = sources.iter().filter(|(_, (path, _))| !path.starts_with("std/")).map(|(k, _)| k.clone()).collect();
        for key in own {
            let other = match key.strip_suffix(".peli") {
                Some(base) => format!("{base}.pel"),
                None => format!("{key}i"),
            };
            if sources.get(&other).is_some_and(|(path, _)| path.starts_with("std/")) {
                sources.remove(&other);
            }
        }
        if needs_main && !sources.contains_key("main.pel") {
            return Err(format!("{dir} has no main.pel"));
        }
        if let Some(r) = request.as_mut().filter(|_| local) {
            r.index.select(root, start, &mut sources);
        }
        sources
    };
    if !local && root != Path::new("std") {
        if let Some(proofs) = proof_references(root, law.as_deref()) {
            select_standard(&mut sources, &proofs);
        }
    }
    if build.is_some() {
        prover.discard_standard(&sources)?;
    }
    let mut keys: Vec<&String> = sources.keys().collect();
    keys.sort();
    keys.retain(|k| k.ends_with(".peli") && !sources.contains_key(&k[..k.len() - 1]));
    if detached {
        keys.retain(|k| !syntax::declares_interface(&sources[*k].1));
    }
    let mut prepared = request.as_mut().and_then(|req| req.prepared.take()).filter(|_| resumed.is_some());
    let mut frozen = prepared.as_mut().and_then(|p| p.declarations.take());
    let reused = frozen.is_some();
    if let (Some(state), Some(p)) = (&frozen, &prepared) {
        state.install(&p.files);
        crate::profile::mark("restored");
    } else {
        syntax::share_files(keys.iter().map(|k| {
            let (path, text) = &sources[*k];
            (path.as_str(), text.as_str())
        }).collect())?;
    }
    for (key, (_, text)) in &sources {
        if !reused || keys.binary_search(&key).is_err() {
            syntax::loan::signatures(text)?;
        }
    }
    crate::carry::know(contracts(&sources));
    crate::profile::mark("sources");
    let vocab_files = if let Some(p) = prepared.as_mut().filter(|_| reused) {
        std::mem::take(&mut p.files)
    } else {
        let mut files = vec![];
        for key in &keys {
            let (path, text) = &sources[*key];
            let items = parse(path, text)?;
            if !items.is_empty() && items.iter().all(|i| matches!(i, Item::Spec(_) | Item::Type(_)) || matches!(i, Item::Fn(f) if f.ghost)) {
                files.push((key.trim_end_matches(".peli").to_string(), path.clone(), items));
            }
        }
        let files = crate::vocab::by_use(files, &sources)?;
        if local && !files.is_empty() && files.len() == keys.len()
            && request.as_ref().and_then(|r| r.project).is_some_and(|p| p.declarations(&keys))
        {
            frozen = Some(syntax::Declarations::capture(&files));
        }
        files
    };
    let parsed = prepared.as_mut().filter(|_| reused).and_then(|p| p.parsed.take());
    let (vocab_items, lemmas, mut known, definitions) = if let Some(p) = parsed {
        (p.items, p.lemmas, p.known, p.definitions)
    } else {
        let vocab_items: Vec<Item> = vocab_files.iter().flat_map(|f| f.2.iter().cloned()).collect();
        let lemmas: Vec<syntax::FnDef> = vocab_items
            .iter()
            .filter_map(|i| match i {
                Item::Fn(f) => Some(f.clone()),
                Item::Spec(d) if d.measure.is_none() && !d.opaque => Some(crate::lower::opening(d)),
                _ => None,
            })
            .collect();
        (vocab_items, lemmas, Vec::new(), None)
    };
    crate::lower::set_vocab(&vocab_items);
    let spec_names: Vec<String> = vocab_items
        .iter()
        .filter_map(|i| if let Item::Spec(d) = i { Some(d.name.clone()) } else { None })
        .collect();
    let mut units: Vec<Unit> = vec![];
    let mut order: Vec<String> = vec![];
    fn visit(
        name: &str,
        sources: &HashMap<String, (String, String)>,
        spec_names: &[String],
        lemmas: &[syntax::FnDef],
        units: &mut Vec<Unit>,
        order: &mut Vec<String>,
        seen: &mut std::collections::HashSet<String>,
        boundary: Option<&syntax::inputs::Boundary>,
        detached: bool,
        assembly: Option<&units::Plan>,
    ) -> Res<()> {
        let first = seen.is_empty();
        if !seen.insert(name.into()) {
            return Ok(());
        }
        let base = syntax::instance::template(name);
        if base != name && (sources.contains_key(&format!("{name}.pel")) || sources.contains_key(&format!("{name}.peli"))) {
            return Err(format!("the generated instance {name} of {base} conflicts with an existing module"));
        }
        if detached && (!first || assembly.is_some()) {
            let (file, text) = sources.get(&format!("{base}.peli"))
                .ok_or_else(|| format!("separate compilation requires the interface {base}.peli"))?;
            let face = syntax::parse_as(text, name).map_err(|e| format!("{file}: {e}"))?;
            let f = modular::declared(&face).map_err(|e| format!("{file}: {e}"))?;
            if f.name != name || !f.public || f.reads.is_some() || f.given.is_some() || f.conv.is_some() {
                return Err(format!("{file}: expected the interface of {name}"));
            }
            let calls = match assembly {
                Some(plan) => plan.claim(name)?.calls.clone(),
                None => vec![],
            };
            for c in &calls {
                visit(c, sources, spec_names, lemmas, units, order, seen, None, detached, assembly)?;
            }
            units.push(Unit { name: name.into(), generated: false, file: file.clone(), contract: file.clone(),
                items: face.clone(), face, calls, area: 0, trusted: false, given: None, again: false,
                cycle: vec![], back: None });
            order.push(name.to_string());
            return Ok(());
        }
        let Some((file, text)) = sources.get(&format!("{base}.pel")) else {
            return Err(format!("there is no {base}.pel in the project or in the standard library"));
        };
        let face = sources.get(&format!("{base}.peli")).map(|(p, t)| (p.as_str(), t.as_str()));
        let hints = sources.get(&format!("{base}.hints")).map(|(p, t)| (p.as_str(), t.as_str()));
        let mut u = unit(name, file, text, face, hints, spec_names, lemmas)?;
        if detached {
            let f = modular::declared(&u.face).map_err(|e| format!("{}: {e}", u.contract))?;
            if !f.public || f.name != name || f.reads.is_some() || f.given.is_some() || f.conv.is_some()
                || !public(&u.items)[0].public || u.trusted || u.given.is_some() || u.again
            {
                return Err(format!("{file}: expected a public nonrecursive Pel implementation of {name}"));
            }
        }
        if u.calls.iter().any(|callee| callee == "stdin_read")
            && sources.get("stdin_read.pel").is_some_and(|(path, _)| path != "std/stdin_read.pel")
            && syntax::uses_reader(text)
        {
            return Err(format!("{file}: a local stdin_read.pel cannot replace the standard reader"));
        }
        for (module, standard, methods) in [
            ("copy_from", include_str!("../../lib/copy_from.pel"), &["resize", "try_reserve", "try_extend", "try_extend_from"][..]),
            ("copy_within", include_str!("../../lib/copy_within.pel"), &["try_extend_within"][..]),
        ] {
            if !u.calls.iter().any(|callee| syntax::instance::template(callee) == module) {
                continue;
            }
            let source = format!("{module}.pel");
            if sources.get(&source).is_none_or(|(path, body)| path != &format!("std/{source}") || body != standard)
                || ["peli", "hints", "steps"].iter().any(|ext| sources.contains_key(&format!("{module}.{ext}")))
            {
                if let Some(method) = methods.iter().find(|m| syntax::uses_method(text, m)) {
                    return Err(format!("{file}: {method} requires the standard {module} module"));
                }
            }
        }
        let next = match boundary {
            Some(scope) => {
                let imports = scope.imports(name, &u.calls)?;
                if !first {
                    u.calls.clear();
                }
                imports
            }
            None => u.calls.as_slice(),
        };
        for c in next {
            visit(c, sources, spec_names, lemmas, units, order, seen, boundary, detached, assembly)?;
        }
        order.push(name.into());
        units.push(u);
        Ok(())
    }
    visit(start, &sources, &spec_names, &lemmas, &mut units, &mut order, &mut std::collections::HashSet::new(), resumed.as_ref(), detached, assembly)?;
    if let Some(name) = selected {
        let unit = units.iter().find(|u| u.name == name).ok_or_else(|| format!("{dir} has no function {name} in the selected project"))?;
        if unit.trusted || units.iter().any(|u| public(&u.face).first().is_some_and(|f| f.reads.is_some())) {
            return Err("use pel build to check a program with trusted bodies or read events".into());
        }
    }
    let buffer = units.iter().find(|u| u.name == "main").and_then(|u| public(&u.items).first().copied())
        .is_some_and(modular::buffer::used);
    if buffer && (!function || x86 || prover.timing || law.is_some() || crate::counted::step_limit(root)?.is_some()
        || units.iter().any(|u| u.trusted || u.given.is_some() || public(&u.items)[0].reads.is_some())) {
        return Err("an owner record entry requires a compiled ARM64 function without a timing or abstract claim".into());
    }
    if read_windows.is_some() && units.iter().any(|u| public(&u.face).iter().any(|f| f.reads.is_some())) {
        return Err("pel.toml: read_windows does not support event functions".into());
    }
    let windows = read_windows.as_ref().map(|rules| reading::Windows::new(&units, rules)).transpose()?;
    let main_function = units.iter().find(|u| u.name == "main").and_then(|u| public(&u.items).first().copied());
    if !function && main_function.and_then(syntax::loan::origin).is_some() {
        return Err("return a slice through an ARM64 function entry or to a Pel caller".into());
    }
    let stack_words = main_function.and_then(arguments::stack_words);
    let pair = match main_function {
        Some(f) if function => results::ResultEntry::new(f)?,
        _ => None,
    };
    if (stack_words.is_some() || pair.is_some()) && (!function || x86 || buffer || detached || assembly.is_some() || maps
        || prover.timing || windows.is_some() || law.is_some() || crate::counted::step_limit(root)?.is_some()
        || crate::freedom::exact_mode(root)?.is_some() || units.iter().any(|u| u.trusted || u.given.is_some()
            || public(&u.items)[0].reads.is_some() || crate::freedom::clause(&checked_contract(u)).is_some())) {
        if pair.is_some() {
            return Err("a Result entry requires an exact compiled ARM64 function with the standard convention".into());
        }
        return Err("stack arguments require an exact compiled ARM64 function with the standard convention".into());
    }
    let eligible = stack_words.is_none() && pair.is_none() && windows.is_none() && assembly.is_none() && approval && function
        && !x86
        && !prover.timing
        && law.is_none()
        && !sources.keys().any(|n| n.split('.').next() == Some(inline::NAME))
        && !spec_names.iter().any(|n| n == inline::NAME)
        && (std::env::var_os("PEL_OPT").is_none() || matches!(std::env::var("PEL_OPT").as_deref(), Ok("inline" | "packed" | "stores" | "ranges" | "bulk" | "copies" | "registers" | "values" | "lean" | "guided")))
        && std::env::var_os("PEL_LOGIC").is_none()
        && std::env::var_os("PEL_LINK").is_none()
        && !root.join(format!("{}.labels", inline::NAME)).exists()
        && !units.iter().any(|u| root.join(format!("{}.labels", u.name)).exists())
        && crate::freedom::exact_mode(root)?.is_none()
        && GOAL.lock().map_err(|e| e.to_string())?.is_none();
    let combine = eligible && std::env::var("PEL_LEAF").as_deref() != Ok("drive");
    let settings = crate::opt::facts::Facts::read()?;
    let synthesize = eligible && guided && (settings.transfer() || settings == crate::opt::facts::Facts::Equation)
        && !detached && selected.is_none() && crate::sepgen::chosen()
        && units.iter().all(|u| public(&u.face).first().is_some_and(|f| f.reads.is_none() && f.conv.is_none() && f.signed_abi.is_none()));
    let fixed = synthesize && settings.transfer();
    let mut inlined = if fixed {
        inline::append(&mut units, &mut order, &vocab_items, inline::Strategy::Transfer)
    } else if synthesize && settings == crate::opt::facts::Facts::Equation {
        inline::append(&mut units, &mut order, &vocab_items, inline::Strategy::Equation)
    } else {
        None
    };
    let synthesized = inlined.is_some();
    if !synthesized && combine {
        inlined = inline::append(&mut units, &mut order, &vocab_items, inline::Strategy::Expand);
    }
    prover.track_checks(&units, &vocab_items, xcalls)?;
    crate::profile::mark("units");
    if !function && units.iter().any(|u| public(&u.items).iter().any(|f| f.signed_abi.is_some())) {
        return Err("i32 arguments and results of main need target = \"function\"".into());
    }
    crate::lower::set_framed(&units.iter().map(|u| u.items.as_slice()).collect::<Vec<_>>());
    if let Some(b) = &resumed {
        crate::lower::extend_framed(&b.frames);
    }
    let ev: Vec<String> = units.iter().filter(|u| public(&u.face).first().is_some_and(|f| f.reads.is_some())).map(|u| u.name.clone()).collect();
    let writers: Vec<String> = units.iter().filter(|u| public(&u.face).first().is_some_and(|f| f.writes)).map(|u| u.name.clone()).collect();
    for u in &units {
        if let Some(c) = u.calls.iter().find(|c| writers.contains(c)).filter(|_| !writers.contains(&u.name)) {
            return Err(format!("{}: {} calls {c}, which writes, so the contract of {} must say `writes` too", u.file, u.name, u.name));
        }
    }
    for u in &units {
        for c in u.calls.iter().filter(|c| ev.contains(c)) {
            if !ev.contains(&u.name) {
                return Err(format!(
                    "{}: {} calls {c}, which reads, so the contract of {} must say what it reads too: `reads at most K times, at most N bytes`",
                    u.file, u.name, u.name
                ));
            }
        }
    }
    if atomic {
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        if !ev.is_empty() || units.iter().any(|u| u.trusted || u.given.is_some())
            || function_abi(public(&main.items)[0]).as_deref() != Ok("ARM64 function (usize, usize, usize) -> usize")
        {
            return Err("the atomic target needs compiled main(usize, usize, usize) -> usize without reads or trust".into());
        }
        if law.is_some() || crate::exe::timing_requested(root)? || crate::freedom::exact_mode(root)?.is_some()
            || units.iter().any(|u| crate::freedom::clause(&checked_contract(u)).is_some())
        {
            return Err("the atomic target requires exact concrete contracts and does not support a timing claim".into());
        }
    }
    if region {
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let f = public(&main.items)[0];
        let element = if region_words { "u64" } else { "u8" };
        if !ev.is_empty() || units.iter().any(|u| u.trusted)
            || !matches!(f.params.as_slice(), [(_, Type::Slice(true, t, _)), (_, Type::Name(a, _)), (_, Type::Name(b, _)), (_, Type::Name(c, _))] if t == element && a == "usize" && b == "usize" && c == "usize")
            || !matches!(&f.result, Some((_, Type::Name(t, _))) if t == "usize")
        {
            return Err(format!("the region target needs main(&mut [{element}], usize, usize, usize) -> usize without reads or trust"));
        }
        if law.is_some() || crate::exe::timing_requested(root)? || crate::freedom::exact_mode(root)?.is_some() {
            return Err("the region target requires exact concrete contracts and does not support a timing claim".into());
        }
    }
    if stream {
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let f = public(&main.items)[0];
        if command {
            if !matches!(f.params.as_slice(), [(_, Type::Slice(true, t, _)), (_, Type::Slice(false, a, _))] if t == "u8" && a == "u8")
                || !matches!(&f.result, Some((_, Type::Name(t, _))) if t == "usize")
            {
                return Err("the command target needs main(&mut [u8], &[u8]) -> usize".into());
            }
            if f.reads.is_none() {
                return Err("main.pel: a command says what it reads and writes; one that only gives a status has `writes` after its ensures, and `write.len() == 0` in them".into());
            }
        } else if f.reads.is_none()
            || !matches!(f.params.as_slice(), [(_, Type::Slice(true, t, _))] if t == "u8")
            || !matches!(&f.result, Some((_, Type::Name(t, _))) if t == "usize")
        {
            return Err("the stream target needs main(&mut [u8]) -> usize with a reads clause".into());
        }
    }
    if function && (!ev.is_empty() || units.iter().any(|u| u.trusted)) {
        return Err("the ARM64 function target requires a program without reads or trust".into());
    }
    let portable = if x86 {
        if crate::exe::timing_requested(root)? {
            return Err("pel.toml: constant_time is only supported on ARM64".into());
        }
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        if main.again || main.given.is_some() {
            return Err("main.pel: x86_64 requires a compiled, nonrecursive entry function".into());
        }
        if let Some(unit) = units.iter().find(|u| crate::syntax::own::owner_fn(public(&u.items)[0])) {
            return Err(format!("{}: owners across calls are ARM64 only", unit.file));
        }
        Some(if xcalls {
            if let Some(unit) = units.iter().find(|u| u.again || u.given.is_some()) {
                return Err(format!("{}: x86_calls needs nonrecursive compiled functions", unit.file));
            }
            crate::x86::calls::compile(units.iter().map(|u| (public(&u.items)[0], u.calls.as_slice())))?
        } else {
            let functions = units.iter().map(|u| public(&u.items)[0]);
            let (bytes, source) = crate::x86::compile(public(&main.items)[0], functions).map_err(|e| format!("main.pel: {e}"))?;
            crate::x86::calls::Image { bytes, source, objects: vec![], stack: None }
        })
    } else {
        None
    };
    if file_target {
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let f = public(&main.items)[0];
        if !ev.is_empty() || units.iter().any(|u| u.trusted)
            || !matches!(f.params.as_slice(), [(_, Type::Slice(false, a, _)), (_, Type::Slice(true, b, _)), (_, Type::Slice(true, c, _))] if a == "u8" && b == "u8" && c == "u8")
            || !matches!(&f.result, Some((_, Type::Name(t, _))) if t == "usize")
        {
            return Err("the file target needs (&[u8], &mut [u8], &mut [u8]) -> usize without reads or trust".into());
        }
        if crate::freedom::exact_mode(root)?.is_some() {
            return Err("the file target requires exact contracts".into());
        }
    }
    if !ev.is_empty() {
        if law.is_some() {
            return Err("main.law requires a function or a Linux service without read events".into());
        }
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        if !ev.contains(&main.name) {
            return Err(format!("{}: main calls a function with events, so its contract must say what it reads: reads at most K times, at most N bytes", main.file));
        }
        for u in &units {
            let f = public(&u.items)[0];
            if u.trusted {
                return Err(format!("{}: in a program with events, no function is trusted, for now", u.file));
            }
            if !ev.contains(&u.name) {
                continue;
            }
            if f.conv.is_some() || u.again || !u.cycle.is_empty() {
                return Err(format!("{}: a function with events keeps the standard convention and calls itself through no other, for now", u.file));
            }
            match u.given.is_some() {
                true => {
                    if f.door.is_some() && !u.calls.is_empty() {
                        return Err(format!("{}: a function with events given by `= \"...\" by \"...\"` calls no other; one that calls gives one whole theory", u.file));
                    }
                }
                false => {
                    if !u.calls.iter().any(|c| ev.contains(c)) && !(command && u.name == "main") {
                        return Err(format!("{}: {} is compiled and says it reads, but calls no function that reads; a compiled function reads only through a call, for now", u.file, u.name));
                    }
                    if let Some(c) = nested_event(f.body.as_deref().unwrap_or_default(), &ev) {
                        return Err(format!("{}: {} calls {c}, which reads, inside the condition of an if or a loop; call it before and test its result", u.file, u.name));
                    }
                    if f.unbounded && !crate::sepgen::chosen() {
                        return Err(format!("{}: the old proof path requires read bounds for {}. Use path = \"driver\" in pel.toml for unbounded I/O", u.file, u.name));
                    }
                }
            }
        }
    }
    let prepared = prepared.filter(|p| (reused || p.files == vocab_files) && p.frames == crate::lower::framed_names());
    if prepared.is_some() {
        if let Some(cache) = definitions {
            cache.install();
        }
        crate::profile::mark("known");
        if known.is_empty() {
            known.clone_from(&vocab_items);
        }
    } else {
        known.clear();
        for (_, path, items) in &vocab_files {
            crate::spectype::check(&known, items).map_err(|e| format!("{path}: {e}"))?;
            known.extend(items.iter().cloned());
        }
    }
    let by_name: HashMap<_, _> = units.iter().map(|u| (&u.name, u)).collect();
    for u in units.iter().filter(|u| resumed.is_none() || u.name == start) {
        known.truncate(vocab_items.len());
        for c in u.calls.iter().filter_map(|c| by_name.get(c)) {
            known.extend(c.face.iter().cloned());
        }
        if u.contract != u.file {
            crate::spectype::check(&known, &u.face).map_err(|e| format!("{}: {e}", u.contract))?;
        }
        crate::spectype::check(&known, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
    }
    drop(by_name);
    crate::profile::mark("types");
    let calls = callgraph::Graph::build(&mut units, &order, selected.is_some())?;
    if let Some((path, text)) = sources.get("main.tests").filter(|_| start == "main") {
        let found = crate::contract::cases(text).map_err(|e| format!("{path}: {e}"))?;
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let f = public(&main.face)[0];
        let mut items = vocab_items.clone();
        items.extend(main.face.iter().cloned());
        items.extend(main.items.iter().cloned());
        let problems = crate::contract::check(f, &items, &found).map_err(|e| format!("{path}: {e}"))?;
        if !problems.is_empty() {
            return Err(format!("{path}: the contract of main fails its tests\n  {}", problems.join("\n  ")));
        }
        if !matches!(approving, Some((_, crate::approve::Decision::Preview(true)))) {
            println!("contract tests: {} passed", found.len());
        }
    }
    if let Some(name) = GOAL.lock().map_err(|e| e.to_string())?.as_ref().filter(|n| *n != "--all" && !units.iter().any(|u| u.name == **n)) {
        return Err(format!("{dir} has no function {name}"));
    }
    let (vocab_texts, previous, previous_vocab) = if let Some(p) = prepared {
        (p.texts, Some(p.interfaces), p.vocabulary)
    } else {
        let mut texts = vec![];
        let mut earlier = vec![];
        for (_, path, items) in &vocab_files {
            texts.push(modular::interface(items, &earlier).map_err(|e| format!("{path}: {e}"))?);
            earlier.extend(items.iter().cloned());
        }
        (texts, None, None)
    };
    crate::profile::mark("declarations");
    let mut face_texts: Vec<String> = vec![];
    let mut shape_texts: Vec<String> = vec![];
    let focused = local && scope != "transitive" && law.is_none() && ev.is_empty()
        && std::env::var_os("PEL_LINK").is_none()
        && std::env::var_os("PEL_LOGIC").is_none()
        && std::env::var_os("PEL_UNIQUE").is_none()
        && calls.local(start, &units)
        && !units.iter().any(|u| root.join(format!("{}.labels", u.name)).exists());
    if resumed.is_some() && !focused {
        return Err("contract scope changed during local checking".into());
    }
    let mut interfaces = previous.unwrap_or_else(|| Interfaces::new(&vocab_items));
    arguments::lower(&mut units, &calls, &mut interfaces)?;
    let belows = if focused {
        for (i, u) in units.iter().enumerate().filter(|(_, u)| resumed.is_none() || u.name == start) {
            interfaces.check(&calls.callees(i, &units), &u.items).map_err(|e| format!("{}: {e}", u.file))?;
        }
        let frames = if resumed.is_none() && request.as_ref().is_some_and(|r| r.project.is_some()) {
            crate::lower::frame_names(&units.iter().filter(|u| u.name != start).map(|u| u.items.as_slice()).collect::<Vec<_>>())
        } else {
            vec![]
        };
        let deps = calls.focus(&mut units, &mut order);
        if let Some(req) = request.as_mut() {
            *req.retry = false;
            *req.boundary = resumed.or_else(|| {
                let mut boundary = req.project?.boundary(&sources, &order)?;
                boundary.frames = frames;
                Some(boundary)
            });
        }
        deps
    } else {
        calls.dependencies()
    };
    for (i, (u, below)) in units.iter().zip(&belows).enumerate() {
        known.truncate(vocab_items.len());
        for &j in below {
            known.extend(units[j].face.iter().filter(|i| matches!(i, Item::Spec(_) | Item::Type(_))).cloned());
        }
        if !focused {
            interfaces.check(&calls.callees(i, &units), &u.items).map_err(|e| format!("{}: {e}", u.file))?;
        }
        let mut text = match ev.contains(&u.name) && u.given.is_none() {
            true => modular::interface_compiled(&u.face, &known),
            false => modular::interface(&u.face, &known),
        }
        .map_err(|e| format!("{}: {e}", u.file))?;
        if u.again || !u.cycle.is_empty() {
            text += &crate::caller::deep_defs(&u.face, &u.items, &known).map_err(|e| format!("{}: {e}", u.file))?;
        }
        let mut shaped = match ev.contains(&u.name) {
            true if crate::sepgen::chosen() => crate::sepgen::sepev::shape(&u.face, &text).map_err(|e| format!("{}: {e}", u.file))?,
            true => String::new(),
            false => modular::shape(&u.face, &text).map_err(|e| format!("{}: {e}", u.file))? + &values(u)?,
        };
        if let Some(w) = &windows {
            shaped += &format!("\ndefine pel_{}_window = {};\n", u.name, w.window(&u.name).external);
        }
        shape_texts.push(shaped);
        face_texts.push(text);
    }
    let retain = !vocab_files.is_empty() && request.as_ref().is_some_and(|r| r.boundary.is_some())
        && sources.iter().filter(|(k, _)| k.ends_with(".peli")).map(|(_, (_, t))| t.len()).sum::<usize>() <= 1 << 20
        && vocab_texts.iter().map(String::len).sum::<usize>() <= 8 << 20;
    let retained = retain.then_some(interfaces);
    known.truncate(vocab_items.len());
    crate::profile::mark("interfaces");
    let results = units.iter().filter_map(|u| {
        let f = public(&u.face).first().copied()?;
        let (_, Type::Name(ty, None)) = f.result.as_ref()? else { return None };
        Some((u.name.clone(), syntax::cast_modulus(ty)?))
    }).collect();
    for u in &mut units {
        crate::narrow::simplify(&mut u.items, &results);
    }
    let step_limit = crate::counted::step_limit(root)?;
    if step_limit.is_some() {
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let split = matches!(public(&main.items)[0].params.as_slice(), [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..))]);
        if !split || !ev.is_empty() || main.given.is_some() || main.trusted || !main.calls.is_empty() || main.again {
            return Err("pel.toml: step_limit requires a single compiled main with an input slice and an output slice".into());
        }
    }
    let all = match approving {
        Some((Some(all), _)) => all,
        _ => crate::approve::mode(root)?.unwrap_or(false),
    };
    if maps && (!function || read_windows.is_some() || detached || assembly.is_some() || x86 || prover.timing || law.is_some()
        || step_limit.is_some() || !crate::sepgen::chosen() || !ev.is_empty()
        || units.iter().any(|u| u.given.is_some() || u.trusted)
        || std::env::var_os("PEL_MODEL").is_some() || std::env::var_os("PEL_LINK").is_some()
        || std::env::var_os("PEL_LOGIC_ONLY").is_some()) {
        return Err("arm_model = neon-map-1 requires a compiled driver ARM64 function without a timing claim or external model".into());
    }
    let theories = mapmodel::get(maps)?;
    let mut texts: Vec<(String, String)> = theories.texts.iter().map(|(n, t)| (format!("base:{n}"), t.to_string())).collect();
    for ((name, _, _), t) in vocab_files.iter().zip(&vocab_texts) {
        texts.push((format!("vocab:{name}"), t.clone()));
    }
    let values_text = match ev.is_empty() {
        true => crate::value::theory()?,
        false => String::new(),
    };
    if !values_text.is_empty() {
        texts.push(("vocab:values".to_string(), values_text.clone()));
    }
    let faced = texts.len();
    for ((u, t), sh) in units.iter().zip(&face_texts).zip(&shape_texts) {
        texts.push((format!("face:{}", u.name), format!("{t}{}", if ev.contains(&u.name) { "" } else { sh.as_str() })));
    }
    let mut roots = vec![];
    for (i, u) in units.iter().enumerate().filter(|(_, u)| !u.generated) {
        let kind = match (u.name == "main", u.trusted, u.given.is_some()) {
            (true, _, _) => "main",
            (_, true, _) => "trust fn",
            (_, _, true) => "given fn",
            _ => "compiled fn",
        };
        if !(all || kind == "main" || kind == "trust fn") {
            continue;
        }
        let mut scope: Vec<usize> = (0..faced).collect();
        scope.extend(belows[i].iter().map(|&j| faced + j));
        scope.push(faced + i);
        let f = public(&u.items)[0];
        let mut extra = vec![];
        if u.trusted {
            extra.push(("assumption".to_string(), format!("trust fn {}", u.name)));
        }
        if let Some(e) = &f.within {
            extra.push(("within".to_string(), format!("within {}", bound(&face_texts[i], &u.name, e).map_err(|e| format!("{}: {e}", u.file))?)));
        }
        if let Some(n) = f.stack {
            extra.push(("stack".to_string(), format!("stack {n}")));
        }
        if u.name == "main" && crate::freedom::exact_mode(root)?.is_some() {
            extra.push(("exact_mode".to_string(), "exact = false".to_string()));
        }
        if u.name == "main" && crate::exe::timing_requested(root)? {
            extra.push(("constant_time".to_string(), "constant_time = true".to_string()));
        }
        if u.name == "main" && function {
            let abi = match stack_words {
                Some(count) => {
                    if f.params.len() != 7 || f.params[6].0 != arguments::WORDS {
                        return Err("stack arguments did not produce the expected word block".into());
                    }
                    format!("ARM64 function ({}) -> usize", vec!["usize"; 8 + count].join(", "))
                }
                None if pair.is_some() => pair.as_ref().unwrap().abi(),
                None => function_abi(f)?,
            };
            extra.push(("target".to_string(), abi));
            if maps {
                extra.push(("arm_model".to_string(), format!("arm_model = \"neon-map-1\" sha256 {}", pel_digest::hex(&theories.digest))));
            }
            if x86 {
                extra.push(("x86_64".to_string(), "x86_64 = true".to_string()));
                if let Some(depth) = portable.as_ref().and_then(|image| image.stack) {
                    extra.push(("x86_calls".to_string(), "x86_calls = true".to_string()));
                    extra.push(("x86_64_stack_bytes".to_string(), format!("x86_64_stack_bytes = {depth}")));
                }
            }
        }
        if u.name == "main" && atomic {
            extra.push(("target".to_string(), "ARM64 LSE atomic v1 (shared aligned u64 pointer, action, argument) -> prior usize, acquire load, acquire-release compare exchange, 48-byte frame plus callback (usize, usize, usize) -> usize, finite interference".to_string()));
        }
        if u.name == "main" && region {
            let target = if target.scoped() && region_words {
                "Linux ARM64 scope64 v1 (owner pointer, requested bytes, argument) -> (value, cleanup), callback (&mut [u64], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, release after success, failure per field = 2^64-1"
            } else if target.scoped() {
                "Linux ARM64 scope v1 (owner pointer, requested bytes, argument) -> (value, cleanup), callback (&mut [u8], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, release after success, failure per field = 2^64-1"
            } else if region_words {
                "Linux ARM64 region64 v1 (owner pointer, requested bytes, argument) -> usize, callback (&mut [u64], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, failure = 2^64-1"
            } else {
                "Linux ARM64 region v1 (owner pointer, requested bytes, argument) -> usize, callback (&mut [u8], previous, requested, argument), 65536-byte blocks, request < 2^48, failure = 2^64-1"
            };
            extra.push(("target".to_string(), target.to_string()));
        }
        if u.name == "main" && command {
            extra.push(("target".to_string(), "Linux ARM64 command v1 (arguments, stdin 0, stdout 1, 1048576-byte output, no initial read)".to_string()));
        } else if u.name == "main" && stream {
            extra.push(("target".to_string(), "Linux ARM64 stream v2 (stdin 0, stdout 1, 1048576-byte output, no initial read, excess result is exit status capped at 125)".to_string()));
        }
        if u.name == "main" && file_target {
            extra.push(("target".to_string(), "Linux ARM64 file v1 (stdin 0, stdout 1, file 3, 1-byte transfers, 1048576-byte state)".to_string()));
        }
        if u.name == "main" {
            if let Some(text) = &law {
                extra.push(("law".to_string(), statements(text).split_whitespace().collect::<Vec<_>>().join(" ")));
            }
        }
        if let Some(w) = &windows {
            extra.push(("read_window".to_string(), w.window(&u.name).external.clone()));
        }
        if let ("main", Some([base, rate])) = (u.name.as_str(), step_limit) {
            extra.push(("step_limit".to_string(), format!("steps <= {base} + {rate} * input.len()")));
        }
        if let Some(c) = crate::freedom::clause(&checked_contract(u)) {
            extra.push(("free".to_string(), c));
        }
        if let Some(c) = crate::syntax::own::record(&checked_contract(u)) {
            extra.push(("owner".to_string(), c));
        }
        roots.push((order.iter().position(|n| *n == u.name).map(|p| (u.name != "main", !u.trusted, p)), crate::approve::Root { name: u.name.clone(), kind, scope, extra }));
    }
    roots.sort_by_key(|(k, _)| *k);
    let roots: Vec<crate::approve::Root> = roots.into_iter().map(|(_, r)| r).collect();
    let mut now = if approval { crate::approve::entries(&texts, &roots) } else { vec![] };
    if let Some((_, decision)) = approving {
        let mut missing = vec![];
        let old = crate::approve::pinned(root)?.unwrap_or_default();
        for (u, t) in units.iter().zip(&face_texts).filter(|(u, _)| !u.generated) {
            match crate::freedom::saved(&out, &u.name, t) {
                Some(facts) => now.extend(facts.iter().map(|(k, t)| crate::approve::fact(k, t))),
                None => {
                    let kept: Vec<_> = old.iter().filter(|o| o.0.starts_with(&format!("{}.", u.name))).filter_map(|o| o.2.as_ref().map(|t| crate::approve::fact(&o.0, t))).collect();
                    missing.push(u.name.clone());
                    if kept.is_empty() && matches!(decision, crate::approve::Decision::Record(_)) {
                        println!("note: no facts of {} from a build of this contract; build, then approve again to pin them", u.name);
                    }
                    now.extend(kept);
                }
            }
        }
        return crate::approve::decide(root, &now, all, decision, &missing);
    }
    if approval && GOAL.lock().map_err(|e| e.to_string())?.is_none() {
        match crate::approve::check(root, &now)? {
            Some(n) => *SIGNED.lock().map_err(|e| e.to_string())? = Some(format!("contracts: match {} ({n} items)", root.join(crate::approve::LOCK).display())),
            None if std::env::var("PEL_APPROVED").is_ok() => {
                return Err(format!("{dir}: PEL_APPROVED is set and there is no {}; run `pel approve {dir}` and read what it writes", crate::approve::LOCK));
            }
            None => println!("contracts: not under approval (no {}); `pel approve {dir}` starts it", crate::approve::LOCK),
        }
    }
    if inlined.is_none() && build.is_some() && !units.iter().any(|u| u.name == inline::NAME) {
        inline::clear(&prover);
    }
    crate::profile::mark("front");
    let mut requested = vec!["links", "grow"];
    if region || atomic {
        requested.push("logic");
    } else if !function {
        requested.push("trace");
    }
    if !ev.is_empty() {
        requested.push("evlogic");
    }
    if crate::sepgen::chosen() {
        requested.push("closing");
    }
    let external = ev.is_empty()
        && (law.is_some() || units.iter().any(|u| u.given.is_some() || root.join(format!("{}.labels", u.name)).exists()));
    let eager_reflect = crate::reflectgen::on()
        && (external || std::env::var("PEL_TRIM_USES").is_ok_and(|v| v == "0"));
    let mut reflecting = eager_reflect;
    if reflecting {
        requested.push("reflect");
    }
    let lab = model(&prover, &requested, theories)?;
    crate::profile::mark("model");
    let mut uses = match ev.is_empty() {
        true => lab.libs(&quiet()),
        false => lab.libs(&needs("evlogic")).into_iter().chain([lab.one("evlogic")]).collect(),
    };
    if compact && ev.is_empty() {
        uses.push(lab.one("sep"));
    }
    let count = lab.one("count");
    let trace = lab.one("trace");
    println!("checking {} function(s): {}", units.len(), order.join(", "));
    let imports = if focused && !vocab_files.is_empty() && vocab_files.len() == keys.len()
        && !all && scope.is_empty() && values_text.is_empty()
        && units.iter().all(|u| !u.generated && !u.trusted && u.given.is_none())
        && prover.worker.enabled("PEL_EDIT_IMPORTS")
        && !crate::proof_cache::isolated() && std::env::var("PEL_FRESH").as_deref() != Ok("1")
    {
        request.as_mut().and_then(|r| {
            if r.expanded {
                return None;
            }
            let required = r.project?.proof_modules(&order, &keys)?;
            *r.retry = true;
            crate::profile::mark("imports");
            Some(required)
        })
    } else {
        None
    };
    let needed = |name: &String| imports.as_ref().is_none_or(|names| names.contains(name));
    let probe = || edit::Vocabulary::probe(&prover.exe, &out, &uses, vocab_files.iter().map(|(name, _, _)| name).filter(|name| needed(name)));
    let mut vocabulary = if retain { probe() } else { None };
    let ready = vocabulary.is_some() && vocabulary == previous_vocab;
    let module_indices: Vec<_> = (0..vocab_files.len()).filter(|&i| needed(&vocab_files[i].0)).collect();
    let vocab_libs: Vec<_> = module_indices.iter().map(|&i| out.join(format!("vocab_{}.lib", vocab_files[i].0))).collect();
    if !prover.scopes.is_empty() {
        prover.vocabulary.extend(vocab_libs.iter().cloned());
    }
    if ready {
        for &i in &module_indices {
            crate::profile::run(&format!("vocab_{}", vocab_files[i].0), std::time::Instant::now(), "unchanged");
        }
    } else if !module_indices.is_empty() {
        let plan = crate::vocab::imports(&vocab_files, &vocab_texts, &module_indices);
        let run = |i: usize| -> Res<()> {
            let at = module_indices[i];
            let (name, path, items) = &vocab_files[at];
            let thy = out.join(format!("vocab_{name}.thy"));
            crate::pool::write_generated(&thy, &vocab_texts[at]).map_err(|e| e.to_string())?;
            let all: Vec<_> = uses.iter().chain(plan.paths[i].iter().map(|&j| &vocab_libs[j])).cloned().collect();
            prover.run(&format!("vocab_{name}"), &all, &thy, &[], &format!("the definitions in {path}"))
                .map_err(|e| vocab_blame(&e, path, items))?;
            Ok(())
        };
        let parallel = !local && module_indices.len() > 1 && crate::pool::jobs() > 1
            && plan.levels.iter().any(|level| level.len() > 1)
            && prover.readers.get_or_init(|| readers(&out)).is_empty();
        if parallel {
            for level in plan.levels {
                if level.len() == 1 {
                    run(level[0])?;
                } else {
                    for result in crate::pool::each(level.len(), |i, _| run(level[i])) {
                        result?;
                    }
                }
            }
        } else {
            for i in 0..module_indices.len() {
                run(i)?;
            }
        }
    }
    let projection = imports.as_ref().map(|_| {
        let mut start = 0;
        let mut selected = Vec::with_capacity(module_indices.len());
        for (name, _, items) in &vocab_files {
            let end = start + items.len();
            if needed(name) {
                selected.push(&vocab_items[start..end]);
            }
            start = end;
        }
        selected
    });
    let set_specs = |u: &Unit| {
        if let Some(sets) = &projection {
            let mut sets = sets.clone();
            sets.extend([u.face.as_slice(), u.items.as_slice()]);
            crate::sepgen::set_specs(&sets);
        } else {
            crate::sepgen::set_specs(&[vocab_items.as_slice(), &u.face, &u.items]);
        }
    };
    if let (Some(interfaces), Some(req)) = (retained, request.as_mut()) {
        if !ready && vocabulary.is_some() && probe() != vocabulary {
            vocabulary = None;
        }
        *req.prepared = Some(edit::Prepared {
            parsed: None,
            declarations: frozen, files: vocab_files, texts: vocab_texts, frames: crate::lower::framed_names(), interfaces, vocabulary,
        });
    }
    let mut value_libs = vec![];
    if !values_text.is_empty() {
        let thy = out.join("values.thy");
        crate::pool::write_generated(&thy, &values_text).map_err(|e| e.to_string())?;
        let all: Vec<PathBuf> = uses.iter().chain(&vocab_libs).cloned().chain([lab.one("sep"), lab.one("layout")].into_iter().filter(|l| !uses.contains(l))).collect();
        value_libs.push(prover.run("values", &all, &thy, &[], "the values and layouts of the structs and enums")?);
    }
    crate::profile::mark("vocab");
    let mut bodies: HashMap<String, PathBuf> = HashMap::new();
    let mut codes: HashMap<String, PathBuf> = HashMap::new();
    let mut jobs = vec![];
    let mut retries = vec![];
    let mut instance = None;
    let mut parallel = None;
    let base: Vec<PathBuf> = uses.iter().chain(&vocab_libs).cloned().collect();
    let mut assumed: Vec<(String, String, String)> = vec![];
    let mut foreign: Vec<(String, String)> = vec![];
    let mut bounded: Vec<(String, String)> = vec![];
    let mut areas: HashMap<String, usize> = HashMap::new();
    let mut framed_leaves: Vec<String> = vec![];
    let mut doors: HashMap<String, Vec<(String, usize, usize)>> = HashMap::new();
    let mut raw: HashMap<String, String> = HashMap::new();
    let entry = entry::Entry::for_target(target);
    let ordinary = ev.is_empty() && crate::sepgen::chosen() && std::env::var_os("PEL_LINK").is_none();
    let exported = guided && settings.exports() && ordinary;
    let independent = detached || ordinary && !focused && !prover.timing
        && std::env::var("PEL_OPT").as_deref() == Ok("guided")
        && units.iter().all(|u| matches!(u.face.as_slice(), [Item::Fn(_)]));
    let public_deps = independent.then(|| vec![vec![]; units.len()]);
    let plain_faces = independent && !detached && vocab_items.iter().all(|item| matches!(item, Item::Spec(_)))
        && face_texts.iter().chain(&shape_texts).all(|text| crate::vocab::independent(text));
    let face_base = if plain_faces { &uses } else { &base };
    let (faces, valued, extension) = warm::faces(&prover, &warm::Faces {
        extension: entry.as_ref().map(|e| (e, &lab)),
        units: &units, belows: public_deps.as_ref().unwrap_or(&belows), texts: &face_texts,
        shapes: &shape_texts, base: face_base, sep: &[lab.one("sep"), lab.one("layout")], values: &value_libs,
    })?;
    let proved = if guided && !prover.timing && (!detached || exported && windows.is_none()) {
        guidance::prove(&prover, &units, &face_texts, &faces, face_base, selected, windows.as_ref(), exported, settings.memory())
    } else {
        HashMap::new()
    };
    crate::profile::mark("faces");
    if let Some(plan) = assembly {
        return plan.link(&prover, &lab, &requested, &units, &vocab_libs, &value_libs, &vocab_items, build.ok_or("missing unit link target")?);
    }
    let mut linked: HashMap<String, PathBuf> = HashMap::new();
    let logic_log = std::env::var("PEL_LOGIC").ok().filter(|v| v != "sep").or_else(|| std::env::var("PEL_LINK").ok().map(|_| out.join("logic.tsv").display().to_string()));
    if let Some(path) = logic_log {
        let mut defs: Vec<String> = vec![];
        for i in vocab_items.iter().chain(units.iter().flat_map(|x| x.face.iter().chain(x.items.iter()))) {
            if let Item::Spec(d) = i {
                if let Some(Expr { kind: ExprKind::Var(n), .. }) = &d.measure {
                    if let Some(at) = d.params.iter().position(|p| p.0 == *n && crate::spectype::named(&p.1).is_none()) {
                        crate::oblige::recursive(&d.name, at);
                    }
                }
                let name = format!("spec_{}_def", d.name);
                if d.measure.is_none() && !d.opaque && !defs.contains(&name) {
                    defs.push(name);
                }
            }
        }
        let mut written: HashMap<String, Vec<syntax::Steps>> = HashMap::new();
        for u in &units {
            if let Some((file, text)) = sources.get(&format!("{}.steps", syntax::instance::template(&u.name))) {
                written.insert(u.name.clone(), syntax::steps(text).map_err(|e| format!("{file}: {e}"))?);
            }
        }
        linked = logic(&prover, dir, &units, &order, &faces, &base, &defs.join(", "), &written, &path)?;
        if std::env::var("PEL_LOGIC_ONLY").is_ok() {
            return Ok(());
        }
    }
    crate::profile::mark("logic");
    let work: Vec<Unit> = units
        .iter()
        .map(|u| Unit { face: u.face.iter().map(strip_event).collect(), items: u.items.iter().map(strip_event).collect(), ..u.clone() })
        .collect();
    let ranges: HashMap<_, _> = work.iter().filter_map(|u| {
        let checks = public(&u.items).first()?.checks.as_slice();
        (!checks.is_empty()).then_some((u.name.as_str(), checks))
    }).collect();
    let driver = std::env::var("PEL_LEAF").as_deref() == Ok("drive");
    let plain_std = crate::opt::wide_homes() || std::env::var("PEL_STD_LEAF").as_deref() == Ok("1");
    let stepped = |u: &Unit| std::env::var("PEL_STD_LEAF").as_deref() != Ok("0") && sources.contains_key(&format!("{}.steps", syntax::instance::template(&u.name)));
    let opened = |u: &Unit| -> Option<Vec<String>> {
        let (_, text) = sources.get(&format!("{}.steps", syntax::instance::template(&u.name)))?;
        crate::modular::step_openings(text).ok()
    };
    let scans = settings.scans() && !prover.timing && !detached && windows.is_none() && crate::sepgen::chosen();
    let vectors = guided && scans && settings.lanes();
    let stores = guided && settings.select();
    let scan_signature = |u: &Unit| {
        scans && u.calls.is_empty() && !u.again && !u.trusted && u.given.is_none() && u.back.is_none()
            && u.cycle.is_empty()
            && crate::modular::declared(&u.face).is_ok_and(|f| {
                use crate::syntax::Type;
                f.reads.is_none() && f.signed_abi.is_none()
                    && f.params.iter().any(|(_, t)| matches!(t, Type::Slice(false, elem, _) if elem == "u8"))
                    && f.params.iter().all(|(_, t)| match t {
                        Type::Name(n, None) => n == "usize",
                        Type::Slice(mutable, elem, _) => elem == "u8" && (!mutable || stores || settings == crate::opt::facts::Facts::Scalar),
                        _ => false,
                    })
            })
    };
    let scan = |u: &Unit| !ranges.contains_key(u.name.as_str()) && scan_signature(u);
    let group_reads = |u: &Unit| -> u16 {
        if !fixed || settings != crate::opt::facts::Facts::Auto || !scan_signature(u) {
            return 0;
        }
        let Some(f) = public(&u.items).first().copied() else { return 0 };
        let Some(body) = f.body.as_deref() else { return 0 };
        let start = body.iter().take_while(|s| matches!(s.kind, StmtKind::Assert(_))).count();
        if crate::flow::has(&body[start..], &|s| !matches!(s.kind, StmtKind::Let(..) | StmtKind::Assign(..) | StmtKind::If(..) | StmtKind::Return(_)))
            || !f.checks.iter().all(|(_, check)| matches!(check, syntax::Check::Layout(_)))
        {
            return 0;
        }
        let Ok(signature) = crate::lower::signature(f) else { return 0 };
        if !signature.unique.is_empty() { return 0; }
        signature.shared.iter().filter(|&&r| r < 16 && !signature.wide.contains(&r)).fold(0, |mask, &r| mask | 1 << r)
    };
    let mut widened = std::collections::HashSet::new();
    let prefer_frame = |u: &Unit| (driver && !(synthesized && u.generated) && !scan(u) && !((plain_std || stepped(u)) && u.file.starts_with("std/"))) || (crate::sepgen::chosen() && ranges.contains_key(u.name.as_str()));
    let direct_return = std::env::var("PEL_OPT").as_deref() == Ok("guided");
    let omit_frame = |u: &Unit| {
        matches!(std::env::var("PEL_OPT").as_deref(), Ok("lean" | "guided"))
            && ev.is_empty() && u.calls.is_empty() && u.cycle.is_empty() && u.back.is_none()
            && !u.again && !u.trusted && u.given.is_none() && crate::sepgen::chosen()
            && crate::sepgen::drive_on() && std::env::var_os("PEL_LINK").is_none()
    };
    let mut tools: Vec<PathBuf> = vec![];
    if ev.is_empty() {
        tools.extend(lab.libs(&["sep", "layout", "count", "ends", "conv", "meets2", "links"]));
        tools.retain(|lib| !base.contains(lib));
        if crate::sepgen::chosen() {
            tools.extend(lab.libs(&["logic", "pieces"]));
            if eager_reflect {
                tools.extend(lab.libs(&["reflect"]));
            }
            tools.extend(lab.libs(&["closing"]));
        }
    }
    let guarded = if windows.is_some() {
        let mut deps = needs("closing");
        deps.push("closing");
        Some(lab.extend(&prover, "guards", &deps, include_str!("../../prover/theories/guards.thy"), "ARM64 read permissions")?)
    } else {
        None
    };
    let mut theirs = vec![known];
    let mut prepared = warm::Codes::default();
    if selected.is_none() && ev.is_empty() && GOAL.lock().map_err(|e| e.to_string())?.is_none() {
        let mut list = vec![];
        for (u, below) in work.iter().zip(&belows).filter(|(u, _)| u.given.is_none()) {
            crate::modular::set_opened(opened(u));
            crate::caller::set_cycle(if u.again || !u.cycle.is_empty() { Some(u.cycle.clone()) } else { None });
            let _ = crate::lower::take_names();
            theirs.truncate(1);
            theirs.extend(u.calls.iter().filter_map(|c| work.iter().find(|x| x.name == *c)).map(|x| x.face.clone()));
            let lone = u.calls.is_empty() && !u.again;
            let plain = crate::direct::supported(&u.face, &u.items, &vocab_items);
            let framed = lone && (prefer_frame(u) || !plain) && crate::caller::framed(&u.face, std::slice::from_ref(&vocab_items), &u.items);
            if u.again {
                theirs.push(u.face.clone());
            }
            let made = match lone && !framed {
                true if !plain => continue,
                true => crate::direct::planned(&u.face, &u.items, &vocab_items),
                false if !framed && !crate::caller::supported(&u.face, &theirs, &u.items) => continue,
                false => crate::caller::code(&u.face, &theirs, &u.items).and_then(|c| crate::caller::hints(&u.face, &theirs, &u.items).map(|h| (c, h))),
            };
            let Ok((text, mut hints)) = made else { continue };
            hints.omit_frame = framed && omit_frame(u);
            hints.direct_return = direct_return;
            hints.transfer_bytes = fixed && !framed && (!synthesized || u.generated);
            hints.grouped_reads = group_reads(u);
            if !framed && (stores || vectors) && scan(u) {
                if stores { hints.select_bytes = hints.writable_bytes; }
                if vectors && hints.writable_bytes == 0 { hints.vector_bytes = hints.shared_bytes; }
                if maps && stores { hints.map_bytes = hints.shared_copy; }
            }
            if let Some(facts) = proved.get(&u.name) {
                facts.apply(&mut hints);
            }
            let mut deps = base.clone();
            deps.extend(below.iter().map(|&j| &order[j]).filter(|n| **n != u.name).map(|n| faces[n].clone()));
            deps.push(faces[&u.name].clone());
            deps.extend(tools.iter().cloned());
            if let Some(facts) = proved.get(&u.name) {
                deps.extend_from_slice(&facts.libraries);
            }
            list.push(warm::Code { name: u.name.clone(), deps, text, hints });
        }
        crate::caller::set_cycle(None);
        crate::modular::set_opened(None);
        let _ = crate::lower::take_names();
        crate::profile::mark("precompile");
        prepared = warm::Codes::build(&prover, list);
    }
    crate::profile::mark("compiled");
    let mut rules = InstructionRules::default();
    for (u, below) in work.iter().zip(&belows) {
        if selected.is_some_and(|n| n != u.name) {
            continue;
        }
        let mut deps = base.clone();
        let callees: Vec<&Unit> = u.calls.iter().filter_map(|c| work.iter().find(|x| x.name == *c)).collect();
        deps.extend(below.iter().map(|&j| &order[j]).filter(|n| **n != u.name).map(|n| faces[n].clone()));
        let lib = faces[&u.name].clone();
        crate::modular::set_opened(opened(u));
        crate::caller::set_cycle(if u.again || !u.cycle.is_empty() { Some(u.cycle.clone()) } else { None });
        let f = public(&u.items)[0];
        if f.within.is_some() && u.given.is_none() {
            return Err(format!("{}: `within ... steps` is only for a function given with its proof, for now", u.file));
        }
        if u.given.is_none() {
            for c in &u.calls {
                if let Some(k) = units.iter().find(|x| x.name == *c).and_then(|x| public(&x.items).first().and_then(|g| g.conv.clone())) {
                    return Err(format!(
                        "{}: {} is compiled and calls {c}, which keeps the convention {k} of its own; a compiled function calls only by the standard convention, so only a function given with its proof may call {c}",
                        u.file, u.name
                    ));
                }
            }
        }
        let mut deps2 = deps.clone();
        let mut signed_reads = false;
        deps2.push(lib);
        deps2.extend(tools.iter().cloned());
        if let Some(facts) = proved.get(&u.name) {
            deps2.extend_from_slice(&facts.libraries);
        }
        let _ = crate::lower::take_names();
        let extended = callees.len() > 1 && callees.iter().any(|c| modular::eight_args(&c.face));
        let flags: Vec<(String, bool)> = u.calls.iter().map(|c| (c.clone(), ev.contains(c))).collect();
        let conv_of = |c: &String| units.iter().find(|x| x.name == *c).and_then(|x| public(&x.items).first().and_then(|g| g.conv.clone()));
        let kid_conv: Vec<(String, String)> = u.calls.iter().filter_map(|c| conv_of(c).map(|k| (c.clone(), k))).collect();
        let cannot = || format!("{}: the machine-level proof cannot handle {} yet", u.file, u.name);
        let lone = u.calls.is_empty() && !u.again;
        let mut framed = lone
            && u.given.is_none()
            && (prefer_frame(u) || !crate::direct::supported(&u.face, &u.items, &vocab_items))
            && crate::caller::framed(&u.face, std::slice::from_ref(&vocab_items), &u.items);
        let wanted = GOAL.lock().map_err(|e| e.to_string())?.clone();
        if wanted.as_deref() == Some(u.name.as_str()) || wanted.as_deref() == Some("--all") {
            let looped = u.again || !u.cycle.is_empty() || u.back.is_some();
            let area = match (&u.given, f.stack) {
                (Some(_), Some(s)) => s.saturating_sub(96),
                (Some(_), None) => 0,
                _ if looped || (lone && !framed) => 0,
                _ => {
                    theirs.truncate(1);
                    theirs.extend(callees.iter().map(|c| c.face.clone()));
                    crate::caller::code(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
                    crate::lower::area(&crate::lower::peek_array())
                }
            };
            let given = u.given.is_some() && !ev.contains(&u.name);
            let stated = crate::direct::Stated {
                extended,
                name: &u.name,
                module: None,
                ev: ev.contains(&u.name),
                calls: &flags,
                framed,
                conv: f.conv.as_deref().filter(|_| given),
                kid_conv: kid_conv.first().map(|k| k.1.as_str()).filter(|_| given),
                area,
                by: crate::direct::By::Lift,
            };
            let thm = match looped {
                true => None,
                false => Some(format!("theorem pel_{}_accepted: {}\n", u.name, crate::direct::statement(&stated))),
            };
            if wanted.as_deref() == Some("--all") {
                let path = out.join(format!("{}.door.thy", u.name));
                let text = thm.unwrap_or_else(|| format!("-- {} is part of a recursion; the linker uses the generator's own pel_{}_contract\n", u.name, u.name));
                std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
                continue;
            }
            *GOAL.lock().map_err(|e| e.to_string())? = None;
            return goal(dir, &out, u, &vocab_items, thm.as_deref());
        }
        let mut alt: Option<Fallback> = None;
        let mut retry = crate::sepgen::Retries::default();
        let mut xk_names: Vec<String> = vec![];
        let text = if let (Some(file), true) = (&u.given, ev.contains(&u.name)) {
            let here = Path::new(&u.file).parent().unwrap_or(Path::new("."));
            let path = here.join(file);
            let theirs = match standard_theory(&u.file, file) {
                Some(text) => text.to_owned(),
                None => read(&path)?,
            };
            let head = format!("define pel_{}_code =", u.name);
            let n = &u.name;
            let (list, rest) = match &f.door {
                None => theirs
                    .trim_start()
                    .split_once("\n\n")
                    .filter(|(first, _)| first.starts_with(&head))
                    .map(|(a, b)| (a.to_string(), b.to_string()))
                    .ok_or_else(|| format!("{}: the file should start with `{head} ...;` and an empty line", path.display()))?,
                Some((proof, lemmas)) => {
                    let list = format!("{head} {};", listing(&theirs, &head).map_err(|e| format!("{}: {e}", path.display()))?);
                    let ppath = here.join(proof);
                    let body = read(&ppath)?;
                    closed(&body).map_err(|e| format!("{}: {e}", ppath.display()))?;
                    let mut text = String::new();
                    if let Some(l) = lemmas {
                        let lpath = here.join(l);
                        let more = read(&lpath)?;
                        theorems(&more).map_err(|e| format!("{}: {e}", lpath.display()))?;
                        text = format!("{}\n\n", more.trim_end());
                    }
                    text += &format!(
                        "theorem pel_{n}_contract: !m0 lo hi q n. placed pel_{n}_code m0 q /\\ lo <= q /\\ q + pel_{n}_size <= hi /\\ hi < WORD ==>\n  meets2_any tlog (sys_conv lo hi m0) n pel_{n}_writes pel_{n}_allowed pel_{n}_spec q\nproof\n{}\nqed",
                        body.trim_end()
                    );
                    (list, text)
                }
            };
            let decode = crate::lower::DECODE.trim().strip_prefix("apply load_word { ").and_then(|d| d.strip_suffix('}')).ok_or("no decode")?.trim_end();
            let body = list.trim().strip_prefix(&head).unwrap_or_default().trim().trim_end_matches(';');
            let ops = instructions(body).map_err(|e| format!("{}: {e}", path.display()))?;
            let steps: Vec<String> = ops
                .iter()
                .map(|o| match o.as_str() {
                    "Undefined" => "  apply place_svc".to_string(),
                    _ => format!("  apply place_word {{ {decode} }} {{ simp }}"),
                })
                .collect();
            let code = format!(
                "{list}\n\ncompute pel_{n}_machine = lay pel_{n}_code [pel_{n}_code_def, Low_def, Lsri_def, Lsli_def, Addw_def, Fmd_def, Fmx_def, Fad_def, Fml_def, split_word_def];\n\nevaluate pel_{n}_size pel_{n}_sized = size pel_{n}_code [size_block, pel_{n}_code_def];\n\ntheorem pel_{n}_placed: !mem p.\n  aligned p /\\ loaded pel_{n}_machine mem p ==> placed pel_{n}_code mem p\nproof\n  unfold [pel_{n}_machine_def, pel_{n}_code_def]\n{}\n  intro; apply place_nil >> assumption\nqed\n",
                steps.join("\n")
            );
            let thy = out.join(format!("{n}_code.thy"));
            crate::pool::write_generated(&thy, code).map_err(|e| e.to_string())?;
            let lib = prover.run(&format!("{n}_code"), &deps2, &thy, &[], &format!("the given machine code of {n}")).map_err(|e| format!("{}: {e}", path.display()))?;
            deps2.push(lib.clone());
            codes.insert(n.clone(), lib);
            let from = match &f.door {
                Some((p, Some(l))) => format!("{}, {}, {}", path.display(), here.join(p).display(), here.join(l).display()),
                Some((p, None)) => format!("{}, {}", path.display(), here.join(p).display()),
                None => path.display().to_string(),
            };
            foreign.push((n.clone(), from));
            raw.insert(n.clone(), path.display().to_string());
            let area = match f.stack {
                None => 0,
                Some(s) if s >= 96 && s % 16 == 0 => s - 96,
                Some(s) => return Err(format!("{}: `stack {s}`: the stack of a function that calls is 96 bytes or more, a multiple of 16", u.file)),
            };
            areas.insert(n.clone(), area);
            let stated = crate::direct::Stated { extended, name: n, module: None, ev: true, calls: &flags, framed: false, conv: None, kid_conv: None, area, by: crate::direct::By::Given };
            Ok::<String, String>(format!(
                "{rest}\n\ntheorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [blen_block, pel_{n}_machine_def, pel_{n}_size_def] qed\n\n{}",
                crate::direct::accepted(&stated)
            ))
        } else if let Some(file) = &u.given {
            if u.again || !crate::direct::supported(&u.face, &u.items, &vocab_items) {
                return Err(format!("{}: a function with a given proof may not call itself, and returns a number, for now", u.file));
            }
            let value = valued.get(&u.name).cloned();
            let area = match f.stack {
                None => 0,
                Some(s) if s >= 96 && s % 16 == 0 => s - 96,
                Some(s) => return Err(format!("{}: `stack {s}`: the stack of a function that calls is 96 bytes or more, a multiple of 16", u.file)),
            };
            areas.insert(u.name.clone(), area);
            if f.door.is_some() && !u.calls.is_empty() {
                return Err(format!(
                    "{}: `= \"...\" by \"...\"` is for a function that calls no other, for now; a function that calls another gives one whole theory: `= \"{}.thy\" calls ...;`",
                    u.file, u.name
                ));
            }
            let here = Path::new(&u.file).parent().unwrap_or(Path::new("."));
            let path = here.join(file);
            let theirs = match standard_theory(&u.file, file) {
                Some(text) => text.to_owned(),
                None => read(&path)?,
            };
            let head = format!("define pel_{}_code =", u.name);
            let (list, rest) = match &f.door {
                Some(_) => (format!("{head} {};", listing(&theirs, &head).map_err(|e| format!("{}: {e}", path.display()))?), String::new()),
                None => theirs
                    .trim_start()
                    .split_once("\n\n")
                    .filter(|(first, _)| first.starts_with(&head))
                    .map(|(a, b)| (a.to_string(), b.to_string()))
                    .ok_or_else(|| format!("{}: the file should start with `{head} ...;` and an empty line", path.display()))?,
            };
            let stub = crate::direct::code(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
            let eval = format!("evaluate pel_{}_code ", u.name);
            let com = format!("define pel_{}_com ", u.name);
            let blocks: Vec<&str> = stub
                .split("\n\n")
                .filter(|b| !b.trim_start().starts_with(&com))
                .map(|b| if b.trim_start().starts_with(&eval) { list.as_str() } else { b })
                .collect();
            let thy = out.join(format!("{}_code.thy", u.name));
            crate::pool::write_generated(&thy, blocks.join("\n\n")).map_err(|e| e.to_string())?;
            let lib = prover
                .run(&format!("{}_code", u.name), &deps2, &thy, &[], &format!("the given machine code of {}", u.name))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            deps2.push(lib.clone());
            codes.insert(u.name.clone(), lib);
            if let Some(shaped) = &value {
                deps2.extend(value_libs.iter().cloned());
                deps2.push(shaped.clone());
            }
            let from = match &f.door {
                Some((p, Some(l))) => format!("{}, {}, {}", path.display(), here.join(p).display(), here.join(l).display()),
                Some((p, None)) => format!("{}, {}", path.display(), here.join(p).display()),
                None => path.display().to_string(),
            };
            foreign.push((u.name.clone(), from));
            let limit = match &f.within {
                Some(e) => Some(bound(&read(&out.join(format!("{}_face.thy", u.name)))?, &u.name, e).map_err(|e| format!("{}: {e}", u.file))?),
                None => None,
            };
            let rest = match &f.door {
                None => rest,
                Some((proof, lemmas)) => {
                    let printed = read(&out.join(format!("{}_code.out", u.name)))?;
                    let ppath = here.join(proof);
                    let body = read(&ppath)?;
                    closed(&body).map_err(|e| format!("{}: {e}", ppath.display()))?;
                    let door = crate::direct::Door::Given(&body, limit.as_deref());
                    let shape = std::fs::read_to_string(out.join(format!("{}_shape.thy", u.name))).unwrap_or_default();
                    let stated = match (&value, &limit) {
                        (Some(_), None) => crate::value::vstated(&u.name, &shape, &body),
                        _ => None,
                    };
                    let stated = match stated {
                        Some(t) => t,
                        None => {
                            let mut stated = crate::direct::door(&u.face, &u.items, &vocab_items, &printed, door).map_err(|e| format!("{}: {e}", u.file))?;
                            if value.is_some() {
                                stated = crate::value::door(&u.name, &stated);
                            }
                            stated
                        }
                    };
                    let mut map = vec![];
                    let mut text = String::new();
                    if let Some(l) = lemmas {
                        let lpath = here.join(l);
                        let more = read(&lpath)?;
                        theorems(&more).map_err(|e| format!("{}: {e}", lpath.display()))?;
                        map.push((lpath.display().to_string(), 1, more.lines().count()));
                        text = format!("{}\n\n", more.trim_end());
                    }
                    let at = stated.find("\nproof\n").ok_or("the stated theorem has no proof")? + "\nproof\n".len();
                    let first = text.matches('\n').count() + stated[..at].matches('\n').count() + 1;
                    map.push((ppath.display().to_string(), first, body.trim_end().lines().count()));
                    doors.insert(u.name.clone(), map);
                    text + &stated
                }
            };
            let mut more = String::new();
            if let Some(b) = limit {
                more = format!(
                    "\ntheorem pel_{n}_within: !f q n. installed pel_{n}_code f q /\\ q + pel_{n}_size < WORD ==>\n  meets_in (\\r. {b}) f q n pel_{n}_writes pel_{n}_spec\nproof\n  intro; apply pel_{n}_bound >> assumption\nqed\n",
                    n = u.name
                );
                if !deps2.contains(&count) {
                    deps2.push(count.clone());
                }
                bounded.push((u.name.clone(), b));
            }
            if f.conv.is_some() || !kid_conv.is_empty() {
                if f.door.is_some() || f.within.is_some() {
                    return Err(format!("{}: a convention of one's own goes with one whole theory, `= \"{}.thy\" conv \"...\";`, and no bound, for now", u.file, u.name));
                }
                if f.conv.is_some() && (!u.calls.is_empty() || u.name == "main") {
                    return Err(format!("{}: a function with a convention of its own calls no other and is not main, for now", u.file));
                }
                if !kid_conv.is_empty() && u.calls.len() > 1 {
                    return Err(format!("{}: {} calls {}, which keeps a convention of its own; such a callee must be the only one its caller calls, for now", u.file, u.name, kid_conv[0].0));
                }
            }
            let by = match f.conv {
                Some(_) => crate::direct::By::Conv,
                None => crate::direct::By::Lift,
            };
            let stated = crate::direct::Stated {
                extended,
                name: &u.name,
                module: None,
                ev: false,
                calls: &flags,
                framed: false,
                conv: f.conv.as_deref(),
                kid_conv: kid_conv.first().map(|k| k.1.as_str()),
                area,
                by,
            };
            let accepted = match value {
                Some(_) => crate::value::accepted(&u.name, &crate::direct::accepted(&stated)),
                None => crate::direct::accepted(&stated),
            };
            if !u.calls.is_empty() && f.within.is_some() {
                return Err(format!("{}: `within ... steps` is not yet for a function that calls another", u.file));
            }
            Ok::<String, String>(format!(
                "{rest}\n\ntheorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [blen_block, pel_{n}_machine_def, pel_{n}_size_def] qed\n\n{accepted}{more}",
                n = u.name
            ))
        } else if lone && !framed {
            if !crate::direct::supported(&u.face, &u.items, &vocab_items) {
                modular::leaf(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
                return Err(cannot());
            }
            let (code, mut hints, plans) = crate::direct::leaf_plan(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
            hints.transfer_bytes = fixed && (!synthesized || u.generated);
            hints.grouped_reads = group_reads(u);
            if (stores || vectors) && scan(u) {
                if stores {
                    hints.select_bytes = hints.writable_bytes;
                    if hints.select_bytes != 0 { widened.insert(u.name.clone()); }
                }
                if vectors && hints.writable_bytes == 0 { hints.vector_bytes = hints.shared_bytes; }
                if maps && stores { hints.map_bytes = hints.shared_copy; }
            }
            if let Some(facts) = proved.get(&u.name) {
                facts.apply(&mut hints);
            }
            let MachineCode { lib, printed, loading, pending, homes: _ } = prepared.take(&prover, &u.name, &code, &deps2, &hints)
                .map_err(|e| explain(&u.name, &u.file, "code", &e, &HashMap::new()))?;
            if let Some(image) = pending {
                if selected != Some(u.name.as_str()) || parallel.replace(image).is_some() {
                    return Err("ambiguous proof target".into());
                }
            }
            deps2.extend(loading);
            deps2.push(lib.clone());
            codes.insert(u.name.clone(), lib);
            if let Some(ob) = linked.get(&u.name) {
                deps2.push(ob.clone());
            }
            let grouped = hints.grouped_reads != 0 && InstructionRules::grouped_load(&printed);
            rules.include(&lab, &prover, &printed, crate::direct::updates(f), false, grouped, &mut deps2)?;
            let transfer_steps = hints.transfer_bytes && InstructionRules::packed_store(&printed);
            if transfer_steps {
                widened.insert(u.name.clone());
                rules.transfers(&lab, &prover, &mut deps2)?;
            }
            if grouped { widened.insert(u.name.clone()); }
            if (hints.vector_bytes != 0 || hints.map_bytes != 0) && printed.contains("Vector (") {
                widened.insert(u.name.clone());
                if !rules.instructions.contains_key("lanesteps") {
                    let mut uses = lab.libs(&needs("closing"));
                    uses.push(lab.one("closing"));
                    let source = concat!(include_str!("../../prover/theories/minv.thy"), "\n", include_str!("../../prover/theories/lanesteps.thy"));
                    let file = lab.extend_with(&prover, "lanesteps", uses, source, "ARM64 vector scan rules")?;
                    rules.instructions.insert("lanesteps", vec![file]);
                }
                deps2.extend(rules.instructions["lanesteps"].iter().cloned());
                if printed.contains("Vstore ") {
                    if !maps { return Err("vector stores require the maps model".into()); }
                    if !rules.instructions.contains_key("mapsteps") {
                        let mut uses = lab.libs(&needs("closing"));
                        uses.push(lab.one("closing"));
                        uses.extend(rules.written.iter().cloned());
                        uses.extend(rules.instructions.get("packed").ok_or("missing packed access rules")?.iter().cloned());
                        uses.extend(rules.stores.iter().cloned());
                        uses.extend(rules.instructions.get("packedsteps").ok_or("missing separation rules")?.iter().cloned());
                        uses.extend(rules.instructions["lanesteps"].iter().cloned());
                        let source = concat!(include_str!("../../prover/theories/maps/splice.thy"), "\n", include_str!("../../prover/theories/maps/steps.thy"));
                        let file = lab.extend_with(&prover, "mapsteps", uses, source, "ARM64 vector map rules")?;
                        rules.instructions.insert("mapsteps", vec![file]);
                    }
                    deps2.extend(rules.instructions["mapsteps"].iter().cloned());
                }
            }
            match crate::sepgen::chosen() {
                true => {
                    let old = crate::direct::proof(&u.face, &u.items, &vocab_items, &printed);
                    set_specs(u);
                    match crate::sepgen::leaf_proof(&out, &u.name, &printed, &plans, transfer_steps) {
                        Ok(t) => {
                            if !eager_reflect && crate::sepgen::reflects(&printed, &u.name)? {
                                if !reflecting {
                                    requested.push("reflect");
                                    model(&prover, &requested, theories)?;
                                    reflecting = true;
                                }
                                let at = deps2.iter().position(|p| *p == lab.one("closing")).unwrap_or(deps2.len());
                                deps2.insert(at, lab.one("reflect"));
                            }
                            for lib in value_libs.iter() {
                                if !deps2.contains(lib) {
                                    deps2.push(lib.clone());
                                }
                            }
                            deps2.push(out.join(format!("{}_shape.lib", u.name)));
                            alt = old.ok().map(Fallback::Ready);
                            Ok(t)
                        }
                        Err(e) => {
                            crate::sepgen::refuse(&u.name, e.lines().find(|l| !l.trim().is_empty()).unwrap_or_default().trim());
                            old
                        }
                    }
                }
                false => crate::direct::proof(&u.face, &u.items, &vocab_items, &printed),
            }
        } else {
            theirs.truncate(1);
            theirs.extend(callees.iter().map(|c| c.face.clone()));
            if u.again {
                theirs.push(u.face.clone());
            }
            if !framed && !crate::caller::supported(&u.face, &theirs, &u.items) {
                modular::caller(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
                return Err(cannot());
            }
            let mut code = crate::caller::code(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
            for k in u.calls.iter().filter(|c| ev.contains(c)) {
                let face = read(&out.join(format!("{k}_face.thy")))?;
                let head = format!("define pel_{k}_call");
                let line = face.lines().find(|l| l.starts_with(&head)).ok_or_else(|| format!("no call of {k}"))?;
                let list = line[head.len()..].split(" (t:elog)").next().unwrap_or_default();
                let qty = line.split("(Q:").nth(1).and_then(|r| r.split(" -> elog -> bool)").next()).ok_or_else(|| format!("no call of {k}"))?;
                let qty = if qty == "num -> num" { "num" } else { qty };
                code = format!("define pel_{}_{k}_qcall{list} (Q:{qty} -> bool) = T;\n\n{}", u.name, code.replace(&format!("pel_{k}_call "), &format!("pel_{}_{k}_qcall ", u.name)));
            }
            areas.insert(u.name.clone(), crate::lower::area(&crate::lower::peek_array()));
            let mut hints = crate::caller::hints(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
            hints.grouped_reads = group_reads(u);
            hints.omit_frame = framed && omit_frame(u);
            hints.direct_return = direct_return;
            if let Some(facts) = proved.get(&u.name) {
                facts.apply(&mut hints);
            }
            let MachineCode { lib, printed, loading, pending, homes } = prepared.take(&prover, &u.name, &code, &deps2, &hints)
                .map_err(|e| explain(&u.name, &u.file, "code", &e, &HashMap::new()))?;
            if hints.omit_frame && !printed.contains("Subsp ") {
                framed = false;
            }
            if let Some(image) = pending {
                if selected != Some(u.name.as_str()) || parallel.replace(image).is_some() {
                    return Err("ambiguous proof target".into());
                }
            }
            deps2.extend(loading);
            deps2.push(lib.clone());
            codes.insert(u.name.clone(), lib);
            if let Some(ob) = linked.get(&u.name) {
                deps2.push(ob.clone());
            }
            signed_reads = printed.contains("Ext (Ldsr 0 3 ") || printed.contains("Ext (Ldsr 1 3 ");
            let grouped = hints.grouped_reads != 0 && hints.read_span.is_none() && InstructionRules::grouped_load(&printed);
            if grouped { widened.insert(u.name.clone()); }
            if grouped || printed.contains("Ext (Bcond 0 ") || printed.contains("Ext (Movw ") || printed.contains("Ext (Csel ") || narrow_instructions(&printed) || windows.is_some() && printed.contains("Ext (Ldsr ") {
                let region = proved.get(&u.name).is_some_and(|p| p.write_base.is_some());
                rules.include(&lab, &prover, &printed, false, region, grouped, &mut deps2)?;
            }
            let reads = match ev.contains(&u.name) {
                false => None,
                true => {
                    let face = read(&out.join(format!("{}_face.thy", u.name)))?;
                    let (names, k, n) = crate::caller::may_of(&face, &u.name).ok_or("no may")?;
                    let f = modular::declared(&u.face)?;
                    let (_, _, args) = modular::given(f, &crate::lower::signature(f)?);
                    if args.len() != names.len() {
                        return Err(format!("{}: the read bounds do not match the function parameters", u.name));
                    }
                    let (k, n) = crate::observation::bounds(k, n, names.iter().zip(&args));
                    let observation = |name: &str| {
                        units.iter().find(|u| u.name == name)
                            .and_then(|u| public(&u.face).into_iter().next())
                            .map(crate::observation::Observation::of)
                            .unwrap_or(crate::observation::Observation::Bytes)
                    };
                    let mut kids = vec![];
                    for c in &u.calls {
                        let theirs = read(&out.join(format!("{c}_face.thy")))?;
                        kids.push(crate::caller::Kid { observation: observation(c), name: c.clone(), event: ev.contains(c), may: crate::caller::may_of(&theirs, c) });
                    }
                    Some(crate::caller::Reads { observation: observation(&u.name), own: (k, n), kids, open: public(&u.face).first().is_some_and(|f| f.diverges), xk: {
                        let opens: Vec<String> = u.calls.iter().filter(|c| units.iter().find(|x| &x.name == *c).and_then(|x| public(&x.face).into_iter().next()).is_some_and(|f| f.diverges)).cloned().collect();
                        let me = public(&u.face).into_iter().next();
                        if let Some(c) = opens.first() {
                            if !me.is_some_and(|f| f.diverges && f.unbounded) {
                                return Err(format!("{}: {c} may not return, so {} needs `reads` with no bound and `may not return`", u.file, u.name));
                            }
                        }
                        opens
                    } })
                }
            };
            xk_names = reads.as_ref().map(|r| r.xk.clone()).unwrap_or_default();
            let face = public(&u.face).into_iter().next();
            let frame = face.map(crate::sepgen::sepev::CallerFrame::new).unwrap_or_default();
            let mut classes: Vec<String> = vec![];
            for v in face.into_iter().flat_map(|f| &f.views) {
                if v.2.starts_with('#') && !classes.contains(&v.1.to_string()) {
                    classes.push(v.1.to_string());
                }
            }
            let ghosts = face.map(crate::observation::ghosts).unwrap_or_default();
            let frames: Vec<_> = u
                .calls
                .iter()
                .filter_map(|c| units.iter().find(|x| &x.name == c).and_then(|x| public(&x.face).into_iter().next()).map(|f| (c.clone(), crate::observation::frame_events(f))))
                .collect();
            let cghosts: Vec<(String, Vec<String>)> = u
                .calls
                .iter()
                .filter_map(|c| units.iter().find(|x| &x.name == c).and_then(|x| public(&x.face).into_iter().next()).map(|f| (c.clone(), crate::observation::ghosts(f))))
                .filter(|x| !x.1.is_empty())
                .collect();
            let evs = reads.as_ref().map(|r| crate::sepgen::sepev::Ev { befores: vec![], head: String::new(), open: r.open, io: r.observation.io(), sys: r.observation.sys(), quiet: vec![], wide: vec![], classes: classes.clone(), ghosts: ghosts.clone(), theirs: vec![], done: vec![], sess: vec![], clauses: units.iter().find(|x| x.name == u.name).and_then(|x| public(&x.face).into_iter().next()).map(|f| f.ensures.iter().flat_map(clause_lines).map(|l| format!("line {l}")).collect()).unwrap_or_default(), cghosts: cghosts.clone(), frame, frames: frames.clone(), counted: r.observation.counted() || r.kids.iter().any(|k| k.observation.counted()), own: r.own.clone(), kids: r.kids.iter().map(|k| (k.name.clone(), k.may.clone())).collect(), path: vec![], name: String::new(), xk: r.xk.clone() });
            let plain = !u.again && u.cycle.is_empty() && u.back.is_none() && u.given.is_none();
            let deferred = reads.is_none() && ev.is_empty() && !u.trusted && u.given.is_none() && crate::sepgen::chosen()
                && std::env::var_os("PEL_LINK").is_none();
            crate::caller::set_reads(reads);
            let (made, whole) = match deferred {
                true => (crate::caller::outline(&u.face, &theirs, &u.items, &vocab_items, &printed), true),
                false => match crate::caller::head(&u.face, &theirs, &u.items, &vocab_items, &printed) {
                    Ok((t, whole)) => (Ok(t), whole),
                    Err(e) => (Err(e), true),
                },
            };
            let made = made.map(|t| crate::steer::scripts(&t));
            let wide = || format!("{} has too many paths for one function: move a part of it into a function of its own", u.name);
            crate::caller::set_reads(None);
            set_specs(u);
            match (made, crate::sepgen::chosen()) {
                (Ok(t), true) => {
                    let mut more = value_libs.clone();
                    more.push(out.join(format!("{}_shape.lib", u.name)));
                    more.extend(u.calls.iter().map(|c| out.join(format!("{c}_shape.lib"))));
                    let made = match plain {
                        true => {
                            crate::sepgen::sepev::set(evs);
                            let r = match windows.as_ref() {
                                Some(w) => crate::sepgen::guarded(&out, &u.name, &printed, &t, w.window(&u.name)),
                                None => crate::sepgen::allocated_caller(&out, &u.name, &printed, &t, &homes),
                            };
                            crate::sepgen::sepev::set(None);
                            r
                        }
                        false if !ev.contains(&u.name) && u.given.is_none() => crate::seprec::caller(&out, &u.name, &printed, &t),
                        false => Err("sep: loops or recursion".to_string()),
                    };
                    let complete = |t: String| {
                        if !whole {
                            Err(wide())
                        } else if deferred {
                            crate::caller::proof(&u.face, &theirs, &u.items, &vocab_items, &printed).map(|t| crate::steer::scripts(&t))
                        } else {
                            Ok(t)
                        }
                    };
                    match made {
                        Ok((text, next)) if more.iter().all(|l| l.exists()) => {
                            retry = next;
                            for lib in more {
                                if !deps2.contains(&lib) {
                                    deps2.push(lib);
                                }
                            }
                            alt = match (deferred, whole) {
                                (true, _) => Some(Fallback::Caller { printed: printed.clone(), tail: String::new() }),
                                (false, true) => Some(Fallback::Ready(t)),
                                (false, false) => None,
                            };
                            Ok(text)
                        }
                        Ok(_) => {
                            crate::sepgen::refuse(&u.name, "sep: a shape library is missing");
                            complete(t)
                        }
                        Err(e) => {
                            crate::sepgen::refuse(&u.name, e.lines().find(|l| !l.trim().is_empty()).unwrap_or_default().trim());
                            complete(t)
                        }
                    }
                }
                (Ok(_), false) if !whole => Err(wide()),
                (made, _) => made,
            }
        };
        if framed {
            framed_leaves.push(u.name.clone());
        }
        let names = registers(f);
        let mut text = text.map_err(|e| format!("{}: {e}", u.file))?;
        if u.given.is_none() && !(u.again || !u.cycle.is_empty() || u.back.is_some()) {
            let by = match ev.contains(&u.name) {
                true => crate::direct::By::Guard,
                false => crate::direct::By::Lift,
            };
            let area = areas.get(&u.name).copied().unwrap_or(0);
            let stated = crate::direct::Stated { extended, name: &u.name, module: None, ev: ev.contains(&u.name), calls: &flags, framed, conv: None, kid_conv: None, area, by };
            let tail = crate::direct::accepted(&stated);
            let tail = match f.diverges && ev.contains(&u.name) {
                true => crate::sepgen::sepev::budgeted(&tail, &u.name, true).replacen("apply guard_post >>", "apply guard_postx >>", 1).replacen(&format!("| apply pel_{}_allowed_back }}", u.name), &format!("| apply pel_{}_allowed_back | {{ intro; assumption }} | {{ intro; simp_at h1 []; assumption }} }}", u.name), 1),
                false => tail,
            };
            let tail = crate::sepgen::sepev::xdeps(&tail, &xk_names);
            if let Some(other) = &mut alt {
                other.append(&tail);
            }
            let finish = move |a: String| format!("{}\n\n{tail}", a.trim_end());
            text = finish(text);
            retry = retry.map(finish);
        }
        if let Some(w) = &windows {
            if !retry.driven || !text.contains("apply tri_fn_r ") {
                return Err(format!("{}: read_windows needs a framed separation proof", u.file));
            }
            deps2.extend(guarded.clone());
            if let Some(narrow) = rules.instructions.get("narrowops").filter(|p| p.iter().any(|x| deps2.contains(x))) {
                if !rules.instructions.contains_key("narrowguard") {
                    let mut uses = lab.libs(&needs("closing"));
                    uses.push(lab.one("closing"));
                    uses.extend(guarded.iter().cloned());
                    uses.extend(narrow.iter().cloned());
                    let file = lab.extend_with(&prover, "narrowguard", uses, include_str!("../../prover/theories/narrowguard.thy"), "ARM64 signed operations within read windows")?;
                    rules.instructions.insert("narrowguard", vec![file]);
                }
                deps2.extend(rules.instructions["narrowguard"].iter().cloned());
            }
            let writes = proved.get(&u.name).is_some_and(|p| p.write_base.is_some());
            if !writes && rules.instructions.get("packed").is_some_and(|p| p.iter().any(|x| deps2.contains(x))) {
                deps2.push(rules.read_steps(&lab, &prover, guarded.as_deref().ok_or("missing read permissions")?)?);
                if signed_reads {
                    if !rules.instructions.contains_key("signedreads") {
                        let mut uses = lab.libs(&needs("closing"));
                        uses.push(lab.one("closing"));
                        uses.extend(guarded.iter().cloned());
                        uses.extend(rules.instructions["packed"].iter().cloned());
                        uses.extend(rules.instructions["windowsteps"].iter().cloned());
                        let file = lab.extend_with(&prover, "signedreads", uses, include_str!("../../prover/theories/signedreads.thy"), "ARM64 signed loads within a proved interval")?;
                        rules.instructions.insert("signedreads", vec![file]);
                    }
                    deps2.extend(rules.instructions["signedreads"].iter().cloned());
                }
            }
            if writes && rules.instructions.get("packedsteps").is_some_and(|p| p.iter().any(|x| deps2.contains(x))) {
                deps2.push(rules.write_steps(&lab, &prover, guarded.as_deref().ok_or("missing write permissions")?)?);
            }
            text = w.contracts(text);
            alt = None;
        }
        if u.trusted {
            alt = None;
        }
        let text = match u.trusted {
            true if u.again || !u.cycle.is_empty() || u.back.is_some() => {
                return Err(format!("{}: a trust fn may not be part of a recursion yet", u.file));
            }
            true => {
                let (kept, claim) = unproved(&text, &format!("pel_{}", u.name)).map_err(|e| format!("{}: {e}", u.file))?;
                assumed.push((u.name.clone(), u.file.clone(), claim));
                kept
            }
            false => text,
        };
        let share = windows.is_none() && selected.is_some() && !u.trusted && std::env::var("PEL_EDIT_RULES").as_deref() != Ok("0");
        let text = if let Some((prefix, rest)) = share.then(|| retry.separate(&text)).flatten() {
            let name = format!("{}_rules", u.name);
            let thy = out.join(format!("{name}.thy"));
            crate::pool::write_generated(&thy, &prefix).map_err(|e| e.to_string())?;
            let code = codes.get(&u.name).ok_or("missing code for call rules")?;
            let loading = out.join(format!("{}_loading.lib", u.name));
            let shared: Vec<_> = deps2.iter().filter(|p| *p != code && **p != loading).cloned().collect();
            let lib = prover.run(&name, &shared, &thy, &[], &format!("call rules for {}", u.name))?;
            deps2.push(lib);
            retry = retry.map(move |script| match script.strip_prefix(&prefix) {
                Some(body) => body.to_string(),
                None => script,
            });
            rest.to_string()
        } else {
            text
        };
        if let Some(req) = request.as_mut().filter(|r| r.name == u.name && r.project.is_some()) {
            if !u.trusted && (parallel.is_some() || fast()) && prover.worker.enabled("PEL_EDIT_OPERANDS") {
                let preview = parallel.as_ref().map(|image| image.printed.as_str());
                instance = fast().then(|| edit::operands::prepare(req.operands, &u.name, &out, &text, preview)).flatten()
                    .or_else(|| edit::operands::concrete(&u.name, preview?, &text));
            }
        }
        let thy = out.join(format!("{}_body.thy", u.name));
        crate::pool::write_generated(&thy, text).map_err(|e| e.to_string())?;
        crate::label::generated(&u.name);
        crate::label::given(root, &out, &u.name)?;
        jobs.push((u.name.clone(), u.file.clone(), names, deps2, thy, alt));
        retries.push(retry);
    }
    crate::profile::mark("code");
    if let Some(req) = request.as_mut() {
        if let Some(image) = parallel {
            let mut installer = prover.clone();
            installer.worker = prover.worker.auxiliary();
            let (_, _, _, uses, _, _) = jobs.iter().find(|(n, ..)| n == &image.name).ok_or("missing parallel proof")?;
            let hint = std::thread::scope(|scope| {
                let job = instance.as_ref().map(|i| scope.spawn(|| i.establish(&prover, uses, None)));
                let installed = installer.run(&format!("{}_code", image.name), &image.deps, &image.source, &[], &image.purpose)
                    .and_then(|lib| read(&lib.with_extension("out")));
                if !installed.as_ref().is_ok_and(|text| text.starts_with(&image.printed)) {
                    *req.retry = true;
                    *req.operands = None;
                    return Err(installed.err().unwrap_or_else(|| "the proof of the machine code differs from the instruction proposal".to_string()));
                }
                req.stage(&codes)?;
                Ok(job.map(|handle| handle.join().unwrap_or_else(|_| Err("proof thread failed".into()))))
            })?;
            if let Some(Err(reason)) = hint {
                if std::env::var_os("PEL_TRACE").is_some() {
                    eprintln!("overlapping instruction proof: {}", reason.lines().next().unwrap_or_default());
                }
                if let Some(i) = instance.take() {
                    i.reject();
                }
            }
        } else {
            req.stage(&codes)?;
        }
    }
    if GOAL.lock().map_err(|e| e.to_string())?.take().is_some() {
        println!("wrote the accepted theorem of each function to {}", out.join("NAME.door.thy").display());
        return Ok(());
    }
    let focused = FOCUS.lock().map_err(|e| e.to_string())?.clone();
    if let Some((f, label)) = focused {
        let Some((name, _, _, deps, thy, _)) = jobs.iter().find(|j| j.0 == f) else { return Ok(()) };
        FOCUS.lock().map_err(|e| e.to_string())?.take();
        return crate::focus::run(&prover.exe, &out, name, deps, thy, &label);
    }
    let defer = fast() && jobs.last().is_some_and(|job| Some(job.0.as_str()) == inlined);
    let primary = jobs.len() - usize::from(defer);
    let weights = jobs.iter().take(primary).map(|j| std::fs::metadata(&j.4).map_or(0, |m| m.len())).collect::<Vec<_>>();
    let slots = crate::pool::Slots::new(&weights);
    let open_names: std::collections::HashSet<String> = units.iter().filter(|x| public(&x.face).into_iter().next().is_some_and(|f| f.diverges || f.unbounded)).map(|x| x.name.clone()).collect();
    let open_names = &open_names;
    let mut results = std::thread::scope(|scope| {
        let mut out: Vec<Res<PathBuf>> = vec![];
        {
            let mut schedule = jobs
                .iter()
                .zip(retries)
                .enumerate()
                .map(|(i, ((name, _, names, deps, thy, alt), mut retry))| {
                    let slots = &slots;
                    let prover = &prover;
                    let instance = instance.as_ref().filter(|p| p.matches(name));
                    let (work, vocab) = (&work, &vocab_items);
                    let try_plain = fallback.is_some() && (proved.contains_key(name) || widened.contains(name));
                    let bounds = ranges.get(name.as_str()).copied().unwrap_or_default();
                    let label = match assumed.iter().any(|a| &a.0 == name) {
                        true => format!("the size of the code of {name} (trusted: the contract is assumed)"),
                        false => format!("{name} meets its contract"),
                    };
                    scope.spawn(move || {
                        let _slot = (i < primary).then(|| slots.take(i));
                        let limit = alt.as_ref().map(|_| sep_secs());
                        let attempt = instance.map(Specialize::Operand).or_else(|| (fast() && alt.is_some()).then_some(Specialize::Check(work)));
                        let got = prover.run_saved(&format!("{name}_body"), deps, thy, &[], &label, limit, true, attempt);
                        let mut got = got;
                        let driven = retry.driven;
                        let mut round = 0;
                        let mut first_err: Option<String> = None;
                        let mut fell = false;
                        while let (Err(e), Some(_), Some(t)) = (&got, alt, got.as_ref().err().filter(|e| !fast() && alt.is_some() && !e.contains("[given: ")).and_then(|_| retry.scripts.next())) {
                            let first = e.lines().find(|l| !l.trim().is_empty()).unwrap_or_default().trim().to_string();
                            let driver = t.contains("drive [");
                            let plain = driver && t.contains("\"join=\"");
                            let old = driven && !driver && !fell;
                            let keep = if plain { "drivej" } else if driver { "drive_loop" } else if old { "drive" } else { "join" };
                            if driven && round == 0 {
                                first_err = Some(e.clone());
                            }
                            let _ = std::fs::copy(thy, thy.with_file_name(format!("{name}_body_{keep}.thy")));
                            crate::pool::write_generated(thy, t).map_err(|e| e.to_string())?;
                            let again = prover.run_limited(&format!("{name}_body"), deps, thy, &[], &label, Some(sep_secs()));
                            match (driver, old, again.is_ok()) {
                                (true, _, true) if plain => println!("  {name}: driver, paths not joined ({first})"),
                                (true, _, true) => println!("  {name}: driver, paths joined before loop head ({first})"),
                                (true, _, false) => {}
                                (_, true, _) => {
                                    fell = true;
                                    println!("  {name}: old script ({first})")
                                }
                                (_, false, true) => println!("  {name}: joins dropped ({first})"),
                                _ => {}
                            }
                            got = again;
                            round += 1;
                        }
                        if driven && round == 0 && got.is_ok() {
                            println!("  {name}: driver");
                        }
                        match (got, alt) {
                            (Err(e), _) if e.contains("[given: ") => Err(e),
                            (Err(e), _) if try_plain => Err(e),
                            (Err(e), Some(_)) if fast() && (e.contains("another function failed first") || std::env::var_os("PEL_NO_SEARCH").is_some()) => Err(e),
                            (Err(e), Some(_)) if fast() => {
                                let why = sep_why(name, &e, names, bounds);
                                if selected.is_some() {
                                    return Err(format!("{name}: no proof on the new path\n{why}"));
                                }
                                if !FAILED.swap(true, std::sync::atomic::Ordering::Relaxed) {
                                    println!("  {name}: no proof on the new path, stopped at the first goal that failed (PEL_FAST=1):\n    {}", why.replace('\n', "\n    "));
                                    if let Some(hint) = crate::label::failure(root, &prover.out, name, &format!("{name}.pel"), &e) {
                                        println!("    {}", hint.trim());
                                    }
                                }
                                match e.find("the proof took longer than ") {
                                    Some(at) => Err(format!("{name}: no proof on the new path: {} (PEL_SEP_SECS sets the limit)", e[at..].lines().take(2).map(|l| l.chars().take(400).collect::<String>()).collect::<Vec<_>>().join(" |"))),
                                    None => Err(format!("{name}: no proof on the new path\n{}", why.lines().take(6).map(|l| l.chars().take(600).collect::<String>()).collect::<Vec<_>>().join("\n"))),
                                }
                            }
                            (Err(e), Some(a)) => {
                                let e = first_err.take().unwrap_or(e);
                                crate::sepgen::refuse(name, &sep_why(name, &e, names, bounds));
                                let _ = std::fs::copy(thy, thy.with_file_name(format!("{name}_body_sep.thy")));
                                if open_names.contains(name.as_str()) {
                                    return Err(format!("{name}: no proof\n{}", sep_why(name, &e, names, bounds)));
                                }
                                if std::env::var("PEL_NEW_ONLY").is_ok() {
                                    return Err(if e.starts_with("the proof took longer than ") { e } else { format!("{name}: no proof on the new path") });
                                }
                                a.write(thy, name, work, vocab)?;
                                prover.run(&format!("{name}_body"), deps, thy, &[], &label).map_err(|last| {
                                    if e.starts_with("the proof took longer than ") {
                                        format!("{e} on the first attempt. The fallback also failed.\n  {}", last.lines().next().unwrap_or("").chars().take(360).collect::<String>())
                                    } else {
                                        last
                                    }
                                })
                            }
                            (Ok(l), Some(_)) => {
                                println!("  {name}: separation logic");
                                crate::reflectgen::report(name, thy);
                                Ok(l)
                            }
                            (got, None) => got.map_err(|e| match crate::sepgen::left(name) {
                                Some(why) => {
                                    let why = why.strip_prefix("sep: ").unwrap_or(&why);
                                    let old = e.lines().find(|l| !l.trim().is_empty() && !l.starts_with("    ")).unwrap_or_default().trim();
                                    format!("{name}: no proof\n  this function is outside what the prover follows yet: {why}\n  the older path was tried and failed: {}", old.chars().take(200).collect::<String>())
                                }
                                None => e,
                            }),
                        }
                    })
                });
            let handles: Vec<_> = schedule.by_ref().take(primary).collect();
            for h in handles {
                out.push(h.join().unwrap_or_else(|_| Err("a proof thread failed".into())));
            }
            if defer {
                if out.iter().all(Result::is_ok) {
                    for h in schedule {
                        out.push(h.join().unwrap_or_else(|_| Err("a proof thread failed".into())));
                    }
                } else {
                    out.push(Err("stopped: another function failed first (PEL_FAST=1)".into()));
                }
            }
        }
        out
    });
    crate::profile::mark("bodies");
    if let Some(retry) = fallback {
        let mut failures = results.iter().zip(&jobs).filter(|(_, job)| !synthesized || !job.0.eq(inline::NAME)).filter_map(|(result, job)| result.as_ref().err().map(|e| (&job.0, e))).peekable();
        if failures.peek().is_some() && failures.all(|(name, e)| (proved.contains_key(name) || widened.contains(name)) && !e.contains("[given: ")) {
            *retry = true;
            return Err("the optimized body did not verify".into());
        }
    }
    if inlined.is_some()
        && (synthesized || !fast() && std::env::var_os("PEL_OPT").is_none() && std::env::var_os("PEL_NO_SEARCH").is_none())
        && jobs.last().is_some_and(|j| Some(j.0.as_str()) == inlined)
        && results.last().is_some_and(Result::is_err)
        && results.iter().rev().skip(1).all(Result::is_ok)
    {
        println!("  could not prove the inlined body, linking the checked calls");
        inlined = None;
        jobs.pop();
        results.pop();
        units.retain(|u| !u.generated);
        face_texts.truncate(units.len());
        shape_texts.truncate(units.len());
        order.retain(|n| n != inline::NAME);
        inline::clear(&prover);
    }
    for ((name, file, _, _, _, _), got) in jobs.iter().zip(&results) {
        crate::label::link(root, &out, name, file, got.is_ok())?;
    }
    if fast() {
        let first = jobs.iter().zip(&results).find_map(|(j, r)| r.as_ref().err().filter(|e| !e.contains("another function failed first")).map(|e| (&j.0, &j.1, e.clone())));
        if let Some((name, file, e)) = first {
            if e.contains("[given: ") {
                return Err(crate::label::failure(root, &out, name, file, &e).unwrap_or(e));
            }
            if let Some(note) = ranges.get(name.as_str()).and_then(|bounds| assertion_note(&e, bounds)) {
                return Err(format!("{e}\n  {file}: {note}"));
            }
            if selected.is_some() {
                return Err(e);
            }
            let said = diagnose(&prover, dir, &units, name, &order, &faces, &base, &vocab_items, &out);
            return Err(format!("{e} (PEL_FAST=1: the first goal that failed is above; no retries, no old path){said}"));
        }
    }
    for ((name, file, names, _, _, _), got) in jobs.iter().zip(results) {
        let direct = got.is_err() && doors.get(name).is_none() && raw.get(name).is_none() && !got.as_ref().err().is_some_and(|e| e.contains("[given: "));
        let lib = got.map_err(|e| match (doors.get(name), raw.get(name), crate::label::failure(root, &out, name, file, &e)) {
            (Some(map), _, _) => blame(name, file, &e, map),
            (None, Some(path), _) => format!("{path}: {e}"),
            (None, None, Some(m)) if e.contains("[given: ") => m,
            (None, None, Some(m)) => format!("{}\n{m}", explain(name, file, "direct", &e, names)),
            (None, None, None) => explain(name, file, "direct", &e, names),
        });
        let lib = match (lib, direct) {
            (Err(e), true) => {
                if let Some(bounds) = ranges.get(name.as_str()) {
                    if let Some(msg) = assertion_note(&e, bounds) {
                        return Err(format!("{file}: {msg}"));
                    }
                }
                let said = diagnose(&prover, dir, &units, name, &order, &faces, &base, &vocab_items, &out);
                let first = said.lines().find_map(|l| l.strip_prefix("    line ").map(|r| format!("line {r}")));
                let e = match first {
                    Some(f) => e
                        .lines()
                        .map(|l| match l.starts_with("  where: ") && !l.contains("line ") {
                            true => format!("  where: {}", f.split(" (false when").next().unwrap_or(&f)),
                            false => l.to_string(),
                        })
                        .collect::<Vec<_>>()
                        .join("\n"),
                    None => e,
                };
                return Err(e + &said);
            }
            (lib, _) => lib?,
        };
        bodies.insert(name.clone(), lib);
    }
    let refused = crate::sepgen::refused();
    if !refused.is_empty() {
        return Err(format!("PEL_OLD=0: {} function(s) have no proof on the new path:\n  {}", refused.len(), refused.join("\n  ")));
    }
    if let Some(r) = request {
        if let Some(p) = r.prepared.as_mut().filter(|p| p.declarations.is_some()) {
            p.parsed = Some(edit::Parsed {
                definitions: crate::lower::Definitions::take(&vocab_items),
                items: vocab_items, lemmas, known: std::mem::take(&mut theirs[0]),
            });
        }
        let unit = units.iter().find(|u| u.name == r.name).ok_or("missing requested function")?;
        let name = r.name;
        return r.finish(
            bodies.get(name).ok_or("missing function proof")?,
            faces.get(name).ok_or("missing function interface")?,
            codes.get(name).ok_or("missing function code")?,
            &unit.calls,
            &keys,
        );
    }
    let build = build.ok_or("no build requested")?;
    crate::profile::mark("freedom");
    for u in units.iter_mut() {
        u.area = areas.get(&u.name).copied().unwrap_or(0);
    }
    let mut graph = HashMap::new();
    for u in &units {
        let mut calls = u.calls.clone();
        if let Some(back) = &u.back {
            calls.retain(|c| c != back);
        }
        let depth = if u.again {
            match crate::caller::depth(public(&u.face)[0], &u.items) {
                Ok((_, deep)) => deep,
                Err(e) if !u.cycle.is_empty() => return Err(format!("{}: {e}", u.file)),
                Err(_) => 0,
            }
        } else {
            0
        };
        graph.insert(u.name.as_str(), modular::Component {
            eight_args: modular::eight_args(&u.face),
            calls, frame: (u.area > 0 || framed_leaves.contains(&u.name)).then_some(u.area), depth, cycle: u.back.is_some(),
            events: ev.contains(&u.name), convention: public(&u.items).first().and_then(|f| f.conv.clone()),
        });
    }
    let claims: Vec<(String, String)> = assumed.iter().map(|(n, _, c)| (format!("pel_{n}"), c.clone())).collect();
    modular::measure(&out, &units.iter().filter(|u| u.given.is_none() && !u.trusted).map(|u| u.name.clone()).collect::<Vec<_>>());
    let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
    let implementation = inlined.or_else(|| {
        (eligible && guided && ordinary && settings.forward() && claims.is_empty())
            .then(|| inline::framed(&units, &face_texts, &shape_texts, &graph))
            .flatten()
    }).or_else(|| {
        if combine && claims.is_empty() && (std::env::var_os("PEL_OPT").is_none() || matches!(std::env::var("PEL_OPT").as_deref(), Ok("ranges" | "bulk" | "copies" | "registers" | "values" | "lean" | "guided"))) {
            inline::forward(&units, &face_texts, &shape_texts, &graph).or_else(|| {
                if matches!(std::env::var("PEL_OPT").as_deref(), Ok("bulk" | "copies" | "registers" | "values" | "lean" | "guided")) {
                    inline::candidate(&units, &face_texts, &shape_texts, &graph, true)
                } else {
                    None
                }
            })
        } else {
            None
        }
    });
    modular::set_open(units.iter().filter(|u| public(&u.face).first().is_some_and(|f| f.diverges)).map(|u| u.name.clone()).collect());
    let modular::Plan { mut text, batches } = modular::link_project(&main.face, &graph, &claims, implementation, windows.as_ref()).map_err(|e| format!("main.pel: {e}"))?;
    if let Some(count) = stack_words {
        text.push('\n');
        text += &arguments::stack_entry(&text, count)?;
    } else if let Some(entry) = &pair {
        text.push('\n');
        text += &entry.proof(&text)?;
    }
    let thy = out.join("program.thy");
    crate::pool::write_generated(&thy, &text).map_err(|e| e.to_string())?;
    let mut all = base.clone();
    for lib in lab.libs(&["count", "sep", "layout", "ends", "conv", "meets2", "links", "grow"]) {
        if !all.contains(&lib) {
            all.push(lib);
        }
    }
    if crate::sepgen::chosen() {
        all.extend(lab.libs(&["logic", "pieces"]));
        if reflecting {
            all.extend(lab.libs(&["reflect"]));
        }
        all.extend(lab.libs(&["closing"]));
        if !ev.is_empty() {
            all.extend(lab.libs(&needs("evlogic")).into_iter().chain([lab.one("evlogic")]).filter(|l| !all.contains(l)).collect::<Vec<_>>());
        }
    }
    all.extend(guarded);
    all.extend(rules.written);
    all.extend(rules.instructions.into_values().flatten());
    all.extend(rules.stores);
    for name in &order {
        all.push(faces[name].clone());
    }
    let mut included = std::collections::HashSet::new();
    for name in &order {
        if let Some(facts) = proved.get(name) {
            for key in &facts.libraries {
                if included.insert(key) {
                    all.push(key.clone());
                }
            }
        }
        if let Some(code) = codes.get(name) {
            all.push(code.clone());
        }
        if let Some(ob) = linked.get(name) {
            if !all.contains(ob) {
                all.push(ob.clone());
            }
        }
        let sep_shape = out.join(format!("{name}_shape.lib"));
        if crate::sepgen::chosen() && sep_shape.exists() && !all.contains(&sep_shape) {
            for lib in value_libs.iter() {
                if !all.contains(lib) {
                    all.push(lib.clone());
                }
            }
            all.push(sep_shape);
        }
        for kid in units.iter().filter(|u| u.name == *name && (u.again || !u.cycle.is_empty())).flat_map(|u| u.calls.iter()) {
            let l = out.join(format!("{kid}_shape.lib"));
            if crate::sepgen::chosen() && l.exists() && !all.contains(&l) {
                all.extend(value_libs.iter().filter(|v| !all.contains(v)).cloned().collect::<Vec<_>>());
                all.push(l);
            }
        }
        if let (Some(shaped), true) = (valued.get(name), units.iter().any(|u| u.name == *name && u.given.is_some())) {
            for lib in value_libs.iter().chain([shaped]) {
                if !all.contains(lib) {
                    all.push(lib.clone());
                }
            }
        }
        all.push(bodies[name].clone());
    }
    let mut seen = std::collections::HashSet::new();
    all.retain(|l| seen.insert(l.clone()));
    link_batches(&prover, &lab, &mut all, &bodies, batches, portable.as_ref())?;
    if !ev.is_empty() {
        let mixed: Vec<String> = order.iter().filter(|n| ev.contains(n) && units.iter().any(|u| u.name == **n && u.given.is_none())).cloned().collect();
        let facts = freedom(root, &prover, &units, &jobs, &bodies, &vocab_items)?;
        let observation = crate::observation::Observation::of(modular::declared(&main.face)?);
        return events(&prover, root, &out, &mixed, all, &text, &foreign, build, facts, observation, &lab);
    }
    let (given, gives) = match public(&main.items)[0].params.as_slice() {
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..))] => {
            ("r 1 < 1048576 /\\ r 3 = 1048576", "input.len() < 1048576 and out.len() == 1048576")
        }
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..)), (x, Type::Slice(true, e, _))] if e == "u64" => (
            &*format!("r 1 < 1048576 /\\ r 3 = 1048576 /\\ r 5 = {}", crate::exe::heap_words()),
            &*format!("input.len() < 1048576, out.len() == 1048576 and {x}.len() == {}", crate::exe::heap_words()),
        ),
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..)), (x, Type::Slice(true, ..))] => (
            "r 1 < 1048576 /\\ r 3 = 1048576 /\\ r 5 = 1048576 /\\ (!i. i < 1048576 ==> view r h 4 i = 0)",
            &*format!("input.len() < 1048576, out.len() == 1048576, {x}.len() == 1048576 and {x} all zero"),
        ),
        _ => ("r 1 = 1048576 /\\ r 2 < 1048576", "input.len() < 1048576 and out.len() == 1048576"),
    };
    let bin = out.join("program.bin");
    let (entry_claim, entry_symbol) = if stack_words.is_some() {
        ("stackgate_machine_code", "stackgate_machine")
    } else if pair.is_some() {
        ("duo_machine_code", "duo_machine")
    } else if buffer {
        ("buffer_machine_code", "buffer_machine")
    } else {
        ("program_machine_code", "program_machine")
    };
    let extra = proved_bytes(entry_claim, entry_symbol, &bin);
    let link = || prover.run("program", &all, &thy, &extra, "the linked machine code");
    let analyze = || freedom(root, &prover, &units, &jobs, &bodies, &vocab_items);
    let (facts, program) = if jobs.len() <= 1 || crate::pool::jobs() == 1 {
        (analyze(), link())
    } else {
        std::thread::scope(|scope| {
            let program = scope.spawn(link);
            (analyze(), program.join().unwrap())
        })
    };
    let facts = facts?;
    let mut started = None;
    if let Some(needs) = text.lines().find_map(|l| l.trim().strip_prefix("pel_main_requires ").and_then(|t| t.strip_suffix(" ==>"))).filter(|_| target == crate::exe::Target::Executable) {
        let start = format!(
            "theorem program_start: !(r:num -> num) (h:num -> num). {given} ==> pel_main_requires {needs}\nproof\n  intro; unfold [pel_main_requires_def]\n  {{ {{ arith }} | {{ simp }} | {{ auto 100 [] }} }}\nqed\n"
        );
        let thy = out.join("start.thy");
        crate::pool::write_generated(&thy, start).map_err(|e| e.to_string())?;
        let lib = prover.run("start", &all, &thy, &[], "what main requires").map_err(|_| {
            format!("main.pel: main requires more than the start code gives\n  the start code gives: {gives}\n  hint: check the other conditions in main with an if")
        })?;
        started = Some(lib);
    }
    let program = program.map_err(|e| explain("main", "main.pel", "link", &e, &HashMap::new()))?;
    if let Some(limit) = step_limit {
        let bound = facts.reports.iter().find(|r| r.name == "main").and_then(|r| r.counted.as_deref())
            .ok_or("pel.toml: step_limit requires a successful counted proof for main")?;
        let thy = out.join("step_limit.thy");
        crate::pool::write_generated(&thy, crate::counted::limit_theory(limit, bound)).map_err(|e| e.to_string())?;
        let mut libs = all.clone();
        let mut seen: std::collections::HashSet<_> = libs.iter().map(|p| p.canonicalize().unwrap_or_else(|_| p.clone())).collect();
        for line in read(&out.join("main_steps.uses"))?.lines().filter(|l| !l.is_empty()) {
            let lib = here(&out, line);
            if seen.insert(lib.canonicalize().unwrap_or_else(|_| lib.clone())) {
                libs.push(lib);
            }
        }
        libs.extend([program.clone(), out.join("main_steps.lib")]);
        prover.run("step_limit", &libs, &thy, &[], "the main step limit").map_err(|e| {
            format!("pel.toml: could not prove step_limit = {limit:?} for main\n  calculated bound: {bound}\n{e}")
        })?;
        println!("theorem: program_step_limit in {}", thy.display());
    }
    crate::profile::mark("link");
    let f = public(&main.items)[0];
    let split = match f.params.as_slice() {
        _ if function || region || atomic => crate::exe::Shape::Split,
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..))] => crate::exe::Shape::Split,
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..)), (_, Type::Slice(true, e, _))] if e == "u64" => crate::exe::Shape::Words,
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..)), (_, Type::Slice(true, ..))] => crate::exe::Shape::Arena,
        [(_, Type::Slice(true, ..)), (_, Type::Name(..))] => crate::exe::Shape::Whole,
        _ => {
            return Err(
                "main.pel: main should be fn main(input: &[u8], out: &mut [u8]) -> (r: usize)\n  hint: a third parameter heap: &mut [u8] gives main 1048576 bytes of working memory"
                    .into(),
            )
        }
    };
    let code = std::fs::read(&bin).map_err(|e| e.to_string())?;
    let [target, linux, serve, x86_file] = evidence::paths(root)?;
    println!("proved and linked {} bytes of ARM64 code", code.len());
    for (name, file, _) in &assumed {
        println!("trusted, not proved: {name} ({file}); its contract is an assumption of program_machine_code");
    }
    for (name, file) in &foreign {
        println!("given, not compiled: {name} (code and proof from {file}); it is proved against the same contract");
        if let Some((_, b)) = bounded.iter().find(|(n, _)| n == name) {
            println!("theorem: pel_{name}_within in ./build/{name}_body.thy ({name} returns within this many steps of the machine model: {b})");
        }
    }
    println!("theorem: {entry_claim} in {}", out.join("program.thy").display());
    if windows.is_some() {
        println!("read window: {} in {}", if buffer { "buffer_read_code" } else { "program_read_code" }, out.join("program.thy").display());
    }
    let need = text.split("stack R W r ").nth(1).map(|t| t.chars().take_while(|c| c.is_ascii_digit()).collect::<String>());
    let served = matches!(split, crate::exe::Shape::Split | crate::exe::Shape::Arena);
    let mut result = Program {
        read_window: windows.as_ref().map(|w| w.window("main").external.as_str()),
        code: &code, x86: None, x86_stack: None, shape: split, buffer, stack_arguments: stack_words.is_some(), pair_result: pair.as_ref().map(|entry| entry.description()), events: false, traces: false, serves: false, step_limit,
        trusted: assumed.iter().map(|(n, _, _)| n.clone()).collect(),
        given: foreign.iter().map(|(n, _)| n.clone()).collect(),
    };
    if let Some(entry) = entry {
        let extra = entry.libraries(&lab, extension.ok_or("missing entry model")?);
        let bytes = entry.link(&prover, all, extra, program, need.as_deref().ok_or("missing callback stack bound")?, &code)?;
        result.code = &bytes;
        build.finish(root, facts, result)?;
        println!("wrote {} ({})", target.display(), entry.label);
        println!("theorem: {}_machine_code in {}", entry.name, out.join(format!("{}entry.thy", entry.name)).display());
        return Ok(());
    }
    if let Some(crate::x86::calls::Image { bytes, source, objects, stack }) = portable {
        let machine = lab.extend(&prover, "x86", &["base", "arm", "machine"], crate::x86::MODEL, "the x86-64 machine model")?;
        let thy = out.join("xprogram.thy");
        crate::pool::write_generated(&thy, source).map_err(|e| e.to_string())?;
        let image = out.join("xprogram.bin");
        let extra = proved_bytes("xprogram_machine_code", "xprogram_machine", &image);
        let mut libs = base.clone();
        libs.push(count.clone());
        libs.extend(order.iter().map(|name| faces[name].clone()));
        libs.push(machine.clone());
        if xcalls {
            let mut shared = lab.libs(&["base", "arm", "machine", "decoding", "link", "modular", "calls", "program", "function", "image"]);
            shared.push(count.clone());
            shared.push(machine.clone());
            let model = lab.extend_with(&prover, "xframe", shared, crate::x86::calls::MODEL, "the x86-64 stack and call rules")?;
            libs.push(model.clone());
            if objects.len() != belows.len() {
                return Err("missing x86-64 object".into());
            }
            let proofs = crate::pool::each(objects.len(), |i, _| -> Res<PathBuf> {
                let (obj, below) = (&objects[i], &belows[i]);
                let key = format!("xunit_{}_x64", obj.name);
                let file = out.join(format!("{key}.thy"));
                crate::pool::write_generated(&file, &obj.source).map_err(|e| e.to_string())?;
                let mut imports = base.clone();
                imports.push(count.clone());
                imports.extend(below.iter().map(|&j| &order[j]).filter(|n| **n != obj.name).map(|n| faces[n].clone()));
                imports.extend([faces[&obj.name].clone(), machine.clone(), model.clone()]);
                prover.run(&key, &imports, &file, &[], &format!("the x86-64 body of {}", obj.name))
                    .map_err(|e| format!("{}.pel: cannot prove the x86-64 body against its imports\n{e}", obj.name))
            });
            libs.extend(proofs.into_iter().collect::<Res<Vec<_>>>()?);
        }
        prover.run("xprogram", &libs, &thy, &extra, "the x86-64 machine code")
            .map_err(|e| format!("main.pel: cannot prove the x86-64 function against the same contract\n{e}"))?;
        if std::fs::read(&image).map_err(|e| e.to_string())? != bytes {
            return Err("x86-64 code differs from its proof".into());
        }
        result.x86 = Some(bytes);
        result.x86_stack = stack;
        println!("theorem: xprogram_machine_code in {}", thy.display());
    }
    let mut service_libs = None;
    'serving: {
        if file_target {
            let need = need.ok_or("missing stack bound for the file target")?;
            let mut deps = needs("trace");
            deps.push("trace");
            let file = lab.extend(&prover, "descriptor", &deps, include_str!("../../prover/theories/file.thy"), "the Linux file descriptor protocol")?;
            let mut libs = all.clone();
            libs.extend([program.clone(), trace, file]);
            let decode = crate::lower::DECODE.trim().strip_prefix("apply load_word { ").and_then(|d| d.strip_suffix('}')).ok_or("no decode")?;
            let theory = include_str!("file.thy")
                .replace("@DECODE@", decode.trim_end())
                .replace("@OFF@", &crate::exe::file_buffer(&code).to_string())
                .replace("@NEED@", &need);
            let thy = out.join("traces.thy");
            crate::pool::write_generated(&thy, theory).map_err(|e| e.to_string())?;
            let image = out.join("linux.bin");
            let extra = proved_bytes("program_file", "file_machine", &image);
            let traces = prover.run("traces", &libs, &thy, &extra, "every file and stream operation").map_err(|e| {
                if e.contains("file_ready") {
                    format!("main.pel: the file target gives input.len() <= 1, out.len() == 1 and state.len() == 1048576 on every turn\n{e}")
                } else {
                    explain("main", "main.pel", "link", &e, &HashMap::new())
                }
            })?;
            if std::fs::read(&image).map_err(|e| e.to_string())? != crate::exe::file_code(&code)? {
                return Err("the proved file code is not the code in the Linux file".into());
            }
            libs.push(traces);
            service_libs = Some(libs);
            result.traces = true;
            break 'serving;
        }
        if let (true, true, Some(start), Some(need)) = (served, assumed.is_empty(), started, need) {
            let batch = split == crate::exe::Shape::Split;
            let image = out.join("linux.bin");
            let again = out.join("serve.bin");
            let decode = crate::lower::DECODE.trim().strip_prefix("apply load_word { ").and_then(|d| d.strip_suffix('}')).ok_or("no decode")?;
            let source = match batch {
                true => [include_str!("traces.thy"), include_str!("serves.thy")].concat(),
                false => include_str!("keeps.thy").to_string(),
            };
            let theory = source
                .replace("@DECODE@", decode.trim_end())
                .replace("@OFF@", &crate::exe::linux_buffer(&code, split).to_string())
                .replace("@SOFF@", &crate::exe::serve_buffer(&code, split).to_string())
                .replace("@NEED@", &need);
            let thy = out.join("traces.thy");
            crate::pool::write_generated(&thy, theory).map_err(|e| e.to_string())?;
            let mut libs = all.clone();
            libs.extend([start, program.clone(), trace]);
            if !batch {
                let gives = out.join("gives.thy");
                std::fs::write(&gives, include_str!("gives.thy")).map_err(|e| e.to_string())?;
                match prover.run("gives", &all, &gives, &[], "that main gives back what it requires") {
                    Ok(lib) => libs.push(lib),
                    Err(_) => {
                        println!("no serving program: ensures of main does not give back what main requires of the third slice");
                        break 'serving;
                    }
                }
            }
            let mut extra = proved_bytes("program_serves", "served_machine", &again);
            if batch {
                extra.extend(proved_bytes("program_traces", "linux_machine", &image));
            }
            let traces = prover
                .run("traces", &libs, &thy, &extra, "the start code and every system call")
                .map_err(|e| explain("main", "main.pel", "link", &e, &HashMap::new()))?;
            libs.push(traces);
            service_libs = Some(libs);
            if batch && std::fs::read(&image).map_err(|e| e.to_string())? != crate::exe::linux_code(&code, split)? {
                return Err("the proved start code is not the start code in the Linux file".into());
            }
            if std::fs::read(&again).map_err(|e| e.to_string())? != crate::exe::serve_code(&code, split)? {
                return Err("the proved serving code is not the code in the serving file".into());
            }
            result.traces = batch;
            result.serves = true;
        }
    }
    if let Some(text) = law {
        let libs = if function {
            all.push(program);
            all
        } else {
            service_libs.ok_or("main.law requires a function or a proved Linux service or file target")?
        };
        let thy = out.join("law.thy");
        crate::pool::write_generated(&thy, text).map_err(|e| e.to_string())?;
        prover.run("law", &libs, &thy, &[], "the public law").map_err(|e| format!("main.law: {e}"))?;
        println!("theorem: pel_public_law in {}", thy.display());
    }
    let (batch, serves) = (result.traces, result.serves);
    build.finish(root, facts, result)?;
    if function {
        println!("wrote {} (ARM64 function)", target.display());
        if x86 {
            println!("wrote {} (x86-64 function)", x86_file.display());
        }
        return Ok(());
    }
    if file_target {
        println!("wrote {} (Linux arm64, stdin 0, stdout 1, file 3)", linux.display());
        println!("theorem: program_file in {} (from the first instruction)", out.join("traces.thy").display());
        return Ok(());
    }
    println!("wrote {} (macOS arm64) and {} (Linux arm64)", target.display(), linux.display());
    if serves {
        let thy = out.join("traces.thy");
        if batch {
            println!("theorem: program_traces in {} (Linux arm64, from the first instruction)", thy.display());
        }
        let kind = if batch { "one answer for each read" } else { "one answer for each read, the third slice kept between them" };
        println!("wrote {} (Linux arm64, {kind}, until the input ends)", serve.display());
        println!("theorem: program_serves in {} (Linux arm64, from the first instruction)", thy.display());
    }
    Ok(())
}

struct Tried {
    way: &'static str,
    secs: f64,
    said: String,
    left: String,
    closed: String,
    shown: Option<String>,
}

fn logic_one(exe: &Path, out: &Path, uses: &[PathBuf], defs: &str, o: &crate::oblige::Obligation, slot: usize) -> Res<Tried> {
    let head = o.statement.split_once(".\n").map_or("", |p| p.0);
    let ones = "intro1; ".repeat(head.matches(':').count());
    let mut tries: Vec<(&'static str, String)> = vec![];
    match &o.lemma {
        Some(l) if l.starts_with('=') => tries.push(("open", format!("intro; {{ simp [spec_{n}_def] }} | {{ unfold [spec_{n}_def]; close }}", n = &l[1..]))),
        Some(l) => {
            tries.push(("lemma", format!("intro; apply lemma_{l}{} >> {{ assumption | same | close }}", o.given)));
            if !o.given.is_empty() && o.statement.contains("sq_of") {
                tries.push(("lemma", format!("intro; use lemma_{l}{}; seq_at; close", o.given)));
            }
        }
        None => {}
    }
    tries.push(("close", "intro; close".to_string()));
    let real = o.statement.clone();
    let empty = real.rsplit_once("\n  ==> ").map(|p| format!("{}\n  ==> F", p.0)).unwrap_or_default();
    tries.insert(0, ("vacuous", "intro; close".to_string()));
    if let Some(script) = &o.script {
        tries.insert(1, ("steps", format!("{ones}{script}")));
    }
    let roles: String = (0..o.facts.max(1)).map(|i| format!("intro_open f{i}; ")).collect();
    tries.push(("each", format!("{ones}{roles}each f; intro; close")));
    let library = crate::poly::library_terms(&o.statement);
    if !library.is_empty() {
        tries.push(("auto", "intro; { simp [UPDATE_def]; auto 300 [] } | { auto 300 [] }".to_string()));
        let keep: String = (1..=real.matches("==>").count()).map(|i| format!("once {{ simp_keep h{i} [UPDATE_def] }}; ")).collect();
        tries.push(("show", format!("intro; {keep}once {{ simp [UPDATE_def] }}; fail")));
    }
    if !defs.is_empty() {
        if std::env::var("PEL_LOGIC_OPEN").is_ok() {
            tries.push(("open", format!("intro; unfold [{defs}]; close")));
            tries.push(("open-each", format!("{ones}{roles}unfold [{defs}]; each f; intro; close")));
        }
    }
    let (mut way, mut secs, mut said) = ("fails", 0.0, String::new());
    let mut left = String::new();
    let mut closed = String::new();
    let mut shown = None;
    for (kind, proof) in &tries {
        let thy = out.join(format!("{}.thy", o.name));
        let claim = if *kind == "vacuous" { &empty } else { &real };
        crate::pool::write_generated(&thy, format!("theorem {}: {claim}\nproof {proof} qed\n", o.name)).map_err(|e| e.to_string())?;
        let mut cmd = Command::new(exe);
        for x in uses {
            cmd.arg("--use").arg(x);
        }
        cmd.arg("--save").arg(out.join(format!("ob{slot}.lib"))).arg(&thy).arg("--export").arg(out.join(format!("ob{slot}.holproof")));
        cmd.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::piped());
        let start = std::time::Instant::now();
        let mut child = cmd.spawn().map_err(|e| e.to_string())?;
        let status = loop {
            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                break Some(status);
            }
            let rss = crate::pool::resident_kib(child.id()).unwrap_or(0);
            if start.elapsed().as_secs() >= 20 || rss > 1_500_000.min(3_600_000 / crate::pool::jobs() as u64) {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        let mut err = String::new();
        if let Some(mut pipe) = child.stderr.take() {
            use std::io::Read;
            let _ = pipe.read_to_string(&mut err);
        }
        secs += start.elapsed().as_secs_f64();
        if status.is_some_and(|s| s.success()) {
            way = kind;
            let proof = if *kind == "vacuous" { "intro; close" } else { proof.as_str() };
            shown = Some(format!("theorem {}: {real}\nproof {proof} qed\n\n", o.name));
            break;
        }
        if *kind == "show" {
            let lines: Vec<&str> = err.lines().map(str::trim).collect();
            let goal = lines.iter().find_map(|l| l.strip_prefix("|- ")).unwrap_or("?");
            let hyps: Vec<&str> = lines.iter().filter(|l| l.starts_with('h') && l.contains(": ") && !crate::poly::library_terms(l).is_empty()).copied().take(6).collect();
            left = format!("{goal}{}", if hyps.is_empty() { String::new() } else { format!(" (from {})", hyps.join("; ")) });
            continue;
        }
        if ["steps", "lemma"].contains(kind) || (*kind == "close" && said.is_empty()) {
            said = err.lines().next().unwrap_or("timeout").chars().take(300).collect();
        }
        if *kind != "vacuous" && (closed.is_empty() || *kind == "close") {
            closed = err.lines().next().unwrap_or("timeout").to_string();
        }
    }
    Ok(Tried { way, secs, said, left, closed, shown })
}

fn logic(prover: &Prover, dir: &str, units: &[Unit], order: &[String], faces: &HashMap<String, PathBuf>, base: &[PathBuf], defs: &str, written: &HashMap<String, Vec<syntax::Steps>>, path: &str) -> Res<HashMap<String, PathBuf>> {
    use std::io::Write;
    let mut log = std::fs::OpenOptions::new().create(true).append(true).open(path).map_err(|e| format!("{path}: {e}"))?;
    let mut uses: Vec<PathBuf> = base.to_vec();
    uses.extend(order.iter().filter_map(|n| faces.get(n).cloned()));
    let fns: Vec<&FnDef> = units.iter().flat_map(|x| public(&x.face)).collect();
    record_uses(&prover.out, "ob", &uses)?;
    let whole = std::fs::canonicalize(dir).unwrap_or_else(|_| PathBuf::from(dir));
    let project = whole.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_string();
    let mut kept = String::new();
    let mut linked = HashMap::new();
    for u in units {
        if ONLY.with(|o| o.borrow().as_ref().is_some_and(|n| *n != u.name)) {
            continue;
        }
        let mut mine = String::new();
        let mut own = public(&u.items)[0].clone();
        if let Some(face) = public(&u.face).into_iter().find(|d| d.name == own.name && d.params == own.params) {
            own.requires = face.requires.clone();
            own.ensures = face.ensures.clone();
            own.result = face.result.clone();
        }
        let f = &own;
        let steps = written.get(&u.name).map(|v| v.as_slice()).unwrap_or_default();
        let opened = crate::lower::set_open(&u.items);
        let found = crate::oblige::obligations(f, &fns, steps);
        drop(opened);
        let list = match found {
            Ok(list) => list,
            Err(e) => {
                let _ = writeln!(log, "{project}\t{}\t0\tskipped\t0\t0\t{e}", u.name);
                continue;
            }
        };
        let mut rows: Vec<String> = vec![];
        if !list.is_empty() && std::env::var_os("PEL_NO_SEARCH").is_some() {
            return Err("checking individual source obligations requires proof search and PEL_NO_SEARCH is set".into());
        }
        let tried = crate::pool::each(list.len(), |i, slot| logic_one(&prover.exe, &prover.out, &uses, defs, &list[i], slot));
        for slot in 0..crate::pool::jobs() {
            for kind in ["lib", "holproof", "holproof.part"] {
                let _ = std::fs::remove_file(prover.out.join(format!("ob{slot}.{kind}")));
            }
        }
        for (o, t) in list.iter().zip(tried) {
            let Tried { way, secs, mut said, left, closed, shown } = t?;
            if let Some(text) = shown {
                kept += &text;
                mine += &text;
                crate::oblige::proved(&own.name, &o.name);
            }
            let library = crate::poly::library_terms(&o.statement);
            if way != "fails" {
                said.clear();
            } else if !o.skipped.is_empty() {
                said += &format!(" | a step was left out: {}", o.skipped.join("; "));
            }
            let odd = unknowns(&o.statement);
            if way == "fails" && library.is_empty() && !odd.is_empty() && said.contains("false when") {
                said += &format!(" | the goal uses {}; close takes them as unknown values, so this \"false when\" may not be a real counterexample", odd.join(", "));
            }
            if way == "fails" && !library.is_empty() {
                said += &format!(" | the goal uses {} from the library (prover/theories/specs.thy); close does not look inside them, so a \"false when\" may not be a real counterexample; auto with their [simp] rules, extensionality and case splits failed too; left after simp: {left}; state the missing step as an assert or a proof fn and call it", library.join(", "));
            }
            let _ = writeln!(log, "{project}\t{}\t{}\t{way}\t{secs:.2}\t{}\t{}\t{said}", u.name, o.line, o.facts, o.what);
            rows.push(row(&u.name, rows.len(), o, way, secs, &closed));
        }
        let _ = std::fs::write(prover.out.join(format!("{}.obligations.json", u.name)), format!("[\n{}\n]\n", rows.join(",\n")));
        if std::env::var("PEL_LINK").is_ok() && !mine.is_empty() {
            let thy = prover.out.join(format!("{}_ob.thy", u.name));
            crate::pool::write_generated(&thy, mine).map_err(|e| e.to_string())?;
            let mut below: Vec<String> = vec![];
            let mut todo: Vec<String> = u.calls.clone();
            while let Some(c) = todo.pop() {
                if !below.contains(&c) {
                    if let Some(x) = units.iter().find(|x| x.name == c) {
                        todo.extend(x.calls.iter().cloned());
                    }
                    below.push(c);
                }
            }
            let mut own: Vec<PathBuf> = base.to_vec();
            own.extend(order.iter().filter(|n| below.contains(n) && **n != u.name).filter_map(|n| faces.get(n).cloned()));
            own.extend(faces.get(&u.name).cloned());
            if let Ok(lib) = prover.run(&format!("{}_ob", u.name), &own, &thy, &[], &format!("the obligations of {}", u.name)) {
                linked.insert(u.name.clone(), lib);
            }
        }
    }
    std::fs::write(prover.out.join("obligations.thy"), kept).map_err(|e| e.to_string())?;
    Ok(linked)
}

pub(crate) fn here(out: &Path, line: &str) -> PathBuf {
    let p = PathBuf::from(line);
    let built = p.parent().and_then(|d| d.file_name()).is_some_and(|n| n == "build");
    match p.file_name().map(|n| out.join(n)) {
        Some(q) if built && q.exists() => q,
        _ => p,
    }
}

fn freedom(root: &Path, prover: &Prover, units: &[Unit], jobs: &[(String, String, HashMap<usize, String>, Vec<PathBuf>, PathBuf, Option<Fallback>)], bodies: &HashMap<String, PathBuf>, vocab: &[Item]) -> Res<Facts> {
    let mut list = vec![];
    let mut uses: HashMap<String, Vec<PathBuf>> = HashMap::new();
    for (name, _, _, deps, thy, _) in jobs {
        let Some(u) = units.iter().find(|u| u.name == *name) else { continue };
        let shaped = prover.out.join(format!("{name}_shape.lib"));
        let mut all: Vec<PathBuf> = vec![];
        if shaped.exists() {
            all.extend(std::fs::read_to_string(prover.out.join(format!("{name}_shape.uses"))).unwrap_or_default().lines().filter(|l| !l.is_empty()).map(|l| here(&prover.out, l)));
            all.push(shaped);
        }
        all.extend(deps.iter().cloned());
        all.extend(bodies.get(name).cloned());
        let mut deps: Vec<PathBuf> = vec![];
        let mut seen = std::collections::HashSet::new();
        for d in all {
            let c = crate::pool::canonical(&d).unwrap_or_else(|_| d.clone());
            if seen.insert(c) {
                deps.push(d);
            }
        }
        uses.insert(name.clone(), deps.clone());
        let face = read(&prover.out.join(format!("{name}_face.thy")))?;
        let f = checked_contract(u);
        list.push(crate::freedom::Job {
            name: name.clone(),
            file: u.contract.clone(),
            kind: match (u.trusted, u.given.is_some()) {
                (true, _) => "trust fn",
                (_, true) => "given fn",
                _ => "compiled fn",
            },
            relations: crate::freedom::relations(&f, &[vocab, &u.face, &u.items]),
            registers: name == "main" && matches!(crate::exe::target(root)?, crate::exe::Target::Function)
                && crate::syntax::descriptor::tag(&f.params).is_empty(),
            f,
            reqdefs: crate::sepgen::contract_specs(&[vocab, &u.face, &u.items], &face, name),
            face,
            shape: std::fs::read_to_string(prover.out.join(format!("{name}_shape.thy"))).unwrap_or_default(),
            body: read(thy)?,
            calls: u.calls.clone(),
            looped: u.again || !u.cycle.is_empty() || u.back.is_some(),
            deps,
            code: std::fs::read_to_string(prover.out.join(format!("{name}_code.thy"))).unwrap_or_default(),
        });
    }
    let start = std::time::Instant::now();
    let reports = crate::freedom::run(&prover.exe, &prover.out, &list)?;
    print!("{}", crate::freedom::table(&reports));
    println!("  freedom: {} function(s), {:.1} s, build/NAME.freedom.json", reports.len(), start.elapsed().as_secs_f64());
    let generated = units.iter().find(|u| u.generated).map(|u| &u.name);
    let declared = reports.iter().filter(|r| Some(&r.name) != generated);
    let pins = crate::freedom::pin(root, &prover.exe, &prover.out, declared, &uses)?;
    let missing: Vec<&String> = reports.iter().flat_map(|r| r.missing.iter()).collect();
    match crate::freedom::exact_mode(root)? {
        Some(why) => println!("  loose mode: {} place(s) left open by the contracts ({why})", missing.len()),
        None if !missing.is_empty() => {
            return Err(format!(
                "exact mode: uniqueness unproved for {} place(s)\n  {}\nexact mode is the default. A project can opt out with exact = false in pel.toml",
                missing.len(),
                missing.iter().map(|m| m.as_str()).collect::<Vec<_>>().join("\n  ")
            ))
        }
        None => println!("  exact mode: every result and every written byte is fixed or marked free"),
    }
    Ok(Facts { reports, pins })
}

pub(crate) fn arguments(text: &str, name: &str) -> Option<Vec<(String, String)>> {
    let line = text.lines().find(|l| l.starts_with(&format!("define {name} ")))?;
    let rest = line.strip_prefix(&format!("define {name} "))?.trim_end().strip_suffix('=')?;
    let mut out = vec![];
    let (mut depth, mut start) = (0, 0);
    for (i, c) in rest.char_indices() {
        match c {
            '(' => {
                if depth == 0 {
                    start = i + 1;
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    let (n, ty) = rest[start..i].split_once(':')?;
                    out.push((n.trim().to_string(), ty.trim().to_string()));
                }
            }
            _ => {}
        }
    }
    Some(out)
}

fn unique(prover: &Prover, name: &str, face: &str, result: Option<&str>, uses: &[PathBuf]) -> Vec<String> {
    let Some(ens) = arguments(face, &format!("pel_{name}_ensures")) else { return vec![] };
    let req = arguments(face, &format!("pel_{name}_requires"));
    let is_out = |n: &str| n.starts_with("t_") || Some(n) == result;
    let ins: Vec<&(String, String)> = ens.iter().filter(|a| !is_out(&a.0)).collect();
    let outs: Vec<&(String, String)> = ens.iter().filter(|a| is_out(&a.0)).collect();
    let mut report = vec![];
    let mut list: Vec<(&(String, String), bool)> = outs.iter().map(|o| (*o, false)).collect();
    if let Some(r) = result.filter(|r| outs.iter().any(|o| o.0 == *r && o.1 != "seq")) {
        let _ = r;
        list.extend(outs.iter().filter(|o| o.1 == "seq").map(|o| (*o, true)));
    }
    for (o, short) in &list {
        let mut binders: Vec<String> = ins.iter().map(|(n, t)| format!("({n}:{t})")).collect();
        for side in ["a", "b"] {
            binders.extend(outs.iter().map(|(n, t)| format!("({n}_{side}:{t})")));
        }
        let call = |side: &str| -> String {
            let args: Vec<String> = ens.iter().map(|(n, _)| if is_out(n) { format!("{n}_{side}") } else { n.clone() }).collect();
            format!("pel_{name}_ensures {}", args.join(" "))
        };
        let (what, goal) = match o.1 == "seq" {
            false => (format!("the result of {name}"), format!("{n}_a = {n}_b", n = o.0)),
            true => {
                let x = o.0.trim_start_matches("t_");
                if !ins.iter().any(|a| a.0 == format!("s_{x}")) {
                    continue;
                }
                match (short, result) {
                    (true, Some(r)) => (format!("what {name} leaves in {x} below its result"), format!("(!i. i < {r}_a ==> sq_at {n}_a i = sq_at {n}_b i)", n = o.0)),
                    _ => (format!("what {name} leaves in all of {x}"), format!("(!i. i < sq_len s_{x} ==> sq_at {n}_a i = sq_at {n}_b i)", n = o.0)),
                }
            }
        };
        let mut hyps = vec![];
        let mut defs = vec![format!("pel_{name}_ensures_def")];
        if let Some(req) = &req {
            let args: Vec<String> = req.iter().map(|a| a.0.clone()).collect();
            hyps.push(format!("pel_{name}_requires {}", args.join(" ")));
            defs.push(format!("pel_{name}_requires_def"));
        }
        hyps.push(call("a"));
        hyps.push(call("b"));
        let claim = format!("!{}.\n  {} ==>\n  {goal}", binders.join(" "), hyps.join(" ==>\n  "));
        let ones = "intro1; ".repeat(binders.len());
        let roles: String = (0..hyps.len()).map(|i| format!("intro_open f{i}; ")).collect();
        let tries = [
            format!("unfold [{}]; intro; close", defs.join(", ")),
            format!("unfold [{}]; {ones}{roles}each f; intro; close", defs.join(", ")),
        ];
        let thy = prover.out.join(format!("{name}_unique.thy"));
        let (mut ok, mut said) = (false, String::new());
        for proof in &tries {
            if crate::pool::write_generated(&thy, format!("theorem {name}_unique: {claim}\nproof {proof} qed\n")).is_err() {
                break;
            }
            let mut cmd = Command::new(&prover.exe);
            for x in uses {
                cmd.arg("--use").arg(x);
            }
            cmd.arg("--save").arg(prover.out.join("unique.lib")).arg(&thy).arg("--export").arg(prover.out.join("unique.holproof"));
            cmd.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::piped());
            let Ok(mut child) = cmd.spawn() else { break };
            let start = std::time::Instant::now();
            let done = loop {
                match child.try_wait() {
                    Ok(Some(status)) => break Some(status),
                    Ok(None) if start.elapsed().as_secs() >= 30 => {
                        let _ = child.kill();
                        let _ = child.wait();
                        break None;
                    }
                    Ok(None) => std::thread::sleep(std::time::Duration::from_millis(20)),
                    Err(_) => break None,
                }
            };
            let mut err = String::new();
            if let Some(mut pipe) = child.stderr.take() {
                use std::io::Read;
                let _ = pipe.read_to_string(&mut err);
            }
            if done.is_some_and(|s| s.success()) {
                ok = true;
                break;
            }
            if said.is_empty() || err.contains("false when") {
                said = err.lines().next().unwrap_or("out of time").rsplit(": ").next().unwrap_or("").chars().take(300).collect();
            }
        }
        report.push(match ok {
            true => format!("{what}: the contract allows one value only"),
            false => format!("{what}: not shown to be one value ({said})"),
        });
    }
    let _ = std::fs::remove_file(prover.out.join("unique.holproof"));
    let _ = std::fs::remove_file(prover.out.join("unique.lib"));
    report
}

fn bound(face: &str, name: &str, e: &Expr) -> Res<String> {
    let names = arguments(face, &format!("pel_{name}_call")).ok_or("the contract has no call form to read the bound against")?;
    let head = format!("pel_{name}_call ");
    let at = face.match_indices(&head).map(|(i, _)| i).find(|i| !face[..*i].ends_with("define ")).ok_or("the contract does not say where the values lie")?;
    let rest = &face[at + head.len()..];
    let mut given: Vec<String> = vec![];
    let (mut depth, mut start) = (0usize, None);
    for (i, c) in rest.char_indices() {
        if given.len() + 1 >= names.len() {
            break;
        }
        match c {
            '(' => {
                if depth == 0 && start.is_none() {
                    start = Some(i);
                }
                depth += 1;
            }
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    if let Some(a) = start.take() {
                        given.push(rest[a..=i].to_string());
                    }
                }
            }
            c if c.is_whitespace() && depth == 0 => {
                if let Some(a) = start.take() {
                    given.push(rest[a..i].to_string());
                }
            }
            _ if depth == 0 && start.is_none() => start = Some(i),
            _ => {}
        }
    }
    let place = |key: &str| -> Res<String> {
        if let Some(x) = key.strip_prefix("len_") {
            let head = format!("sq_len s_{x} = r ");
            let n: String = face.split(&head).nth(1).map(|t| t.chars().take_while(|c| c.is_ascii_digit()).collect()).unwrap_or_default();
            return match n.is_empty() {
                false => Ok(format!("(r {n})")),
                true => Err(format!("the bound may speak only of numbers and lengths that come in registers ({key} does not)")),
            };
        }
        let i = names.iter().position(|n| n.0 == key).ok_or(format!("the bound speaks of something that is not a parameter ({key})"))?;
        let text = given.get(i).ok_or("the contract does not say where the values lie")?;
        let inner = text.trim_start_matches('(').trim_end_matches(')');
        match inner.strip_prefix("r ").is_some_and(|n| n.chars().all(|c| c.is_ascii_digit())) {
            true => Ok(format!("({inner})")),
            false => Err(format!("the bound may speak only of numbers and lengths that come in registers ({key} does not)")),
        }
    };
    fn test(e: &Expr, place: &dyn Fn(&str) -> Res<String>) -> Res<String> {
        match &e.kind {
            ExprKind::Bin(op @ ("<" | "<="), a, b) => Ok(format!("({} {op} {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::Bin("==", a, b) => Ok(format!("({} = {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::Bin(">", a, b) => Ok(format!("({} < {})", lower(b, place)?, lower(a, place)?)),
            ExprKind::Bin(">=", a, b) => Ok(format!("({} <= {})", lower(b, place)?, lower(a, place)?)),
            ExprKind::Bin("&&", a, b) => Ok(format!("({} /\\ {})", test(a, place)?, test(b, place)?)),
            ExprKind::Bin("||", a, b) => Ok(format!("({} \\/ {})", test(a, place)?, test(b, place)?)),
            ExprKind::Not(a) => Ok(format!("(~{})", test(a, place)?)),
            _ => Err("a test in the bound may compare with < <= > >= == and join with && || !".into()),
        }
    }
    fn lower(e: &Expr, place: &dyn Fn(&str) -> Res<String>) -> Res<String> {
        match &e.kind {
            ExprKind::Num(n) if *n >= 0 => Ok(n.to_string()),
            ExprKind::Var(x) => place(&format!("v_{x}")),
            ExprKind::Len(s) => match &s.kind {
                ExprKind::Var(x) => place(&format!("len_{x}")),
                _ => Err("the bound may take the length of a parameter only".into()),
            },
            ExprKind::Bin(op @ ("+" | "*"), a, b) => Ok(format!("({} {op} {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::Bin("/", a, b) => Ok(format!("(DIV {} {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::Bin("%", a, b) => Ok(format!("(MOD {} {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::Bin("-", a, b) => Ok(format!("(DIFF {} {})", lower(a, place)?, lower(b, place)?)),
            ExprKind::If(c, a, b) => Ok(format!("(if {} then {} else {})", test(c, place)?, lower(a, place)?, lower(b, place)?)),
            _ => Err("the bound may use numbers, parameters, lengths, + - * / % and if only".into()),
        }
    }
    lower(e, &place)
}

pub(crate) fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            c if (c as u32) < 32 => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}

fn row(function: &str, index: usize, o: &crate::oblige::Obligation, way: &str, secs: f64, closed: &str) -> String {
    let link = crate::oblige::link(function).unwrap_or_default();
    let used = link.used.get(index).cloned().unwrap_or_default();
    let live = link.lives.get(index).cloned().unwrap_or_default();
    let mut binders = vec![];
    for (i, (name, origin)) in link.binders.iter().enumerate().take(o.binders) {
        if !used.get(i).copied().unwrap_or(true) {
            continue;
        }
        let from = match origin {
            crate::oblige::Origin::Number(x) => format!("value of {x}"),
            crate::oblige::Origin::Length(x) => format!("length of {x}"),
            crate::oblige::Origin::View(x) => format!("view of {x}"),
            crate::oblige::Origin::Head(l, x) => format!("{x} at the head of the loop at line {l}"),
            crate::oblige::Origin::Other => "other".to_string(),
        };
        let now = live.iter().find(|(v, _)| v == name).map_or("null".to_string(), |(_, x)| quoted(x));
        binders.push(format!(
            "{{\"name\": {}, \"type\": {}, \"origin\": {}, \"source\": {now}}}",
            quoted(name),
            quoted(link.types.get(i).map_or("", |t| t.as_str())),
            quoted(&from)
        ));
    }
    let hyps: Vec<String> = o
        .hyps
        .iter()
        .map(|(labels, text)| {
            let labels: Vec<String> = labels.iter().map(|l| quoted(l)).collect();
            format!("{{\"labels\": [{}], \"text\": {}}}", labels.join(", "), quoted(text))
        })
        .collect();
    let (status, detail) = match way {
        "fails" => match closed {
            c if c.contains("false when ") => ("false", c.split_once("false when ").map_or("", |p| p.1)),
            c if c.contains("outside") => ("outside", c.split_once("outside").map_or("", |p| p.1.trim_start_matches([':', ' ']))),
            c if c.contains("not settled") => ("not_settled", ""),
            c if c.is_empty() || c == "timeout" => ("timeout", ""),
            c => ("error", c),
        },
        _ => ("proved", ""),
    };
    let mut more = String::new();
    if status == "false" {
        let pairs: Vec<String> = detail
            .split(", ")
            .filter_map(|p| p.rsplit_once(" = "))
            .map(|(a, b)| format!("{}: {}", quoted(a.trim()), quoted(b.trim())))
            .collect();
        more += &format!(",\n   \"model\": {{{}}}", pairs.join(", "));
    } else if !detail.is_empty() {
        more += &format!(",\n   \"detail\": {}", quoted(&detail.chars().take(600).collect::<String>()));
    }
    if !o.skipped.is_empty() {
        let list: Vec<String> = o.skipped.iter().map(|x| quoted(x)).collect();
        more += &format!(",\n   \"steps_left_out\": [{}]", list.join(", "));
    }
    let trail: Vec<String> = o.trail.iter().map(|l| l.to_string()).collect();
    format!(
        "  {{\"name\": {}, \"function\": {}, \"line\": {}, \"kind\": {}, \"path\": [{}],\n   \"binders\": [{}],\n   \"hyps\": [{}],\n   \"goal\": {},\n   \"status\": {}, \"way\": {}, \"seconds\": {secs:.2}{more}}}",
        quoted(&o.name),
        quoted(function),
        o.line,
        quoted(&o.what),
        trail.join(", "),
        binders.join(", "),
        hyps.join(",\n     "),
        quoted(&o.goal),
        quoted(status),
        quoted(way)
    )
}

fn instructions(list: &str) -> Res<Vec<String>> {
    fn arg(s: &str) -> Res<(String, &str)> {
        let s = s.trim_start();
        if !s.starts_with('(') {
            let end = s.find(|c: char| c.is_whitespace() || c == ')').unwrap_or(s.len());
            return Ok((s[..end].to_string(), &s[end..]));
        }
        let mut depth = 0;
        for (i, c) in s.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok((s[1..i].trim().to_string(), &s[i + 1..]));
                    }
                }
                _ => {}
            }
        }
        Err("unbalanced parentheses in the list of instructions".into())
    }
    let mut out = vec![];
    let mut rest = list.trim().to_string();
    loop {
        let t = rest.trim().to_string();
        let t = t.strip_prefix('(').and_then(|x| x.strip_suffix(')')).map(|x| x.trim().to_string()).filter(|_| arg(&t).is_ok_and(|(_, r)| r.trim().is_empty())).unwrap_or(t);
        if t == "Nil" {
            return Ok(out);
        }
        let Some(after) = t.strip_prefix("Cons") else { return Err(format!("the list of instructions should be Cons (I1) (Cons ... Nil), not {t}")) };
        let (head, more) = arg(after)?;
        let (tail, end) = arg(more)?;
        if !end.trim().is_empty() {
            return Err(format!("unexpected {} after the list of instructions", end.trim()));
        }
        out.push(head);
        rest = tail;
    }
}

fn nested_event(body: &[Stmt], ev: &[String]) -> Option<String> {
    fn called(s: &Stmt, ev: &[String]) -> Option<String> {
        let text = format!("{:?}", s.kind);
        ev.iter().find(|c| text.contains(&format!("Call(\"{c}\"")) || text.contains(&format!("Call({c:?}"))).cloned()
    }
    for s in body {
        match &s.kind {
            StmtKind::If(c, a, b) => {
                let test = Stmt { kind: StmtKind::Assert(c.clone()), line: s.line };
                if let Some(c) = called(&test, ev).or_else(|| nested_event(a, ev)).or_else(|| nested_event(b, ev)) {
                    return Some(c);
                }
            }
            StmtKind::While(c, _, _, b) => {
                let test = Stmt { kind: StmtKind::Assert(c.clone()), line: s.line };
                if let Some(c) = called(&test, ev).or_else(|| nested_event(b, ev)) {
                    return Some(c);
                }
            }
            _ => {}
        }
    }
    None
}

fn clause_lines(e: &Expr) -> Vec<u32> {
    match &e.kind {
        ExprKind::Bin("&&", a, b) => clause_lines(a).into_iter().chain(clause_lines(b)).collect(),
        _ => vec![e.line],
    }
}

fn strip_event(item: &Item) -> Item {
    let mut item = item.clone();
    if let Item::Fn(f) = &mut item {
        if f.reads.take().is_some() {
            let views: Vec<String> = f.views.iter().map(|v| v.0.clone()).collect();
            let named = |e: &Expr| !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Var(v) if views.iter().any(|n| n == v.split('.').next().unwrap_or(v))));
            f.ensures.retain(|e| !crate::observation::mentions(e) && !crate::observation::asks_open(e) && !named(e));
        }
    }
    item
}

#[allow(clippy::too_many_arguments)]
fn events(prover: &Prover, root: &Path, out: &Path, mixed: &[String], mut all: Vec<PathBuf>, text: &str, foreign: &[(String, String)], build: evidence::Build, facts: Facts, observation: crate::observation::Observation, lab: &Model) -> Res<()> {
    let decode = crate::lower::DECODE.trim().strip_prefix("apply load_word { ").and_then(|d| d.strip_suffix('}')).ok_or("no decode")?.trim_end();
    let open = text.contains("meets2x tlog (sys_conv lo hi m0) ");
    let need = text.split(if open { "meets2x tlog (sys_conv lo hi m0) " } else { "meets2 tlog (sys_conv lo hi m0) " }).nth(1).map(|t| t.chars().take_while(|c| c.is_ascii_digit()).collect::<String>()).ok_or("no depth")?;
    let thy = out.join("program.thy");
    crate::pool::write_generated(&thy, text).map_err(|e| e.to_string())?;
    let bin = out.join("program.bin");
    let extra = proved_bytes("program_contract", "program_machine", &bin);
    let program = prover.run("program", &all, &thy, &extra, "the linked machine code").map_err(|e| format!("main.pel: {e}"))?;
    let command = build.target == crate::exe::Target::Command;
    let (split, template) = if command || build.target == crate::exe::Target::Stream {
        let mut deps = needs("evtrace");
        deps.push("evtrace");
        let stream = lab.extend(prover, "stream", &deps, include_str!("../../prover/theories/stream.thy"), "the streaming entry and output protocol")?;
        all.push(stream.clone());
        if command {
            let mut uses = lab.libs(&deps);
            uses.push(stream);
            let argv = lab.extend_with(prover, "command", uses, include_str!("../../prover/theories/argv.thy"), "the argument entry protocol")?;
            all.push(argv);
            (crate::exe::Shape::Command, include_str!("commandtraces.thy"))
        } else {
            (crate::exe::Shape::Stream, include_str!("streamtraces.thy"))
        }
    } else {
        (crate::exe::Shape::Split, include_str!("evtraces.thy"))
    };
    let code = std::fs::read(&bin).map_err(|e| e.to_string())?;
    let [_, linux, _, _] = evidence::paths(root)?;
    println!("proved and linked {} bytes of ARM64 code", code.len());
    for (name, file) in foreign {
        println!("given, not compiled: {name} (code and proof from {file}); it is proved against the same contract");
    }
    if !mixed.is_empty() {
        println!("compiled, with events: {} (each proved once against meets2, its callees' accepted theorems as premises)", mixed.join(", "));
    }
    println!("theorem: program_contract in {}", thy.display());
    let image = out.join("linux.bin");
    let template = match open {
        true => template.replace("stream_env R W", "stream_envx R W").replace("apply stream_link ", "apply stream_linkx ").replace("apply stream_traces ", "apply stream_tracesx ").replace("apply argv_traces ", "apply argv_tracesx ").replace("{ apply program_contract >> {", "{ intro; apply program_contract >> {"),
        false => template.to_string(),
    };
    let theory = template
        .replace("@READ@", &observation.args("e", if matches!(build.target, crate::exe::Target::Stream | crate::exe::Target::Command) { "Enil" } else { "t0" }))
        .replace("@CALL@", observation.contract(false))
        .replace("@BOUND@", observation.bound())
        .replace("@DECODE@", decode).replace("@OFFA@", &(crate::exe::linux_buffer(&code, split).wrapping_sub(8)).to_string()).replace("@OFFS@", &(crate::exe::linux_buffer(&code, split).wrapping_sub(100)).to_string()).replace("@ARGS@", &(crate::exe::linux_buffer(&code, split) + 1048576).to_string()).replace("@OFF@", &crate::exe::linux_buffer(&code, split).to_string()).replace("@NEED@", &need.to_string());
    let thy = out.join("traces.thy");
    crate::pool::write_generated(&thy, theory).map_err(|e| e.to_string())?;
    all.push(program);
    let mut extra = proved_bytes("program_traces", "linux_machine", &image);
    if command {
        extra.splice(..0, ["--require".into(), "program_status".into()]);
    }
    prover.run("traces", &all, &thy, &extra, "the start code and every system call").map_err(|e| format!("main.pel: {e}"))?;
    if std::fs::read(&image).map_err(|e| e.to_string())? != crate::exe::linux_code(&code, split)? {
        return Err("the proved start code is not the start code in the Linux file".into());
    }
    build.finish(root, facts, Program {
        read_window: None,
        code: &code, x86: None, x86_stack: None, shape: split, buffer: false, stack_arguments: false, pair_result: None, events: true, traces: true, serves: false, step_limit: None,
        trusted: vec![], given: foreign.iter().map(|(n, _)| n.clone()).collect(),
    })?;
    println!("wrote {} (Linux arm64; no macOS file: the code makes Linux system calls)", linux.display());
    println!("theorem: program_traces in {} (Linux arm64, from the first instruction; main's reads as its contract allows)", thy.display());
    Ok(())
}

fn contracts(sources: &HashMap<String, (String, String)>) -> Vec<FnDef> {
    let mut out: Vec<FnDef> = vec![];
    let mut keys: Vec<&String> = sources.keys().filter(|k| k.ends_with(".pel")).collect();
    keys.sort();
    for key in keys {
        let face = sources.get(&format!("{key}i")).map(|f| &f.1);
        let text = face.unwrap_or(&sources[key].1);
        let Ok(items) = crate::poly::lenient(|| syntax::parse(text)) else { continue };
        let name = key.trim_end_matches(".pel");
        out.extend(public(&items).into_iter().filter(|f| f.name == name && !f.ghost).cloned());
    }
    out
}

fn unknowns(text: &str) -> Vec<String> {
    let mut out = crate::poly::library_terms(text);
    for w in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        let typed = w.strip_prefix("spec_").is_some_and(|r| r.starts_with(|c: char| c.is_ascii_uppercase()));
        if typed && !out.iter().any(|o| o == w) {
            out.push(w.to_string());
        }
    }
    out
}

fn vocab_blame(e: &str, path: &str, items: &[Item]) -> String {
    let first = e.lines().next().unwrap_or("");
    let found = items.iter().find_map(|i| match i {
        Item::Fn(f) if f.ghost && first.contains(&format!(": lemma_{}: ", f.name)) => Some((format!("the proof fn {} could not be proved from its body; add an assert for the step that fails, or a call of a lemma", f.name), f.line)),
        Item::Spec(d) if first.contains(&format!(": spec_{}_", d.name)) => Some((format!("the rules of spec fn {} could not be proved (this is a bug in pel)", d.name), d.line)),
        _ => None,
    });
    match found {
        Some((what, line)) => format!("{path}: line {line}: {what}\n  {}", e.trim_end().replace('\n', "\n  ")),
        None => e.to_string(),
    }
}

fn split_top<'a>(text: &'a str, op: &str) -> Vec<&'a str> {
    let (mut out, mut depth, mut start) = (vec![], 0i32, 0);
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ if depth == 0 && text[i..].starts_with(op) => {
                out.push(text[start..i].trim());
                i += op.len();
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(text[start..].trim());
    out
}

fn product(line: &str) -> bool {
    let c: Vec<char> = line.chars().collect();
    (2..c.len().saturating_sub(2)).any(|i| c[i] == '*' && c[i - 1] == ' ' && c[i + 1] == ' ' && (c[i - 2].is_alphabetic() || c[i - 2] == ')') && (c[i + 2].is_alphabetic() || c[i + 2] == '('))
}

fn assertion_note(error: &str, checks: &[(u32, syntax::Check)]) -> Option<String> {
    error.lines().find_map(|s| {
        let n = s.trim().strip_prefix("where: line ")?.strip_suffix(": this assert")?.parse().ok()?;
        range_note(n, checks)
    })
}

fn range_note(line: u32, checks: &[(u32, syntax::Check)]) -> Option<String> {
    use syntax::Check;
    let mut signed = Vec::new();
    let mut conditions = Vec::new();
    for (_, c) in checks.iter().filter(|(n, _)| *n == line) {
        match c {
            Check::Signed(op) => signed.push(*op),
            Check::SignedFit(name) => conditions.push(format!("the range of {name} before assignment")),
            Check::Bounds(x) => conditions.push(format!("the bounds of {x}")),
            Check::Layout(x) => conditions.push(x.clone()),
            Check::Separate(x, y) => conditions.push(format!("non-overlap of {x} and the live borrow {y}")),
        }
    }
    signed.sort_unstable();
    signed.dedup();
    if !conditions.is_empty() {
        conditions.dedup();
        return Some(format!("line {line}: this assert needs a proof of {}", conditions.join(" and ")));
    }
    (!signed.is_empty()).then(|| format!("line {line}: could not prove the assertion here. Check the range of i32 {} (-2147483648..=2147483647)", signed.join(" and ")))
}

fn sep_why(name: &str, e: &str, names: &HashMap<usize, String>, bounds: &[(u32, syntax::Check)]) -> String {
    let first = e.lines().find(|l| l.contains("sep: ")).or_else(|| e.lines().find(|l| !l.trim().is_empty())).unwrap_or_default().trim();
    let Some(at) = first.find("sep: ") else {
        return match e.lines().find(|l| l.trim_start().starts_with("it was showing ")) {
            Some(l) => format!("sep: {first}\n  {}", l.trim()),
            None => {
                let goal = e.lines().find_map(|l| l.trim_start().strip_prefix("|- "));
                match goal.filter(|g| !g.is_empty() && g.len() <= 512 && !g.starts_with("tri ")) {
                    Some(g) => format!("sep: {first}\n      could not show: {}", tidy(&machine(g, names))),
                    None => format!("sep: {first}"),
                }
            }
        };
    };
    let msg = &first[at + 5..];
    let pc = msg.find("q + ").and_then(|k| msg[k + 4..].chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse::<usize>().ok());
    let location = pc.and_then(|pc| crate::sepgen::line_at(name, pc));
    let location = if msg.contains("this is asserted here") {
        e.lines().find_map(|s| {
            let line = s.trim().strip_prefix("where: line ")?.strip_suffix(": this assert")?.parse().ok()?;
            Some((line, true))
        }).or(location)
    } else {
        location
    };
    if msg.contains("this is asserted here") {
        if let Some((line, true)) = location {
            if let Some(note) = range_note(line, bounds) {
                return note;
            }
        }
    }
    let place = match location {
        Some((line, true)) => format!("line {line}: "),
        Some((line, false)) => format!("after line {line}: "),
        None => match msg.contains("at the return").then(|| crate::sepgen::return_line(name)).flatten() {
            Some(line) => format!("line {line}: "),
            None => String::new(),
        },
    };
    let cond = e.lines().find_map(|l| l.trim_start().strip_prefix("condition: "));
    if msg.contains("the loop invariant is not shown again after the body") && cond.is_some_and(|c| c.contains(&format!("pel_{name}_ensures "))) {
        let obligation = if cond.is_some_and(|c| split_top(c, " \\/ ").len() > 1) {
            "could not prove the loop invariant on continuation or the postcondition on return"
        } else {
            "could not prove the postcondition on return from the loop"
        };
        return format!("{place}{obligation} in {name}");
    }
    let mut out = format!("{place}{msg}");
    if let Some(c) = cond {
        out += &format!("\n      could not show: {}", tidy(&machine(c.trim(), names)));
    }
    out
}

fn tidy(goal: &str) -> String {
    let never = |p: &str| {
        let parts = split_top(p, " < ");
        parts.len() == 2 && parts[0] == parts[1]
    };
    let ways: Vec<&str> = split_top(goal, " \\/ ").into_iter().filter(|w| !split_top(w, " /\\ ").iter().any(|c| never(c) || c.starts_with("(r 30 = ") || c.starts_with("r 30 = "))).collect();
    let [one] = ways.as_slice() else { return goal.to_string() };
    let inner = one.strip_prefix('(').and_then(|o| o.strip_suffix(')')).filter(|o| balanced(o));
    let one = inner.unwrap_or(one);
    let kept: Vec<&str> = split_top(one, " /\\ ").into_iter().filter(|c| !c.starts_with("(!y. 16 <= y ==>") && !c.starts_with("(!p. ~(")).collect();
    match kept.is_empty() {
        true => goal.to_string(),
        false => kept.join(" /\\ "),
    }
}

fn balanced(t: &str) -> bool {
    let mut depth = 0i32;
    for c in t.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

thread_local! {
    static ONLY: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

#[allow(clippy::too_many_arguments)]
fn diagnose(prover: &Prover, dir: &str, units: &[Unit], name: &str, order: &[String], faces: &HashMap<String, PathBuf>, base: &[PathBuf], vocab: &[Item], out: &Path) -> String {
    if std::env::var_os("PEL_NO_SEARCH").is_some() || std::env::var("PEL_LOGIC").is_ok_and(|v| v != "sep") || std::env::var_os("PEL_NO_DIAGNOSE").is_some() {
        return String::new();
    }
    let mut defs: Vec<String> = vec![];
    for i in vocab.iter().chain(units.iter().flat_map(|x| x.face.iter().chain(x.items.iter()))) {
        if let Item::Spec(d) = i {
            if let Some(Expr { kind: ExprKind::Var(n), .. }) = &d.measure {
                if let Some(at) = d.params.iter().position(|p| p.0 == *n && crate::spectype::named(&p.1).is_none()) {
                    crate::oblige::recursive(&d.name, at);
                }
            }
            let def = format!("spec_{}_def", d.name);
            if d.measure.is_none() && !d.opaque && !defs.contains(&def) {
                defs.push(def);
            }
        }
    }
    let path = out.join("diagnose.tsv");
    let _ = std::fs::remove_file(&path);
    let quiet = Prover::new(prover.exe.clone(), prover.out.clone(), true);
    ONLY.with(|o| *o.borrow_mut() = Some(name.to_string()));
    let done = logic(&quiet, dir, units, order, faces, base, &defs.join(", "), &HashMap::new(), &path.display().to_string());
    ONLY.with(|o| *o.borrow_mut() = None);
    let text = std::fs::read_to_string(&path).unwrap_or_default();
    let mut failed: Vec<(u32, String, String)> = text
        .lines()
        .filter_map(|l| {
            let c: Vec<&str> = l.split('\t').collect();
            (c.len() >= 8 && c[3] == "fails").then(|| (c[2].parse().unwrap_or(0), c[6].to_string(), c[7].to_string()))
        })
        .collect();
    if done.is_err() || failed.is_empty() {
        return String::new();
    }
    failed.sort_by_key(|f| f.0);
    let mut lines = vec!["  the logic stage, which checks each step on its own, could not prove:".to_string()];
    for (line, what, said) in failed.iter().take(4) {
        let eg = said.split_once("false when ").map(|p| p.1.split(" | ").next().unwrap_or("").trim().to_string()).filter(|e| !e.is_empty()).map(|e| format!(" (false when {e})")).unwrap_or_default();
        lines.push(format!("    line {line}: {what}{eg}"));
    }
    format!("\n{}", lines.join("\n"))
}

#[cfg(test)]
mod interface_tests {
    use super::*;

    #[test]
    fn split_failure_keeps_the_original_bound() {
        let why = |text: &str| sep_why("consume", text, &HashMap::new(), &[]);
        assert_eq!(why("apply failed\n    |- lo + n <= size\n    |- tri f state"), "sep: apply failed\n      could not show: lo + n <= size");
        assert_eq!(why("apply failed\n    |- tri f state\n    |- other"), "sep: apply failed");
        assert_eq!(why("apply failed\n    it was showing x\n    |- other"), "sep: apply failed\n  it was showing x");
    }

    fn parse_items(src: &str) -> Vec<Item> {
        syntax::parse(src).unwrap()
    }

    #[test]
    fn wait_records_are_word_sequences_even_in_nested_specs() {
        let source = "pub fn observe(x: usize) -> (r: usize) ensures seen(events), r == x waits as events { return x; }";
        let own = parse_items(source);
        for body in ["s.len() == 0", "s.concat(s).len() == 0"] {
            for elem in ["u64", "u8"] {
                let defs = parse_items(&format!("spec fn seen(s: &[{elem}]) -> bool {{ {body} }}"));
                let result = Interfaces::new(&defs).check(&[], &own);
                assert_eq!(result.is_ok(), elem == "u64", "{elem} {body} {result:?}");
            }
        }
    }

    #[test]
    fn continuous_observations_require_distinct_fixed_streams() {
        let input = "pub fn observe(d: usize) -> (r: usize) ensures r == 0 reads file 3 as a writes file 3 as b throughout safe(a, b) may not return { return 0; }";
        let items = parse_items(input);
        let f = public(&items)[0];
        assert_eq!(f.throughout.len(), 1);
        assert_eq!(f.throughout[0].check("e"), "prefixes e 51 52 spec_safe");
        assert_eq!(f.throughout[0].allowed(), "watches 51 52 spec_safe t t1");
        for bad in [
            input.replace("safe(a, b)", "safe(a, a)"),
            input.replace("safe(a, b)", "safe(a, other)"),
            input.replace("safe(a, b)", "safe(a, b) throughout safe(a, b)"),
            input.replace("writes file 3", "writes file d"),
            input.replace("may not return", ""),
        ] {
            assert!(syntax::parse(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn external_word_slices_share_the_generated_event_layout() {
        let pair = parse_items(r#"pub fn adapt(a: &mut [u64], b: &mut [u64]) -> (r: usize)
            ensures read.len() == 0, r == 0
            reads at most 0 times, at most 0 bytes
            = "adapt.thy";"#);
        let pair = header(&pair, public(&pair)[0]);
        let face = modular::interface(&pair, &[]).unwrap();
        assert_eq!(face, modular::interface_compiled(&pair, &[]).unwrap());
        assert!(face.contains("contract_evn "));
        let shape = crate::sepgen::sepev::shape(&pair, &face).unwrap();
        for (base, len) in [(0, 1), (2, 3)] {
            assert!(face.contains(&format!("readq U h (r {base}) (r {len})")));
            assert!(face.contains(&format!("p < r {base} + 8 * r {len}")));
            assert!(face.contains(&format!("load 8 h1 (r {base} + 8 * i)")));
            assert!(shape.contains(&format!("Wmu (r {base}) (r {len})")));
            assert!(face.contains(&format!("(sq_of (a {len}) (\\i. load 8 h (a {base} + 8 * i)))")));
        }
        let bytes = parse_items(r#"pub fn legacy(a: &mut [u8]) -> (r: usize)
            ensures read.len() == 0, r == 0
            reads at most 0 times, at most 0 bytes
            = "legacy.thy";"#);
        let bytes = header(&bytes, public(&bytes)[0]);
        let legacy = modular::interface(&bytes, &[]).unwrap();
        assert!(legacy.contains("contract_ev "));
        assert!(!legacy.contains("readq U h"));
    }

    #[test]
    fn nonnull_uses_the_word_slice_address_in_both_contracts() {
        let src = r#"pub fn watch(fd: usize, rows: &[u64], timeout: &mut [u64]) -> (r: usize)
            nonnull timeout
            ensures event.count() == 1, event[0] == r
            waits as event
            = "watch.thy";"#;
        let items = parse_items(src);
        let items = header(&items, public(&items)[0]);
        let face = modular::interface(&items, &[]).unwrap();
        let shape = crate::sepgen::sepev::shape(&items, &face).unwrap();
        assert!(face.contains("0 < r 3 /\\ sq_len s_timeout = r 4 /\\ readq U h (r 3) (r 4)"));
        assert!(face.contains("~(pel_k = 9)"));
        assert!(shape.contains("0 < r 3 /\\ r 4 <"));
        for invalid in ["fd", "missing"] {
            let items = parse_items(&src.replace("nonnull timeout", &format!("nonnull {invalid}")));
            let items = header(&items, public(&items)[0]);
            assert!(modular::interface(&items, &[]).unwrap_err().contains("word slice"));
        }
        assert!(syntax::parse(&src.replace("nonnull timeout", "nonnull timeout nonnull timeout")).is_err());
    }

    fn application(main: &str) -> evidence::Sources {
        let mut sources: evidence::Sources = STD.into_iter()
            .map(|(key, text)| (key.into(), (format!("std/{key}"), text.into())))
            .collect();
        sources.insert("main.pel".into(), ("main.pel".into(), main.into()));
        sources
    }

    #[test]
    fn standard_vocabulary_follows_contracts_and_nested_calls() {
        for (source, args, same, width) in [
            ("pub fn main() { return 0; }", false, false, false),
            ("pub fn main(s: &[u8]) -> (r: usize) ensures r == arg_len(s, 0) { return 0; }", true, false, false),
            ("pub fn main(s: &[u8]) { return arg_next(s, 0, 0); }", true, false, false),
            ("pub fn main(out: &mut [u8]) { return stdout_dec_line(out, 0); }", false, true, true),
            ("pub fn main(out: &mut [u8]) { return put_dec(out, 0, 9); }", false, false, true),
            ("pub fn main() { let input = stdin(); read(input); }", false, false, false),
            ("pub fn main() = \"external.thy\";", true, true, true),
        ] {
            let mut sources = application(source);
            select_standard(&mut sources, "");
            assert_eq!(sources.contains_key("args.peli"), args, "{source}");
            assert_eq!(sources.contains_key("same.peli"), same, "{source}");
            assert_eq!(sources.contains_key("decimal_width.peli"), width, "{source}");
            for key in [PRELUDE, "put_dec.pel", "put_dec.peli", "put_dec.steps"] {
                assert!(sources.contains_key(key), "{source} lost {key}");
            }
        }
    }

    #[test]
    fn standard_vocabulary_keeps_local_proofs_and_respects_overrides() {
        let entry = "pub fn main() -> (r: usize) ensures r == 0 { return 0; }";
        let mut sources = application(entry);
        let proof = "proof fn step(s: &[u8]) ensures arg_at(s, 0) == 1 {}";
        sources.insert("check.peli".into(), ("check.peli".into(), proof.into()));
        select_standard(&mut sources, "");
        assert_eq!(sources["check.peli"].1, proof);
        assert!(sources.contains_key("args.peli"));
        let mut sources = application(entry);
        let local = "spec fn local(x: nat) -> nat { x }";
        sources.insert("args.peli".into(), ("args.peli".into(), local.into()));
        select_standard(&mut sources, "");
        assert_eq!(sources["args.peli"].1, local);
        let mut modules = Interfaces::new(&parse_items(local));
        let bad = parse_items("pub fn f(s: &[u8]) -> (r: usize) ensures arg_len(s, 1) == r { return 0; }");
        assert!(modules.check(&[], &bad).is_err());
    }

    #[test]
    fn standard_vocabulary_tracks_laws_labels_and_obsolete_artifacts() {
        use std::fs;
        let dir = std::env::temp_dir().join(format!("pel-std-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let root = dir.canonicalize().unwrap();
        let mut prover = Prover::new(PathBuf::new(), root.clone(), true);
        prover.project = true;
        let select = |law| {
            let mut files = application("pub fn main() { return 0; }");
            if let Some(refs) = proof_references(&root, Some(law)) {
                select_standard(&mut files, &refs);
            }
            files
        };
        let local = "rewrite [spec_local_def]";
        assert!(!select(local).contains_key("args.peli"));
        assert!(select("rewrite [spec_arg_at_def]").contains_key("args.peli"));
        fs::write(root.join("main.labels"), "1 = \"case.proof\" for \"case.thy\"").unwrap();
        fs::write(root.join("case.thy"), "spec_local x").unwrap();
        assert!(select(local).contains_key("args.peli"));
        fs::write(root.join("case.proof"), "apply lemma_shows_same").unwrap();
        let from_proof = select(local);
        assert!(from_proof.contains_key("same.peli"));
        assert!(!from_proof.contains_key("args.peli"));
        fs::write(root.join("case.proof"), "assumption").unwrap();
        fs::write(root.join("case.thy"), "spec_arg_stop s n").unwrap();
        let from_goal = select(local);
        assert!(from_goal.contains_key("args.peli"));
        assert!(!from_goal.contains_key("same.peli"));
        for name in ["vocab_same", "vocab_digits", "vocab_args", "main_body"] {
            for ext in ["lib", "holproof", "thy"] {
                fs::write(root.join(format!("{name}.{ext}")), "old").unwrap();
            }
        }
        fs::write(root.join("main_body.uses"), format!("{}\n", root.join("vocab_same.lib").display())).unwrap();
        prover.discard_standard(&from_goal).unwrap();
        assert!(!root.join("main_body.holproof").exists());
        for ext in ["lib", "holproof", "thy"] {
            assert!(!root.join(format!("vocab_same.{ext}")).exists());
            assert!(root.join(format!("vocab_args.{ext}")).exists());
            assert!(root.join(format!("vocab_digits.{ext}")).exists());
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn model_identity_uses_the_full_dependency_set() {
        let common = model_parts(&["links", "grow", "closing"]);
        assert_eq!(common, model_parts(&["links", "grow", "logic", "closing"]));
        assert_eq!(common, model_parts(&["closing", "links", "grow", "closing"]));
        assert_ne!(common, model_parts(&["links", "grow", "closing", "trace"]));
        for name in names() {
            let full = model_parts(&[name]);
            assert_eq!(full.iter().filter(|s| **s == name).count(), 1);
            assert_eq!(full, model_parts(&full));
            assert_ne!(full, model_parts(&needs(name)));
            for dep in &full {
                for needed in needs(dep) {
                    assert!(full.contains(&needed));
                }
            }
        }
    }

    #[test]
    fn private_names_do_not_cross_units() {
        let vocab = parse_items("spec fn shared(x: nat) -> nat { x + 1 }");
        let mut modules = Interfaces::new(&vocab);
        let local = parse_items("spec fn own(x: nat) -> bool { x == shared(0) } pub fn read_one(x: usize) -> (r: usize) ensures own(r) { return x; }");
        modules.check(&[], &local).unwrap();
        modules.check(&[], &local).unwrap();
        let other = parse_items("pub fn another(x: usize) -> (r: usize) ensures own(r) { return x; }");
        assert!(modules.check(&[], &other).is_err());
        let clash = parse_items("pub fn shared(x: usize) -> (r: usize) { return x; }");
        assert!(modules.check(&[], &clash).unwrap_err().contains("already defined"));
        modules.check(&[], &local).unwrap();
    }

    #[test]
    fn specification_types_are_local_to_the_checked_unit() {
        let vocab = parse_items("spec fn base(x: nat) -> nat { x }");
        let mut modules = Interfaces::new(&vocab);
        let own = parse_items("spec type TestPair { Empty, Pair(nat, nat) } spec fn present(x: TestPair) -> bool { x != TestPair::Empty }");
        let other = parse_items("pub fn first(x: usize) -> (r: usize) ensures base(r) == x { return x; }");
        let bad = parse_items("spec type TestPair { Empty, Pair(nat, nat) } spec fn present(x: TestPair) -> bool { base(x) == 1 }");
        for next in [&own, &other, &bad, &other, &own] {
            let combined: Vec<_> = vocab.iter().chain(next).cloned().collect();
            let single = crate::spectype::check(&[], &combined).and_then(|items| crate::elab::check("module", &items));
            assert_eq!(modules.check(&[], next), single);
            assert_eq!(single.is_err(), std::ptr::eq(next, &bad));
        }
    }

    #[test]
    fn rendering_compares_the_entire_definition() {
        let left = parse_items("spec fn size(x: nat) -> nat { x + 1 }");
        let right = parse_items("spec fn size(x: nat) -> nat { x + 2 }");
        let a = modular::interface(&left, &[]).unwrap();
        let b = modular::interface(&right, &[]).unwrap();
        assert_ne!(a, b);
        assert!(modular::interface(&right, &left).unwrap_err().contains("a second meaning"));
        assert!(modular::interface(&left, &right).unwrap_err().contains("a second meaning"));
        assert_eq!(modular::interface(&left, &left).unwrap(), "");
        assert_eq!(modular::interface(&left, &[]).unwrap(), a);
    }
}
