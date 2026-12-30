use pel_hol::term::{Kind, Term};
use pel_prover::{eprintln, heap, library, println, units};
mod pool;
mod protocol;
mod service;
mod switch;
use pel_prover::script::Script;

#[global_allocator]
static POOL: pool::Pool = pool::Pool;

fn byte_list(t: &Term, reads: &mut std::collections::BTreeSet<(char, String)>) -> Result<Vec<u8>, String> {
    use pel_hol::thm::{events_from, Event};
    use std::collections::HashMap;
    let mut out = vec![];
    let mut pending = Vec::new();
    let mut literals = None;
    let mut t = t.clone();
    let mut joined = false;
    let mut leaf = false;
    loop {
        match t.kind() {
            Kind::Const(n) if &**n == "End" => {
                let Some(next) = pending.pop() else { return Ok(out) };
                t = next;
                leaf = false;
            }
            Kind::Const(n) if joined && !leaf => {
                let defs = literals.get_or_insert_with(|| {
                    events_from(0).into_iter().filter_map(|e| match e {
                        Event::Define(name, rhs) => Some((name, rhs)),
                        _ => None,
                    }).collect::<HashMap<_, _>>()
                });
                reads.insert(('d', n.to_string()));
                t = defs.get(n).ok_or("missing byte fragment")?.clone();
                leaf = true;
            }
            Kind::App(head, rest) => {
                let Kind::App(cons, byte) = head.kind() else { return Err("expected a byte list".into()) };
                if matches!(cons.kind(), Kind::Const(n) if &**n == "join") && !leaf && pending.len() < 3 {
                    joined = true;
                    pending.push(rest.clone());
                    t = byte.clone();
                    continue;
                }
                if !matches!(cons.kind(), Kind::Const(n) if &**n == "Byte") {
                    return Err("expected a byte list".into());
                }
                let value = pel_prover::arith::dest_numeral(byte).filter(|v| *v < 256).ok_or("expected a byte")?;
                out.push(value as u8);
                t = rest.clone();
            }
            _ => return Err("expected a byte list".into()),
        }
    }
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

type Prepared = (Script, Vec<String>, Option<String>);

fn run(args: Vec<String>, mut cache: Option<&mut library::Cache>, prepared: Option<Prepared>, retirement: &mut Option<Script>) -> Result<(), String> {
    let after = |flag: &str| -> Vec<&String> {
        args.windows(2).filter(|w| w[0] == flag).map(|w| &w[1]).collect()
    };
    let mut scope = match after("--scope").as_slice() {
        [] => None,
        [names] if cache.is_none() && prepared.is_none() => Some(library::Scope::new(names)?),
        _ => return Err("a proof scope requires fresh imports and one list of names".into()),
    };
    let inputs = args.windows(2).filter(|arg| arg[0] == "--use" || arg[0] == "--vocab");
    let mut vocabulary = std::collections::BTreeSet::new();
    for pair in inputs.clone().filter(|arg| arg[0] == "--vocab") {
        if scope.is_none() {
            return Err("a vocabulary import needs a proof scope".into());
        }
        vocabulary.insert(&pair[1]);
    }
    let reading = std::time::Instant::now();
    let (script, prefix, mut definitions) = match prepared {
        Some((script, inputs, source)) => (Some(script), inputs, source),
        None => (None, vec![], None),
    };
    let mut prefix = prefix.into_iter();
    let ready = prefix.len();
    let libraries = inputs.map(|pair| {
        let path = &pair[1];
        let text = match prefix.next() {
            Some(text) => text,
            None => read(path)?,
        };
        Ok((path, text))
    }).collect::<Result<Vec<_>, String>>()?;
    if prefix.len() != 0 {
        return Err("unused prepared input".into());
    }
    pel_prover::stats::add("read imports", reading.elapsed());
    let indexing = std::time::Instant::now();
    let mut kinds = Default::default();
    let keys = if let Some(cache) = cache.as_deref_mut() {
        let keys = cache.prepare(&libraries, &mut kinds)?;
        pel_prover::stats::add("prepare imports", indexing.elapsed());
        keys
    } else {
        let keys = library::matching(&libraries)?;
        pel_prover::stats::add("import digests", indexing.elapsed());
        if after("--still").is_empty() {
            let scanning = std::time::Instant::now();
            for (_, text) in &libraries {
                library::kinds(text, &mut kinds);
            }
            pel_prover::stats::add("declaration scan", scanning.elapsed());
        }
        keys
    };
    if let Some(lib) = after("--still").first() {
        let text = read(lib)?;
        let kept = library::still_with(&text, &libraries, &keys, cache.as_deref()).map_err(|e| format!("{lib}: {e}"))?;
        std::fs::write(lib, kept).map_err(|e| format!("{lib}: {e}"))?;
        println!("{lib}: what it reads is unchanged");
        return Ok(());
    }
    let prepare = std::time::Instant::now();
    if let Some(out) = after("--export").first() {
        pel_prover::fragments::bind(out, &libraries, &keys);
        pel_hol::trace::record(format!("{out}.part").as_ref(), kinds.clone())?;
    }
    let ways = std::env::var("PEL_WAYS_LOG").is_ok();
    if ways {
        pel_prover::tactic::ways_open();
    }
    pel_prover::cert::set(&libraries);
    let mut s = match script {
        None => Script::new()?,
        Some(s) => {
            pel_prover::stats::count("prepared imports");
            s
        }
    };
    pel_prover::stats::add("prepare script", prepare.elapsed());
    let loading = std::time::Instant::now();
    pel_prover::resident::imports(&libraries[..ready], &s.ctx);
    for (index, (path, text)) in libraries.iter().enumerate().skip(ready) {
        match (scope.as_mut(), cache.as_deref_mut()) {
            (Some(scope), _) => scope.load(&mut s, text, vocabulary.contains(path)),
            (_, Some(cache)) => cache.apply(&mut s, path, text),
            _ => library::load(&mut s, text),
        }.map_err(|e| format!("{path}: {e}"))?;
        pel_prover::resident::imports(&libraries[..=index], &s.ctx);
    }
    pel_prover::stats::add("load libraries", loading.elapsed());
    pel_prover::stats::loaded(loading.elapsed());
    let compact = args.iter().any(|a| a == "--compact");
    if compact {
        pel_prover::request::open();
    }
    if let [folder] = after("--units").as_slice() {
        s.units = Some(units::Units::open(folder.as_ref(), args.iter().any(|a| a == "--again")));
    }
    let saved = after("--save").first().map(|p| p.to_string());
    let (began, mut wrote, made) = (std::time::Instant::now(), 0, pel_hol::thm::made());
    let mut extraction = std::collections::BTreeSet::new();
    let mut args = args.iter();
    while let Some(path) = args.next() {
        if path == "--export" {
            let out = args.next().ok_or("--export needs a file and theorem names")?;
            let mut results = vec![];
            let named = args.clone().cloned().collect::<std::collections::BTreeSet<String>>();
            if compact {
                s.statements.retain(|(name, ..)| named.contains(name));
            }
            if cache.is_none() {
                pel_prover::memo::empty();
            }
            if saved.is_some() {
                for (name, th, _) in &s.statements {
                    results.push((name.as_str().into(), th.clone(), false));
                }
            }
            for name in args.by_ref() {
                let th = s.ctx.thms.get(name).ok_or_else(|| format!("unknown theorem {name}"))?;
                results.push((name.as_str().into(), th.clone(), true));
            }
            let exporting = std::time::Instant::now();
            let export = pel_hol::trace::export(out.as_ref(), &results)?;
            pel_prover::stats::add("write trace", exporting.elapsed());
            let size = export.bytes;
            if let Some(path) = &saved {
                if std::env::var_os("PEL_CHECK_READS").is_some() && library::cert_names(out.as_ref())? != export.reads {
                    return Err(format!("{out}: the proof and the list of references differ"));
                }
                let encoding = std::time::Instant::now();
                let mut reads = export.reads;
                reads.append(&mut extraction);
                if let Some(scope) = scope.take() {
                    scope.include(&mut reads)?;
                }
                let text = library::save_with(&s, &kinds, &libraries, &keys, &reads, cache.as_deref());
                pel_prover::stats::add("save library", encoding.elapsed());
                std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))?;
            }
            println!("wrote {out} ({size} bytes)");
            wrote += size;
            pel_prover::tactic::sizes();
            continue;
        }
        if path == "--require" {
            let name = args.next().ok_or("--require needs a local theorem name")?;
            if !s.statements.iter().any(|(n, th, _)| n == name && th.hyps().is_empty()) {
                return Err(format!("missing local theorem {name}"));
            }
            continue;
        }
        if path == "--bytes" {
            let name = args.next().ok_or("--bytes needs a name and a file")?;
            let out = args.next().ok_or("--bytes needs a name and a file")?;
            let th = s.ctx.thms.get(&format!("{name}_def")).ok_or_else(|| format!("{name} is not defined"))?;
            let (_, value) = th.concl().dest_eq().ok_or_else(|| format!("{name}_def is not an equation"))?;
            let bytes = byte_list(value, &mut extraction)?;
            std::fs::write(out, &bytes).map_err(|e| format!("{out}: {e}"))?;
            println!("wrote {} bytes of {name} to {out}", bytes.len());
            continue;
        }
        if matches!(path.as_str(), "--use" | "--save" | "--scope" | "--vocab" | "--units") {
            args.next();
            continue;
        }
        if path == "--compact" || path == "--again" {
            continue;
        }
        if path == "-v" {
            s.verbose = true;
            continue;
        }
        let text = match definitions.take() {
            Some(text) => text,
            None => read(path)?,
        };
        let (start, before) = (std::time::Instant::now(), s.statements.len());
        let loaded = s.load(&text);
        if let Some(units) = &s.units {
            units.save();
        }
        loaded.map_err(|e| format!("{path}: {e}"))?;
        pel_prover::stats::add("script proof", start.elapsed());
        println!("{path}: {} theorems in {:.1?}", s.statements.len() - before, start.elapsed());
    }
    if ways {
        pel_prover::tactic::ways_close();
    }
    if let Some(units) = &s.units {
        println!("units: {} of {}", units.found, units.asked);
    }
    let files: Vec<&str> = after("--save").iter().map(|s| s.as_str()).collect();
    pel_prover::stats::dump(&files.join(","), began.elapsed().as_secs_f64(), wrote, made);
    if cache.is_some() {
        *retirement = Some(s);
    }
    Ok(())
}

fn execute(args: Vec<String>, cache: Option<&mut library::Cache>, prepared: Option<Prepared>, retirement: &mut Option<Script>) -> bool {
    let begun = (std::time::SystemTime::now(), std::time::Instant::now());
    let what = args.windows(2).find(|w| w[0] == "--save").map(|w| w[1].clone()).or_else(|| args.iter().find(|a| a.ends_with(".thy")).cloned()).unwrap_or_default();
    heap::start();
    let got = run(args, cache, prepared, retirement);
    pel_prover::cert::finish(got.is_ok());
    pel_prover::stats::profile(&what, begun, got.is_ok());
    if let Err(e) = got {
        eprintln!("{e}");
        if heap::gave() && !e.contains(heap::NAME) {
            eprintln!("{}", heap::told());
        }
        for text in pel_prover::tactic::furthest() {
            eprintln!("{text}");
        }
        return false;
    }
    true
}

fn main() {
    pel_digest::parent::follow();
    if let Err(e) = POOL.start(1) {
        eprintln!("pel-prover: {e}");
        std::process::exit(1);
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let stack = if cfg!(target_os = "linux") { 512 << 20 } else { 4 << 30 };
    if args.first().is_some_and(|arg| arg == "--switches") {
        std::print!("{}", switch::told());
        return;
    }
    if args.first().is_some_and(|arg| arg == "--worker") {
        use service::Mode;
        let mode = match &args[1..] {
            [] => Some(Mode::Standard),
            [flag] if flag == "--pipeline" => Some(Mode::Pipeline),
            [flag, n] if flag == "--preload" => n.parse().ok().filter(|&v| v > 0).map(Mode::Preload),
            [flag, n, keep] if flag == "--preload" && keep == "--resident" => {
                n.parse().ok().filter(|&v| v > 0).map(Mode::Resident)
            }
            _ => None,
        };
        let Some(mode) = mode else {
            eprintln!("pel-prover: expected --worker [--pipeline | --preload COUNT [--resident]]");
            std::process::exit(1);
        };
        heap::quiet();
        if let Err(e) = service::serve(stack, mode) {
            eprintln!("pel-prover: {e}");
            std::process::exit(1);
        }
        return;
    }
    let worker = std::thread::Builder::new().stack_size(stack).spawn(move || {
        std::process::exit(if execute(args, None, None, &mut None) { 0 } else { 1 })
    });
    match worker {
        Ok(w) => {
            if w.join().is_err() {
                eprintln!("pel-prover: proof worker panicked");
                std::process::exit(101);
            }
        }
        Err(e) => {
            eprintln!("pel-prover: could not start proof worker: {e}");
            std::process::exit(1);
        }
    }
}
