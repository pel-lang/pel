use pel_hol::term::{Kind, Term};
use pel_prover::library;
use pel_prover::script::Script;

struct Counted;

unsafe impl std::alloc::GlobalAlloc for Counted {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        pel_prover::memo::took(l.size());
        unsafe { std::alloc::System.alloc(l) }
    }

    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        pel_prover::memo::gave(l.size());
        unsafe { std::alloc::System.dealloc(p, l) }
    }

    unsafe fn realloc(&self, p: *mut u8, l: std::alloc::Layout, n: usize) -> *mut u8 {
        pel_prover::memo::took(n);
        pel_prover::memo::gave(l.size());
        unsafe { std::alloc::System.realloc(p, l, n) }
    }
}

#[global_allocator]
static COUNTED: Counted = Counted;

fn byte_list(t: &Term) -> Result<Vec<u8>, String> {
    let mut out = vec![];
    let mut t = t.clone();
    loop {
        match t.kind() {
            Kind::Const(n) if &**n == "End" => return Ok(out),
            Kind::App(head, rest) => {
                let Kind::App(cons, byte) = head.kind() else { return Err("expected a byte list".into()) };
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

fn run(args: Vec<String>) -> Result<(), String> {
    let after = |flag: &str| -> Vec<&String> {
        args.windows(2).filter(|w| w[0] == flag).map(|w| &w[1]).collect()
    };
    let (mut known, mut libraries) = (Default::default(), vec![]);
    let mut kinds = Default::default();
    for path in after("--use") {
        let text = read(path)?;
        library::names(&text, &mut known);
        library::kinds(&text, &mut kinds);
        libraries.push((path, text));
    }
    library::matching(&libraries)?;
    if let Some(lib) = after("--still").first() {
        let text = read(lib)?;
        let kept = library::still(&text, &libraries).map_err(|e| format!("{lib}: {e}"))?;
        std::fs::write(lib, kept).map_err(|e| format!("{lib}: {e}"))?;
        println!("{lib}: what it reads is unchanged");
        return Ok(());
    }
    if let Some(out) = after("--export").first() {
        pel_hol::trace::record(format!("{out}.part").as_ref(), known.clone())?;
    }
    let ways = std::env::var("PEL_WAYS_LOG").is_ok();
    if ways {
        pel_prover::tactic::ways_open();
    }
    pel_prover::cert::set(&libraries);
    let mut s = Script::new()?;
    let loading = std::time::Instant::now();
    for (path, text) in &libraries {
        library::load(&mut s, text).map_err(|e| format!("{path}: {e}"))?;
    }
    pel_prover::stats::add("load libraries", loading.elapsed());
    pel_prover::stats::loaded(loading.elapsed());
    let saved = after("--save").first().map(|p| p.to_string());
    let (began, mut wrote, made) = (std::time::Instant::now(), 0, pel_hol::thm::made());
    let mut args = args.iter();
    while let Some(path) = args.next() {
        if path == "--export" {
            let out = args.next().ok_or("--export needs a file and theorem names")?;
            let mut results = vec![];
            pel_prover::memo::empty();
            if let Some(path) = &saved {
                let text = library::save(&s, &kinds, &libraries);
                std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))?;
                for (name, th, _) in &s.statements {
                    results.push((name.as_str().into(), th.clone(), false));
                }
            }
            for name in args.by_ref() {
                let th = s.ctx.thms.get(name).ok_or_else(|| format!("unknown theorem {name}"))?;
                results.push((name.as_str().into(), th.clone(), true));
            }
            let size = pel_hol::trace::finish(out.as_ref(), &results)?;
            if let Some(path) = &saved {
                let names = library::cert_names(out.as_ref())?;
                let text = library::with_reads(&read(path)?, &names, &libraries);
                std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))?;
            }
            println!("wrote {out} ({size} bytes)");
            wrote += size;
            pel_prover::tactic::sizes();
            continue;
        }
        if path == "--bytes" {
            let name = args.next().ok_or("--bytes needs a name and a file")?;
            let out = args.next().ok_or("--bytes needs a name and a file")?;
            let th = s.ctx.thms.get(&format!("{name}_def")).ok_or_else(|| format!("{name} is not defined"))?;
            let (_, value) = th.concl().dest_eq().ok_or_else(|| format!("{name}_def is not an equation"))?;
            let bytes = byte_list(&value)?;
            std::fs::write(out, &bytes).map_err(|e| format!("{out}: {e}"))?;
            println!("wrote {} bytes of {name} to {out}", bytes.len());
            continue;
        }
        if path == "--use" || path == "--save" {
            args.next();
            continue;
        }
        if path == "-v" {
            s.verbose = true;
            continue;
        }
        let text = read(path)?;
        let (start, before) = (std::time::Instant::now(), s.statements.len());
        s.load(&text).map_err(|e| format!("{path}: {e}"))?;
        println!("{path}: {} theorems in {:.1?}", s.statements.len() - before, start.elapsed());
    }
    if ways {
        pel_prover::tactic::ways_close();
    }
    let files: Vec<&str> = after("--save").iter().map(|s| s.as_str()).collect();
    pel_prover::stats::dump(&files.join(","), began.elapsed().as_secs_f64(), wrote, made);
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let stack = if cfg!(target_os = "linux") { 512 << 20 } else { 4 << 30 };
    let worker = std::thread::Builder::new().stack_size(stack).spawn(move || {
        let begun = std::time::SystemTime::now();
        let what = args.windows(2).find(|w| w[0] == "--save").map(|w| w[1].clone()).or_else(|| args.iter().find(|a| a.ends_with(".thy")).cloned()).unwrap_or_default();
        let got = run(args);
        pel_prover::cert::flush();
        pel_prover::stats::profile(&what, begun, got.is_ok());
        let code = match got {
            Ok(()) => 0,
            Err(e) => {
                eprintln!("{e}");
                1
            }
        };
        std::process::exit(code)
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
