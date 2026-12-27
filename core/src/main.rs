use pel_core::arm::Insn;
use pel_core::flow::Unit;
use pel_core::heap;
use pel_core::model::Model;
use pel_core::narrow::Narrow;
use pel_core::parse::place::{excerpt, placed, Places, MARK};
use pel_core::Goal;
use std::{env, fs, io::Write, path::Path, process::ExitCode};

mod obligations;

#[path = "../../prover/src/pool.rs"]
mod pool;

#[global_allocator]
static POOL: pool::Pool = pool::Pool;

fn save(out: &Path, files: &[(&str, &[u8])]) -> Result<(), String> {
    let mut all = files.iter();
    all.try_for_each(|(name, data)| fs::write(out.join(name), data).map_err(|e| e.to_string()))
}

fn picture(unit: &Unit, source: &str, out: &Path) -> Result<(), String> {
    let listing = unit.listing.as_bytes();
    let facts = Places::of(source).table(&unit.facts, '\t', 0);
    let facts = facts.as_bytes();
    let files = [
        ("body.bin", &unit.image[..]),
        ("body.txt", listing),
        ("facts.txt", facts),
    ];
    save(out, &files)
}

fn instructions(code: &[Insn], out: &Path) -> Result<Vec<u8>, String> {
    let bytes = pel_core::arm::bytes(code);
    let listing = code.iter().map(|i| i.term() + "\n").collect::<String>();
    let listing = listing.as_bytes();
    let files = [
        ("body.bin", &bytes[..]),
        ("body.txt", listing),
        ("facts.txt", &[]),
    ];
    save(out, &files)?;
    Ok(bytes)
}

fn outline(unit: &Unit, out: &Path) -> Result<(), String> {
    if unit.reference.is_empty() {
        return Err(pel_core::OPEN.into());
    }
    let files = [
        ("reference.thy", unit.reference.as_bytes()),
        ("demands.thy", unit.demands.as_bytes()),
        ("source.thy", unit.source.as_bytes()),
        ("origins.tsv", unit.origins.as_bytes()),
    ];
    save(out, &files)
}

fn contract(model: &Model, source: &str, out: &Path) -> Result<(), String> {
    let mut p = model.contract()?;
    if let Some(narrow) = Narrow::of(&pel_core::parse::parse(source)?)? {
        p.reference = narrow.reference(&p.reference);
        p.demands = narrow.demands(&p.demands);
        p.proof = narrow.source(&p.proof)?;
    }
    let origins = Places::of(source).table(&p.origins, '\t', 1);
    let files = [
        ("reference.thy", p.reference.as_bytes()),
        ("demands.thy", p.demands.as_bytes()),
        ("source.thy", p.proof.as_bytes()),
        ("origins.tsv", origins.as_bytes()),
    ];
    save(out, &files)
}

fn evidence(image: &[u8], source: &str, out: &Path) -> Result<(), String> {
    let function = pel_core::parse::parse(source)?;
    let sig = &function.signature;
    sig.exported(function.effects)?;
    let narrow = Narrow::of(&function)?;
    let front = narrow.as_ref().map_or_else(Vec::new, Narrow::code);
    let image = image.strip_prefix(&pel_core::arm::bytes(&front)[..]);
    let image = image.ok_or("the image does not reduce its narrow arguments first")?;
    let code = pel_core::arm::inspect(image)?;
    let mut proof = pel_core::evidence::evidence(&code, sig)?;
    if let Some(narrow) = narrow {
        proof = narrow.candidate(&proof);
    }
    let empty = ["search.txt", "pieces.txt", "pieces.thy"];
    save(out, &empty.map(|name| (name, &[][..])))?;
    let (line, text) = (function.line, excerpt(source, function.line));
    let line = Places::of(source).line(line);
    let reasons = format!("fn\u{1f}{line}\u{1f}{}\u{1f}{text}\n", function.name);
    save(
        out,
        &[("reasons.txt", reasons.as_bytes()), ("found.tsv", b"")],
    )?;
    if !out.join("origins.tsv").exists() {
        save(out, &[("origins.tsv", &[])])?;
    }
    save(out, &[("candidate.thy", proof.as_bytes())])
}

fn adopted(bytes: &[u8], source: &str, goal: Goal) -> Result<Box<Unit>, String> {
    let differs = "the image differs from the compiled control graph";
    let function = pel_core::parse::parse(source)?;
    let narrow = Narrow::of(&function)?;
    let front = narrow.as_ref().map_or_else(Vec::new, Narrow::code);
    let body = bytes.strip_prefix(&pel_core::arm::bytes(&front)[..]);
    if body.is_none() {
        pel_core::flow::adopt::unreduced();
    }
    pel_core::flow::adopt::give(body.unwrap_or(bytes).to_vec());
    let mut found: Option<(Result<pel_core::Route, String>, usize)> = None;
    let shapes = pel_core::flow::adopt::SHAPES;
    let count = if function.hollow() { 1 } else { shapes.len() };
    for shape in shapes.into_iter().take(count) {
        pel_core::flow::adopt::turn(shape);
        let next = pel_core::route(source, goal);
        let far = match pel_core::flow::adopt::reached() {
            _ if count > 1 && shape == shapes[0] => 0,
            far => far,
        };
        let whole = matches!(&next, Ok(pel_core::Route::Graph(unit)) if unit.whole());
        let better = match &found {
            None => true,
            Some((made, near)) => whole || made.is_err() && (next.is_ok() || far >= *near),
        };
        if better {
            found = Some((next, far));
        }
        if whole {
            break;
        }
    }
    let made = found.map_or(Err(pel_core::OPEN.into()), |f| f.0);
    match made {
        Ok(pel_core::Route::Graph(mut unit)) if unit.image == bytes => {
            if body.is_none() {
                let all = pel_core::narrow::named(&function.signature).join(", ");
                let line = function.line;
                unit.reasons
                    .push_str(&format!("raw\u{1f}{line}\u{1f}{all}\u{1f}\n"));
            }
            Ok(unit.eased())
        }
        Ok(_) => Err(differs.into()),
        Err(e) => Err(format!("{differs}: {e}")),
    }
}

fn certificate(unit: &Unit, out: &Path) -> Result<(), String> {
    if unit.candidate.is_empty() {
        return Err(pel_core::OPEN.into());
    }
    let rows = unit.files.iter().map(|f| {
        let (proves, uses) = (f.proves.join(","), f.uses.join(","));
        format!("{}\t{}\t{proves}\t{uses}\n", f.name, f.text.len())
    });
    let rows = rows.collect::<String>();
    let found = pel_core::flow::cache::close();
    let files = [
        ("search.txt", found.as_bytes()),
        ("reasons.txt", unit.reasons.as_bytes()),
        ("found.tsv", unit.found.as_bytes()),
        ("origins.tsv", unit.origins.as_bytes()),
        ("pieces.txt", rows.as_bytes()),
        ("candidate.thy", unit.candidate.as_bytes()),
    ];
    save(out, &files)?;
    let texts = fs::File::create(out.join("pieces.thy"));
    let mut texts = texts.map_err(|e| e.to_string())?;
    let mut all = unit.files.iter();
    all.try_for_each(|file| texts.write_all(file.text.as_bytes()))
        .map_err(|e| e.to_string())
}

fn focus(name: &str, edits: bool) -> std::io::Result<()> {
    use pel_core::parse::module;
    use std::collections::BTreeMap;
    use std::io::{self, BufRead, Read};

    fn count(input: &mut impl Read) -> io::Result<u32> {
        let mut bytes = [0; 4];
        input.read_exact(&mut bytes)?;
        Ok(u32::from_be_bytes(bytes))
    }

    fn text(input: &mut impl Read) -> io::Result<String> {
        let size = count(input)?;
        let mut data = String::new();
        if input.take(u64::from(size)).read_to_string(&mut data)? != size as usize {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        Ok(data)
    }

    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let files = (0..count(&mut input)?)
        .map(|_| text(&mut input))
        .collect::<io::Result<Vec<_>>>()?;
    let used = files.iter().map(String::as_str).collect::<Vec<_>>();
    let original = module::Imports::new(&used);
    let mut changes = BTreeMap::new();
    loop {
        let imports = original.updated(&changes).map_err(io::Error::other)?;
        loop {
            if input.fill_buf()?.is_empty() {
                return Ok(());
            }
            let request = if edits { count(&mut input)? } else { 0 };
            let result = match request {
                0 => imports.focus(&text(&mut input)?, name),
                1 => {
                    let source = text(&mut input)?;
                    module::names(&source).map_err(|e| {
                        if source.starts_with(MARK) {
                            Places::of(&source).told(&e)
                        } else {
                            e
                        }
                    })
                }
                2 => break,
                _ => return Err(io::ErrorKind::InvalidData.into()),
            };
            let (status, body) = match result {
                Ok(body) => (0, body),
                Err(e) => (1, e),
            };
            let size = u32::try_from(body.len()).map_err(io::Error::other)?;
            output.write_all(&[status])?;
            output.write_all(&size.to_be_bytes())?;
            output.write_all(body.as_bytes())?;
            output.flush()?;
        }
        for _ in 0..count(&mut input)? {
            let index = count(&mut input)? as usize;
            let base = files.get(index).ok_or(io::ErrorKind::InvalidData)?;
            let body = text(&mut input)?;
            if *base == body {
                changes.remove(&index);
            } else {
                changes.insert(index, body);
            }
        }
    }
}

fn run() -> Result<(), String> {
    let mut argv = env::args().collect::<Vec<_>>();
    if let [_, action, name] = argv.as_slice() {
        if matches!(action.as_str(), "focus" | "edits") {
            return focus(name, action == "edits").map_err(|e| e.to_string());
        }
    }
    if argv.get(1).is_some_and(|word| word == "switches") {
        print!("{}", pel_core::switch::told());
        return Ok(());
    }
    if argv.get(1).is_some_and(|a| a == "--without") && argv.len() > 2 {
        pel_core::flow::facts::without(&argv[2])?;
        argv.drain(1..3);
    }
    if let [_, action, level, source, out, rest @ ..] = argv.as_slice() {
        if action == "caller" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let level = level.parse().map_err(|_| "expected a call depth")?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            let save = |name: &str, data: &[u8]| {
                fs::write(out.join(name), data).map_err(|e| e.to_string())
            };
            match rest {
                [saved] => {
                    return save(
                        "policy.thy",
                        pel_core::module::contract(level, &source, saved)?.as_bytes(),
                    )
                }
                [dependency, saved, place] => {
                    let dependency = fs::read_to_string(dependency).map_err(|e| e.to_string())?;
                    let layer = pel_core::module::caller(
                        level,
                        &source,
                        &dependency,
                        saved,
                        place == "outer",
                    )?;
                    save("interface.peli", layer.interface.as_bytes())?;
                    save("saved", layer.saved.to_string().as_bytes())?;
                    save("origins.tsv", layer.origins.as_bytes())?;
                    save("front.bin", &layer.image)?;
                    save("policy.thy", layer.policy.as_bytes())?;
                    save("caller.thy", layer.proof.as_bytes())?;
                    return save("assembly.thy", layer.assembly.as_bytes());
                }
                _ => {
                    return Err("expected an import, its preserved registers and a position".into())
                }
            }
        }
    }
    if let [_, action, relation, out, rest @ ..] = argv.as_slice() {
        if action == "prefix" || action == "fold" {
            let dir = Path::new(out);
            let text = fs::read_to_string(relation).map_err(|e| e.to_string())?;
            let source = match rest {
                [] => None,
                [input] => Some(pel_core::reference(
                    &fs::read_to_string(input).map_err(|e| e.to_string())?,
                )?),
                _ => return Err("expected at most one source for a relation proof".into()),
            };
            let (policy, proof) = if action == "prefix" {
                let rule = pel_core::prefix::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            } else {
                let rule = pel_core::fold::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            };
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            fs::write(dir.join("policy.thy"), policy).map_err(|e| e.to_string())?;
            if let Some(proof) = proof {
                fs::write(dir.join("client.thy"), proof?).map_err(|e| e.to_string())?;
            }
            return Ok(());
        }
    }
    if let [_, action, image, source, out, stored @ ..] = argv.as_slice() {
        let goal = match action.as_str() {
            "prove" => Some(Goal::Proof),
            "split" => Some(Goal::Apart),
            _ => None,
        };
        if let Some(goal) = goal {
            POOL.start(pel_core::flow::workers())?;
            if let [folder, again @ ..] = stored {
                pel_core::flow::cache::open(Path::new(folder), again);
            }
            let bytes = fs::read(image).map_err(|e| e.to_string())?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            let drafted = pel_core::route(&source, Goal::Image);
            let own = matches!(&drafted, Ok(pel_core::Route::Graph(unit)) if unit.image == bytes);
            let route = match own {
                true => pel_core::route(&source, goal),
                false => drafted,
            };
            if let (Err(e), true) = (&route, pel_core::reference(&source).is_err()) {
                return Err(e.clone());
            }
            if let Ok(pel_core::Route::Graph(unit)) = &route {
                if unit.image == bytes {
                    outline(unit, out)?;
                    return certificate(unit, out);
                }
            }
            let strange = [
                "unsupported instruction",
                "invalid branch target",
                "does not reduce its narrow",
            ];
            let mut first = None;
            let said = !pel_core::parse::parse(&source)?.hollow();
            if let (true, Ok(model)) = (said, pel_core::reference(&source)) {
                match evidence(&bytes, &source, out) {
                    Ok(()) => return contract(&model, &source, out),
                    Err(e) if strange.iter().any(|word| e.contains(word)) => {}
                    Err(e) => first = Some(e),
                }
            }
            let tree = matches!(route, Ok(pel_core::Route::Tree(_)));
            let unit = adopted(&bytes, &source, goal);
            let unit = unit.map_err(|e| first.filter(|_| tree).unwrap_or(e))?;
            outline(&unit, out)?;
            return certificate(&unit, out);
        }
    }
    if let [_, action, source, out, stored @ ..] = argv.as_slice() {
        let goal = match action.as_str() {
            "whole" => Some(Goal::Proof),
            "whole-split" => Some(Goal::Apart),
            _ => None,
        };
        if let Some(goal) = goal {
            POOL.start(pel_core::flow::workers())?;
            if let [folder, again @ ..] = stored {
                pel_core::flow::cache::open(Path::new(folder), again);
            }
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            return match pel_core::route(&source, goal)? {
                pel_core::Route::Graph(unit) => {
                    outline(&unit, out)?;
                    certificate(&unit, out)?;
                    picture(&unit, &source, out)
                }
                pel_core::Route::Tree(model) => {
                    let code = pel_core::module::Program::parse(&source, &[])?.compile()?;
                    let bytes = instructions(&code, out)?;
                    evidence(&bytes, &source, out)?;
                    contract(&model, &source, out)
                }
            };
        }
    }
    if let [_, action, source, name, used @ ..] = argv.as_slice() {
        if action == "constants" && name == "beside" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            for (name, held) in pel_core::flow::constants(&source)? {
                let held = held.iter().map(|b| format!("{b:02x}"));
                println!("{name} {}", held.collect::<String>());
            }
            return Ok(());
        }
        if action == "told" {
            let read = |path: &String| fs::read_to_string(path).map_err(|e| e.to_string());
            let used = used.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let used = used.iter().map(String::as_str).collect::<Vec<_>>();
            println!(
                "{}",
                pel_core::parse::module::told(&read(source)?, name, &used)?
            );
            return Ok(());
        }
    }
    if let [_, action, source, name, out, stored @ ..] = argv.as_slice() {
        if action == "open" {
            POOL.start(pel_core::flow::workers())?;
            if let [folder, again @ ..] = stored {
                pel_core::flow::cache::open(Path::new(folder), again);
            }
            pel_core::flow::only::look(name);
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            let pel_core::Route::Graph(unit) = pel_core::route(&source, Goal::Proof)? else {
                return Err("expected a control graph".into());
            };
            let open = unit.lacking.iter().map(|(n, _)| format!("{n}\n"));
            let files = [
                ("open.txt", open.collect::<String>()),
                ("origins.tsv", unit.origins.clone()),
                ("reasons.txt", unit.reasons.clone()),
            ];
            let files = files
                .each_ref()
                .map(|(name, text)| (*name, text.as_bytes()));
            return save(out, &files);
        }
    }
    if let [_, action, source, name, out, used @ ..] = argv.as_slice() {
        if action == "select" {
            let read = |path: &String| fs::read_to_string(path).map_err(|e| e.to_string());
            let source = read(source)?;
            let used = used.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let used = used.iter().map(String::as_str).collect::<Vec<_>>();
            let chosen = pel_core::parse::module::select(&source, name, &used)?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            return fs::write(Path::new(out).join("chosen.pel"), chosen).map_err(|e| e.to_string());
        }
    }
    if let [_, action, source, out, used @ ..] = argv.as_slice() {
        if action == "lemmas" {
            let read = |path: &String| fs::read_to_string(path).map_err(|e| e.to_string());
            let source = read(source)?;
            let used = used.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let used = used.iter().map(String::as_str).collect::<Vec<_>>();
            let (text, idle) = pel_core::parse::module::lemmas(&source, &used)?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            fs::write(out.join("chosen.pel"), text).map_err(|e| e.to_string())?;
            let idle = idle.iter().map(|name| format!("{name}\n"));
            return fs::write(out.join("idle.txt"), idle.collect::<String>())
                .map_err(|e| e.to_string());
        }
    }
    if let [_, action, source, options @ ..] = argv.as_slice() {
        if action == "units" {
            let system = match options {
                [flag, system] if flag == "--system" => system,
                _ => return Err("expected units SOURCE --system SYSTEM".into()),
            };
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            print!("{}", obligations::units(&source, system)?);
            return Ok(());
        }
    }
    if let [_, action, source] = argv.as_slice() {
        if action == "left" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let pel_core::Route::Graph(unit) = pel_core::route(&source, Goal::Needed)? else {
                return Err("expected a control graph".into());
            };
            print!("{}", unit.left);
            return Ok(());
        }
        if action == "names" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            println!("{}", pel_core::parse::module::names(&source)?);
            return Ok(());
        }
        if action == "sizes" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            for size in pel_core::flow::sizes(&source)? {
                println!("{}", size.map_or("-".into(), |n| n.to_string()));
            }
            return Ok(());
        }
    }
    if let [_, action, source, rooms @ ..] = argv.as_slice() {
        if action == "rooms" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let rooms = rooms.iter().map(|n| n.parse::<u64>());
            let rooms = rooms.collect::<Result<Vec<_>, _>>();
            let rooms = rooms.map_err(|_| "expected the size of each room")?;
            return pel_core::flow::fits(&source, &rooms);
        }
    }
    let [_, action, input, out, callers @ ..] = argv.as_slice() else {
        return Err("expected a command, source and output directory".into());
    };
    let compile = matches!(
        action.as_str(),
        "compile" | "compile-scalar" | "compile-checked" | "compile-needed"
    );
    if !callers.is_empty() && !compile && action != "page" {
        return Err("unexpected arguments".into());
    }
    let out = Path::new(out);
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let src = fs::read_to_string(input).map_err(|e| e.to_string())?;
    if action == "page" {
        let source = callers.first().map(fs::read_to_string).transpose();
        let source = source.map_err(|e| e.to_string())?;
        let (policy, proof) = pel_core::page(&src, source.as_deref())?;
        fs::write(out.join("policy.thy"), policy).map_err(|e| e.to_string())?;
        if let Some(proof) = proof {
            let free = callers.get(1).is_some_and(|word| word == "18");
            let proof = if free {
                pel_core::flow::eased(&proof)
            } else {
                proof
            };
            fs::write(out.join("client.thy"), proof).map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    if matches!(action.as_str(), "interface" | "implement") {
        let declaration = pel_core::declaration(&src)?;
        let (policy, proof) = declaration.interface(action == "implement")?;
        fs::write(out.join("policy.thy"), policy).map_err(|e| e.to_string())?;
        if let Some(proof) = proof {
            fs::write(out.join("client.thy"), proof).map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    if action == "scan" {
        let scanner = pel_core::prefix::scanner(&src)?;
        return fs::write(out.join("scan.pel"), scanner).map_err(|e| e.to_string());
    }
    let goal = match action.as_str() {
        "reference" => Goal::Outline,
        "compile-scalar" => Goal::Scalar,
        "compile-checked" => Goal::Checked,
        "compile-needed" => Goal::Needed,
        _ => Goal::Image,
    };
    let tested = matches!(goal, Goal::Checked | Goal::Needed);
    let (goal, callers) = match callers {
        [option, system] if compile && option == "--system" => {
            (goal.for_system(system)?, &callers[2..])
        }
        _ => (goal, callers),
    };
    if callers.is_empty() && (compile || action == "reference") {
        if let pel_core::Route::Graph(unit) = pel_core::route(&src, goal)? {
            if tested {
                let files = [("checks.txt", &unit.checks), ("left.txt", &unit.left)];
                save(out, &files.map(|(name, text)| (name, text.as_bytes())))?;
            }
            if compile {
                return picture(&unit, &src, out);
            }
            return outline(&unit, out);
        }
    }
    if tested {
        return Err("tests at run time need one function without callers".into());
    }
    if compile {
        let texts = callers
            .iter()
            .map(fs::read_to_string)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let stack = texts.iter().map(String::as_str).collect::<Vec<_>>();
        let program = pel_core::module::Program::parse(&src, &stack)?;
        let code = if action == "compile-scalar" {
            program.scalar()?
        } else {
            program.compile()?
        };
        return instructions(&code, out).map(|_| ());
    }
    let m = pel_core::reference(&src)?;
    match action.as_str() {
        "reference" => {
            contract(&m, &src, out)?;
        }
        _ => return Err(format!("unknown command {action}")),
    }
    println!(
        "{}: {} values, {} stores, {} obligations",
        m.name,
        m.values.len(),
        m.stores.len(),
        m.checks.len()
    );
    Ok(())
}
fn main() -> ExitCode {
    pel_digest::parent::follow();
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            let texts = env::args()
                .skip(2)
                .filter_map(|p| fs::read_to_string(p).ok());
            let texts = texts.collect::<Vec<_>>();
            let marked = texts.iter().find(|text| text.starts_with(MARK));
            let places = Places::of(marked.map_or("", String::as_str));
            let whole = env::args().nth(1).is_some_and(|a| {
                matches!(
                    &*a,
                    "select" | "focus" | "edits" | "lemmas" | "names" | "told"
                )
            });
            let e = if whole { e } else { placed(&texts, e) };
            let told = places.told(&e);
            eprintln!(
                "{}",
                if heap::gave() {
                    heap::cause(&told)
                } else {
                    told
                }
            );
            ExitCode::FAILURE
        }
    }
}
