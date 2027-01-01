use pel_core::arm::Insn;
use pel_core::flow::Unit;
use pel_core::heap;
use pel_core::model::Model;
use pel_core::narrow::Narrow;
use pel_core::parse::place::{excerpt, placed, Places, MARK};
use pel_core::Goal;
use std::{env, fs, io::Write, path::Path, process::ExitCode};

mod images;
mod launch;
mod obligations;
mod projections;
mod revisions;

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
        p.proof = narrow.source(&p.proof, &p.reference)?;
        p.reference = narrow.reference(&p.reference);
        p.demands = narrow.demands(&p.demands);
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

fn evidence(
    image: &[u8],
    source: &str,
    out: &Path,
    external: Option<&Model>,
) -> Result<(), String> {
    let function = pel_core::parse::parse(source)?;
    let sig = &function.signature;
    sig.exported(function.effects)?;
    let narrow = Narrow::of(&function)?;
    let front = narrow.as_ref().map_or_else(Vec::new, Narrow::code);
    let image = image.strip_prefix(&pel_core::arm::bytes(&front)[..]);
    let image = image.ok_or("the image does not reduce its narrow arguments first")?;
    let code = pel_core::arm::inspect(image)?;
    let mut proof = pel_core::evidence::evidence(&code, sig)?;
    if let Some(model) = external {
        match pel_core::route(source, Goal::Outline)? {
            pel_core::Route::Tree(selected) => contract(&selected, source, out)?,
            pel_core::Route::Graph(mut unit) => {
                let applied = model.contract()?;
                unit.origins = Places::of(source).table(&applied.origins, '\t', 1);
                proof = pel_core::evidence::for_graph(applied, &proof);
                outline(&unit, out)?;
            }
        }
    }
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

fn has_invariant(lines: &[pel_core::parse::Line]) -> bool {
    use pel_core::parse::Stmt;
    lines.iter().any(|line| match &line.1 {
        Stmt::Invariant(claims) => !claims.is_empty(),
        Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => has_invariant(body),
        Stmt::If(_, yes, no) => has_invariant(yes) || has_invariant(no),
        _ => false,
    })
}

fn adopted(bytes: &[u8], source: &str, goal: Goal) -> Result<Box<Unit>, String> {
    let differs = "the image differs from the compiled control graph";
    let function = pel_core::parse::parse(source)?;
    let narrow = Narrow::of(&function)?;
    let front = narrow.as_ref().map_or_else(Vec::new, Narrow::code);
    if narrow.is_none() && matches!(goal, Goal::Proof | Goal::Apart) {
        if let Some(unit) = pel_core::flow::adopt::compaction(bytes, source, &function) {
            return Ok(unit);
        }
    }
    let body = bytes.strip_prefix(&pel_core::arm::bytes(&front)[..]);
    if body.is_none() {
        pel_core::flow::adopt::unreduced();
    }
    pel_core::flow::adopt::give(body.unwrap_or(bytes).to_vec());
    let [signature, direct, ..] = pel_core::flow::adopt::SHAPES;
    let read = |shape| {
        pel_core::flow::adopt::turn(shape);
        let next = pel_core::route(source, goal);
        let far = match pel_core::flow::adopt::reached() {
            _ if !function.hollow() && shape == signature => 0,
            far => far,
        };
        (next, far)
    };
    let mut guided = has_invariant(&function.body).then(|| read(direct));
    let mut found = guided.take_if(|(result, _)| {
        matches!(result, Ok(pel_core::Route::Graph(unit)) if unit.whole() && unit.image == bytes)
    });
    if found.is_none() {
        for shape in pel_core::flow::adopt::shapes(&function) {
            let trial = guided.take_if(|_| shape == direct);
            let (next, far) = trial.unwrap_or_else(|| read(shape));
            let done = matches!(&next, Ok(pel_core::Route::Graph(unit)) if unit.whole());
            let better = match &found {
                None => true,
                Some((made, near)) => done || made.is_err() && (next.is_ok() || far >= *near),
            };
            if better {
                found = Some((next, far));
            }
            if done {
                break;
            }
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

fn stopped(unit: &Unit) -> Option<String> {
    let pending = unit
        .lacking
        .iter()
        .map(|(n, text)| (*n, text.as_str()))
        .collect::<std::collections::BTreeMap<_, _>>();
    let origins = unit.origins.lines().filter_map(|row| {
        let mut cells = row.split('\t');
        let n = cells.next()?.parse::<usize>().ok()?;
        Some((n, cells.next()?, cells.next()?, *pending.get(&n)?))
    });
    let (number, line, kind, text) =
        origins.min_by_key(|(n, _, kind, text)| (*kind == "Lemma", text.is_empty(), *n))?;
    let kind = match kind {
        "Step" => "assertion".to_string(),
        _ => kind.to_lowercase(),
    };
    let key = format!("{number}\u{1f}");
    let goal = unit.reasons.lines().find_map(|row| row.strip_prefix(&key));
    let goal = goal.unwrap_or(text).split('\u{1f}').next()?;
    let condition = match goal.is_empty() {
        true => String::new(),
        false => format!(" ({goal})"),
    };
    Some(format!("line {line}: cannot prove {kind}{condition}"))
}

fn certificate(unit: &Unit, out: &Path, mapped: &mut bool) -> Result<(), String> {
    if unit.candidate.is_empty() {
        if unit.lacking.is_empty() {
            return Err(pel_core::OPEN.into());
        }
        let message =
            stopped(unit).unwrap_or_else(|| "the initial search left an open condition".into());
        *mapped = true;
        return Err(format!(
            "{message}\n  Retry with --without haste for a longer proof search."
        ));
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

fn focus(name: &str, action: &str) -> std::io::Result<()> {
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

    let edits = action != "focus";
    let mut feedback = (action == "goal-edits").then(pel_core::flow::Feedback::default);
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
                0 => {
                    let chosen = imports.focus(&text(&mut input)?, name);
                    match &mut feedback {
                        Some(watch) => {
                            heap::start();
                            chosen.and_then(|src| watch.search(src))
                        }
                        None => chosen,
                    }
                }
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

fn run(
    args: &[String],
    reply: &mut String,
    mapped: &mut bool,
    open: &mut bool,
) -> Result<(), String> {
    let mut argv = args.to_vec();
    let classify = argv.get(1).is_some_and(|a| a == "--report-open");
    if classify {
        argv.remove(1);
    }
    if argv.get(1).is_some_and(|a| a == "fixed-start") {
        let rooms = argv[2..]
            .iter()
            .map(|n| n.parse::<u32>())
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "invalid size for a fixed byte room")?;
        let bytes = pel_core::flow::LinuxEntry::startup(&rooms)?;
        return std::io::stdout()
            .write_all(&bytes)
            .map_err(|e| e.to_string());
    }
    if matches!(argv.as_slice(), [_, action] if action == "definitions") {
        return images::definitions().map_err(|e| e.to_string());
    }
    if let [_, action, name] = argv.as_slice() {
        if action == "projections" {
            return projections::serve(name).map_err(|e| e.to_string());
        }
        if action == "launch" {
            return launch::run(name, None).map_err(|e| e.to_string());
        }
        if action == "goal-edits" {
            POOL.start(pel_core::flow::workers())?;
            pel_core::flow::only::look(name);
        }
        if matches!(action.as_str(), "focus" | "edits" | "goal-edits") {
            return focus(name, action).map_err(|e| e.to_string());
        }
    }
    if let [_, action, name, system, names @ ..] = argv.as_slice() {
        if action == "launch" {
            let images = pel_core::flow::separate::Session::new(system, names)?;
            return launch::run(name, Some(images)).map_err(|e| e.to_string());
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
    if let [_, action, system, names @ ..] = argv.as_slice() {
        if action == "images" {
            return images::serve(system, names);
        }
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
            let input = match rest {
                [] => None,
                [input] => Some(fs::read_to_string(input).map_err(|e| e.to_string())?),
                _ => return Err("expected at most one source for a relation proof".into()),
            };
            let source = input.as_deref().map(pel_core::reference).transpose()?;
            let (policy, proof) = if action == "prefix" {
                let rule = pel_core::prefix::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            } else {
                let rule = pel_core::fold::Rule::parse(&text)?;
                (rule.policy(), source.as_ref().map(|m| rule.proof(m)))
            };
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            fs::write(dir.join("policy.thy"), policy).map_err(|e| e.to_string())?;
            if let (Some(input), Some(source), Some(proof)) = (input, source, proof) {
                let proof = pel_core::flow::local_client(&input, &source, proof?)?;
                fs::write(dir.join("client.thy"), proof).map_err(|e| e.to_string())?;
            }
            return Ok(());
        }
    }
    if let [_, action, image, source, out, inputs, result, extra @ ..] = argv.as_slice() {
        if action == "call-window" && extra.is_empty() {
            let bytes = fs::read(image).map_err(|e| e.to_string())?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let unit = pel_core::flow::adopt::call_window(&source, bytes, inputs, result)?;
            return certificate(&unit, Path::new(out), mapped);
        }
        if matches!(action.as_str(), "window" | "guided-window") {
            let bytes = fs::read(image).map_err(|e| e.to_string())?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let unit = pel_core::flow::adopt::slice(
                &source,
                bytes,
                inputs,
                result,
                match extra {
                    [] => "",
                    [list] => list.as_str(),
                    _ => return Err("expected one list of extra clobbers".into()),
                },
                action == "guided-window",
            )?;
            return certificate(&unit, Path::new(out), mapped);
        }
    }
    if let [_, action, image, source, out, stored @ ..] = argv.as_slice() {
        let goal = match action.as_str() {
            "prove" | "traversal" => Some(Goal::Proof),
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
                true if action == "traversal" => pel_core::flow::traversal(&source),
                true => pel_core::route(&source, goal),
                false => drafted,
            };
            if let Err(e) = &route {
                if action == "traversal" || pel_core::reference(&source).is_err() {
                    return Err(e.clone());
                }
            }
            if let Ok(pel_core::Route::Graph(unit)) = &route {
                if unit.image == bytes {
                    outline(unit, out)?;
                    return certificate(unit, out, mapped);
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
                match evidence(&bytes, &source, out, Some(&model)) {
                    Ok(()) => return Ok(()),
                    Err(e) if action == "traversal" => return Err(e),
                    Err(e) if strange.iter().any(|word| e.contains(word)) => {}
                    Err(e) => first = Some(e),
                }
            }
            let tree = matches!(route, Ok(pel_core::Route::Tree(_)));
            let unit = adopted(&bytes, &source, goal);
            let unit = unit.map_err(|e| first.filter(|_| tree).unwrap_or(e))?;
            outline(&unit, out)?;
            return certificate(&unit, out, mapped);
        }
    }
    if let [_, action, source, out, image] = argv.as_slice() {
        if action == "placed-inputs" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let image = fs::read(image).map_err(|e| e.to_string())?;
            let inputs = pel_core::flow::placed_inputs(&source, image)?;
            return save(Path::new(out), &[("inputs.bin", &inputs)]);
        }
        if action == "placed-execution" {
            POOL.start(pel_core::flow::workers())?;
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let image = fs::read(image).map_err(|e| e.to_string())?;
            let unit = pel_core::flow::placed(&source, image).inspect_err(|_| *open = classify)?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            outline(&unit, out)?;
            *open = classify && unit.candidate.is_empty();
            certificate(&unit, out, mapped)?;
            return picture(&unit, &source, out);
        }
    }
    if let [_, action, source, out, stored @ ..] = argv.as_slice() {
        let (launch, stored) = match (action.as_str(), stored) {
            (
                "process" | "process-rules" | "prefix-process" | "prefix-process-rules",
                [size, start],
            ) => {
                let size = size.parse::<u32>().map_err(|_| "invalid fixed room size")?;
                let bytes = fs::read(start).map_err(|e| e.to_string())?;
                let entry = pel_core::flow::LinuxEntry::new(size, &bytes)?;
                (Some(entry), &stored[2..])
            }
            _ => (None, stored),
        };
        if matches!(
            action.as_str(),
            "behavior" | "event-rules" | "process-rules" | "prefix-rules" | "prefix-process-rules"
        ) && stored.is_empty()
        {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let out = Path::new(out);
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            let behavior = match action.as_str() {
                "event-rules" => pel_core::flow::events(&source)?,
                "prefix-rules" => pel_core::flow::prefixes(&source, None)?,
                "prefix-process-rules" => {
                    pel_core::flow::prefixes(&source, Some(launch.ok_or("missing process entry")?))?
                }
                "process-rules" => {
                    pel_core::flow::process(&source, launch.ok_or("missing process entry")?)?
                }
                _ => pel_core::behavior(&source).inspect_err(|_| *open = classify)?,
            };
            return save(
                out,
                &[
                    ("symbol.txt", behavior.name.as_bytes()),
                    ("reference.thy", behavior.reference.as_bytes()),
                    ("demands.thy", behavior.demands.as_bytes()),
                ],
            );
        }
        let goal = match action.as_str() {
            "execution" if stored.is_empty() => Some(Goal::Execution),
            "events" if stored.is_empty() => Some(Goal::Events),
            "process" => launch.map(Goal::Process),
            "prefix-events" if stored.is_empty() => Some(Goal::Prefixes(None)),
            "prefix-process" => launch.map(|entry| Goal::Prefixes(Some(entry))),
            "whole" | "whole-traversal" => Some(Goal::Proof),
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
            let classify = classify && goal == Goal::Execution;
            let route = if action == "whole-traversal" {
                pel_core::flow::traversal(&source)
            } else {
                pel_core::route(&source, goal)
            }
            .inspect_err(|_| *open = classify)?;
            return match route {
                pel_core::Route::Graph(unit) => {
                    outline(&unit, out)?;
                    *open = classify && unit.candidate.is_empty();
                    certificate(&unit, out, mapped)?;
                    picture(&unit, &source, out)
                }
                pel_core::Route::Tree(model) => {
                    let code = pel_core::module::Program::parse(&source, &[])?.compile()?;
                    let bytes = instructions(&code, out)?;
                    evidence(&bytes, &source, out, None)?;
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
            *reply = pel_core::parse::module::told(&read(source)?, name, &used)?;
            reply.push('\n');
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
        if action == "page-body" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let model = pel_core::model::page_body(&source, name)?;
            let claim = model.contract()?;
            let memory = model.signature.has_writes();
            let out = Path::new(out);
            save(
                out,
                &[
                    ("page.kind", if memory { b"memory" } else { b"scalar" }),
                    ("reference.thy", claim.reference.as_bytes()),
                    ("demands.thy", claim.demands.as_bytes()),
                    ("source.thy", claim.proof.as_bytes()),
                ],
            )?;
            return match used {
                [] => Ok(()),
                [image] if !memory => {
                    let body = fs::read(image).map_err(|e| e.to_string())?;
                    let code = pel_core::arm::inspect(&body)?;
                    let proof = pel_core::evidence::evidence(&code, &model.signature)?;
                    save(out, &[("candidate.thy", proof.as_bytes())])
                }
                [image] => {
                    let body = fs::read(image).map_err(|e| e.to_string())?;
                    if body.is_empty() || !body.len().is_multiple_of(4) || body.len() > 4096 {
                        return Err("expected 1 to 1024 page body instructions".into());
                    }
                    let code = body
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|w| pel_core::arm::Insn::Plain(u32::from_le_bytes(*w)).term())
                        .collect::<Vec<_>>()
                        .join("\n");
                    save(out, &[("page.ops", code.as_bytes())])
                }
                _ => Err("expected page-body INPUT NAME OUTPUT [BODY]".into()),
            };
        }
        if action == "page-plan" {
            let [target, body] = used else {
                return Err("expected page-plan INPUT NAME OUTPUT TARGET BODY".into());
            };
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            let body = fs::read(body).map_err(|e| e.to_string())?;
            let plan = pel_core::flow::page_plan(&source, name, target, &body)?;
            return save(Path::new(out), &[("pages.tsv", plan.as_bytes())]);
        }
        if matches!(action.as_str(), "select" | "project" | "goals") {
            let read = |path: &String| fs::read_to_string(path).map_err(|e| e.to_string());
            let source = read(source)?;
            let used = used.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let used = used.iter().map(String::as_str).collect::<Vec<_>>();
            if action == "goals" {
                POOL.start(pel_core::flow::workers())?;
                pel_core::flow::only::look(name);
                let imports = pel_core::parse::module::Imports::new(&used);
                let chosen = imports.focus(&source, name)?;
                let places = Places::of(&chosen);
                let unit = pel_core::flow::compile(&chosen, Goal::Feedback)
                    .map_err(|e| places.told(&e))?;
                let left = places.table(&unit.left, '\t', 0);
                fs::create_dir_all(out).map_err(|e| e.to_string())?;
                return save(Path::new(out), &[("goals.tsv", left.as_bytes())]);
            }
            let select = if action == "project" {
                pel_core::parse::module::project
            } else {
                pel_core::parse::module::select
            };
            let chosen = select(&source, name, &used)?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            return fs::write(Path::new(out).join("chosen.pel"), chosen).map_err(|e| e.to_string());
        }
    }
    if let [_, action, source, out, used @ ..] = argv.as_slice() {
        if action == "entries" {
            let source = fs::read_to_string(source).map_err(|e| e.to_string())?;
            if used.is_empty() {
                let members = obligations::members(&source)?;
                save(Path::new(out), &[("members.tsv", members.as_bytes())])?;
                return Ok(());
            }
            let entries = pel_core::parse::module::Entries::new(&source, &[])?;
            fs::create_dir_all(out).map_err(|e| e.to_string())?;
            for (i, name) in used.iter().enumerate() {
                let (status, text) = match entries.body(name) {
                    Ok(text) => (0, text),
                    Err(error) => (1, error),
                };
                let target = Path::new(out).join(i.to_string());
                let bytes = [&[status][..], text.as_bytes()].concat();
                fs::write(target, bytes).map_err(|e| e.to_string())?;
            }
            return Ok(());
        }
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
            *reply = pel_core::parse::module::names(&source)?;
            reply.push('\n');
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
    if !callers.is_empty()
        && !compile
        && action != "page"
        && action != "definition-example"
        && action != "compile-isolated"
        && action != "whole-isolated"
        && action != "compile-library"
    {
        return Err("unexpected arguments".into());
    }
    let out = Path::new(out);
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let src = fs::read_to_string(input).map_err(|e| e.to_string())?;
    if action == "definition-equations" {
        let page = pel_core::parse::equations(&src)?;
        return save(out, &[("equations.peli", page.as_bytes())]);
    }
    if action == "definition-requires" {
        let proposal = pel_core::parse::suggest_requires(&src)?;
        let mut edits = String::new();
        for add in proposal.edits {
            edits.push_str(&format!(
                "{}\t{}\t{}\t{}\t{}\n",
                add.function, add.module, add.line, add.at, add.text
            ));
        }
        return save(
            out,
            &[
                ("suggestions.tsv", edits.as_bytes()),
                ("example.txt", proposal.example.as_bytes()),
                ("suggested.pel", proposal.source.as_bytes()),
            ],
        );
    }
    if action == "infer-stack" {
        let plan = pel_core::stack::infer(&src)?;
        let metadata = format!(
            "{}\t{}\t{}\n",
            plan.name,
            plan.bytes,
            u8::from(plan.inferred)
        );
        return save(
            out,
            &[
                ("library.pel", plan.library.as_bytes()),
                ("stack.tsv", metadata.as_bytes()),
                ("body.bin", &plan.image),
                ("facts.txt", plan.facts.as_bytes()),
            ],
        );
    }
    if action == "definition-example" {
        use std::io::Read;
        let [request] = callers else {
            return Err("expected one definition example request".into());
        };
        let mut text = String::new();
        fs::File::open(request)
            .and_then(|file| file.take(65537).read_to_string(&mut text))
            .map_err(|e| e.to_string())?;
        let report = pel_core::parse::definition_example(&src, &text)?;
        return save(out, &[("example.txt", report.as_bytes())]);
    }
    if action == "definition" {
        let definition = pel_core::parse::define(&src)?;
        return save(
            out,
            &[
                ("defined.pel", definition.source.as_bytes()),
                ("definition.peli", definition.interface.as_bytes()),
                ("model.pel", definition.executable.as_bytes()),
            ],
        );
    }
    if matches!(
        action.as_str(),
        "compile-isolated" | "whole-isolated" | "compile-library"
    ) {
        let [target, names @ ..] = callers else {
            return Err("choose a target and at least one function".into());
        };
        if names.is_empty() {
            return Err("select one or more functions".into());
        }
        let definition = if action == "whole-isolated" {
            POOL.start(pel_core::flow::workers())?;
            Some(pel_core::parse::define(&src)?.source)
        } else {
            None
        };
        let (unit, regions) = if action == "compile-isolated" {
            pel_core::flow::separate::program(&src, target, names)?
        } else {
            pel_core::flow::separate::joined(&src, target, names, definition.as_deref())?
        };
        if let Some(text) = &definition {
            save(out, &[("defined.pel", text.as_bytes())])?;
            outline(&unit, out)?;
            certificate(&unit, out, mapped)?;
        }
        picture(&unit, &src, out)?;
        let places = images::symbols(&regions);
        let mut calls = String::new();
        for region in regions {
            for call in region.calls {
                calls.push_str(&format!(
                    "{}\t{}\t{}\t{}\t{}\n",
                    region.name,
                    call.caller,
                    call.offset,
                    call.stack,
                    u8::from(call.keep)
                ));
            }
        }
        return save(
            out,
            &[
                ("symbols.tsv", places.as_bytes()),
                ("calls.tsv", calls.as_bytes()),
            ],
        );
    }
    if action == "window-page" {
        let policy = pel_core::window_policy(&src)?;
        return save(out, &[("policy.thy", policy.as_bytes())]);
    }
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
        let route = pel_core::route(&src, goal).inspect_err(|_| *open = classify && compile)?;
        if let pel_core::Route::Graph(unit) = route {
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
        let program =
            pel_core::module::Program::parse(&src, &stack).inspect_err(|_| *open = classify)?;
        let code = if action == "compile-scalar" {
            program.scalar()
        } else {
            program.compile()
        }
        .inspect_err(|_| *open = classify)?;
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
fn execute(argv: &[String]) -> Result<String, (u8, String)> {
    let mut mapped = false;
    let mut open = false;
    let mut reply = String::new();
    match run(argv, &mut reply, &mut mapped, &mut open) {
        Ok(()) => Ok(reply),
        Err(e) => {
            let texts = argv
                .iter()
                .skip(2)
                .filter_map(|p| fs::read_to_string(p).ok());
            let texts = texts.collect::<Vec<_>>();
            let marked = texts.iter().find(|text| text.starts_with(MARK));
            let places = Places::of(marked.map_or("", String::as_str));
            let whole = argv.get(1).is_some_and(|a| {
                matches!(
                    a.as_str(),
                    "select"
                        | "project"
                        | "entries"
                        | "goals"
                        | "focus"
                        | "edits"
                        | "goal-edits"
                        | "lemmas"
                        | "names"
                        | "told"
                )
            });
            let e = if whole { e } else { placed(&texts, e) };
            let told = if mapped { e } else { places.told(&e) };
            if heap::gave() {
                Err((1, heap::cause(&told)))
            } else {
                Err((if open { 3 } else { 1 }, told))
            }
        }
    }
}

fn main() -> ExitCode {
    pel_digest::parent::follow();
    let argv = env::args().collect::<Vec<_>>();
    if matches!(argv.as_slice(), [_, action] if action == "revisions") {
        if let Err(e) = revisions::serve() {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }
    match execute(&argv) {
        Ok(reply) => {
            if !reply.is_empty() {
                print!("{reply}");
            }
            ExitCode::SUCCESS
        }
        Err((code, message)) => {
            eprintln!("{message}");
            ExitCode::from(code)
        }
    }
}
