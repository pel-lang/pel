use crate::lower::{signature, take_loops, take_stops, Place};
use crate::modular::{declared, given, leaf, perms_of, post, unfolds};
use crate::syntax::Item;
use crate::Res;

pub(crate) fn updates(f: &crate::syntax::FnDef) -> bool {
    crate::lower::COMPACT_UPDATES.load(std::sync::atomic::Ordering::Relaxed)
        && !crate::sepgen::chosen()
        && f.ensures.iter().any(|e| {
            !crate::value::walk(e, &mut |a| !matches!(&a.kind, crate::syntax::ExprKind::Call(op, _) if op == "#put"))
        })
}

pub(crate) fn bulk_update(printed: &str) -> bool {
    !crate::sepgen::chosen()
        && printed.contains("(Strb ")
        && printed.contains("Ext (Ldsr 3 0 ")
        && printed.contains("(Branch ")
}

pub(crate) fn bulk_suffix(printed: &str) -> bool {
    bulk_update(printed) && printed.contains("(Subi ") && printed.contains("Ext (Ldsr 3 1 ")
}

pub(crate) fn repeated_byte(printed: &str) -> bool {
    bulk_update(printed) && printed.contains("Ext (LogI 1 1 ")
}

pub(crate) fn range_update(printed: &str) -> bool {
    let earlier = matches!(std::env::var("PEL_OPT").as_deref(), Ok("basic" | "flow"));
    bulk_update(printed) || !earlier && !crate::sepgen::chosen() && printed.contains("(Strb ") && printed.contains("(Add ")
}

fn written_post(name: &str, n: usize, x: &str, specs: &str) -> String {
    let m = n + 1;
    format!(
        "have seen \"sq_of (r {m}) (\\j. h (r {n} + j)) = s_{x}\" {{ apply sq_ext >> {{ {{ simp []; auto }} | {{ intro; auto }} }} }}; \
         simp [at_def, written_slice, written_offset, written_first, written_div_2, written_div_3, written_div_4, written_div_5, written_div_6, written_div_7, seen, {name}_ensures_def]; \
         conjs >> {{ {{ repeat {{ apply upd_low {{ arith }} }}; intro; simp }} | \
         {{ repeat {{ apply written_frame {{ arith }} {{ arith }} }}; intro; simp }} | \
         {{ simp [{specs}written_at, add_eq_self]; {{ {{ intro; ifs >> arith }} | auto 300 }} }} | auto 300 }}"
    )
}

pub fn proof_calls(face: &[Item], items: &mut [Item], known: &[Item]) -> Res<()> {
    let declarations = known.iter().chain(face.iter().filter(|i| !matches!(i, Item::Fn(f) if !f.ghost)));
    let module = declarations.chain(items.iter());
    let mut lemmas = Vec::new();
    for item in module.clone() {
        if let Item::Fn(f) = item {
            if f.ghost {
                if f.trusted || f.body.is_none() {
                    return Err(format!("line {}: {} needs a proof body", f.line, f.name));
                }
                lemmas.push(f.clone());
            }
        }
    }
    if lemmas.is_empty() {
        return Ok(());
    }
    let module = crate::spectype::check(&[], &module.cloned().collect::<Vec<_>>())?;
    crate::elab::check("module", &module)?;
    crate::lower::lemma_calls(items, &lemmas)
}

pub fn supported(face: &[Item], items: &[Item], known: &[Item]) -> bool {
    let _ = take_loops();
    let ok = leaf(face, items, known).is_ok();
    let _ = take_loops();
    ok
}

pub fn code(face: &[Item], items: &[Item], known: &[Item]) -> Res<String> {
    planned(face, items, known).map(|p| p.0)
}

pub(crate) fn planned(face: &[Item], items: &[Item], known: &[Item]) -> Res<(String, crate::opt::Hints)> {
    leaf_plan(face, items, known).map(|(code, hints, _)| (code, hints))
}

pub(crate) fn leaf_plan(face: &[Item], items: &[Item], known: &[Item]) -> Res<(String, crate::opt::Hints, Vec<Option<crate::lower::LoopPlan>>)> {
    let f = declared(face)?;
    let name = format!("pel_{}", f.name);
    let _ = (take_loops(), crate::lower::take_heads());
    let (text, exit) = crate::modular::lowered_leaf(face, items, known)?;
    let plans = crate::lower::take_plans();
    let exits = plans.iter().flatten().fold(exit.map_or(0, crate::lower::flag), |mask, p| mask | p.mask());
    let mut keep = 0;
    for (i, (_, scope)) in crate::lower::take_heads().into_iter().enumerate() {
        for (n, place) in scope {
            if plans.get(i).and_then(Option::as_ref).is_some_and(|p| p.is_guard(&n)) {
                continue;
            }
            match place {
                Place::Local(n) | Place::Truth(n) | Place::Param(n) if n < 16 => keep |= 1 << n,
                Place::Slice(n, _) | Place::Unique(n, _) if n < 15 => keep |= 3 << n,
                _ => {}
            }
        }
    }
    let mut shared_bytes = 0;
    let mut shared_copy = 0;
    if f.params.iter().any(|(_, ty)| matches!(ty, crate::syntax::Type::Slice(false, t, _) if t == "u8")) {
        let signature = crate::lower::signature(f)?;
        for r in signature.shared {
            if r < 16 && !signature.wide.contains(&r) {
                if signature.unique.is_empty() {
                    shared_bytes |= 1 << r;
                } else {
                    shared_copy |= 1 << r;
                }
            }
        }
    }
    let writable_bytes = if f.params.iter().any(|(_, ty)| matches!(ty, crate::syntax::Type::Slice(true, t, _) if t == "u8")) {
        let signature = crate::lower::signature(f)?;
        match signature.unique.as_slice() {
            [n] if *n < 16 && !signature.wide.contains(n) => 1 << n,
            _ => 0,
        }
    } else {
        0
    };
    let (mut shared_words, mut writable_words) = (0, 0);
    if crate::opt::sep_pairs() && f.params.iter().any(|(_, ty)| matches!(ty, crate::syntax::Type::Slice(true, t, _) if t == "u64")) {
        let signature = crate::lower::signature(f)?;
        if let [n] = signature.unique.as_slice() {
            if *n < 16 && signature.wide.contains(n) {
                writable_words = 1 << n;
                for r in signature.shared {
                    if r < 16 && signature.wide.contains(&r) {
                        shared_words |= 1 << r;
                    }
                }
            }
        }
    }
    let hints = crate::opt::Hints {
        shared_bytes,
        shared_copy,
        writable_bytes,
        shared_words,
        writable_words,
        leaf: Some(crate::opt::Leaf { keep, exits }),
        scalar: f.params.iter().all(|(_, t)| matches!(t, crate::syntax::Type::Name(_, None))),
        ..Default::default()
    };
    let installed = format!("theorem {name}_installed");
    let blocks: Vec<&str> = text
        .split("\n\n")
        .filter(|b| {
            let t = b.trim_start();
            !t.starts_with("theorem") || t.starts_with(&installed)
        })
        .collect();
    Ok((format!("{}\n\nprint {name}_code;\n{}", blocks.join("\n\n"), marked(&name, "com", &blocks)), hints, plans))
}

pub(crate) fn marked(name: &str, kind: &str, blocks: &[&str]) -> String {
    let com = blocks.iter().find(|b| b.trim_start().starts_with(&format!("define {name}_{kind} ")));
    let eval = blocks.iter().find(|b| b.trim_start().starts_with(&format!("evaluate {name}_code ")));
    let (Some(com), Some(eval)) = (com, eval) else { return String::new() };
    let (preds, text) = asserts(com);
    if preds.is_empty() {
        return String::new();
    }
    let rename = |t: &str| {
        let t = ident_replace(t, &format!("{name}_{kind}"), &format!("{name}_m{kind}"));
        let t = ident_replace(&t, &format!("{name}_{kind}_def"), &format!("{name}_m{kind}_def"));
        let t = ident_replace(&t, &format!("{name}_code"), &format!("{name}_marked"));
        ident_replace(&t, &format!("{name}_compiled"), &format!("{name}_markedc"))
    };
    format!("\n{}\n\n{}\n\nprint {name}_marked;\n", rename(&text), rename(eval))
}

pub(crate) const MARK: usize = 64000;

pub(crate) fn asserts(com: &str) -> (Vec<String>, String) {
    let open = "(Assert (\\s l a. ";
    let (mut preds, mut out, mut rest) = (vec![], String::new(), com);
    while let Some(i) = rest.find(open) {
        out += &rest[..i];
        let inner = &rest[i + open.len()..];
        let mut depth = 0usize;
        let mut end = inner.len();
        for (j, ch) in inner.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = j;
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        out += &format!("(Assign 9 (Lit {}))", MARK + preds.len());
        preds.push(inner[..end].to_string());
        rest = inner.get(end + 2..).unwrap_or("");
    }
    (preds, out + rest)
}

pub(crate) type Marks = (Vec<(usize, String, u32)>, Vec<u32>, Vec<u32>, Vec<u32>);

pub(crate) fn marks(name: &str, kind: &str, text: &str, printed: &str) -> Res<(String, Marks)> {
    let lines = crate::lower::take_lines();
    let of = |k: char| -> Vec<u32> { lines.iter().filter(|l| l.0 == k).map(|l| l.1).collect() };
    let (asserted, loops, calls, returns) = (of('a'), of('l'), of('c'), of('r'));
    let tag = format!("print {name}_marked");
    let main: String = printed.lines().filter(|l| !l.starts_with(&tag)).collect::<Vec<_>>().join("\n");
    let com = text.split("\n\n").find(|b| b.trim_start().starts_with(&format!("define {name}_{kind} "))).unwrap_or("");
    let (preds, _) = asserts(com);
    if preds.is_empty() {
        return Ok((main, (vec![], loops, calls, returns)));
    }
    let known = asserted.len() == preds.len();
    let line = printed.lines().find(|l| l.starts_with(&tag)).ok_or("direct: the marked code is missing")?;
    let list: Vec<&str> = line.split("Cons ").skip(1).collect();
    let mut out = vec![];
    for (j, p) in preds.into_iter().enumerate() {
        let key = format!("(Movz 10 {})", MARK + j);
        if main.contains(&key) {
            return Err("direct: the code uses a marker number".into());
        }
        let at = list.iter().position(|i| i.trim().starts_with(&key)).ok_or("direct: an assert marker is missing")?;
        out.push((4 * (at - 2 * j), p, if known { self::nth(&lines, j) } else { 0 }));
    }
    if list.len() != main.split("Cons ").count() - 1 + 2 * out.len() {
        return Err("direct: the marked code has an unexpected size".into());
    }
    Ok((main, (out, loops, calls, returns)))
}

fn nth(lines: &[(char, u32)], j: usize) -> u32 {
    lines.iter().filter(|l| l.0 == 'a').nth(j).map(|l| l.1).unwrap_or(0)
}

pub(crate) fn ident_replace(text: &str, from: &str, to: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(from) {
        let before = rest[..i].chars().last().or(out.chars().last());
        let after = rest[i + from.len()..].chars().next();
        out += &rest[..i];
        if before.is_some_and(word) || after.is_some_and(word) {
            out += from;
        } else {
            out += to;
        }
        rest = &rest[i + from.len()..];
    }
    out + rest
}

pub(crate) fn reads(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("((a ") {
        out += &rest[..i];
        let after = &rest[i + 4..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        let tail = &after[digits.len()..];
        if digits.is_empty() || !tail.starts_with(") ") {
            out += "((a ";
            rest = after;
            continue;
        }
        let body = &tail[2..];
        let mut depth = 0usize;
        let mut end = None;
        for (j, ch) in body.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = Some(j);
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        let Some(end) = end else {
            out += "((a ";
            rest = after;
            continue;
        };
        let index = reads(&body[..end]);
        match digits.parse::<usize>().is_ok_and(crate::lower::is_wide) {
            true if index.contains(' ') => out += &format!("(load 8 h1 (r {digits} + 8 * ({index})))"),
            true => out += &format!("(load 8 h1 (r {digits} + 8 * {index}))"),
            false => out += &format!("(h1 (r {digits} + {index}))"),
        }
        rest = &body[end + 1..];
    }
    out + rest
}

struct Layout {
    heads: Vec<usize>,
    size: usize,
}

fn layout(printed: &str) -> Res<Layout> {
    let instrs: Vec<&str> = printed.split("Cons ").skip(1).collect();
    let mut loops = vec![];
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(rest) = ins.strip_prefix("(Branch ") {
            let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            let off: u128 = digits.parse().map_err(|_| "direct: a branch offset")?;
            if off >= 1 << 63 {
                let back = (1u128 << 64) - off;
                let head = (4 * i as u128).checked_sub(back).ok_or("direct: a jump before the code")? as usize;
                loops.push((head, 4 * i));
            }
        }
    }
    if let Some(r) = crate::opt::rotated(&crate::caller::instrs(printed)) {
        loops.push((4 * r.check, 4 * r.tail));
    }
    loops.sort();
    let mut heads: Vec<usize> = loops.iter().map(|l| l.0).collect();
    heads.dedup();
    Ok(Layout { heads, size: 4 * instrs.len() })
}

#[derive(Clone, Copy)]
pub enum Door<'a> {
    Own,
    Given(&'a str, Option<&'a str>),
    Goal(Option<&'a str>),
}

pub fn proof(face: &[Item], items: &[Item], known: &[Item], printed: &str) -> Res<String> {
    made(face, items, known, printed, Door::Own)
}

pub fn door(face: &[Item], items: &[Item], known: &[Item], printed: &str, door: Door) -> Res<String> {
    made(face, items, known, printed, door)
}

fn selection(name: &str, pick: crate::opt::Choice, defs: &str) -> String {
    let [a, b] = pick.compare;
    let mut used = pick.compare.into_iter().chain(pick.arms).collect::<Vec<_>>();
    used.sort_unstable();
    used.dedup();
    let mut proof = String::from("  have lim \"!y. r y < WORD\" { assumption }\n");
    let mut rules = String::from("aholds_def");
    for reg in used {
        proof += &format!(
            "  have bound{reg} \"r {reg} < WORD\" {{ apply lim }}\n  \
             have red{reg} \"MOD (r {reg}) WORD = r {reg}\" {{ apply arith_mod \"r {reg}\" \"WORD\" \"0\" \"r {reg}\" >> arith }}\n"
        );
        rules += &format!(", red{reg}");
    }
    let test = match pick.condition {
        0 => format!("cases \"r {a} = r {b}\""),
        2 => format!("cases \"r {b} <= r {a}\""),
        _ => {
            let s = 1u64 << 63;
            proof += &format!(
                "  have ge \"(aneg 1 (MOD (asum 1 1 (r {a}) (r {b}) T) (alim 1)) <=> aov 1 1 (r {a}) (r {b}) T) <=> \
                (r {a} < {s} <=> r {b} < {s}) /\\ r {b} <= r {a} \\/ r {a} < {s} /\\ {s} <= r {b}\" {{ apply a64_sub_ge >> assumption }}\n"
            );
            rules += ", ge";
            format!("cases \"r {a} < {s}\" >> cases \"r {b} < {s}\" >> cases \"r {b} <= r {a}\"")
        }
    };
    proof += &format!(
        "  run_to \"r 30\" [{rules}] >> {{\n    \
         at_pc \"r 30\"; apply reach_here; simp [at_def, UPDATE_def]; conjs >> {{\n      \
         {{ intro; have a \"~(y = 0)\" {{ arith }}; simp [a] }}\n    \
         | {{ unfold [{name}_ensures_def]; simp_all [{rules}]; {test} >> auto 300 {defs} }} }} }}"
    );
    proof
}

fn made(face: &[Item], items: &[Item], known: &[Item], printed: &str, door: Door) -> Res<String> {
    let own = matches!(door, Door::Own);
    let f = declared(face)?;
    let g = signature(f)?;
    let name = format!("pel_{}", f.name);
    let _ = take_loops();
    let _ = take_stops();
    let _ = crate::lower::take_lines();
    let _ = crate::lower::take_heads();
    let _ = crate::lower::take_points();
    let text = leaf(face, items, known)?;
    let mut stops = take_stops();
    let at_heads = crate::lower::take_heads();
    let at_points = crate::lower::take_points();
    let link = std::env::var("PEL_LINK").ok().and_then(|_| crate::oblige::link(&f.name));
    let (main, marks) = marks(&name, "com", &text, printed)?;
    let printed = main.as_str();
    let used = own.then(|| crate::opt::registers(&crate::caller::instrs(printed))).flatten();
    if let Some(mask) = used {
        for stop in &mut stops {
            *stop = stop.filter(|&reg| reg >= 32 || mask & (1 << reg) != 0);
        }
    }
    let loops = crate::lower::take_leaf_loops(used);
    let Layout { heads, size } = layout(printed)?;
    if own && loops.len() != heads.len() {
        return Err(format!("direct: {} loops in the source and {} in the code", loops.len(), heads.len()));
    }
    let specs = unfolds(&[known, face, items]);
    let defs = |extra: &str| format!("[{}]", format!("{specs}diff_cancel, diff_cancel2, {extra}").trim_end_matches([',', ' ']));
    let (_, spec_facts, actual) = given(f, &g);
    let actual = actual.join(" ");
    let mut vars = String::new();
    let mut hyp = vec![
        format!("installed {name}_code f q"),
        format!("q + {size} < WORD"),
        "(!y. r y < WORD)".to_string(),
        "(!p. h p < 256)".to_string(),
    ];
    let mut slots = vec![];
    let mut shared = vec![];
    let mut unique = None;
    let mut owned: Vec<usize> = vec![];
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(n, _) | Place::Unique(n, _) => {
                let m = n + 1;
                vars += &format!(" (s_{x}:seq)");
                if g.wide.contains(n) {
                    hyp.push(format!("r {n} + 8 * r {m} < WORD"));
                    hyp.push(format!("(!p. r {n} <= p /\\ p < r {n} + 8 * r {m} ==> R p)"));
                    hyp.push(format!("(!i. i < r {m} ==> load 8 h (r {n} + 8 * i) = sq_at s_{x} i)"));
                } else {
                    hyp.push(format!("r {n} + r {m} < WORD"));
                    hyp.push(format!("(!i. i < r {m} ==> R (r {n} + i) /\\ h (r {n} + i) = sq_at s_{x} i)"));
                }
                slots.push(format!("k {n} = r {n} /\\ k {m} = r {m}"));
                match &g.before[x] {
                    Place::Unique(..) => {
                        match g.wide.contains(n) {
                            true => hyp.push(format!("(!p. r {n} <= p /\\ p < r {n} + 8 * r {m} ==> W p)")),
                            false => hyp.push(format!("(!i. i < r {m} ==> W (r {n} + i))")),
                        }
                        owned.push(*n);
                        unique = unique.or(Some((*n, x.clone())));
                    }
                    _ => shared.push((*n, x.clone())),
                }
            }
            Place::Param(n) => slots.push(format!("k {n} = r {n}")),
            _ => {}
        }
    }
    hyp.extend(spec_facts.iter().filter(|t| !t.starts_with("read") && !t.contains(" V (") && !t.contains(" V p)")).cloned());
    hyp.push(format!("{name}_requires {actual}"));
    let hyp = hyp.join(" /\\\n  ");
    let many = owned.len() >= crate::modular::MANY;
    let heldo: Vec<crate::owner::Owner> = owned.iter().map(|n| crate::owner::Owner::of(*n, g.wide.contains(n))).collect();
    let areas = crate::owner::spans(&heldo, "r");
    let frame = match &unique {
        Some(_) if many => format!("kept {areas} h1 h"),
        Some((n, _)) if g.wide.contains(n) => format!("(!p. ~(r {n} <= p /\\ p < r {n} + 8 * r {}) ==> h1 p = h p)", n + 1),
        Some((n, _)) => format!("(!p. ~(r {n} <= p /\\ p < r {n} + r {}) ==> h1 p = h p)", n + 1),
        None => "(!p. h1 p = h p)".to_string(),
    };
    let written = unique
        .as_ref()
        .map(|(n, _)| match g.wide.contains(n) {
            true => format!(" (sq_of (r {}) (\\i. load 8 h1 (r {n} + 8 * i)))", n + 1),
            false => format!(" (sq_of (r {}) (\\i. h1 (r {n} + i)))", n + 1),
        })
        .unwrap_or_default();
    let written = match many {
        true => heldo.iter().map(|o| format!(" {}", o.view("h1"))).collect(),
        false => written,
    };
    let ens = post(f, &format!("{actual}{written}"), "(k 0)")?;
    let mut rets: Vec<Option<String>> = vec![];
    for (_, _, r) in &loops {
        rets.push(match r {
            Some((d, v)) => Some(format!("k {d} = 1 /\\ {}", post(f, &format!("{actual}{written}"), &format!("(k {v})"))?)),
            None => None,
        });
    }
    let kept = if printed.contains("(Vector (") { "16 <= y /\\ y < 64 \\/ 192 <= y" } else { "16 <= y" };
    let fin_body = format!("p1 = r 30 /\\ (!y. {kept} ==> k y = r y) /\\ {frame} /\\ {ens}");
    let fin = format!("(\\k z1 c1 p1 h1. {fin_body})");
    let disj = |preds: &[String], u: &str| -> String {
        preds.iter().map(|p| format!("at {u} {p}")).collect::<Vec<_>>().join(" \\/ ")
    };
    let opens = format!(
        "  have t \"installed {name}_code f q\" {{ assumption }}\n  \
         unfold_at t [{name}_code_def, installed_def, add_assoc]\n  \
         have rq \"{name}_requires {actual}\" {{ assumption }}\n  \
         unfold_at rq [{name}_requires_def]\n"
    );
    let names: String = f
        .params
        .iter()
        .filter(|(x, _)| matches!(g.before[x], Place::Slice(..) | Place::Unique(..)))
        .map(|(x, _)| format!(" \"s_{x}\""))
        .collect();
    let given_all = format!("\"f\" \"R\" \"W\" \"q\" \"r\" \"z\" \"c\" \"h\" \"nf\" \"vf\"{names}");
    let binders = 8 + f.params.iter().filter(|(x, _)| matches!(g.before[x], Place::Slice(..) | Place::Unique(..))).count() + 1;
    let mut frame_reads = String::new();
    for (n, x) in &shared {
        let m = n + 1;
        if g.wide.contains(n) {
            let same = match &unique {
                Some((u, _)) => {
                    let eu = match g.wide.contains(u) {
                        true => format!("8 * r {}", u + 1),
                        false => format!("r {}", u + 1),
                    };
                    format!(
                        "{{ {{ have ap \"~(r {u} <= j /\\ j < r {u} + {eu})\" {{ apply wide_apart \"r {u}\" \"{eu}\" \"r {n}\" \"8 * r {m}\" \"i\" \"j\" >> {{ assumption | arith }} }}; have fr \"!p. ~(r {u} <= p /\\ p < r {u} + {eu}) ==> h1 p = h p\" {{ assumption }}; apply fr; assumption }} | auto }}"
                    )
                }
                None => "auto".to_string(),
            };
            frame_reads += &format!(
                "  have rd_{x} \"!i. i < r {m} ==> load 8 h1 (r {n} + 8 * i) = sq_at s_{x} i\" {{ intro; \
                 have e \"load 8 h1 (r {n} + 8 * i) = load 8 h (r {n} + 8 * i)\" {{ apply load_same; intro; {same} }}; rewrite [e]; auto }}\n"
            );
            continue;
        }
        frame_reads += &match &unique {
            Some(_) if many => {
                let free = owned.iter().fold("apply free_open".to_string(), |p, _| {
                    format!("apply free_span >> {{ assumption | {{ {p} }} | {{ intro; auto }} }}")
                });
                format!(
                    "  have rd_{x} \"!i. i < r {m} ==> h1 (r {n} + i) = sq_at s_{x} i\"\n    \
                     {{ apply kept_read \"{areas}\" \"h1\" \"h\" \"r {n}\" \"r {m}\" \"sq_at s_{x}\" >> {{ assumption | {{ {free} }} | {{ intro; auto }} | auto }} }}\n"
                )
            }
            Some((u, _)) => format!(
                "  have rd_{x} \"!i. i < r {m} ==> h1 (r {n} + i) = sq_at s_{x} i\"\n    \
                 {{ apply frame_read \"h1\" \"h\" \"r {u}\" \"r {}\" \"r {n}\" \"r {m}\" \"sq_at s_{x}\" >> {{ assumption | {{ intro; auto }} | auto }} }}\n",
                u + 1
            ),
            None => format!("  have rd_{x} \"!i. i < r {m} ==> h1 (r {n} + i) = sq_at s_{x} i\" {{ intro; auto }}\n"),
        };
    }
    let shows = format!("unfold [{specs}diff_cancel]; conjs >> {{ assumption | arith | {{ simp [diff_cancel, diff_cancel2]; assumption }} | {{ intro; auto }} }}");
    let sized: Vec<(String, usize)> = f
        .params
        .iter()
        .filter_map(|(x, _)| match g.before.get(x) {
            Some(Place::Slice(n, _) | Place::Unique(n, _)) => Some((x.clone(), *n)),
            _ => None,
        })
        .collect();
    let lens = format!(
        "{{ antisym; simp_all [diff_cancel2]; {}unfold [{name}_ensures_def, {}]; {{ {{ focus [pre, inv, rd]; auto 300 {d0} }} | auto {d0} | {{ conjs >> {{ assumption | arith | {{ intro; auto }} | auto {d0} }} }} }} }}",
        sized.iter().map(|(x, n)| format!("have sl{n} \"sq_len s_{x} = r {}\" {{ assumption }}; ", n + 1)).collect::<String>(),
        sized.iter().map(|(_, n)| format!("sl{n}")).collect::<Vec<_>>().join(", "),
        d0 = defs("")
    );
    let ens_tac = format!(
        "{{ {{ focus [pre, inv, rd]; auto 300 {e} }} | {{ focus [pre, inv, rd]; auto 300 {ew} }} | auto {} | {lens} | {{ antisym; simp_all [diff_cancel2]; unfold [{name}_ensures_def]; \
         conjs >> {{ assumption | arith | {{ intro; auto }} | {{ right; {shows} }} | {{ intro; {shows} }} | {{ left; conjs >> {{ assumption | arith | auto {} }} }} | {{ focus [pre, inv, rd]; auto 300 {} }} | auto {} }} }} }}",
        defs(&format!("{name}_ensures_def")),
        defs(""),
        defs(""),
        defs(""),
        e = defs(&format!("{name}_ensures_def")),
        ew = defs(&format!("{name}_ensures_def, WORD_def"))
    );
    let apq = crate::caller::apart_names(f, &g);
    let lone = g.unique.len() < crate::modular::MANY;
    let ens_tac = match apq.is_empty() {
        true => ens_tac,
        false => {
            let new = format!(
                "{{ unfold [{name}_ensures_def]; simp [sq_at_of_if, {}, storeq_k0, storeq_k1, storeq_k2, storeq_k3]; conjs >> {{ assumption | arith | {{ intro; auto }} | {{ apply rdqm; {{ arith | {{ unfold [WORD_def]; arith }} }} }} | {{ focus [pre, rd, asm, rin, rdw, apq]; auto 300 {} }} | {{ focus [pre, rd, asm, rin, rdw, apq]; auto 300 {} }} | auto {} }} }}",
                apq.join(", "),
                defs(""),
                defs("WORD_def"),
                defs("")
            );
            match lone {
                true => format!("{ens_tac} | {new}"),
                false => format!("{new} | {ens_tac}"),
            }
        }
    };
    let mut out = String::new();
    let d = defs("");
    let au = format!("{{ close | decide | {{ intro; close }} | {{ intro; decide }} | {{ focus [pre, inv, rd]; auto 300 {d} }} | auto 300 {d} }}");
    let wq = match unique.as_ref().is_some_and(|(n, _)| g.wide.contains(n)) {
        true => format!("{{ simp [storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_k4, storeq_k5, storeq_k6, storeq_k7, storeq_k8, storeq_k9, storeq_k10, storeq_k11, storeq_k12, storeq_k13, storeq_k14, storeq_k15, storeq_at]; {au} }} | "),
        false => String::new(),
    };
    let held = |deep: usize| -> String {
        (0..owned.len())
            .map(|i| format!("{{ {}apply held_here >> arith }}", "apply held_next; ".repeat(i)))
            .collect::<Vec<_>>()
            .join(" | ")
            .repeat(deep.min(1))
    };
    let wq = match apq.is_empty() {
        true => wq,
        false if lone => format!("{wq}{{ simp [{}, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_at]; {au} }} | ", apq.join(", ")),
        false => format!("{{ simp [{}, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_at]; {au} }} | {wq}", apq.join(", ")),
    };
    let wq = match many {
        true => {
            let h = held(1);
            format!(
                "{{ apply kept_upd >> {{ {{ apply kept_upd >> {{ {{ apply kept_upd >> {{ assumption | {h} }} }} | assumption | {h} }} }} | assumption | {h} }} }} | {wq}"
            )
        }
        false => wq,
    };
    let offset = if range_update(printed) {
        " | { apply_pred upd_pred_offset >> { assumption | auto 300 } }"
    } else {
        ""
    };
    let alts = format!(
        "{{ repeat {{ apply upd_low {{ arith }} }}; assumption }} | {{ apply upd_inside >> {{ {{ apply upd_inside >> {{ {{ apply upd_inside >> {{ assumption | arith }} }} | assumption | arith }} }} | assumption | arith }} }} | \
         {{ apply done_lt0; arith }} | {{ simp [update_at]; apply done_lt0; arith }} | \
         {{ apply done_lt1 >> {{ arith | {{ apply diff_down; arith }} }} }} | {{ simp [update_at]; apply done_lt1 >> {{ arith | {{ apply diff_down; arith }} }} }} | \
         {{ apply_pred upd_pred0 >> {{ assumption | {au} }} }}{offset} | {{ apply_upd upd_out >> {{ {{ intro; arith }} | assumption | {au} }} }} | \
         {{ apply_upd upd_any >> {au} }} | {{ apply diff_down; arith }} | arith | assumption | \
         {{ apply all_next0 >> {{ assumption | {au} }} }} | {wq}{au}{sv}",
        sv = match (crate::spectype::sliced(&[known, face, items]), crate::lower::frames(&[known, face, items])) {
            (false, list) if list.is_empty() => String::new(),
            (_, list) if list.is_empty() => format!(" | {{ simp [UPDATE_def]; auto 300 {} }}", defs("UPDATE_def")),
            (_, list) => format!(" | {{ simp [{}, arith_le_refl]; {{ {au} | auto 300 {} }} }} | {{ simp [UPDATE_def]; auto 300 {} }}", list.join(", "), defs("UPDATE_def"), defs("UPDATE_def")),
        }
    );
    let alts = match many {
        true => {
            let mut pairs = vec![];
            for (i, a) in owned.iter().enumerate() {
                for b in &owned[i + 1..] {
                    pairs.push(format!("{{ intro; cases presep{a}x{b} {{ arith }} {{ arith }} {{ arith }} {{ arith }} }}"));
                }
            }
            let apart = pairs.join(" | ");
            let mut prefix = String::new();
            if many {
                let mut peel = "assumption".to_string();
                for _ in 0..owned.len() {
                    peel = format!(
                        "{{ apply_upd upd_far >> {{ {apart} | {peel} }} }} | \
                         {{ apply_pred upd_pred0 >> {{ {peel} | {{ focus [pre, inv, rd]; auto 300 [UPDATE_def] }} }} }} | assumption"
                    );
                }
                prefix = format!("{peel} | ");
            }
            format!(
                "{prefix}{{ apply_upd upd_far >> {{ {apart} | {alts} }} }} | \
                 {{ apply_pred upd_pred0 >> {{ {{ apply_upd upd_far >> {{ {apart} | assumption | {au} }} }} | {{ focus [pre, inv, rd]; auto 300 [UPDATE_def] }} | {au} }} }} | {alts}"
            )
        }
        false => alts,
    };
    let bulk = bulk_update(printed);
    let alts = if bulk {
        "{ repeat { apply bulk_byte { auto 30 } }; assumption } | \
         { repeat { apply written_frame { arith } { arith } }; assumption } | \
         { apply_pred bulk_prefix_8 >> { assumption | auto 22 } } | \
         { apply_pred bulk_prefix_at_8 >> { assumption | auto 22 } } | \
         { intro; apply bulk_away { intro; arith }; repeat { apply bulk_away { intro; arith } }; auto 22 } | \
         { intro1; intro_role within; intro_role outside; cases outside_0 >> { repeat { apply bulk_away { intro; arith } }; auto 22 } } | \
         { repeat { apply upd_low { arith } }; assumption } | \
         { apply_pred bulk_prefix_1 >> { assumption | auto 22 } } | \
         { apply_pred bulk_prefix_at_1 >> { assumption | auto 22 } } | \
         { apply diff_down; arith } | assumption | arith | close | decide".to_string()
    } else {
        alts
    };
    let alts = if bulk_suffix(printed) {
        let suffix = "{ apply_pred bulk_suffix_at_8 >> { assumption | auto 30 | { intro; focus [inv]; auto 100 } } } | \
                      { apply_pred bulk_suffix_at_1 >> { assumption | auto 30 | { intro; focus [inv]; auto 100 } } } | \
                      { intro1; intro_role within; intro_role outside; cases outside_0 >> { repeat { apply bulk_away { intro; arith } }; focus [inv, within, outside]; auto 100 } }";
        format!("{suffix} | {alts}")
    } else {
        alts
    };
    let backs: Vec<String> = rets
        .iter()
        .map(|r| match r {
            Some(_) => format!(
                "{{ left; conjs >> {{ {alts} }} }} | {{ right; conjs >> {{ assumption | arith | {ens_tac} }} }} | \
                 {{ focus [pre, inv, rd]; unfold [{name}_ensures_def]; auto 300 {d} }} | {alts}"
            ),
            None => alts.clone(),
        })
        .collect();
    let leaf = crate::caller::Leaf {
        bulk,
        repeated_byte: repeated_byte(printed),
        update: unique.as_ref()
            .filter(|(b, _)| owned.len() == 1 && !g.wide.contains(b) && updates(f))
            .map(|(b, x)| written_post(&name, *b, x, &specs)),
        ens: ens_tac.clone(),
        backs,
        frame: ident_replace(&frame, "h1", "@H@"),
        written: ident_replace(&written, "h1", "@H@"),
        actual: actual.clone(),
        heads: at_heads,
        points: at_points,
        link: link.clone(),
    };
    let select = printed.contains("Ext (Csel ").then(|| crate::opt::choice(&crate::caller::instrs(printed))).flatten();
    let pro = match (own, select) {
        (true, Some(pick)) => selection(&name, pick, &d),
        (true, None) => crate::caller::leaf_run(f, &g, &name, printed, d.trim_start_matches('[').trim_end_matches(']'), leaf, &fin, &loops, &stops, marks)?,
        (false, _) => String::new(),
    };
    let preds0 = vec![fin.clone()];
    if link.is_some() {
        out += &format!(
            "theorem {name}_view: !(h:num -> num) b i v j. UPDATE h (b + i) v (b + j) = UPDATE (\\j. h (b + j)) i v j\nproof intro; unfold [UPDATE_def]; close qed\n\n"
        );
    }
    let head = format!("!f R W q (r:num -> num) z c h nf vf{vars}.\n  {hyp} ==>\n  ");
    let reach = format!("?u. reaches f R W (Mach r z c q h nf vf) u /\\ ({})", disj(&preds0, "u"));
    let spent = |b: &str| format!("?u. spent 0 ({b}) f R W (Mach r z c q h nf vf) u /\\ ({})", disj(&preds0, "u"));
    match door {
        Door::Own => {
            out += &format!(
                "theorem {name}_pro: {head}{reach}\nproof\n  {}\n  intro_role pre\n{opens}{pro}\nqed\n\n",
                vec!["intro1"; binders + 1].join("; ")
            );
        }
        Door::Goal(b) => {
            let mut regs = String::new();
            for (x, _) in &f.params {
                regs += &match &g.before[x] {
                    Place::Slice(n, _) | Place::Unique(n, _) if g.wide.contains(n) => format!("--   {x}: address in r {n}, number of 8-byte words in r {}; the value is s_{x}\n", n + 1),
                    Place::Slice(n, _) | Place::Unique(n, _) => format!("--   {x}: address in r {n}, length in r {}; the value is s_{x}\n", n + 1),
                    Place::Param(n) => format!("--   {x}: r {n}\n"),
                    _ => String::new(),
                };
            }
            let thm = match b {
                None => format!("theorem {name}_pro: {head}{reach}\nproof\n  ...\nqed\n"),
                Some(b) => format!("theorem {name}_steps: {head}{}\nproof\n  ...\nqed\n", spent(b)),
            };
            return Ok(format!("{regs}\n{thm}"));
        }
        Door::Given(body, None) => out += &format!("theorem {name}_pro: {head}{reach}\nproof\n{}\nqed\n\n", body.trim_end()),
        Door::Given(body, Some(b)) => {
            out += &format!("theorem {name}_steps: {head}{}\nproof\n{}\nqed\n\n", spent(b), body.trim_end());
            out += &format!(
                "theorem {name}_pro: {head}{reach}\nproof\n  intro\n  \
                 apply spent_plain \"f\" \"R\" \"W\" \"Mach r z c q h nf vf\" \"\\u. at u {fin}\" \"0\" \"{b}\"\n  \
                 apply {name}_steps {given_all} >> {{ assumption | auto }}\nqed\n\n"
            );
        }
    }
    let chain = |start: &str, preds: &[String], first: usize| -> String {
        let mut text = format!("{{ exists \"u\"; split >> assumption }}");
        let mut opened = String::new();
        let mut closing = String::new();
        let mut parts = vec![];
        for (j, p) in preds.iter().enumerate().skip(1) {
            let k = first + j - 1;
            parts.push(format!(
                "cases \"at u {p}\"\n      {{ obtain \"?w. reaches f R W u w /\\ at w {fin}\" {{ apply loop{k}; assumption }}\n        \
                 exists \"w\"; split {{ apply reaches_trans \"f\" \"R\" \"W\" \"{start}\" \"u\" >> assumption }} {{ assumption }} }}"
            ));
        }
        for p in parts {
            opened += &format!("\n      {{ {p}");
            closing += " }";
        }
        let _ = &mut text;
        format!("cases \"at u {fin}\"\n      {text}{opened}\n      {{ meson }}{closing}")
    };
    let runs = String::new();
    out += &format!(
        "theorem {name}_runs: !f R W q (r:num -> num) z c h nf vf{vars}.\n  {hyp} ==>\n  \
         ?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ {fin_body}\n\
         proof\n  intro\n{runs}  \
         obtain \"?u. reaches f R W (Mach r z c q h nf vf) u /\\ ({})\" {{ apply {name}_pro {given_all} >> assumption }}\n  \
         have all \"?w. reaches f R W (Mach r z c q h nf vf) w /\\ at w {fin}\"\n    {{ {} }}\n  \
         obtain \"?w. reaches f R W (Mach r z c q h nf vf) w /\\ at w {fin}\" {{ assumption }}\n  \
         apply at_reach \"f\" \"R\" \"W\" \"Mach r z c q h nf vf\" \"w\" >> assumption\nqed\n\n",
        disj(&preds0, "u"),
        chain("Mach r z c q h nf vf", &preds0, 0)
    );
    let qt = "(Q:num -> (num -> num) -> bool)";
    let (cq, use_q, frame_proof) = match &unique {
        Some(_) if many => {
            let perms = perms_of(&g);
            let ws: String = (0..owned.len()).map(|i| format!(" (w {i})")).collect();
            let outs: Vec<String> =
                heldo.iter().enumerate().map(|(i, o)| format!("sq_len (w {i}) = r {m} /\\ (!i. i < r {m} ==> {} = sq_at (w {i}) i)", o.at("r", "h1", "i"), m = o.n + 1)).collect();
            let pick = heldo
                .iter()
                .enumerate()
                .rev()
                .fold("SNil".to_string(), |e, (i, o)| format!("(if y = {i} then {} else {e})", o.view("h1").trim_start_matches('(').strip_suffix(')').unwrap_or_default()));
            let nws: String = heldo
                .iter()
                .enumerate()
                .map(|(at, o)| match crate::owner::mixed(&heldo) {
                    true => format!(
                        "have nw{n} \"~{}\"\n          \
                         {{ intro\n            have ow \"{name}_writes r p\" {{ unfold [{name}_writes_def]; {}{}arith }}\n            absurd }}\n        ",
                        o.range("r", "p"),
                        "right; ".repeat(at),
                        if at + 1 < heldo.len() { "left; " } else { "" },
                        n = o.n
                    ),
                    false => format!(
                        "have nw{n} \"~(r {n} <= p /\\ p < r {n} + r {m})\"\n          \
                         {{ intro\n            have ow \"{name}_writes r p\"\n              \
                         {{ unfold [{name}_writes_def]; apply owned_take \"{perms}\" \"lens r\" \"r\" \"{n}\" \"p\" >> \
                         {{ simp [UPDATE_def] | {{ simp [lens_def]; arith }} | arith }} }}\n            absurd }}\n        ",
                        n = o.n,
                        m = o.n + 1
                    ),
                })
                .collect();
            (
                format!("!w v. {} ==> (!h1. {} ==> {qt} v h1)", post(f, &format!("{actual}{ws}"), "v")?, outs.join(" /\\ ")),
                format!("apply cq \"\\y. {pick}\" >> {{ {{ simp []; assumption }} | {{ conjs >> {{ {{ intro; simp [] }} | {{ simp [] }} }} }} | assumption | {{ intro; simp [] }} }}"),
                format!(
                    "{{ intro1; intro\n        {nws}have kf \"!p. ~held {areas} p ==> h1 p = h p\" {{ have k0 \"kept {areas} h1 h\" {{ assumption }}; unfold_at k0 [kept_def]; assumption }}\n        \
                     apply kf; simp [held_def, nnf_not_or]; conjs >> assumption }}"
                ),
            )
        }
        Some((n, _)) if g.wide.contains(n) => {
            let m = n + 1;
            (
                format!(
                    "!w v. {} ==> (!h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> load 8 h1 (r {n} + 8 * i) = sq_at w i) ==> {qt} v h1)",
                    post(f, &format!("{actual} w"), "v")?
                ),
                format!("apply cq \"sq_of (r {m}) (\\i. load 8 h1 (r {n} + 8 * i))\" >> {{ assumption | {{ apply sq_len_of }} | {{ intro; simp [] }} }}"),
                format!(
                    "{{ intro1; intro\n        have nw \"~(r {n} <= p /\\ p < r {n} + 8 * r {m})\"\n          \
                     {{ intro\n            have ow \"{name}_writes r p\" {{ unfold [{name}_writes_def]; arith }}\n            absurd }}\n        auto }}"
                ),
            )
        }
        Some((n, x)) => {
            let m = n + 1;
            let perms = perms_of(&g);
            let _ = x;
            (
                format!(
                    "!w v. {} ==> (!h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> h1 (r {n} + i) = sq_at w i) ==> {qt} v h1)",
                    post(f, &format!("{actual} w"), "v")?
                ),
                format!("apply cq \"sq_of (r {m}) (\\i. h1 (r {n} + i))\" >> {{ assumption | {{ apply sq_len_of }} | {{ intro; simp [] }} }}"),
                format!(
                    "{{ intro1; intro\n        have nw \"~(r {n} <= p /\\ p < r {n} + r {m})\"\n          \
                     {{ intro\n            have ow \"{name}_writes r p\"\n              \
                     {{ unfold [{name}_writes_def]; apply owned_take \"{perms}\" \"lens r\" \"r\" \"{n}\" \"p\" >> \
                     {{ simp [UPDATE_def] | {{ simp [lens_def]; arith }} | arith }} }}\n            absurd }}\n        auto }}"
                ),
            )
        }
        None => (
            format!("!v. {} ==> (!h1. {qt} v h1)", post(f, &actual, "v")?),
            "apply cq >> assumption".to_string(),
            "{ intro1; intro; auto }".to_string(),
        ),
    };
    if own {
        out += &format!("theorem {name}_bytes: blen {name}_machine = {name}_size\nproof simp [blen_block, {name}_machine_def, {name}_size_def] qed\n\n");
    }
    out += &format!(
        "theorem {name}_contract: !f q n. installed {name}_code f q /\\ q + {name}_size < WORD ==>\n  \
         meets f q n {name}_writes {name}_spec\nproof\n  intro\n  \
         have sz \"q + {size} < WORD\" {{ have a \"q + {name}_size < WORD\" {{ assumption }}; unfold_at a [{name}_size_def]; assumption }}\n  \
         unfold [meets_def]\n  intro\n  \
         have fn \"fine r h\" {{ assumption }}\n  unfold_at fn [fine_def]\n  \
         have sp \"{name}_spec (safe R r n) (safe W r n) r h Q\" {{ assumption }}\n  \
         unfold_at sp [{name}_spec_def, {name}_call_def, contract_def, contract_sq_def, contract_sqn_def, reads_def, readq_def, safe_def]\n  \
         have cq \"{cq}\" {{ assumption }}\n  \
         obtain \"?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ {fin_body}\"\n    \
         {{ apply {name}_runs {given_all} >> {{ assumption | auto }} }}\n  \
         exists \"k\" \"z1\" \"c1\" \"h1\" \"nf1\" \"vf1\"\n  \
         have pe \"p1 = r 30\" {{ assumption }}\n  \
         conjs >> {{ {{ have e \"r 30 = p1\" {{ rewrite [pe] }}; rewrite [e]; assumption }}\n    \
         | {{ {use_q} }}\n    | {{ unfold [abi_def]; intro1; intro; auto }}\n    | {frame_proof} }}\nqed\n"
    );
    if let Door::Given(_, Some(b)) = door {
        out += &format!(
            "\ntheorem {name}_bound: !f q n. installed {name}_code f q /\\ q + {name}_size < WORD ==>\n  \
             meets_in (\\r. {b}) f q n {name}_writes {name}_spec\nproof\n  intro\n  \
             have sz \"q + {size} < WORD\" {{ have a \"q + {name}_size < WORD\" {{ assumption }}; unfold_at a [{name}_size_def]; assumption }}\n  \
             unfold [meets_in_def]\n  intro\n  \
             have fn \"fine r h\" {{ assumption }}\n  unfold_at fn [fine_def]\n  \
             have sp \"{name}_spec (safe R r n) (safe W r n) r h Q\" {{ assumption }}\n  \
             unfold_at sp [{name}_spec_def, {name}_call_def, contract_def, contract_sq_def, contract_sqn_def, reads_def, readq_def, safe_def]\n  \
             have cq \"{cq}\" {{ assumption }}\n  \
             obtain \"{}\"\n    {{ apply {name}_steps {given_all} >> {{ assumption | auto }} }}\n  \
             obtain \"?k z1 c1 p1 h1 j nf1 vf1. 0 + j <= ({b}) /\\ took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ {fin_body}\"\n    \
             {{ apply at_reach_in \"f\" \"R\" \"W\" \"Mach r z c q h nf vf\" \"u\" \"\\k z1 c1 p1 h1. {fin_body}\" \"0\" \"{b}\" >> assumption }}\n  \
             exists \"k\" \"z1\" \"c1\" \"h1\" \"j\" \"nf1\" \"vf1\"\n  \
             have pe \"p1 = r 30\" {{ assumption }}\n  \
             conjs >> {{ arith | {{ have e \"r 30 = p1\" {{ rewrite [pe] }}; rewrite [e]; assumption }}\n    \
             | {{ {use_q} }}\n    | {{ unfold [abi_def]; intro1; intro; auto }}\n    | {frame_proof} }}\nqed\n",
            spent(b)
        );
    }
    Ok(out)
}

pub enum By {
    Lift,
    Conv,
    Guard,
    Given,
}

pub struct Stated<'a> {
    pub extended: bool,
    pub name: &'a str,
    pub module: Option<&'a str>,
    pub ev: bool,
    pub calls: &'a [(String, bool)],
    pub framed: bool,
    pub conv: Option<&'a str>,
    pub kid_conv: Option<&'a str>,
    pub area: usize,
    pub by: By,
}

pub(crate) fn fold(list: &[String], op: &str) -> String {
    match list {
        [] => String::new(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("({op} {first} {})", fold(rest, op)),
    }
}

pub fn statement(s: &Stated) -> String {
    let n = format!("pel_{}", s.name);
    let m = s.module.map_or(n.clone(), |m| m.to_string());
    let writes: Vec<String> = s.calls.iter().map(|(c, _)| format!("pel_{c}_writes")).collect();
    let frame = match (s.calls.is_empty() && !s.framed, s.area) {
        (true, _) => "n".to_string(),
        (false, 0) => "(n + 96)".to_string(),
        (false, a) => format!("(n + 96 + {a})"),
    };
    if s.ev {
        let specs: Vec<String> = s.calls.iter().map(|(c, e)| if *e { format!("pel_{c}_spec") } else { format!("(liftq pel_{c}_spec)") }).collect();
        let premise = match s.calls.is_empty() {
            true => String::new(),
            false => format!(" /\\\n  meets2 tlog (sys_conv lo hi m0) n {} anyl {} (q + {m}_size)", fold(&writes, if s.extended { "pickm8" } else { "pickm" }), fold(&specs, if s.extended { "pick2_8" } else { "pick2" })),
        };
        return format!(
            "!m0 lo hi q n. aligned q /\\ loaded {m}_machine m0 q /\\ lo <= q /\\ q + {m}_size <= hi /\\ hi < WORD{premise} ==>\n  meets2 tlog (sys_conv lo hi m0) {frame} {n}_writes {n}_allowed {n}_spec q"
        );
    }
    let specs: Vec<String> = s.calls.iter().map(|(c, _)| format!("pel_{c}_spec")).collect();
    let tame = if s.calls.is_empty() && !s.framed { "" } else { "(!p. tame (f p)) /\\ " };
    let premise = match s.calls.is_empty() {
        true => String::new(),
        false => format!(
            " /\\\n  meets2 (arm f) {} n {} quiet (lift_z {}) (q + {m}_size)",
            s.kid_conv.map_or("arm_std".to_string(), |c| format!("({c})")),
            fold(&writes, if s.extended { "pickm8" } else { "pickm" }),
            fold(&specs, if s.extended { "pick8" } else { "pick" })
        ),
    };
    format!(
        "!f q n. {tame}installed {m}_code f q /\\ q + {m}_size < WORD{premise} ==>\n  meets2 (arm f) {} {frame} {n}_writes quiet (lift_z {n}_spec) q",
        s.conv.map_or("arm_std".to_string(), |c| format!("({c})"))
    )
}

pub fn accepted(s: &Stated) -> String {
    let n = format!("pel_{}", s.name);
    let m = s.module.map_or(n.clone(), |m| m.to_string());
    let placed = format!("{{ apply {m}_placed >> assumption }}");
    let proof = match s.by {
        By::Lift => format!("intro; apply lift2; apply {m}_contract >> {{ assumption | {{ apply low2; assumption }} | {{ apply to_any; assumption }} | apply meets_none }}"),
        By::Conv => format!("intro; apply any_meets2; apply {n}_contract >> assumption"),
        By::Guard => {
            let empty = if s.calls.is_empty() && s.framed { " | { apply tlog_lift; apply meets_none }" } else { "" };
            format!(
                "intro; apply guard_post >> {{ {{ apply {n}_contract >> {{ assumption | {{ apply installed_within {{ apply {n}_installed >> assumption }} {{ arith }} {{ rewrite [{n}_sized]; arith }} }} | arith{empty} }} }} | apply {n}_spec_more | apply {n}_allowed_back }}"
            )
        }
        By::Given => format!(
            "intro; {{ {{ apply {n}_contract >> {{ assumption | {placed} }} }} | {{ apply any_meets2; apply {n}_contract >> {{ assumption | {placed} }} }} | {{ apply guard_post >> {{ {{ apply {n}_contract >> {{ assumption | {placed} }} }} | apply {n}_spec_more | apply {n}_allowed_back }} }} }}"
        ),
    };
    format!("theorem {m}_accepted: {}\nproof\n  {proof}\nqed\n", statement(s))
}

#[cfg(test)]
mod proof_call_tests {
    use super::*;
    use crate::syntax::{parse, ExprKind, StmtKind};

    const FACE: &str = "pub trust fn step_value(x: usize) -> (r: usize) ensures r == x;";
    const LEMMA: &str = "proof fn below_bound(v: nat) requires v < 8 ensures v <= 7 {}";

    fn source(statement: &str) -> Res<Vec<Item>> {
        parse(&format!("pub fn step_value(x: usize) -> (r: usize) {{ {statement} return x; }}"))
    }

    #[test]
    fn supplied_proof_calls_preserve_the_implication_and_marker() -> Res<()> {
        let face = parse(FACE)?;
        let known = parse(LEMMA)?;
        let mut items = source("below_bound(x);")?;
        proof_calls(&face, &mut items, &known)?;
        let Item::Fn(f) = &items[0] else { panic!() };
        let first = &f.body.as_ref().unwrap()[0];
        let StmtKind::Assert(assertion) = &first.kind else { panic!() };
        assert!(matches!(&assertion.kind, ExprKind::Bin("==>", _, _)));
        let text = code(&face, &items, &known)?;
        assert!(text.contains("print pel_step_value_marked;"));
        Ok(())
    }

    #[test]
    fn a_runtime_call_is_never_a_proof_step() -> Res<()> {
        let face = parse(FACE)?;
        let given = parse("pub trust fn below_bound(v: usize);")?;
        let mut items = source("below_bound(x);")?;
        proof_calls(&face, &mut items, &given)?;
        assert!(code(&face, &items, &given).unwrap_err().contains("a call to below_bound"));
        let mut both = parse(LEMMA)?;
        both.extend(given);
        assert!(proof_calls(&face, &mut items, &both).is_err());
        Ok(())
    }

    #[test]
    fn logical_results_are_checked_before_inlining_a_proof_call() -> Res<()> {
        let face = parse(FACE)?;
        let mut items = source("below_bound(x);")?;
        let known = parse(&format!("spec fn bad(a: &[u8]) -> [u64] {{ a }} {LEMMA}"))?;
        let error = proof_calls(&face, &mut items, &known).unwrap_err();
        assert!(error.contains("element type"), "{error}");
        Ok(())
    }

    #[test]
    fn invalid_proof_arguments_are_rejected_before_substitution() -> Res<()> {
        let face = parse(FACE)?;
        let known = parse("proof fn trivial(unused: nat) ensures 0 == 0 {}")?;
        for statement in ["trivial();", "trivial(missing(x));", "trivial(unknown);"] {
            let mut items = source(statement)?;
            assert!(proof_calls(&face, &mut items, &known).is_err(), "{statement}");
        }
        Ok(())
    }
}
