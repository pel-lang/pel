use super::{place, system, Code, Data, Part, Writer};
use crate::arm::Insn;
use crate::parse::Kernel;
use std::fmt::Write;

pub(super) struct Site {
    pub block: usize,
    pub offset: usize,
    pub callee: usize,
    pub distance: usize,
}

pub(super) fn sites(parts: &[Part], index: usize) -> Vec<Site> {
    let part = &parts[index];
    let mut out = Vec::new();
    for &k in &part.code.placed {
        let segment = &part.code.segments[&k];
        for (i, op) in segment.code.iter().enumerate() {
            if let Insn::Call(distance) = *op {
                let (offset, distance) = (segment.offset + 4 * i, distance as usize);
                let to = part.code.base + offset + distance;
                let callee = parts.iter().position(|p| p.code.base == to);
                let callee = callee.expect("a function at the target of a call");
                out.push(Site {
                    block: k,
                    offset,
                    callee,
                    distance,
                });
            }
        }
    }
    out
}

impl Part {
    pub(super) fn acts(&self) -> bool {
        self.system.is_some() || self.flow.blocks[0].fuel().is_some()
    }

    pub(super) fn lead(&self) -> &'static str {
        match self.acts() {
            true => "Y ",
            false => "",
        }
    }
}

fn typed(lead: &str) -> &'static str {
    match lead {
        "" => "",
        _ => " (Y:num -> bool)",
    }
}

fn traps(code: &Code) -> Vec<usize> {
    let mut out = Vec::new();
    for k in &code.placed {
        let segment = &code.segments[k];
        let all = segment.code.iter().enumerate();
        let all = all.filter(|(_, op)| matches!(op, Insn::Trap(_)));
        out.extend(all.map(|(i, _)| segment.offset + 4 * i));
    }
    out
}

pub(super) fn tag(index: usize, last: usize, tall: bool) -> usize {
    match index == last && !tall {
        true => 0,
        false => index + 1,
    }
}

fn moved(base: usize, offset: usize) -> String {
    match offset {
        0 => place(base),
        n if base == 0 => place(n),
        n => format!("({} + {n})", place(base)),
    }
}

impl Site {
    fn name(&self) -> String {
        format!("d{}", self.block)
    }

    fn target(&self, base: usize, distance: &str) -> String {
        format!("({} + {distance})", moved(base, self.offset))
    }
}

pub(super) fn code(parts: &[Part], index: usize, tag: usize, tags: &[usize]) -> String {
    let part = &parts[index];
    let sites = sites(parts, index);
    let mut out = String::new();
    let mut every = Vec::new();
    for &k in &part.code.placed {
        let segment = &part.code.segments[&k];
        let words = segment.code.iter().enumerate().map(|(i, op)| {
            let term = match op {
                Insn::Call(_) => "Ext (Bl dist)".to_string(),
                op => op.term(),
            };
            format!("f {} = {term}", place(segment.offset + 4 * i))
        });
        let mut words = words.collect::<Vec<_>>();
        if words.is_empty() {
            words.push("T".into());
        }
        let calls = sites.iter().any(|s| s.block == k);
        let given = if calls { " dist" } else { "" };
        let words = words.join(" /\\ ");
        writeln!(out, "define part{k} (f:num -> instr) p{given} = {words};").unwrap();
        every.push((k, calls));
    }
    let mut term = "rest".to_string();
    for &k in part.code.placed.iter().rev() {
        for op in part.code.segments[&k].code.iter().rev() {
            let text = match op {
                Insn::Call(_) => format!("Ext (Bl d{k})"),
                op => op.term(),
            };
            term = match op {
                Insn::Ret => format!("Cons {text} ({term})"),
                _ => format!("Cons ({text}) ({term})"),
            };
        }
    }
    let given = |all: &[(usize, bool)]| {
        let named = all.iter().filter(|e| e.1);
        named.map(|(k, _)| format!(" d{k}")).collect::<String>()
    };
    let width = every.len().isqrt().max(4);
    let batches = every.chunks(width).collect::<Vec<_>>();
    let mut all = Vec::new();
    for (b, group) in batches.iter().enumerate() {
        let inner = group.iter().map(|(k, calls)| match calls {
            true => format!("part{k} f p d{k}"),
            false => format!("part{k} f p"),
        });
        let inner = inner.collect::<Vec<_>>().join(" /\\ ");
        let own = given(group);
        writeln!(
            out,
            "define batch{tag}_{b} (f:num -> instr) p{own} = {inner};"
        )
        .unwrap();
        all.push(format!("batch{tag}_{b} f p{own}"));
    }
    let own = given(&every);
    writeln!(
        out,
        "define code{tag} (f:num -> instr) p{own} = {};",
        all.join(" /\\ ")
    )
    .unwrap();
    let defs = every.iter().map(|(k, _)| format!("part{k}_def"));
    let defs = defs.chain((0..batches.len()).map(|b| format!("batch{tag}_{b}_def")));
    let defs = defs.collect::<Vec<_>>().join(", ");
    writeln!(
        out,
        r#"define list{tag}{} rest = {term};
theorem cut{tag}: !f p{own} rest. installed (list{tag}{own} rest) f p ==> code{tag} f p{own} /\ installed rest f {}
proof
  intro; unfold_at h1 [list{tag}_def, installed_def, add_assoc]
  unfold [code{tag}_def, {defs}]; conjs >> {{ assumption | simp }}
qed"#,
        sites.iter().map(|s| format!(" ({}:num)", s.name())).collect::<String>(),
        place(part.code.own),
    )
    .unwrap();
    let mut held = vec![format!("code{tag} f p{own}")];
    for site in &sites {
        let to = site.target(0, &site.name());
        held.push(format!("{to} < WORD"));
        let lead = parts[site.callee].lead();
        held.push(format!("meets{} {lead}f {to}", tags[site.callee]));
    }
    let bells = traps(&part.code);
    held.extend(bells.iter().map(|at| format!("Y {}", place(*at))));
    let lead = part.lead();
    let hidden = match own.trim() {
        "" => String::new(),
        own => format!("?{own}. "),
    };
    writeln!(
        out,
        "define ready{tag}{} (f:num -> instr) p = {hidden}{};",
        typed(lead),
        held.join(" /\\ ")
    )
    .unwrap();
    let open = match sites.is_empty() && bells.is_empty() {
        true => "",
        false => "; cases h1",
    };
    for (b, group) in batches.iter().enumerate() {
        for (k, _) in *group {
            let near = format!("have own \"code{tag} f p{own}\" {{ assumption }}; unfold_at own [code{tag}_def]; have near \"batch{tag}_{b} f p{}\" {{ assumption }}; unfold_at near [batch{tag}_{b}_def]", given(group));
            let (goal, close) = match sites.iter().find(|s| s.block == *k) {
                None => (format!("part{k} f p"), "assumption".to_string()),
                Some(site) => {
                    let to = site.target(0, "dist");
                    let goal = format!(
                        "(?dist. part{k} f p dist /\\ {to} < WORD /\\ meets{} {}f {to})",
                        tags[site.callee],
                        parts[site.callee].lead()
                    );
                    (goal, format!("exists \"d{k}\"; conjs >> assumption"))
                }
            };
            writeln!(out, "theorem pick{k}: !{lead}f p. ready{tag} {lead}f p ==> {goal}\nproof intro; unfold_at h1 [ready{tag}_def]{open}; {near}; {close} qed").unwrap();
        }
    }
    out
}

fn tail(at: usize) -> String {
    match at {
        0 => "code_image".into(),
        n => format!("tail{n}"),
    }
}

fn distances(sites: &[Site]) -> String {
    let given = sites.iter().map(|s| format!(" {}", s.distance));
    given.collect()
}

pub(super) fn image(
    out: &mut String,
    parts: &[Part],
    data: &Data,
    tags: &[usize],
    kernel: Option<Kernel>,
) {
    let size = parts[0].code.size;
    let body = data.name();
    let lead = usize::from(!data.stub.is_empty());
    let count = parts.len() + lead;
    let mut defs = Vec::new();
    for (at, index) in (0..parts.len()).rev().enumerate().rev() {
        let (at, tag) = (at + lead, tags[index]);
        let rest = match at + 1 == count {
            true => "Nil".into(),
            false => tail(at + 1),
        };
        let given = distances(&sites(parts, index));
        writeln!(out, "define {} = list{tag}{given} {rest};", tail(at)).unwrap();
        defs.push(format!("list{tag}_def"));
    }
    if lead > 0 {
        let code = data.stub.iter().rev();
        let code = code.fold(tail(1), |rest, op| format!("Cons ({}) ({rest})", op.term()));
        writeln!(out, "define code_image = {code};").unwrap();
    }
    defs.extend((0..count).map(|at| tail(at) + "_def"));
    let defs = defs.join(", ");
    writeln!(
        out,
        r#"{}
theorem decode_image: !mem p.
  aligned p /\ loaded {body} mem p ==> installed code_image (fetch mem) p
proof
  unfold [{body}_def, {defs}]
  repeat {{ apply load_word {{ compute [decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem install_image: !mem p.
  aligned p ==> loaded {body} mem p ==> p + {size} < WORD ==>
  installed code_image (within p (p + {size}) (fetch mem)) p
proof
  intro
  have len "size code_image = {}" {{ simp [{defs}, size_def] }}
  apply installed_within {{ apply decode_image >> assumption }} {{ arith }} {{ rewrite [len]; arith }}
qed
"#,
        match kernel {
            Some(kernel) => system::header(&data.list(parts), kernel, data),
            None => data.header(&defs),
        },
        data.code,
    )
    .unwrap();
    if let Some(kernel) = kernel {
        out.push_str(&system::bells(&data.list(parts), size, kernel, body));
    }
}

pub(super) fn join(parts: &[Part], data: &Data, tags: &[usize], tall: bool) -> String {
    let last = parts.len() - 1;
    let size = parts[last].code.size;
    let ahead = usize::from(!data.stub.is_empty());
    let mut out = String::new();
    writeln!(out, "\ntheorem located0: !f p. installed code_image f p ==> installed code_image f p\nproof intro; assumption qed").unwrap();
    if ahead > 0 {
        let code = data.stub.iter().enumerate();
        let code = code.map(|(i, op)| format!("f {} = {}", place(4 * i), op.term()));
        let code = code.collect::<Vec<_>>().join(" /\\ ");
        let next = place(4 * data.stub.len());
        writeln!(out, "define stub (f:num -> instr) p = {code};\ntheorem located1: !f p. installed code_image f p ==> stub f p /\\ installed tail1 f {next}\nproof\n  intro; unfold_at h1 [code_image_def, installed_def, add_assoc]\n  unfold [stub_def]; conjs >> {{ assumption | simp }}\nqed").unwrap();
    }
    for (at, index) in (0..=last).rev().enumerate() {
        let (at, tag, code) = (at + ahead, tags[index], &parts[index].code);
        let (base, given) = (place(code.base), distances(&sites(parts, index)));
        let words = given.split(' ').filter(|d| !d.is_empty());
        let words = words.map(|d| format!(" \"{d}\"")).collect::<String>();
        let split = if at == 0 { "" } else { "; cases before" };
        let after = moved(code.base, code.own);
        let next = place(code.base + code.own);
        let (rest, goal, shown) = match index {
            0 => ("Nil".to_string(), String::new(), String::new()),
            _ => {
                let rest = tail(at + 1);
                let goal = format!(" /\\ installed {rest} f {next}");
                let shown = format!("\n  have same \"{after} = {next}\" {{ arith }}\n  have moved \"installed {rest} f {after}\" {{ assumption }}\n  unfold_at moved [same]");
                (rest, goal, shown)
            }
        };
        writeln!(
            out,
            r#"
theorem located{}: !f p. installed code_image f p ==> code{tag} f {base}{given}{goal}
proof
  intro; note before located{at} "f" "p"{split}
  have own "installed {} f {base}" {{ assumption }}
  unfold_at own [{}_def]
  have cut "code{tag} f {base}{given} /\ installed {rest} f {after}" {{ apply cut{tag} "f" "{base}"{words}; assumption }}
  cases cut{shown}
  conjs >> assumption
qed"#,
            at + 1,
            tail(at),
            tail(at),
        )
        .unwrap();
    }
    for (index, part) in parts.iter().enumerate() {
        let (tag, base) = (tags[index], part.code.base);
        let sites = sites(parts, index);
        let mut steps = String::new();
        let mut given = String::new();
        for site in &sites {
            let to = site.target(base, &site.distance.to_string());
            let callee = tags[site.callee];
            let there = place(parts[site.callee].code.base);
            writeln!(steps, "  have same{} \"{to} = {there}\" {{ arith }}\n  have room{} \"{to} < WORD\" {{ arith }}\n  have near{} \"meets{callee} {}f {to}\" {{ rewrite [same{}]; apply placed{callee} >> assumption }}", site.block, site.block, site.block, parts[site.callee].lead(), site.block).unwrap();
            write!(given, " \"{}\"", site.distance).unwrap();
        }
        let lead = part.lead();
        let first = if lead.is_empty() { "" } else { "\"Y\" " };
        let bells = match lead {
            "" => "",
            _ => " ==> bells Y p",
        };
        let traps = traps(&part.code);
        if !traps.is_empty() {
            steps.push_str("  have rung \"bells Y p\" { assumption }\n  unfold_last [bells_def]\n");
            if system::rings(parts) > 1 {
                steps.push_str("  cases rung\n");
            }
        }
        for at in traps {
            let (near, far) = (moved(base, at), place(base + at));
            writeln!(steps, "  have spot{at} \"{near} = {far}\" {{ arith }}\n  have bell{at} \"Y {near}\" {{ rewrite [spot{at}]; assumption }}").unwrap();
        }
        let (goal, close) = match index == last && !tall && !data.stub.is_empty() {
            false => (
                format!("meets{tag} {lead}f {}", place(base)),
                format!(
                    "apply unit{tag} {first}\"f\" \"{}\"{given} >> {{ assumption | arith }}",
                    place(base)
                ),
            ),
            true => {
                let exists = sites.iter().map(|s| format!("exists \"{}\"; ", s.distance));
                (
                    format!("ready{tag} {lead}f {}", place(base)),
                    format!(
                        "unfold [ready{tag}_def]; {}conjs >> assumption",
                        exists.collect::<String>()
                    ),
                )
            }
        };
        writeln!(
            out,
            "\ntheorem placed{tag}: !{lead}f p. installed code_image f p ==> p + {size} < WORD{bells} ==> {goal}\nproof\n  intro\n  note own located{} \"f\" \"p\"\n{}{steps}  {close}\nqed",
            last - index + ahead + 1,
            if index == 0 { "" } else { "  cases own\n" }
        )
        .unwrap();
    }
    out
}

impl Writer<'_> {
    pub(super) fn whole(&self) -> String {
        format!("ready{} {}f p", self.private.unwrap_or(0), self.lead())
    }

    pub(super) fn trap(&self) -> &'static str {
        match self.acting {
            true => " \"Y\"",
            false => "",
        }
    }

    fn lead(&self) -> &'static str {
        match self.acting {
            true => "Y ",
            false => "",
        }
    }

    pub(super) fn meets(&mut self) {
        let tag = self.private.unwrap_or(0);
        let (ghosts, admitted, goal) = match (self.private, self.tall) {
            (Some(tag), true) => (
                " (H:num -> bool) (G:num -> num)",
                format!("need{tag} H G"),
                format!("(done{tag} H G r h)"),
            ),
            _ => ("", self.admitted(), self.goal()),
        };
        let memory = match self.tall {
            true => "(veil H G h)",
            false => "h",
        };
        writeln!(self.out, "define meets{tag}{} (f:num -> instr) e = !R W{ghosts} (r:num -> num) z c (h:num -> num) nf vf. {admitted} R W r h ==> returns f R W (Mach r z c e {memory} nf vf) {goal};", typed(self.lead())).unwrap();
    }

    pub(super) fn unit(&mut self, sites: &[Site], tags: &[usize]) {
        let tag = self.private.unwrap_or(0);
        let own = sites.iter().map(|s| format!(" {}", s.name()));
        let own = own.collect::<String>();
        let mut premises = vec![
            format!("code{tag} f p{own}"),
            format!("p + {} < WORD", self.code.own),
        ];
        for site in sites {
            let to = site.target(0, &site.name());
            premises.push(format!("{to} < WORD"));
            let lead = self
                .callees
                .get(site.callee)
                .map_or(self.lead(), Part::lead);
            premises.push(format!("meets{} {lead}f {to}", tags[site.callee]));
        }
        let bells = traps(self.code);
        premises.extend(bells.iter().map(|at| format!("Y {}", place(*at))));
        let lead = self.lead();
        let exists = sites.iter().map(|s| format!("exists \"{}\"; ", s.name()));
        writeln!(
            self.out,
            "\ntheorem unit{tag}: !{lead}f p{own}. {} ==> meets{tag} {lead}f p\nproof\n  intro\n  have all \"ready{tag} {lead}f p\" {{ unfold [ready{tag}_def]; {}conjs >> assumption }}\n  unfold [meets{tag}_def]; intro; apply run{tag} >> assumption\nqed",
            premises.join(" ==> "),
            exists.collect::<String>()
        )
        .unwrap();
    }
}
