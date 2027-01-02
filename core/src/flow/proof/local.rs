use super::super::data::Block;
use super::super::emit::Segment;
use super::{crew, manner::Manner, place, system, Code, Data, Part, Writer};
use crate::arm::Insn;
use crate::model::{Declaration, TABLES};
use crate::parse::Kernel;
use std::collections::BTreeMap;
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

pub(super) struct Aim {
    pub block: usize,
    pub offset: usize,
    pub table: usize,
    pub distance: usize,
}

pub(super) fn aims(code: &Code) -> Vec<Aim> {
    let mut out = Vec::new();
    for &block in &code.placed {
        let segment = &code.segments[&block];
        for (i, op) in segment.code.iter().enumerate() {
            if let Insn::Table(_, table, distance) = *op {
                out.push(Aim {
                    block,
                    offset: segment.offset + 4 * i,
                    table: table.into(),
                    distance: distance as usize,
                });
            }
        }
    }
    out
}

impl Aim {
    pub(super) fn name(&self) -> String {
        format!("to{}", self.offset)
    }

    pub(super) fn fact(&self) -> String {
        format!(
            "WADD {} {} = table{}",
            place(self.offset),
            self.name(),
            self.table
        )
    }
}

impl Segment {
    pub(super) fn given(&self) -> String {
        let all = self.code.iter().enumerate();
        let all = all.map(|(i, op)| match op {
            Insn::Call(_) => " dist".to_string(),
            Insn::Table(..) => format!(" to{}", self.offset + 4 * i),
            _ => String::new(),
        });
        all.collect()
    }
}

pub(super) fn besides(law: &Declaration) -> Vec<String> {
    let beside = &law.signature.beside;
    let all = tables(law).into_iter().filter_map(|k| {
        let slot = TABLES + 2 * k;
        let own = law.signature.placed().find(|b| b.region.0 == slot)?;
        let far = beside.of(&own.name)?;
        Some(format!("table{k} = WADD p {far}"))
    });
    let page = beside.page.map(|n| format!("MOD p 4096 = {n}"));
    all.chain(page).collect()
}

pub(super) fn paged(law: &Declaration) -> String {
    let page = law.signature.beside.page;
    page.map_or(String::new(), |n| format!(" ==> MOD p 4096 = {n}"))
}

pub(super) fn spots(law: &Declaration) -> String {
    let all = tables(law).into_iter();
    all.map(|k| format!(" (table{k}:num)")).collect()
}

pub(super) fn tables(law: &Declaration) -> Vec<usize> {
    let all = law.signature.placed().filter(|b| b.table());
    all.map(|b| (b.region.0 - TABLES) / 2).collect()
}

fn leading(manner: Manner, tables: &[usize]) -> Vec<(String, &'static str)> {
    let first = manner.names().iter().map(|x| (x.0.to_string(), x.1));
    let tables = tables.iter().map(|k| (format!("table{k}"), "num"));
    first.chain(tables).collect()
}

pub(super) fn spelled(names: &[(String, &str)]) -> String {
    names.iter().map(|x| format!("{} ", x.0)).collect()
}

pub(super) fn quoted(names: &[(String, &str)]) -> String {
    names.iter().map(|x| format!("\"{}\" ", x.0)).collect()
}

fn typed(names: &[(String, &str)]) -> String {
    names
        .iter()
        .map(|x| format!(" ({}:{})", x.0, x.1))
        .collect()
}

impl Part {
    fn leading(&self) -> Vec<(String, &'static str)> {
        leading(self.manner(), &tables(&self.law))
    }

    pub(super) fn acts(&self) -> bool {
        self.system.is_some() || self.flow.blocks[0].fuel().is_some()
    }

    pub(super) fn manner(&self) -> Manner {
        match self.acts() {
            true => Manner::Acting,
            false if self.law.signature.crew().is_some() => Manner::Weaving,
            false if self.calm => Manner::Calm,
            false => Manner::Plain,
        }
    }

    pub(super) fn lead(&self) -> String {
        spelled(&self.leading())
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

pub(super) fn code(
    parts: &[Part],
    index: usize,
    tag: usize,
    tags: &[usize],
    positions: &super::position::Positions,
) -> String {
    let part = &parts[index];
    let sites = sites(parts, index);
    let aims = aims(&part.code);
    let names = |k: usize| {
        let calls = sites.iter().filter(|s| s.block == k);
        let calls = calls.map(|s| (s.offset, s.name()));
        let aims = aims.iter().filter(|a| a.block == k);
        let mut all = calls
            .chain(aims.map(|a| (a.offset, a.name())))
            .collect::<Vec<_>>();
        all.sort();
        all.iter().map(|x| format!(" {}", x.1)).collect::<String>()
    };
    let mut out = String::new();
    positions.declarations(&part.code, &mut out);
    let param = positions.parameter();
    let binder = positions.binder();
    if positions.byte.is_some() {
        let terms = positions.clauses(&part.law);
        let tests = part.law.published(&terms);
        writeln!(out, "define search_agreed (a0:num) (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {tests};\ndefine search_expected a0 r h t = promises 16 (search_agreed a0) r h t;").unwrap();
    }

    let mut every = Vec::new();
    for &k in &part.code.placed {
        let segment = &part.code.segments[&k];
        let words = segment.code.iter().enumerate().map(|(i, op)| {
            let at = segment.offset + 4 * i;
            let term = match op {
                Insn::Call(_) => "Ext (Bl dist)".to_string(),
                Insn::Table(d, ..) => format!("Adr {d} to{}", segment.offset + 4 * i),
                op => positions.instruction(at, *op),
            };
            format!("f {} = {term}", positions.address(at))
        });
        let mut words = words.collect::<Vec<_>>();
        if words.is_empty() {
            words.push("T".into());
        }
        let calls = names(k);
        let given = calls.replace(&format!(" d{k}"), " dist");
        let words = words.join(" /\\ ");
        writeln!(
            out,
            "define part{k} (f:num -> instr) p{binder}{given} = {words};"
        )
        .unwrap();
        every.push((k, calls));
    }
    let cut = super::super::adopt::window_cut(part.code.own);
    let mut term = "rest".to_string();
    for (i, op) in part.code.flat.iter().enumerate().rev() {
        let instruction = match op {
            Insn::Word(word) if cut.is_some() => format!("understood {word}"),
            _ => positions.instruction(4 * i, *op),
        };
        term = format!("Cons ({instruction}) ({term})");
    }
    let placed = part.code.placed.iter().rev();
    for &k in placed.filter(|_| part.code.flat.is_empty()) {
        let segment = &part.code.segments[&k];
        for (i, op) in segment.code.iter().enumerate().rev() {
            let text = match op {
                Insn::Call(_) => format!("Ext (Bl d{k})"),
                Insn::Table(d, ..) => format!("Adr {d} to{}", segment.offset + 4 * i),
                op => op.term(),
            };
            term = match op {
                Insn::Ret => format!("Cons {text} ({term})"),
                _ => format!("Cons ({text}) ({term})"),
            };
        }
    }
    let given = |all: &[(usize, String)]| {
        let named = all.iter().map(|e| e.1.as_str());
        named.collect::<String>()
    };
    let width = every.len().isqrt().max(4);
    let batches = every.chunks(width).collect::<Vec<_>>();
    let mut all = Vec::new();
    for (b, group) in batches.iter().enumerate() {
        let inner = group
            .iter()
            .map(|(k, own)| format!("part{k} f p{param}{own}"));
        let inner = inner.collect::<Vec<_>>().join(" /\\ ");
        let own = given(group);
        writeln!(
            out,
            "define batch{tag}_{b} (f:num -> instr) p{binder}{own} = {inner};"
        )
        .unwrap();
        all.push(format!("batch{tag}_{b} f p{param}{own}"));
    }
    let own = given(&every);
    writeln!(
        out,
        "define code{tag} (f:num -> instr) p{binder}{own} = {};",
        all.join(" /\\ ")
    )
    .unwrap();
    let defs = every.iter().map(|(k, _)| format!("part{k}_def"));
    let defs = defs.chain((0..batches.len()).map(|b| format!("batch{tag}_{b}_def")));
    let defs = defs
        .chain(positions.unfold())
        .collect::<Vec<_>>()
        .join(", ");
    if let Some(route) = super::super::adopt::through() {
        let split = route.split / 4;
        let (caller, leaf) = part.code.flat.split_at(split);
        let list = |ops: &[Insn]| {
            ops.iter().rev().fold("Nil".to_string(), |tail, op| {
                format!("Cons ({}) ({tail})", op.term())
            })
        };
        let start = place(0);
        let other = place(route.split);
        writeln!(out, r#"define caller_steps = {};
define leaf_steps = {};
theorem placed_steps: !f p. installed caller_steps f {start} ==> installed leaf_steps f {other} ==> code0 f p
proof
  intro; unfold_at h1 [caller_steps_def, installed_def, add_assoc]
  unfold_at h2 [leaf_steps_def, installed_def, add_assoc]
  unfold [code0_def, {defs}]; conjs >> {{ assumption | simp }}
qed"#, list(caller), list(leaf)).unwrap();
    } else {
        writeln!(
        out,
        r#"define list{tag}{binder}{} rest = {term};
theorem cut{tag}: !f p{param}{own} rest. installed (list{tag}{param}{own} rest) f p ==> code{tag} f p{param}{own} /\ installed rest f {}
proof
  intro; unfold_at h1 [list{tag}_def, installed_def, add_assoc]
  unfold [code{tag}_def, {defs}]; conjs >> {{ assumption | simp }}
qed"#,
        own.split_whitespace().map(|n| format!(" ({n}:num)")).collect::<String>(),
        place(part.code.own),
    )
    .unwrap();
    }
    let mut held = vec![format!("code{tag} f p{param}{own}")];
    for site in &sites {
        let to = site.target(0, &site.name());
        held.push(format!("{to} < WORD"));
        let lead = parts[site.callee].lead();
        held.push(format!("meets{} {lead}f {to}", tags[site.callee]));
    }
    held.extend(crew::shape(part).map(|c| format!("Q = {}", place(c.enter))));
    held.extend(aims.iter().map(Aim::fact));
    held.extend(besides(&part.law));
    let bells = traps(&part.code);
    held.extend(bells.iter().map(|at| format!("Y {}", place(*at))));
    let lead = part.lead();
    let hidden = match own.trim() {
        "" => String::new(),
        own => format!("?{own}. "),
    };
    writeln!(
        out,
        "define ready{tag}{binder}{} (f:num -> instr) p = {hidden}{};",
        typed(&part.leading()),
        held.join(" /\\ ")
    )
    .unwrap();
    if let Some(at) = cut {
        writeln!(
            out,
            r#"theorem live_instruction: !f p x i. ~(p = x) ==> f p = i ==> cut_fetch x f p = i
proof intro; simp [cut_fetch_def, h1, h2] qed

theorem at_decision: !f p. ready0 f p ==> ready0 (cut_fetch (p + {at}) f) p
proof
  intro
  unfold_at h1 [ready0_def, code0_def, {defs}]
  unfold [ready0_def, code0_def, {defs}]
  conjs >> {{ assumption | simp | {{ apply live_instruction {{ arith }} {{ assumption }} }} }}
qed"#
        )
        .unwrap();
    }
    let open = match sites.is_empty() && aims.is_empty() && bells.is_empty() {
        true => "",
        false => "; cases h1",
    };
    for (b, group) in batches.iter().enumerate() {
        for (k, _) in *group {
            let near = format!("have own \"code{tag} f p{param}{own}\" {{ assumption }}; unfold_at own [code{tag}_def]; have near \"batch{tag}_{b} f p{param}{}\" {{ assumption }}; unfold_at near [batch{tag}_{b}_def]", given(group));
            let mine = names(*k);
            let site = sites.iter().find(|s| s.block == *k);
            let mut facts = Vec::new();
            if let Some(site) = site {
                let to = site.target(0, "dist");
                facts.push(format!("{to} < WORD"));
                facts.push(format!(
                    "meets{} {}f {to}",
                    tags[site.callee],
                    parts[site.callee].lead()
                ));
            }
            facts.extend(aims.iter().filter(|a| a.block == *k).map(Aim::fact));
            let (goal, close) = match mine.trim() {
                "" => (format!("part{k} f p{param}"), "assumption".to_string()),
                all => {
                    let shown = all.replace(&format!("d{k}"), "dist");
                    let goal = format!(
                        "(?{shown}. part{k} f p {shown} /\\ {})",
                        facts.join(" /\\ ")
                    );
                    let exists = all.split(' ').map(|n| format!("exists \"{n}\"; "));
                    let exists = exists.collect::<String>();
                    (goal, format!("{exists}conjs >> assumption"))
                }
            };
            writeln!(out, "theorem pick{k}: !{lead}f p{param}. ready{tag}{param} {lead}f p ==> {goal}\nproof intro; unfold_at h1 [ready{tag}_def]{open}; {near}; {close} qed").unwrap();
        }
    }
    out
}

fn tail(at: usize, data: &Data) -> String {
    match at {
        0 if data.entry.is_empty() => "code_image".into(),
        n => format!("tail{n}"),
    }
}

fn order(sites: &[Site], aims: &[Aim]) -> Vec<(usize, String, usize)> {
    let calls = sites.iter().map(|s| (s.offset, s.name(), s.distance));
    let aims = aims.iter().map(|a| (a.offset, a.name(), a.distance));
    let mut all = calls.chain(aims).collect::<Vec<_>>();
    all.sort();
    all
}

pub(super) fn distances(sites: &[Site], aims: &[Aim]) -> String {
    let all = order(sites, aims);
    all.iter().map(|x| format!(" {}", x.2)).collect()
}

fn physical(data: &Data, count: usize) -> Vec<usize> {
    if data.order.is_empty() {
        return (0..count).rev().collect();
    }
    data.order.clone()
}

const SCALAR: &str = "compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def]";
const VECTOR: &str = "simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, wdecode_def, reg_def, sext_def, word_def]";

fn decode(wide: bool) -> String {
    match wide {
        true => format!("{SCALAR} | {VECTOR}"),
        false => SCALAR.into(),
    }
}

pub(super) fn decoding(wide: bool) -> String {
    format!("repeat {{ apply load_word {{ {} }} }}", decode(wide))
}

fn decode_blocks(parts: &[Part], data: &Data, wide: bool) -> Option<(String, String)> {
    const WORDS: usize = 16;
    let [part] = parts else { return None };
    let ops = &part.code.flat;
    if !wide
        || ops.len() < 2 * WORDS
        || data.name() != "body"
        || super::super::adopt::window().is_some()
        || super::super::adopt::through().is_some()
    {
        return None;
    }
    let image = data.image(parts);
    if image.len() != 4 * ops.len() {
        return None;
    }
    let words = ops.iter().map(|op| op.term()).collect::<Vec<_>>();
    let vector = |op: &String| op.starts_with("Wide");
    let runs = words.chunk_by(|a, b| vector(a) == vector(b));
    let blocks = runs.flat_map(|run| run.chunks(WORDS)).collect::<Vec<_>>();
    if 4 * blocks.len() > ops.len() {
        return None;
    }
    let mut lemmas = String::new();
    let mut steps = Vec::new();
    let mut at = 0;
    for block in blocks {
        let bytes = &image[4 * at..4 * (at + block.len())];
        let body = super::super::data::prefix(bytes, "rest");
        let code = block.iter().rev().fold("code".to_string(), |rest, op| {
            format!("Cons ({op}) ({rest})")
        });
        let prove = if vector(&block[0]) {
            format!("repeat {{ apply load_word {{ {VECTOR} | {SCALAR} }} }}")
        } else {
            decoding(true)
        };
        writeln!(
            lemmas,
            r#"theorem load_block{at}: !rest code.
  (!mem p. aligned p /\ loaded rest mem p ==> installed code (fetch mem) p) ==>
  !mem p. aligned p /\ loaded ({body}) mem p ==> installed ({code}) (fetch mem) p
proof
  intro1; intro1; intro1
  {prove}
  assumption
qed"#
        )
        .unwrap();
        steps.push(format!("apply load_block{at}"));
        at += block.len();
    }
    Some((lemmas, steps.join("\n  ")))
}

fn decode_group(
    positions: &super::position::Positions,
    bytes: &[u8],
    code: &Code,
    wide: bool,
) -> (String, String) {
    let mut body = String::new();
    let mut parameters = vec!["a0".to_string()];
    let mut goals = Vec::new();
    for (i, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let at = i * 4;
        if positions.lifted(at) {
            let names = [0, 1, 2, 3].map(|j| format!("b{}", at + j));
            let op = positions.instruction(at, code.flat[i]);
            goals.push(format!("understood (word {}) = {op}", names.join(" ")));
            for name in &names {
                write!(body, "Byte {name} (").unwrap();
            }
            parameters.extend(names);
        } else {
            for byte in word {
                write!(body, "Byte {byte} (").unwrap();
            }
        }
    }
    body.push_str("End");
    body.push_str(&")".repeat(bytes.len()));
    let intro = "intro1; ".repeat(parameters.len() + goals.len());
    let parameters = parameters.join(" ");
    let goals = goals.join(" ==> ");
    let proof = decode(wide);
    let lemma = format!(
        r#"theorem decode_group: !{parameters}. {goals} ==>
  !mem p. aligned p /\ loaded ({body}) mem p ==> installed (list0 a0 Nil) (fetch mem) p
proof
  {intro}unfold [list0_def]
  repeat {{ apply load_word {{ assumption | {proof} }} }}
  intro; apply load_nil >> assumption
qed
"#
    );
    let apply = format!("unfold [body_def, code_image_def]; apply decode_group >> {{ {proof} }}");
    (lemma, apply)
}

fn install(
    out: &mut String,
    body: &str,
    size: usize,
    code: usize,
    defs: &str,
    lemma: &str,
    read: &str,
) {
    writeln!(out, r#"{lemma}theorem decode_image: !mem p.
  aligned p /\ loaded {body} mem p ==> installed code_image (fetch mem) p
proof
  {read}
qed

theorem install_image: !mem p.
  aligned p ==> loaded {body} mem p ==> p + {size} < WORD ==>
  installed code_image (within p (p + {size}) (fetch mem)) p
proof
  intro
  have len "size code_image = {code}" {{ simp [{defs}, size_def] }}
  apply installed_within {{ apply decode_image >> assumption }} {{ arith }} {{ rewrite [len]; arith }}
qed
"#).unwrap();
}

pub(super) fn standalone(out: &mut String, bytes: &[u8], code: &[String]) {
    out.push_str("define code_image = ");
    for op in code {
        write!(out, "Cons ({op}) (").unwrap();
    }
    writeln!(out, "Nil{};", ")".repeat(code.len())).unwrap();
    writeln!(
        out,
        "define body = {};\n",
        super::super::data::literal(bytes)
    )
    .unwrap();
    let defs = "code_image_def";
    let read = format!(
        "unfold [body_def, {defs}]\n  {}\n  intro; apply load_nil >> assumption",
        decoding(true)
    );
    install(out, "body", bytes.len(), bytes.len(), defs, "", &read);
}

pub(super) fn image(
    out: &mut String,
    parts: &[Part],
    data: &Data,
    tags: &[usize],
    kernel: Option<Kernel>,
    positions: &super::position::Positions,
) {
    if !data.gaps.is_empty() {
        return super::sparse::image(out, parts, data, tags);
    }
    let size = parts[0].code.size;
    let body = data.name();
    let count = parts.len();
    let mut defs = Vec::new();
    let order = physical(data, count);
    for (at, &index) in order.iter().enumerate().rev() {
        let tag = tags[index];
        let rest = match order.get(at + 1) {
            None => "Nil".into(),
            Some(_) => tail(at + 1, data),
        };
        let given = positions.value() + &distances(&sites(parts, index), &aims(&parts[index].code));
        writeln!(out, "define {} = list{tag}{given} {rest};", tail(at, data)).unwrap();
        defs.push(format!("list{tag}_def"));
    }
    defs.extend((0..count).map(|at| tail(at, data) + "_def"));
    let front = data.front();
    if let Some(front) = &front {
        let list = front.list(&tail(0, data));
        writeln!(out, "define code_image = {list};").unwrap();
        defs.push(format!("wipe{}_def", front.answers));
        defs.push("code_image_def".into());
    }
    let defs = defs.join(", ");
    let ops = parts.iter().flat_map(|p| p.code.segments.values());
    let mut ops = ops.flat_map(|s| &s.code);
    let wide = front.is_some() || ops.any(|op| op.term().starts_with("Wide"));
    let (lemma, read) = if positions.byte.is_some() {
        decode_group(positions, &data.image(parts), &parts[0].code, wide)
    } else {
        let (lemmas, load) =
            decode_blocks(parts, data, wide).unwrap_or_else(|| (String::new(), decoding(wide)));
        (
            lemmas,
            format!("unfold [{body}_def, {defs}]\n  {load}\n  intro; apply load_nil >> assumption"),
        )
    };
    let header = match kernel {
        Some(kernel) => system::header(&data.list(parts), kernel, data),
        None => match parts.iter().find_map(crew::shape) {
            Some(shape) => crew::header(&data.list(parts), shape, data),
            None if data.name() == "body" && parts.iter().any(|p| !p.code.flat.is_empty()) => {
                let bytes = data.image(parts);
                format!("define body = {};\n", super::super::data::literal(&bytes))
            }
            None => data.header(&defs),
        },
    };
    writeln!(out, "{header}").unwrap();
    install(out, body, size, data.code, &defs, &lemma, &read);
    if let Some(kernel) = kernel {
        out.push_str(&system::bells(&data.list(parts), size, kernel, body));
    }
}

fn contiguous(
    out: &mut String,
    parts: &[Part],
    data: &Data,
    tags: &[usize],
    value: &str,
) -> Vec<usize> {
    let mut locations = vec![0; parts.len()];
    match data.front() {
        Some(front) => out.push_str(&front.theorem()),
        None => writeln!(out, "\ntheorem located0: !f p. installed code_image f p ==> installed code_image f p\nproof intro; assumption qed").unwrap(),
    }
    let layout = physical(data, parts.len());
    for (at, &index) in layout.iter().enumerate() {
        locations[index] = at;
        let (tag, code) = (tags[index], &parts[index].code);
        let (base, given) = (
            place(code.base),
            value.to_owned() + &distances(&sites(parts, index), &aims(&parts[index].code)),
        );
        let words = given.split(' ').filter(|d| !d.is_empty());
        let words = words.map(|d| format!(" \"{d}\"")).collect::<String>();
        let split = if at == 0 { "" } else { "; cases before" };
        let after = moved(code.base, code.own);
        let (rest, goal, shown) = match layout.get(at + 1) {
            None => ("Nil".to_string(), String::new(), String::new()),
            Some(&index) => {
                let next = place(parts[index].code.base);
                let rest = tail(at + 1, data);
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
            tail(at, data),
            tail(at, data),
        )
        .unwrap();
    }
    locations
}

pub(super) fn join(parts: &[Part], data: &Data, tags: &[usize], value: &str) -> String {
    let last = parts.len() - 1;
    let size = parts[last].code.size;
    let mut out = String::new();
    let installation = data.installation();
    let locations = data
        .gaps
        .is_empty()
        .then(|| contiguous(&mut out, parts, data, tags, value));
    for (index, part) in parts.iter().enumerate() {
        let (tag, base) = (tags[index], part.code.base);
        let (sites, aims) = (sites(parts, index), aims(&part.code));
        let order = order(&sites, &aims);
        let mut steps = String::new();
        for site in &sites {
            let to = site.target(base, &site.distance.to_string());
            let callee = tags[site.callee];
            let there = place(parts[site.callee].code.base);
            writeln!(steps, "  have same{} \"{to} = {there}\" {{ arith }}\n  have room{} \"{to} < WORD\" {{ arith }}\n  have near{} \"meets{callee} {}f {to}\" {{ rewrite [same{}]; apply placed{callee} >> assumption }}", site.block, site.block, site.block, data.at(&parts[site.callee]), site.block).unwrap();
        }
        for aim in &aims {
            let (at, n) = (aim.offset, aim.distance);
            let to = data.spot(aim.table);
            writeln!(steps, "  have aim{at} \"WADD {} {n} = {to}\" {{ have flat \"WADD {} {n} = {} + {n}\" {{ apply wadd_small >> arith }}; arith }}", moved(base, at), moved(base, at), moved(base, at)).unwrap();
        }
        let given = order.iter().map(|x| format!(" \"{}\"", x.2));
        let given = given.collect::<String>();
        let first = data.quoted(part);
        let own = part.manner().lead();
        let lead = data.at(part);
        let bells = match part.manner() {
            Manner::Plain | Manner::Calm => String::new(),
            Manner::Acting => " ==> bells Y p".into(),
            Manner::Weaving => {
                let shape = parts.iter().find_map(crew::shape);
                shape.map_or(String::new(), |c| format!(" ==> Q = {}", place(c.at)))
            }
        };
        if let Some(own) = crew::shape(part) {
            let near = moved(base, own.enter);
            writeln!(steps, "  have seat \"Q = {near}\" {{ arith }}").unwrap();
        }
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
        let paged = paged(&part.law);
        for (i, text) in besides(&part.law).iter().enumerate() {
            let Some((_, far)) = text.split_once(" = WADD") else {
                continue;
            };
            writeln!(
                steps,
                "  have beside{i} \"WADD{far} = WADD{far}\" {{ rewrite [reflexive] }}"
            )
            .unwrap();
        }
        let goal = format!("meets{tag} {lead}f {}", place(base));
        let close = format!(
            "apply unit{tag} {first}\"f\" \"{}\"{given} >> {{ assumption | arith }}",
            place(base)
        );
        let own_code = if let Some(positions) = &locations {
            let pos = positions[index];
            let more = if pos == last { "" } else { "  cases own\n" };
            format!("  note own located{} \"f\" \"p\"\n{more}", pos + 1)
        } else {
            "  have own \"installed_parts f p\" { assumption }\n  unfold_at own [installed_parts_def]\n".to_string()
        };
        writeln!(
            out,
            "\ntheorem placed{tag}: !{own}f p. {installation} f p ==> p + {size} < WORD{bells}{paged} ==> {goal}\nproof\n  intro\n{own_code}{steps}  {close}\nqed"
        )
        .unwrap();
    }
    out
}

impl Data {
    pub(super) fn filled(&self, text: &str) -> String {
        let named = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let known = self.blocks.iter();
        let known = known.map(|b| (format!("table{}", (b.slot - TABLES) / 2), b.place()));
        let known = known.collect::<BTreeMap<_, _>>();
        let mut out = String::new();
        let mut rest = text;
        while !rest.is_empty() {
            let end = rest.find(|c| !named(c)).unwrap_or(rest.len());
            let (word, after) = rest.split_at(end);
            out.push_str(known.get(word).map_or(word, String::as_str));
            let next = after.find(named).unwrap_or(after.len());
            out.push_str(&after[..next]);
            rest = &after[next..];
        }
        out
    }

    pub(crate) fn addresses(&self) -> String {
        let all = self.blocks.iter().map(Block::place);
        all.map(|x| format!(" {x}")).collect()
    }

    pub(super) fn spot(&self, table: usize) -> String {
        let slot = TABLES + 2 * table;
        let block = self.blocks.iter().find(|b| b.slot == slot);
        block.expect("the values of a table").place()
    }

    fn at(&self, part: &Part) -> String {
        let first = part.manner().lead();
        let tables = tables(&part.law).into_iter();
        let tables = tables.map(|k| format!("{} ", self.spot(k)));
        first.to_string() + &tables.collect::<String>()
    }

    fn quoted(&self, part: &Part) -> String {
        let first = part.manner().first();
        let tables = tables(&part.law).into_iter();
        let tables = tables.map(|k| format!("\"{}\" ", self.spot(k)));
        first.to_string() + &tables.collect::<String>()
    }
}

impl Writer<'_> {
    pub(super) fn whole(&self) -> String {
        let ready = format!(
            "ready{}{} {}f p",
            self.private.unwrap_or(0),
            self.positions.parameter(),
            self.lead()
        );
        match self.manned("r") {
            Some(manned) => format!("{ready} ==> {manned}"),
            None => ready,
        }
    }

    pub(super) fn trap(&self) -> String {
        let all = quoted(&self.leading());
        match all.is_empty() {
            true => all,
            false => format!(" {}", all.trim_end()),
        }
    }

    pub(super) fn leading(&self) -> Vec<(String, &'static str)> {
        leading(self.manner, &tables(self.outer))
    }

    pub(super) fn lead(&self) -> String {
        spelled(&self.leading())
    }

    pub(super) fn meets(&mut self) {
        let tag = self.private.unwrap_or(0);
        let tables = self.addresses();
        let (ghosts, admitted, goal) = match (self.private, self.tall) {
            (Some(tag), true) => (
                " (H:num -> bool) (G:num -> num)",
                format!("need{tag} H G{tables}"),
                format!("(done{tag} H G r h)"),
            ),
            _ if self.positions.byte.is_some() => ("", self.admitted(), "(expected r h)".into()),
            _ => ("", self.admitted(), self.goal()),
        };
        let memory = match self.tall {
            true => "(veil H G h)",
            false => "h",
        };
        if !self.code.raw.is_empty() {
            let raw = &self.code.raw;
            let other = raw.iter().map(|x| format!("~(j = {})", x.1));
            let other = other.collect::<Vec<_>>().join(" /\\ ");
            let low = raw.iter().map(|(_, r, n)| {
                format!(" /\\ MOD (s {r}) {} = r {r} /\\ s {r} < WORD", 1u64 << n)
            });
            let low = low.collect::<String>();
            writeln!(self.out, "define seated (s:num -> num) (r:num -> num) = (!j. {other} ==> s j = r j){low};\n\ntheorem seated_at: !s r j. seated s r ==> {other} ==> s j = r j\nproof intro; unfold_at h1 [seated_def]; cases h1; have all \"!j. {other} ==> s j = r j\" {{ assumption }}; apply all; assumption qed\n").unwrap();
            writeln!(self.out, "define meets{tag} (f:num -> instr) e = !R W (r:num -> num) (s:num -> num) z c (h:num -> num) nf vf. {admitted} R W r h ==> seated s r ==> returns f R W (Mach s z c e h nf vf) {goal};").unwrap();
            return;
        }
        let start = self.opening_run();
        let log = if self.top {
            ""
        } else if self.behavior.private_history {
            self.prior_type()
        } else {
            self.journal_type()
        };
        writeln!(self.out, "define meets{tag}{} (f:num -> instr) e = !R W{ghosts} (r:num -> num) z c (h:num -> num) nf vf{log}. {admitted} R W r h ==>{} {start} (Mach r z c e {memory} nf vf) {goal};", typed(&self.leading()), self.manned("r").map_or(String::new(), |m| format!(" {m} ==>"))).unwrap();
    }

    pub(super) fn unit(&mut self, sites: &[Site], tags: &[usize]) {
        if let Some(byte) = self.positions.byte {
            let n = byte.literal;
            let size = self.code.own;
            writeln!(self.out, r#"
theorem unit0: !f p. code0 f p {n} ==> p + {size} < WORD ==> meets0 f p
proof
  intro
  have all "ready0 {n} f p" {{ unfold [ready0_def]; assumption }}
  have agree "agreed = search_agreed {n}" {{ ext; ext; ext; ext; rewrite [agreed_def, search_agreed_def] }}
  have shape "expected = search_expected {n}" {{ ext; ext; ext; rewrite [expected_def, search_expected_def, agree] }}
  have byte "{n} < 256" {{ arith }}
  unfold [meets0_def]; intro; rewrite [shape]; apply run0 "f" "R" "W" "{n}" >> assumption
qed"#).unwrap();
            return;
        }

        let tag = self.private.unwrap_or(0);
        let aims = aims(self.code);
        let order = order(sites, &aims);
        let own = order.iter().map(|x| format!(" {}", x.1));
        let own = own.collect::<String>();
        let mut premises = vec![
            format!("code{tag} f p{own}"),
            format!("p + {} < WORD", self.code.own),
        ];
        for site in sites {
            let to = site.target(0, &site.name());
            premises.push(format!("{to} < WORD"));
            let lead = self.callees.get(site.callee);
            let lead = lead.map_or_else(|| self.lead(), Part::lead);
            premises.push(format!("meets{} {lead}f {to}", tags[site.callee]));
        }
        let shape = crew::found(&self.outer.signature);
        premises.extend(shape.map(|c| format!("Q = {}", place(c))));
        premises.extend(aims.iter().map(Aim::fact));
        premises.extend(besides(self.outer));
        let bells = traps(self.code);
        premises.extend(bells.iter().map(|at| format!("Y {}", place(*at))));
        let lead = self.lead();
        let exists = order.iter().map(|x| format!("exists \"{}\"; ", x.1));
        let named = match self.tables().is_empty() {
            true => String::new(),
            false => format!(" \"f\" \"R\" \"W\"{}", self.given()),
        };
        writeln!(
            self.out,
            "\ntheorem unit{tag}: !{lead}f p{own}. {} ==> meets{tag} {lead}f p\nproof\n  intro\n  have all \"ready{tag} {lead}f p\" {{ unfold [ready{tag}_def]; {}conjs >> assumption }}\n  unfold [meets{tag}_def]; intro; apply run{tag}{} >> assumption\nqed",
            premises.join(" ==> "),
            exists.collect::<String>(),
            match self.woven() && named.is_empty() {
                true => self.manner.trap(),
                false => &named,
            }
        )
        .unwrap();
    }
}
