use super::local::Site;
use super::{
    answer, cell, input, place, plain, same, word, Claim, Data, Fact, Flow, Names, Part, Slot,
    Writer, TRY,
};
use crate::arm::Insn;
use crate::flow::data::literal;
use crate::model::{Access, Buffer, Region, Signature};
use crate::parse::{ROOM, TARGET};
use std::fmt::Write;

const START: usize = 8;
const FINISH: usize = 4;
const CREW: usize = 288;
const LOW: usize = 12;
const REACH: u64 = 98272;
const ACTS: [(usize, &str); 4] = [
    (116, "Last 8 T 1 9"),
    (192, "First 8 1 8 9"),
    (228, "First 8 1 8 1"),
    (280, "Last 8 T 0 9"),
];
const PARTS: [(&str, usize, usize); 6] = [
    ("crew_open", 0, 52),
    ("crew_give", 56, 120),
    ("crew_own", 124, 152),
    ("crew_take", 156, 204),
    ("crew_close", 208, 224),
    ("crew_kid", 232, 284),
];

#[derive(Clone, Copy)]
pub(super) struct Shape {
    pub enter: usize,
    pub at: usize,
    base: usize,
    tag: usize,
    words: usize,
    target: bool,
    far: u32,
}

impl Shape {
    fn passed(self) -> usize {
        self.words - if self.target { 5 } else { 3 }
    }
}

pub(super) fn found(own: &Signature) -> Option<usize> {
    own.buffer(ROOM).map(|_| 4 * own.slots() + 44)
}

pub(super) fn shape(part: &Part) -> Option<Shape> {
    let own = &part.law.signature;
    let enter = found(own)?;
    let far = part.code.segments[&0].code.iter().find_map(|op| match op {
        Insn::Call(far) => Some(*far),
        _ => None,
    })?;
    Some(Shape {
        enter,
        at: part.code.base + enter,
        base: part.code.base,
        tag: 0,
        words: own.slots(),
        target: own.buffer(TARGET).is_some(),
        far,
    })
}

pub(super) fn shapes(parts: &[Part]) -> Vec<Option<Shape>> {
    let all = parts.iter().enumerate();
    all.map(|(k, p)| shape(p).map(|own| Shape { tag: k + 1, ..own }))
        .collect()
}

pub(super) fn manned(room: usize, state: &str) -> String {
    let next = room + 1;
    format!("manned f act J Q ({state} {room}) ({state} {next}) {state}")
}

fn edges(
    flow: &Flow,
    own: &Signature,
    at: usize,
    strip: &crate::flow::Strip,
    names: Names,
) -> (String, String, Vec<String>) {
    let mut asked = Vec::new();
    let region = strip.region;
    let base = names(Slot::Arg(region.0));
    let place = |x| match own.unit(region).stride {
        1 => format!("{base} + {}", flow.show(x, names)),
        stride => format!("{base} + {} * {stride}", flow.show(x, names)),
    };
    let claim = |k: usize| &flow.duties[at + k].1;
    let mut all = |cases: Vec<(&[Fact], String)>| {
        let mut cases = cases.into_iter().rev();
        let last = cases.next().map(|c| c.1).unwrap_or_default();
        cases.fold(last, |rest, (given, x)| {
            let given = given.iter().map(|&g| flow.state(g, names));
            let given = given.collect::<Vec<_>>().join(" /\\ ");
            let text = format!("(if {given} then {x} else {rest})");
            asked.push(given);
            text
        })
    };
    let ends = (0..strip.highs).map(|j| {
        let c = claim(strip.lows * strip.highs + j);
        (&c.guards[..], place(c.goal.0))
    });
    let ends = ends.collect::<Vec<_>>();
    let less = ends.first().map_or(0, |e| e.0.len());
    let starts = (0..strip.lows).map(|i| {
        let c = claim(i * strip.highs);
        (&c.guards[..c.guards.len() - less], place(c.goal.0))
    });
    let (low, high) = (all(starts.collect()), all(ends));
    asked.sort();
    asked.dedup();
    (low, high, asked)
}

fn parted(asked: &[String], body: &str) -> String {
    let Some((first, rest)) = asked.split_first() else {
        return format!("{{ {body} }}");
    };
    let rest = parted(rest, body);
    format!("cases \"{first}\" >> {{ {{ ifs >> {rest} }} | {rest} }}")
}

fn choice(all: &[String]) -> String {
    match all {
        [] => "F".into(),
        all => all.join(" \\/ "),
    }
}

fn road(i: usize, all: usize) -> String {
    let last = if i + 1 == all { "" } else { "left; " };
    format!("{}{last}", "right; ".repeat(i))
}

fn alike(a: usize, b: usize) -> String {
    let more = |k: usize| k - LOW;
    match (a < LOW, b < LOW) {
        (true, true) => format!("args_low \"s\" \"r\" \"{a}\" \"{b}\""),
        (true, false) => format!("args_mid \"s\" \"r\" \"{a}\" \"{b}\" \"{}\"", more(b)),
        _ => format!(
            "args_high \"s\" \"r\" \"{a}\" \"{b}\" \"{}\" \"{}\"",
            more(a),
            more(b)
        ),
    }
}

fn swap(text: &str, names: &[(&str, &str)]) -> String {
    let names = names.iter().map(|&(a, b)| (a, b.to_string())).collect();
    crate::module::rename(&names, text)
}

fn at_turn(text: &str) -> String {
    swap(text, &[("turn", "i"), ("h", "l")])
}

fn after_team(text: &str) -> String {
    swap(text, &[("h", "l")])
}

fn refused(reason: &str) -> String {
    format!("no proof is available yet for together {reason}, compile this program without a proof")
}

pub(in crate::flow) fn check(parts: &[Part]) -> Result<(), String> {
    let mut teams = parts.iter().filter(|p| found(&p.law.signature).is_some());
    let Some(team) = teams.next() else {
        return match parts.iter().any(|p| p.law.signature.crew().is_some()) {
            true => Err(refused("without a block of threads")),
            false => Ok(()),
        };
    };
    if teams.next().is_some() {
        return Err(refused("with more than one block"));
    }
    if parts.iter().any(|p| p.system.is_some()) {
        return Err(refused("beside system calls"));
    }
    let mut buffers = parts.iter().flat_map(|p| &p.law.signature.buffers);
    if buffers.any(Buffer::table) {
        return Err(refused("beside a constant table"));
    }
    let own = &team.law.signature;
    if own.buffer(TARGET).is_some_and(|b| b.unit.stride != 8) {
        return Err(refused("unless each part gives a u64 to x[i]"));
    }
    let given = own.placed().filter(|b| !b.crew && b.name != TARGET);
    let alone = |b: &Buffer| {
        let own = team.flow.strips.iter().find(|s| s.region == b.region);
        own.is_some_and(|s| s.alone)
    };
    if given
        .filter(|b| b.access == Access::Write)
        .any(|b| !alone(b))
    {
        return Err(refused(
            "unless each part writes to one piece of a slice, such as x[i * n..(i + 1) * n]",
        ));
    }
    if parts.iter().any(|p| p.flow.measure.is_some()) {
        return Err(refused("beside a recursive function"));
    }
    if team.code.depth.unit > 0 || team.code.depth.base > REACH {
        return Err(refused("with parts that need this much stack"));
    }
    Ok(())
}

pub(super) fn woven(text: &str) -> String {
    text.replace("!f R W", "!act J Q f R W")
        .replace("\"f\" \"R\" \"W\"", "\"act\" \"J\" \"Q\" \"f\" \"R\" \"W\"")
        .replace("returns f R W", "weaves f act J R W")
        .replace("returns  f", "returns f")
}

pub(super) fn header(list: &[Insn], shape: Shape, data: &Data) -> String {
    let code = data.name();
    let bytes = crate::arm::bytes(list);
    let n = data.code;
    let mut out = String::new();
    let mut pieces = Vec::new();
    let mut from = 0;
    let ends = ACTS.iter().map(|(at, _)| shape.at + at);
    for at in ends.chain([bytes.len()]) {
        for (name, low, high) in [("run", from, at), ("spot", at, at + 4)] {
            if high <= bytes.len() {
                let name = format!("{name}{at}");
                writeln!(out, "define {name} = {};", literal(&bytes[low..high])).unwrap();
                pieces.push((name, low, high - low));
            }
        }
        from = at + 4;
    }
    let whole = |k: usize| {
        let rest = pieces[k..].iter().rev();
        rest.fold("End".to_string(), |rest, x| {
            format!("(join {} {rest})", x.0)
        })
    };
    let names = pieces.iter().map(|p| format!("{}_def, ", p.0));
    let rules = format!("{}join_def", names.collect::<String>());
    writeln!(out, "compute {code} = {} [{rules}];", whole(0)).unwrap();
    let mut facts = Vec::new();
    let mut proof = format!("  have ready \"loaded {} h p\" {{ have same \"{} = {code}\" {{ simp [{code}_def, {rules}] }}; rewrite [same]; assumption }}\n", whole(0), whole(0));
    for (i, (name, from, size)) in pieces.iter().enumerate() {
        let here = place(*from);
        let (rest, next) = (whole(i + 1), place(from + size));
        writeln!(proof, "  have size{i} \"extent {name} = {size}\" {{ simp [{name}_def, extent_def] }}\n  have cut{i} \"loaded {name} h {here} /\\ loaded {rest} h ({here} + extent {name})\" {{ apply grouped_load; assumption }}\n  have move{i} \"{here} + extent {name} = {next}\" {{ rewrite [size{i}]; arith }}\n  unfold_at cut{i} [move{i}]").unwrap();
        if name.starts_with("spot") {
            facts.push(format!("loaded {name} h {here}"));
        }
    }
    writeln!(out, "\ntheorem body_spots: !h p. loaded {code} h p ==> {}\nproof\n  intro\n{proof}  conjs >> assumption\nqed", facts.join(" /\\ ")).unwrap();
    let mut goals = Vec::new();
    let mut steps = String::new();
    for (k, (at, act)) in ACTS.iter().enumerate() {
        let at = shape.at + at;
        let four = &bytes[at..at + 4];
        let list = four.iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
        let given = four
            .iter()
            .map(|b| format!("\"{b}\""))
            .collect::<Vec<_>>()
            .join(" ");
        let sum = u32::from_le_bytes([four[0], four[1], four[2], four[3]]);
        goals.push(format!("text_act p (p + {n}) h door {} = {act}", place(at)));
        writeln!(steps, "  have order{k} \"order (word {list}) = {act}\" {{ have w \"word {list} = {sum}\" {{ unfold [word_def]; arith }}; rewrite [w]; unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }}\n  have here{k} \"loaded spot{at} h {}\" {{ assumption }}; unfold_at here{k} [spot{at}_def]\n  have even{k} \"aligned {}\" {{ apply aligned_on {{ assumption }} {{ simp }} }}\n  have act{k} \"text_act p (p + {n}) h door {} = {act}\" {{ apply act_here \"p\" \"p + {n}\" \"h\" \"door\" \"{}\" {given} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} }}", place(at), place(at), place(at), place(at)).unwrap();
    }
    writeln!(out, "\ntheorem body_acts: !h p door. aligned p ==> loaded {code} h p ==> {}\nproof\n  intro; note spots body_spots \"h\" \"p\"; cases spots\n{steps}  conjs >> assumption\nqed\n", goals.join(" /\\ ")).unwrap();
    out + &data.tail()
}

impl Writer<'_> {
    pub(super) fn guarded_entry(&self) -> String {
        let mut text = self.outer.entry();
        if found(&self.outer.signature).is_some() {
            return text;
        }
        for strip in &self.flow.strips {
            let own = &self.outer.signature;
            let (a, len) = (word(strip.region.0), own.room(strip.region));
            let (low, high, _) = edges(self.flow, own, strip.own, strip, &plain);
            for right in ["R", "W"] {
                let whole = format!("permits {right} ({a}) ({len})");
                let part = format!("opened {right} ({a}) ({len}) ({low}) ({high})");
                text = text.replace(&whole, &part);
            }
        }
        text
    }

    pub(super) fn cutout(&self, right: &str, from: usize, len: &str) -> Option<String> {
        if found(&self.law.signature).is_some() {
            return None;
        }
        let own = self.flow.strips.iter().find(|s| s.region.0 == from)?;
        let (low, high, asked) = edges(self.flow, &self.law.signature, own.own, own, &plain);
        let base = word(from);
        let near = parted(&asked, TRY);
        Some(format!(
            "apply opened_window \"{right}\" \"{base}\" \"{len}\" \"{low}\" \"{high}\" >> {{ {TRY} | {near} }}"
        ))
    }

    pub(super) fn tally(&self, base: &str) -> Option<String> {
        let own = self.law.signature.crew()?;
        if word(own.0) != base {
            return None;
        }
        let known = self.law.noted(own);
        let (least, rights) = known.split_once(" ==> ")?;
        Some(format!("have known \"{known}\" {{ assumption }}; have least \"{least}\" {{ arith }}; have rights \"{rights}\" {{ apply known; assumption }}; cases rights; assumption"))
    }

    pub(super) fn woven(&self) -> bool {
        self.manner == super::Manner::Weaving
    }

    pub(super) fn manned(&self, state: &str) -> Option<String> {
        let own = self.woven().then(|| self.outer.signature.crew())??;
        Some(manned(own.0, state))
    }

    fn passed(&self) -> Vec<Region> {
        let all = self.outer.signature.placed();
        let all = all.filter(|b| !b.crew && b.name != TARGET);
        all.map(|b| b.region).collect()
    }

    fn told(&self) -> String {
        let Some(target) = self.outer.signature.buffer(TARGET) else {
            return "T".into();
        };
        let target = target.region;
        let place = word(target.0);
        let all = self.flow.ensures.iter().filter_map(|claim| {
            let (p, ..) = claim.bound?;
            let one = Claim {
                bound: None,
                ..claim.clone()
            };
            let text = self.flow.announce(&one, &|slot| match slot {
                Slot::Param(own) if own == p => "turn".into(),
                slot => plain(slot),
            });
            let own = format!("(load 8 after (({place}) + (turn * 8)))");
            Some(text.replace(&own, "value"))
        });
        let all = all.collect::<Vec<_>>();
        match all.is_empty() {
            true => "T".into(),
            false => all.join(" /\\ "),
        }
    }

    fn piece(&mut self, tag: usize, shape: Shape, site: &Site) -> Result<(), String> {
        let own = self.outer.signature.clone();
        let m = shape.passed();
        let count = word(shape.words - 1);
        let callee = &self.callees[site.callee];
        let near = site.callee + 1;
        let reach = callee.code.depth.base;
        let area = format!("(cellar s {reach})");
        let bytes = |r: Region| format!("byte_in ({}) ({}) x", word(r.0), own.room(r));
        let strips = self.flow.strips.clone();
        let written = |r: Region| strips.iter().any(|s| s.region == r);
        let still = self.passed().into_iter().filter(|&r| !written(r));
        let still = still.collect::<Vec<_>>();
        let sees = still.iter().map(|&r| bytes(r)).collect::<Vec<_>>();
        let outs = strips.iter().map(|s| bytes(s.region)).collect::<Vec<_>>();
        let names = |slot: Slot| match slot {
            Slot::Arg(0) => "turn".into(),
            Slot::Arg(k) if k < super::FORMAL => format!("({})", word(k + 1)),
            slot => plain(slot),
        };
        let inner = &callee.law.signature;
        let ends = |w: usize| {
            let strip = &callee.flow.strips[w];
            edges(&callee.flow, inner, strip.own, strip, &names)
        };
        let sets = (0..strips.len()).map(|w| {
            let (low, high, _) = ends(w);
            format!("({} /\\ {low} <= x /\\ x < {high})", outs[w])
        });
        let sets = sets.collect::<Vec<_>>();
        let mut steps = String::new();
        let mut back = "  have c \"i = s 0\" { rewrite [b] }\n".to_string();
        for j in 0..m {
            let (mine, given) = (cell("s", input(j + 1)), word(j + 2));
            writeln!(
                back,
                "  have c{j} \"{given} = {mine}\" {{ rewrite [b{j}] }}"
            )
            .unwrap();
            writeln!(steps, "  have w{j} \"arg s {} = arg r {}\" {{ apply picked_at \"s\" \"r\" \"{m}\" \"{j}\" >> {{ assumption | arith }} }}\n  have b{j} \"{mine} = {given}\" {{ apply {} >> {{ assumption | arith }} }}", j + 1, j + 2, alike(j + 1, j + 2)).unwrap();
        }
        for (i, &r) in still.iter().enumerate() {
            let (a, len) = (word(r.0), own.room(r));
            writeln!(steps, "  have in{i} \"!x. {} ==> sees{tag} r x\" {{ intro; unfold [sees{tag}_def]; {}assumption }}", bytes(r), road(i, still.len())).unwrap();
            writeln!(steps, "  have got{i} \"permits R ({a}) ({len}) /\\ clear {area} ({a}) ({len})\" {{ apply slice_held \"R\" \"{area}\" \"(sees{tag} r)\" >> {{ assumption | {{ intro; apply in{i}; assumption }} }} }}; cases got{i}").unwrap();
        }
        let all = strips.len();
        for (w, s) in strips.iter().enumerate() {
            let (a, len) = (word(s.region.0), own.room(s.region));
            let (low, high, _) = ends(w);
            let [low, high] = [low, high].map(|x| at_turn(&x));
            writeln!(steps, "  have out{w} \"!x. {} ==> outs{tag} r x\" {{ intro; unfold [outs{tag}_def]; {}assumption }}", outs[w], road(w, all)).unwrap();
            writeln!(steps, "  have free{w} \"clear {area} ({a}) ({len})\" {{ apply clear_within \"{area}\" \"(outs{tag} r)\" >> {{ assumption | {{ intro; apply out{w}; assumption }} }} }}").unwrap();
            for right in ["R", "W"] {
                writeln!(steps, "  have open{w}{right} \"opened {right} ({a}) ({len}) ({low}) ({high})\" {{ unfold [opened_def]; intro; have y \"R x /\\ W x\" {{ apply sets; unfold [sets{tag}_def]; {}conjs >> assumption }}; cases y; assumption }}", road(w, all)).unwrap();
            }
            for part in 0..(s.lows + 1) * s.highs {
                let mine = &self.flow.duties[s.at + part].1;
                let text = after_team(&self.flow.announce(mine, &plain));
                let goal = callee
                    .flow
                    .announce(&callee.flow.duties[s.own + part].1, &names);
                let goal = at_turn(&goal);
                writeln!(steps, "  have all{w}{part} \"{text}\" {{ assumption }}\n  have fit{w}{part} \"{goal}\" {{ {{ apply all{w}{part} >> {{ assumption | arith }} }} | {{ intro; apply all{w}{part} >> {{ assumption | arith }} }} | close }}").unwrap();
            }
        }
        let rules = (0..m).map(|j| format!(", b{j}")).collect::<String>();
        if callee.flow.replies().len() != 1 {
            return Err(refused("with parts of more than one value"));
        }
        let mut ends = vec![format!("u 0 = {}", answer(0))];
        ends.extend(callee.kept().map(|r| same("u", "s", r)));
        ends.extend(callee.left("u", "s"));
        ends.push("(!j. 16 <= j ==> ~scratch j ==> u j = s j)".into());
        let ends = ends.join(" /\\ ");
        let turned = (0..m).map(|j| format!(", c{j}")).collect::<String>();
        let told = self.told();
        let show = match told.as_str() {
            "T" => format!("rewrite [told{tag}_def]"),
            _ => format!(
                "unfold [told{tag}_def]; rewrite [c{turned}]; conjs >> {{ assumption | close }}"
            ),
        };
        let done = format!("done{near} {area} G' s l");
        let after = format!("(veil {area} g' m)");
        let settle = match callee.law.signature.write_set() {
            None => "have quiet \"m = l\" { assumption }; rewrite [quiet]; assumption".to_string(),
            Some(mask) => {
                let mask = swap(&mask, &[("r", "s")]);
                format!("apply live_bytes \"{mask}\" \"l\" >> assumption")
            }
        };
        let (sees, outs, sets) = (choice(&sees), choice(&outs), choice(&sets));
        writeln!(self.out, r#"
define sees{tag} (r:num -> num) (x:num) = ({sees});
define outs{tag} (r:num -> num) (x:num) = ({outs});
define sets{tag} (r:num -> num) (h:num -> num) (turn:num) (x:num) = ({sets});
define told{tag} (r:num -> num) (h:num -> num) (turn:num) (value:num) (now:num -> num) = ({told});

theorem local{tag}: !n Rp Wp r h. fact_local n Rp Wp (told{tag} r h)
proof intro; unfold [fact_local_def, told{tag}_def]; intro; {{ assumption | simp }} qed

theorem inside{tag}: !r h i x. sets{tag} r h i x ==> outs{tag} r x
proof intro; unfold_at h1 [sets{tag}_def]; unfold [outs{tag}_def]; {inside} qed

theorem share{tag}: !(f:num -> instr) q H G Ra Wa (r:num -> num) l g. meets{near} f q ==> need{tag} H G Ra Wa r l ==> (!x. sees{tag} r x ==> g x = l x) ==> (!x. outs{tag} r x ==> g x = l x) ==>
  piece_good f q {m} ({count}) {reach} (always (sees{tag} r)) (owns ({count}) (sets{tag} r l) (outs{tag} r)) (told{tag} r l) (arg r) g
proof
  intro; have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  have allowed "need{tag} H G Ra Wa r l" {{ assumption }}; unfold_at allowed [need{tag}_def]
  apply piece_from "f" "q" "{m}" "{count}" "{reach}" "sees{tag} r" "sets{tag} r l" "outs{tag} r" "told{tag} r l" "r" "g" "l" {{ apply local{tag} }} {{ intro; apply inside{tag} "r" "l" "i"; assumption }} {{ assumption }} {{ assumption }}
  intro
  have b "s 0 = i" {{ assumption }}; have sets "!x. sets{tag} r l i x ==> R x /\ W x" {{ assumption }}
{steps}{back}  have ready "need{near} {area} G' R W s l" {{ unfold [need{near}_def]; rewrite [b{rules}]; conjs >> {TRY} }}
  have meets "meets{near} f q" {{ assumption }}; unfold_last [meets{near}_def]
  have ran "returns  f R W (Mach s z c q (veil {area} G' l) nf vf) ({done})" {{ apply meets >> assumption }}
  apply follow "{done}" {{ assumption }}
  intro; have over "{done} t" {{ assumption }}; unfold_at over [done{near}_def]
  have gave "give{near} s l v m" {{ assumption }}; unfold_at gave [give{near}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (s 30) {after} x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "{after}" "s 30"; assumption }}
  cases down
  have still "still {area} (s 31) g' G'" {{ assumption }}; unfold_at still [still_def]
  have fact "told{tag} r l i v m" {{ {show} }}
  have pure "!x. l x < 256 ==> m x < 256" {{ intro; {settle} }}
  apply leave; unfold [piece_ends_def]; exists "v"; exists "m"; exists "g'"; exists "u"; exists "x1"; exists "x2"; exists "x3"; exists "x4"; conjs >> {{ assumption | arith }}
qed"#, inside = match all {
            0 => "assumption".to_string(),
            1 => "assumption".to_string(),
            _ => format!("cases h1 {}", (0..all).map(|w| format!("{{ {}assumption }} ", road(w, all))).collect::<String>()),
        }).unwrap();
        self.spread(tag, shape);
        Ok(())
    }

    fn spread(&mut self, tag: usize, shape: Shape) {
        let own = self.outer.signature.clone();
        let strips = self.flow.strips.clone();
        let count = word(shape.words - 1);
        let all = strips.len();
        let turn = |slot: Slot| match slot {
            Slot::Param(_) => "turn".into(),
            slot => plain(slot),
        };
        let mut steps = String::new();
        let mut cases = Vec::new();
        let mut held = Vec::new();
        for (w, s) in strips.iter().enumerate() {
            let (low, high, asked) = edges(self.flow, &own, s.at, s, &turn);
            let last = |k: &str, x: &str| swap(x, &[("turn", k)]);
            let split = |k: &str, body: &str| {
                let asked = asked.iter().map(|c| last(k, c)).collect::<Vec<_>>();
                parted(&asked, body)
            };
            let (near, next) = (s.lows * s.highs, (s.lows + 1) * s.highs);
            let mut told = |name: &str, from: usize, tail: &str| {
                let mut out = String::new();
                for k in 0..near {
                    let claim = &self.flow.duties[s.at + from + k].1;
                    let text = self.flow.announce(claim, &plain);
                    writeln!(steps, "  have {name}{w}_{k} \"{text}\" {{ assumption }}").unwrap();
                    let goal = last("k", &self.flow.state(claim.goal, &turn));
                    write!(out, "{{ have y \"{goal}\" {{ apply {name}{w}_{k} >> {{ assumption | arith }} }}; {tail} }} | ").unwrap();
                }
                out + "absurd | close"
            };
            let one = told("one", 0, "arith");
            let two = told("two", next, "{ { unfold_at y [e]; rewrite [e]; { assumption | arith } } | { rewrite [e]; { assumption | arith | { diffs; arith } } } | arith | { diffs; arith } }");
            writeln!(
                steps,
                "  have up{w} \"!k. k < {count} ==> {} <= {}\" {{ intro; {} }}",
                last("k", &low),
                last("k", &high),
                split("k", &one)
            )
            .unwrap();
            let both = split("k", &split("(DIFF k 1)", &two));
            writeln!(steps, "  have on{w} \"!k. 1 <= k ==> k < {count} ==> {} <= {}\" {{ intro; have e \"DIFF k 1 + 1 = k\" {{ have y \"k = 1 + DIFF k 1\" {{ apply arith_diff_ge; assumption }}; arith }}; {} }}", last("(DIFF k 1)", &high), last("k", &low), both).unwrap();
            held.push(format!(
                "(byte_in ({}) ({}) x /\\ {low} <= x /\\ x < {high})",
                word(s.region.0),
                own.room(s.region)
            ));
            let mut arms = Vec::new();
            for (v, far) in strips.iter().enumerate() {
                let body = match v == w {
                    true => format!("apply chain_apart \"\\turn. {low}\" \"\\turn. {high}\" \"{count}\" \"i\" \"k\" \"x\" >> {{ assumption | {{ simp; assumption }} }}"),
                    false => {
                        format!("have no \"~byte_in ({b}) ({m}) x\" {{ apply slice_apart \"{a}\" \"{n}\" >> {{ assumption | {{ apply separate_reverse; assumption }} }} }}; absurd", a = word(s.region.0), n = own.room(s.region), b = word(far.region.0), m = own.room(far.region))
                    }
                };
                arms.push(match all {
                    1 => body,
                    _ => format!("{{ {body} }}"),
                });
            }
            cases.push(arms.join(" "));
        }
        let split = match all {
            0 => "absurd".to_string(),
            1 => cases.join(" "),
            _ => {
                let both = |k: &str| choice(&held).replace("turn", k);
                let near = cases.iter().map(|c| format!("{{ cases later {c} }}"));
                let near = near.collect::<Vec<_>>().join(" ");
                format!("have early \"{}\" {{ assumption }}; have later \"{}\" {{ assumption }}; cases early {near}", both("i"), both("k"))
            }
        };
        writeln!(self.out, r#"
theorem parted{tag}: !H G R W (r:num -> num) h. need{tag} H G R W r h ==> spread ({count}) (sets{tag} r h)
proof
  intro; have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}; unfold_at h1 [need{tag}_def]
{steps}  unfold [spread_def]; intro; intro
  have first "sets{tag} r h i x" {{ assumption }}; have second "sets{tag} r h k x" {{ assumption }}; unfold_at first [sets{tag}_def]; unfold_at second [sets{tag}_def]
  {split}
qed"#).unwrap();
    }

    pub(super) fn team(&mut self, tag: usize, shape: Shape, sites: &[Site]) -> Result<(), String> {
        let [site] = sites else {
            return Err(refused("without its part"));
        };
        self.piece(tag, shape, site)?;
        self.display(tag, shape);
        let (k, m) = (shape.words, shape.passed());
        let frame = (8 * k + 8).next_multiple_of(16);
        let reach = self.callees[site.callee].code.depth.base;
        let depth = self.code.depth.base;
        let run = shape.enter + CREW;
        let mut spots = Spots::default();
        let push = |j: usize| match j < LOW {
            true => format!("Strx {j} {}", 8 * j),
            false => format!("Wide (Ws 3 0 {} 31 {j})", j - LOW),
        };
        let pull = |j: usize| match j + 1 < LOW {
            true => format!("Ext (Ldst 3 1 {} 12 0 {})", j + 1, 8 * j + 16),
            false => format!("Wide (Ws 3 1 {} 12 {})", j + 1 - LOW, j + 2),
        };
        for j in 1..k {
            spots.spot("p", &format!("p + 4 + {}", 4 * j), 4 + 4 * j, &push(j));
        }
        let from = 4 * k;
        for at in (4..=40).step_by(4) {
            let real = match at {
                24 => "Ext (Bl 20)".into(),
                at => self.term(from + at),
            };
            spots.spot("p", &format!("p + {from} + {at}"), from + at, &real);
        }
        for at in [0, 4, 8, 12, 16] {
            let real = self.term(run + at);
            let goal = match at {
                0 => "Q + 288".into(),
                at => format!("Q + 288 + {at}"),
            };
            spots.spot("p", &goal, run + at, &real);
        }
        for j in 0..m {
            let goal = match j {
                0 => "Q + 288 + 20".into(),
                j => format!("Q + 288 + 20 + {}", 4 * j),
            };
            spots.spot("p", &goal, run + 20 + 4 * j, &pull(j));
        }
        let tail = match shape.target {
            true => 48,
            false => 36,
        };
        for at in (20..=tail).step_by(4) {
            let at4 = run + 4 * m + at;
            let real = match at {
                24 => "Ext (Bl d0)".into(),
                _ => self.term(at4),
            };
            spots.spot("p", &format!("Q + 288 + {} + {at}", 4 * m), at4, &real);
        }
        let mut each = |name: &str, n: usize, head: &str, term: &dyn Fn(usize) -> String| {
            let given = (0..n).map(|j| match j {
                0 => format!("f ({head}) = {} ==> ", term(0)),
                j => format!("f ({head} + {}) = {} ==> ", 4 * j, term(j)),
            });
            let edge = match name {
                "pushes" => LOW,
                _ => LOW - 1,
            };
            let pick = |low: usize, high: usize| {
                let all = (low..high).map(|j| format!("j = {j}")).collect::<Vec<_>>();
                match all.len() {
                    0 => "arith".to_string(),
                    1 => format!("have c \"{}\" {{ arith }}; rewrite [c] >> {{ assumption | {{ simp; assumption }} | {{ diffs; simp; assumption }} }}", all[0]),
                    _ => {
                        let each = (low..high).map(|j| format!("{{ have e \"j = {j}\" {{ assumption }}; rewrite [e] >> {{ assumption | {{ simp; assumption }} | {{ diffs; simp; assumption }} }} }} "));
                        format!("have c \"{}\" {{ arith }}; cases c {}", all.join(" \\/ "), each.collect::<String>())
                    }
                }
            };
            let low = n.min(edge);
            writeln!(self.out, "\ntheorem {name}{tag}: !(f:num -> instr) p. {}{name} f p {n}\nproof\n  intro; unfold [{name}_def]; split\n  {{ intro; {} }}\n  {{ intro; {} }}\nqed", given.collect::<String>(), pick(0, low), pick(low, n)).unwrap();
        };
        each("pushes", k, "p + 4", &push);
        each("pulls", m, "p + 20", &pull);
        let near = k.min(LOW);
        let low = (0..near).map(|j| format!("r {j} < WORD ==> "));
        let all = (0..near).map(|j| format!("j = {j}")).collect::<Vec<_>>();
        let turns = format!("{{ rewrite [h{}]; assumption }} ", near + 3).repeat(near);
        writeln!(self.out, "\ntheorem low_word{tag}: !(r:num -> num). {}(!j. j < {k} ==> arg r j < WORD)\nproof intro1; {}apply arg_words; intro; have c \"{}\" {{ arith }}; cases c {turns}qed", low.collect::<String>(), "intro1; ".repeat(near), all.join(" \\/ ")).unwrap();
        let mut spells = String::new();
        for j in m + 2..k {
            let how = match j < LOW {
                true => "apply arg_low; arith".to_string(),
                false => format!("apply arg_at \"r\" \"{j}\" \"{}\"; arith", j - LOW),
            };
            writeln!(spells, "  have n{j} \"{m} + {} = {j}\" {{ arith }}; have v{j} \"arg r ({m} + {}) = {}\" {{ rewrite [n{j}]; {how} }}", j - m, j - m, word(j)).unwrap();
        }
        let own = self.outer.signature.clone();
        let strips = self.flow.strips.clone();
        let written = |r: Region| strips.iter().any(|s| s.region == r);
        let still = self.passed().into_iter().filter(|&r| !written(r));
        let still = still.collect::<Vec<_>>();
        let target = own
            .buffer(TARGET)
            .map(|b| (word(b.region.0), own.room(b.region)));
        let outs = strips
            .iter()
            .map(|s| (word(s.region.0), own.room(s.region)));
        let mut outs = outs.collect::<Vec<_>>();
        outs.extend(target.clone());
        let set = match &target {
            None => format!("outs{tag} r x"),
            Some((a, l)) => format!("outs{tag} r x \\/ byte_in ({a}) ({l}) x"),
        };
        let mut inner = String::new();
        let far = |a: &str, len: &str, to: &str, n: &str| {
            format!("have no \"~byte_in ({to}) ({n}) x\" {{ apply slice_apart \"{a}\" \"{len}\" >> {{ assumption | {{ apply separate_reverse \"{to}\" \"{n}\"; assumption }} | {{ apply separate_reverse; assumption }} }} }}")
        };
        let room = ("r 0".to_string(), "r 1 * 8".to_string());
        let mut opens = Vec::new();
        for (w, (a, len)) in outs.iter().enumerate() {
            writeln!(inner, "  have wide{w} \"!x. byte_in ({a}) ({len}) x ==> R x /\\ W x /\\ ~H x /\\ ~byte_in (r 0) (r 1 * 8) x /\\ h x < 256\" {{ intro; conjs {{ apply slice_in \"R\" \"{a}\" \"{len}\" >> assumption }} {{ apply slice_in \"W\" \"{a}\" \"{len}\" >> assumption }} {{ apply slice_clear \"H\" \"{a}\" \"{len}\" >> assumption }} {{ {}; assumption }} {{ apply slice_byte \"h\" \"{a}\" \"{len}\" >> assumption }} }}", far(a, len, &room.0, &room.1)).unwrap();
            opens.push(format!("byte_in ({a}) ({len}) x"));
        }
        let parts = opens.len();
        let to = choice(&opens);
        writeln!(inner, "  have flat \"!x. {set} ==> {to}\" {{ intro; {} }}", match (&target, strips.len()) {
            (None, 1) => format!("have one \"{set}\" {{ assumption }}; unfold_at one [outs{tag}_def]; assumption"),
            (None, _) => format!("have one \"{set}\" {{ assumption }}; unfold_at one [outs{tag}_def]; assumption"),
            (Some(_), 0) => format!("have one \"{set}\" {{ assumption }}; cases one {{ have two \"outs{tag} r x\" {{ assumption }}; unfold_at two [outs{tag}_def]; absurd }} {{ assumption }}"),
            (Some(_), n) => format!("have one \"{set}\" {{ assumption }}; cases one {{ have two \"outs{tag} r x\" {{ assumption }}; unfold_at two [outs{tag}_def]; have three \"{}\" {{ assumption }}; {} }} {{ {}assumption }}", choice(&opens[..n]), match n {
                1 => "left; assumption".to_string(),
                n => format!("cases three {}", (0..n).map(|w| format!("{{ {}assumption }} ", road(w, parts))).collect::<String>()),
            }, road(parts - 1, parts)),
        }).unwrap();
        let split = |n: usize, one: &str, f: &dyn Fn(usize) -> String| match n {
            0 => "absurd".to_string(),
            1 => f(0),
            n => format!(
                "cases {one} {}",
                (0..n)
                    .map(|i| format!("{{ {} }} ", f(i)))
                    .collect::<String>()
            ),
        };
        writeln!(inner, "  have rims \"!x. {set} ==> R x /\\ W x /\\ ~H x /\\ ~byte_in (r 0) (r 1 * 8) x /\\ h x < 256\" {{ intro; have one \"{to}\" {{ apply flat; assumption }}; {} }}", split(parts, "one", &|w| format!("apply wide{w}; assumption"))).unwrap();
        for (i, &r) in still.iter().enumerate() {
            let (a, len) = (word(r.0), own.room(r));
            let away = split(parts, "two", &|w| {
                format!("{}; absurd", far(&a, &len, &outs[w].0, &outs[w].1))
            });
            writeln!(inner, "  have own{i} \"!x. byte_in ({a}) ({len}) x ==> R x /\\ ~H x /\\ ~byte_in (r 0) (r 1 * 8) x /\\ ~({set})\" {{ intro; conjs {{ apply slice_in \"R\" \"{a}\" \"{len}\" >> assumption }} {{ apply slice_clear \"H\" \"{a}\" \"{len}\" >> assumption }} {{ {}; assumption }} {{ intro; have two \"{to}\" {{ apply flat; assumption }}; {away} }} }}", far(&a, &len, &room.0, &room.1)).unwrap();
        }
        for b in own.placed() {
            let (a, len) = (word(b.region.0), own.room(b.region));
            writeln!(inner, "  have top{0} \"{a} + {len} < WORD\" {{ apply span_end \"{a}\" \"{len}\" \"h\"; assumption }}\n  have low{0} \"{a} < WORD\" {{ arith }}", b.region.0).unwrap();
        }
        let seen = split(still.len(), "one", &|i| format!("apply own{i}; assumption"));
        if let Some((a, l)) = &target {
            let off = split(strips.len(), "one", &|w| {
                format!("{}; absurd", far(&outs[w].0, &outs[w].1, a, l))
            });
            writeln!(inner, "  have aside \"!x. outs{tag} r x ==> ~byte_in ({a}) ({l}) x\" {{ intro; intro; have one \"outs{tag} r x\" {{ assumption }}; unfold_at one [outs{tag}_def]; {} }}", match strips.len() {
                0 => "absurd".to_string(),
                n => format!("have one \"{}\" {{ assumption }}; {off}", choice(&opens[..n])),
            }).unwrap();
        }
        let mask = own.write_set().unwrap_or_default();
        let mut marks = vec!["byte_in (r 0) (r 1 * 8) x".to_string()];
        marks.extend(
            own.buffers
                .iter()
                .filter(|b| !b.crew && b.access == Access::Write)
                .map(|b| format!("byte_in ({}) ({}) x", word(b.region.0), own.room(b.region))),
        );
        let spot = |x: &String| marks.iter().position(|y| y == x).unwrap_or(0);
        let tail = split(parts, "two", &|w| {
            format!("{}assumption", road(spot(&opens[w]), marks.len()))
        });
        let sides: &[&str] = match &target {
            None => &[""],
            Some(_) => &["left; ", "right; "],
        };
        let sides = sides.iter().map(|side| format!("{{ have both \"{set}\" {{ {side}assumption }}; have two \"{to}\" {{ apply flat; assumption }}; {tail} }}"));
        let sides = sides.collect::<Vec<_>>().join(" ");
        let cover = format!("cases one {{ {}assumption }} {sides}", road(0, marks.len()));
        let crew = manned(0, "r");
        let need = format!("need{tag} H G R W r h");
        let count = word(k - 1);
        let (theorem, good, more, last) = match &target {
            Some((a, l)) => (
                "block_target",
                format!("(put_value ({a}) (told{tag} r h))"),
                format!(" \"{a}\" \"{l}\""),
                "run_out",
            ),
            None => (
                "block_plain",
                format!("(any_value (told{tag} r h))"),
                String::new(),
                "run_end",
            ),
        };
        let os = match &target {
            None => format!("(outs{tag} r)"),
            Some(_) => format!("(\\x. {set})"),
        };
        let closing = match &target {
            Some((a, _)) => format!("{{ intro_as \"i\"; intro; have one \"put_value ({a}) (told{tag} r h) i m\" {{ apply all; assumption }}; unfold_at one [put_value_def, told{tag}_def]; {{ assumption | close }} }}"),
            None => "assumption".to_string(),
        };
        writeln!(self.out, r#"
theorem run{tag}: !f R W (H:num -> bool) (G:num -> num) (r:num -> num) z c p (h:num -> num) nf vf.
  {whole} ==> p + {size} < WORD ==> {need} ==>
  returns f R W (Mach r z c p (veil H G h) nf vf) (done{tag} H G r h)
proof
  intro; have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  have allowed "{need}" {{ assumption }}; unfold_at allowed [need{tag}_def]
  have mine "ready{tag} act J Q f p" {{ assumption }}; unfold_at mine [ready{tag}_def]
  have code "code{tag} f p d0" {{ assumption }}; unfold_at code [code{tag}_def, batch{tag}_0_def, part0_def]
  have seat "Q = (p + {enter})" {{ assumption }}
  have crew "{crew}" {{ assumption }}; unfold_at crew [manned_def]
{spots}{spells}  have ti "team_in f p {k} {frame} 0 20" {{ unfold [team_in_def]; conjs >> {{ assumption | {{ apply pushes{tag} >> assumption }} | {{ diffs; simp; assumption }} }} }}
  have to "team_out f p {k} {frame}" {{ unfold [team_out_def]; conjs >> assumption }}
  have ri "run_in f (Q + 288) {m} d0" {{ unfold [run_in_def]; conjs >> {{ assumption | {{ apply pulls{tag} >> assumption }} }} }}
  have ro "{last} f (Q + 288) {m}" {{ unfold [{last}_def]; conjs >> assumption }}
  have w1 "WADD (p + {from} + 24) 20 = (p + {enter})" {{ have w "WADD (p + {from} + 24) 20 = p + {from} + 24 + 20" {{ apply wadd_small; arith }}; arith }}
  have four "4 * {m} = {fold}" {{ arith }}
  have near "((p + {from2}) + d0) < WORD" {{ assumption }}
  have w2 "WADD (Q + 288 + {fold} + 24) d0 = ((p + {from2}) + d0)" {{ have w "WADD (Q + 288 + {fold} + 24) d0 = Q + 288 + {fold} + 24 + d0" {{ apply wadd_small; arith }}; arith }}
{inner}  have sees "!x. sees{tag} r x ==> R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~({set})" {{ intro; have one "sees{tag} r x" {{ assumption }}; unfold_at one [sees{tag}_def]; {seen} }}
  have bn "block_need {k} {frame} {depth} ({reach} + 32) (sees{tag} r) {os} H G R W r h"
  {{ unfold [block_need_def]; conjs >> {{ assumption | arith | {{ intro; apply low_word{tag} >> {{ assumption | arith }} }} | simp }} }}
  have pg "!g. (!x. sees{tag} r x ==> g x = h x) ==> (!x. outs{tag} r x ==> g x = h x) ==> piece_good f ((p + {from2}) + d0) {m} ({count}) {reach} (always (sees{tag} r)) (owns ({count}) (sets{tag} r h) (outs{tag} r)) (told{tag} r h) (arg r) g"
  {{ intro; apply share{tag} "f" "((p + {from2}) + d0)" "H" "G" "R" "W" "r" "h" "g" >> assumption }}
  have form "J = tent (r 0) (DIV (r 1) 16384) (kids Q kr kz kc kn kv) RP WP" {{ assumption }}
  apply follow_w "block_done {os} {good} ({count}) H G r h"
  {{ rewrite [form]; apply {theorem} "f" "act" "Q" "d1" "d2" "ds" "df" "DIV (r 1) 16384" "{m}" "{k}" "{count}"{more} "{frame}" "{depth}" "{reach}" "(sees{tag} r)" "(outs{tag} r)" "(sets{tag} r h)" "(told{tag} r h)" "H" "G" "RP" "WP" "kr" "kz" "kc" "kn" "kv" "R" "W" "p" "20" "((p + {from2}) + d0)" "d0" "r" "z" "c" "h" "nf" "vf"
    >> {{ assumption | arith | {{ intro; apply inside{tag} "r" "h" "i"; assumption }} | {{ apply parted{tag} "H" "G" "R" "W"; assumption }} | {{ apply local{tag} }} | {{ rewrite [four]; assumption }} | simp }} }}
  intro; have over "block_done {os} {good} ({count}) H G r h t" {{ assumption }}
  have down "?g m. settles t (\u. {ends}) (veil H g m) (r 30) /\ still H (r 31) g G /\ live (\x. byte_in (r 0) (r 1 * 8) x \/ {set}) h m /\ (!i. i < {count} ==> {good} i m)"
  {{ apply block_settles "\u. {ends}" "{os}" "{good}" "{count}" {{ assumption }} {{ intro; have keep "!j. 15 <= j ==> ~scratch j ==> s j = r j" {{ assumption }}; conjs >> {{ assumption | {{ intro; apply keep >> {{ assumption | arith }} }} | {{ apply keep {{ arith }} {{ unfold [scratch_def]; simp }} }} }} }} }}
  cases down; have all "!i. i < {count} ==> {good} i m" {{ assumption }}
  have open "live {mask} h m" {{ apply live_more "\x. byte_in (r 0) (r 1 * 8) x \/ {set}" {{ assumption }} {{ intro; have one "byte_in (r 0) (r 1 * 8) x \/ {set}" {{ assumption }}; {cover} }} }}
  apply leave_w; unfold [done{tag}_def]; exists "0"; exists "m"; exists "g"
  conjs {{ assumption }} {{ assumption }} {{ unfold [give{tag}_def]; conjs >> {{ arith | assumption | {closing} }} }}
qed"#,
            whole = self.whole(),
            size = self.code.own,
            enter = shape.enter,
            spots = spots.0,
            from2 = run + 4 * m + 24,
            fold = 4 * m,
            ends = self.ends().join(" /\\ ").replace("u 0 = v", "u 0 = 0"),
        ).unwrap();
        Ok(())
    }

    fn term(&self, at: usize) -> String {
        self.code.segments[&0].code[at / 4].term()
    }

    pub(super) fn muster(&mut self, bound: u64, shape: Shape) {
        let tag = self.private.expect("a stack proof has a tag");
        let base = place(self.code.base);
        let n = self.code.size;
        let area = format!("(byte_in (DIFF (r 31) {bound}) {bound})");
        let after = format!("(veil {area} g m)");
        let mut clears = String::new();
        for b in self.outer.signature.placed() {
            let (a, len) = (b.region.0, self.outer.signature.room(b.region));
            let ra = word(a);
            writeln!(clears, "  have clear{a} \"clear {area} ({ra}) ({len})\" {{ apply below_clear; assumption }}").unwrap();
        }
        let ends = self.ends().join(" /\\ ");
        let room = self.outer.signature.crew().map_or(0, |r| r.0);
        let known = manned(room, "r");
        let at = shape.at;
        writeln!(
            self.out,
            r#"
theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> Q = {spot} ==> admitted R W r h ==> {known} ==>
  returns f R W (Mach r z c {base} h nf vf) (expected r h)
proof
  intro
  have allowed "admitted R W r h" {{ assumption }}
  unfold_at allowed [admitted_def]
{clears}  have full "roomy {area} R W (r 31) {bound}"
  {{ unfold [roomy_def]; split {{ assumption }} {{ split {{ assumption }} {{ split {{ assumption }} {{ apply below_usable >> assumption }} }} }} }}
  have less "roomy {area} R W (r 31) {depth}" {{ apply roomy_less "{area}" "R"  "W" "r 31" "{bound}" {{ assumption }} {{ arith }} }}
  have mild "tame {area} h" {{ apply below_tame; assumption }}
  have ready "need{tag} {area} h R W r h" {{ unfold [need{tag}_def]; conjs >> {TRY} }}
  have parts "meets{tag} act J Q f {base}" {{ apply placed{tag} >> assumption }}
  unfold_last [meets{tag}_def]
  have ran "returns f R W (Mach r z c {base} (veil {area} h h) nf vf) (done{tag} {area} h r h)" {{ apply parts >> assumption }}
  have plain "veil {area} h h = h" {{ apply veil_self }}
  unfold_at ran [plain]
  apply follow_w "done{tag} {area} h r h" {{ assumption }}
  intro
  have over "done{tag} {area} h r h t" {{ assumption }}
  unfold_at over [done{tag}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (r 30) {after} x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "{after}" "r 30"; assumption }}
  cases down
  have shape "t = Mach u x1 x2 (r 30) {after} x3 x4" {{ assumption }}
  have gave "give{tag} r h v m" {{ assumption }}
  unfold_at gave [give{tag}_def]
  rewrite [shape]; apply leave_w
  unfold [expected_def, promises_def]; exists "v"; exists "{after}"
  split {{ rewrite [observed_def]; conjs >> {{ assumption | arith | simp }} }}
  unfold [agreed_def]; exists "m"
  split {{ intro; apply veil_out; assumption }}
  conjs >> {{ assumption | arith | simp | {{ apply live_frame; assumption }} | {TRY} }}
qed"#,
            spot = place(at),
            depth = self.depth(),
        )
        .unwrap();
        let far = |k: usize, back: usize| 0u64.wrapping_sub((at + k + back) as u64);
        let (d1, d2) = (far(96, START), far(172, FINISH));
        let names = PARTS.map(|(name, ..)| {
            let far = match name {
                "crew_give" => format!(" {d1}"),
                "crew_take" => format!(" {d2}"),
                _ => String::new(),
            };
            format!("{name} (within p (p + {n}) (fetch g)){far} (p + {at})")
        });
        let image = format!("(within p (p + {n}) (fetch g))");
        writeln!(self.out, r#"
theorem crew_there: !p g door. aligned p ==> 8 <= p ==> loaded {body} g p ==> p + {n} < WORD ==> door (DIFF p 8) = Call steady T 8192 ==> door (DIFF p 4) = Call steady T 8192 ==>
  crew_here (within p (p + {n}) (fetch g)) (text_act p (p + {n}) g door) (p + {at})
proof
  intro; have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  have there "installed code_image (within p (p + {n}) (fetch g)) p" {{ apply install_image >> assumption }}
  note own located{turn} "(within p (p + {n}) (fetch g))" "p"; cases own
  have opened "{held}" {{ have e "p + {at} = {there} + {enter}" {{ arith }}; rewrite [e]; apply opened{mine} "{image}" "{there}" "{far}" >> assumption }}; cases opened
  note acts body_acts "g" "p" "door"; cases acts
  have r0 "p + {at} + 116 = p + {b0}" {{ arith }}; have r1 "p + {at} + 192 = p + {b1}" {{ arith }}; have r2 "p + {at} + 228 = p + {b2}" {{ arith }}; have r3 "p + {at} + 280 = p + {b3}" {{ arith }}
  have s1 "WADD (p + {at} + 96) {d1} = DIFF p 8" {{ have e "p + {at} + 96 = p + {a1}" {{ arith }}; rewrite [e]; apply door_at >> arith }}
  have s2 "WADD (p + {at} + 172) {d2} = DIFF p 4" {{ have e "p + {at} + 172 = p + {a2}" {{ arith }}; rewrite [e]; apply door_at >> arith }}
  have t1 "text_act p (p + {n}) g door (DIFF p 8) = Call steady T 8192" {{ have e "text_act p (p + {n}) g door (DIFF p 8) = door (DIFF p 8)" {{ apply act_beyond; left; diffs; arith }}; rewrite [e]; assumption }}
  have t2 "text_act p (p + {n}) g door (DIFF p 4) = Call steady T 8192" {{ have e "text_act p (p + {n}) g door (DIFF p 4) = door (DIFF p 4)" {{ apply act_beyond; left; diffs; arith }}; rewrite [e]; assumption }}
  unfold [crew_here_def]; exists "{d1}"; exists "{d2}"; exists "DIFF p 8"; exists "DIFF p 4"; rewrite [r0, r1, r2, r3]
  conjs >> {{ assumption | arith }}
qed

theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def]; apply crew_image "{at}" "{room}" "admitted" "expected" "body" "{n}" {{ assumption }}
  {{ intro; apply crew_there >> assumption }}
  {{ intro; have n1 "{room} + 1 = {next}" {{ arith }}; have crew "manned (within p (p + {n}) (fetch g)) act J (p + {at}) (r {room}) (r ({room} + 1)) r" {{ assumption }}; unfold_at crew [n1]; apply implements "act" "J" "(p + {at})" >> {{ assumption | arith | simp | {{ apply install_image >> assumption }} }} }}
  {{ intro; have over "expected r g t" {{ assumption }}; unfold_at over [expected_def, promises_def]; apply crew_back "t" "16" "r" "v" "m"; assumption }}
  {{ intro; have allowed "admitted R W r g" {{ assumption }}; unfold_at allowed [admitted_def]; have n1 "{room} + 1 = {next}" {{ arith }}; rewrite [n1]; assumption }}
qed"#,
            body = self.data.name(),
            turn = self.callees.len() + 2 - shape.tag,
            mine = shape.tag,
            next = room + 1,
            far = shape.far,
            held = names.join(" /\\ "),
            there = place(shape.base),
            enter = shape.enter,
            b0 = at + 116,
            b1 = at + 192,
            b2 = at + 228,
            b3 = at + 280,
            a1 = at + 96,
            a2 = at + 172,
        ).unwrap();
    }

    fn display(&mut self, tag: usize, shape: Shape) {
        let from = shape.enter;
        let mut spots = Spots::default();
        for (_, low, high) in PARTS {
            for k in (low..=high)
                .step_by(4)
                .filter(|k| ACTS.iter().all(|a| a.0 != *k))
            {
                let real = self.term(from + k);
                let goal = match k {
                    0 => format!("p + {from}"),
                    k => format!("p + {from} + {k}"),
                };
                spots.spot("p", &goal, from + k, &real);
            }
        }
        let held = PARTS.map(|(name, ..)| {
            let call = match name {
                "crew_give" => self.term(from + 96),
                "crew_take" => self.term(from + 172),
                _ => String::new(),
            };
            let far = call.trim_start_matches("Ext (Bl").trim_end_matches(')');
            format!("{name} f{far} (p + {from})")
        });
        let rules = PARTS.map(|(name, ..)| format!("{name}_def"));
        writeln!(self.out, r#"
theorem opened{tag}: !(f:num -> instr) p d0. code{tag} f p d0 ==> {held}
proof
  intro; have code "code{tag} f p d0" {{ assumption }}; unfold_at code [code{tag}_def, batch{tag}_0_def, part0_def]
{spots}  unfold [{rules}]; conjs >> assumption
qed"#, held = held.join(" /\\ "), spots = spots.0, rules = rules.join(", ")).unwrap();
    }
}

#[derive(Default)]
struct Spots(String, usize);

impl Spots {
    fn spot(&mut self, base: &str, goal: &str, at: usize, term: &str) {
        let k = self.1;
        self.1 += 1;
        let near = format!("{base} + {at}");
        let turn = format!("have a \"{goal} = {near}\" {{ arith }}; rewrite [a]; assumption");
        writeln!(
            self.0,
            "  have i{k} \"f ({goal}) = {term}\" {{ assumption | {{ {turn} }} }}"
        )
        .unwrap();
    }
}
