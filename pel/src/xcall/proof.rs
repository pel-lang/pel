use super::*;
use std::fmt::Write;

fn pc(base: &str, offset: usize) -> String {
    match offset {
        0 => base.to_string(),
        n => format!("({base} + {n})"),
    }
}

fn actual(b: u8, l: u8, wide: bool, r: &str, h: &str) -> String {
    if wide {
        format!("(sq_of ({r} {l}) (\\i. load 8 {h} ({r} {b} + 8 * i)))")
    } else {
        format!("(sq_of ({r} {l}) (view {r} {h} {b}))")
    }
}

struct Contract<'a> {
    name: &'a str,
    sig: &'a Signature,
}

impl<'a> Contract<'a> {
    fn new(name: &'a str, sigs: &'a Signatures) -> Self {
        Self {
            name,
            sig: &sigs[name],
        }
    }

    fn registers(&self) -> impl Iterator<Item = (u8, Option<(u8, bool)>)> + '_ {
        let mut regs = ARGS.into_iter();
        self.sig.params.iter().map(move |p| {
            let b = regs.next().unwrap();
            (
                b,
                match p {
                    Param::Word => None,
                    Param::Slice(wide) => Some((regs.next().unwrap(), *wide)),
                },
            )
        })
    }

    fn args(&self, r: &str, h: &str) -> String {
        self.registers()
            .map(|(b, slice)| match slice {
                None => format!(" ({r} {b})"),
                Some((l, wide)) => format!(" {}", actual(b, l, wide, r, h)),
            })
            .collect()
    }

    fn pre(&self, r: &str, h: &str) -> String {
        let mut conditions = vec![];
        for (b, slice) in self.registers() {
            let Some((l, wide)) = slice else { continue };
            let (width, guard, addr) = if wide {
                (
                    "8 * ",
                    format!("{r} {b} <= i /\\ i < {r} {b} + 8 * {r} {l}"),
                    "i".to_string(),
                )
            } else {
                ("", format!("i < {r} {l}"), format!("({r} {b} + i)"))
            };
            conditions.extend([
                format!("{r} {b} + {width}{r} {l} < WORD"),
                format!("{r} {l} < {}", crate::lower::fits(wide)),
                format!("(!i. {guard} ==> R {addr})"),
                format!("(!i. {guard} ==> ~W {addr})"),
            ]);
        }
        conditions.push(format!("pel_{}_requires{}", self.name, self.args(r, h)));
        conditions.join(" /\\ ")
    }

    fn predicates(&self, h: &str) -> (String, String) {
        (
            format!("\\k. {}", self.pre("k", h)),
            format!("\\k. pel_{}_ensures{}", self.name, self.args("k", h)),
        )
    }

    fn proc(&self, p: &str, h: &str) -> String {
        let (pre, post) = self.predicates(h);
        format!("xproc R W {h} {p} {} ({pre}) ({post})", self.sig.need)
    }
}

pub(super) fn leaf(body: &Body, sigs: &Signatures, text: String) -> String {
    let name = &body.name;
    let root = format!("xunit_{name}");
    let mut out = text
        .replace("pel_main_requires", &format!("pel_{name}_requires"))
        .replace("pel_main_ensures", &format!("pel_{name}_ensures"))
        .replace("xprogram_", &format!("{root}_"));
    let contract = Contract::new(name, sigs);
    let claim = contract.proc("p", "H");
    writeln!(
        out,
        r#"
theorem {root}_correct: !R W H p.
  xtext W H p {root}_machine ==> {claim}
proof
  intro; apply xleaf "{root}_machine" {{ assumption }}
  intro
  have limit "p + blen {root}_machine < WORD" {{ assumption }}
  unfold_at limit [{root}_sized]"#
    )
    .unwrap();
    let mut updates = vec![];
    for (b, slice) in contract.registers() {
        let Some((l, wide)) = slice else { continue };
        let before = actual(b, l, wide, "r", "H");
        let now = actual(b, l, wide, "r", "h");
        let unit = if wide { "words" } else { "bytes" };
        let view = if wide { "" } else { "unfold [view_def]; " };
        writeln!(
            out,
            r#"  have slice{b} "{before} = {now}"
  {{ {view}note saved xsame_{unit} "W" "H" "h" "r {b}" "r {l}"; rewrite [saved]; simp }}"#
        )
        .unwrap();
        updates.push(format!("slice{b}"));
    }
    if !updates.is_empty() {
        let laws = updates.join(", ");
        writeln!(
            out,
            r#"  have pre "pel_{name}_requires{}" {{ assumption }}
  unfold_at pre [{laws}]
  rewrite [{laws}]"#,
            contract.args("r", "H")
        )
        .unwrap();
    }
    writeln!(out, "  apply {root}_machine_code >> assumption\nqed").unwrap();
    out
}

impl Inst {
    fn term(&self) -> String {
        match *self {
            Self::Frame(n) => format!("XFrame {n}"),
            Self::Release(n) => format!("XPlain (XAddi 4 {n})"),
            Self::Save(r, i) => format!("XSave {r} {}", i * 8),
            Self::Fill(r, i) => format!("XFill {r} {}", i * 8),
            Self::Call(_) => unreachable!(),
            Self::Move(d, s) => format!("XPlain (XMov {d} {s})"),
            Self::Literal(d, n) => format!("XPlain ({} {d} {n})", self.mov()),
            Self::Binary(op) => format!("XPlain ({} 0 2)", binary(op).1),
            Self::Ret => "XPlain XRet".into(),
        }
    }

    fn mov(&self) -> &'static str {
        if self.bytes().len() == 5 {
            "XMovi"
        } else {
            "XMov64"
        }
    }
}

impl Body {
    fn target(&self, name: &str) -> String {
        format!("q{}", self.imports.iter().position(|n| n == name).unwrap())
    }

    fn premise(&self, at: usize, op: &Inst) -> String {
        let p = pc("p", at);
        if let Inst::Call(name) = op {
            format!("xsite W H {p} {}", self.target(name))
        } else {
            format!("xop W H {p} ({})", op.term())
        }
    }
}

const SOLVE: &str = r#"{ conjs >> { assumption | arith | { diffs; arith } | { reads bytes nums; arith [WORD_def] } | { intro; arith } | auto } }"#;

fn put(instr: &str, d: u8, len: usize, arg: &str, value: &str) -> String {
    let lemma = instr.to_ascii_lowercase();
    format!(
        r#"  apply xput "{instr} {d} {arg}" "{d}" "{len}" "\k. {value}"
  {{ assumption }} {{ arith }} {{ simp [xvolatile_def] }} {{ apply assign_{lemma}; arith [WORD_def] }}
"#
    )
}

pub(super) fn caller(body: &Body, sigs: &Signatures) -> String {
    let name = &body.name;
    let contract = Contract::new(name, sigs);
    let mut vars = String::new();
    let mut conditions = vec![
        format!("p + {} < WORD", body.bytes.len()),
        "(!j. H j < 256)".into(),
    ];
    for child in &body.imports {
        let q = body.target(child);
        vars += &format!(" {q}");
        conditions.push(Contract::new(child, sigs).proc(&q, "H"));
    }
    conditions.extend(body.ops.iter().map(|(at, op)| body.premise(*at, op)));
    let mut out = format!(
        "theorem xunit_{name}_correct: !R W H p{vars}.\n  {} ==>\n  {}\nproof\n  intro\n",
        conditions.join(" /\\\n  "),
        contract.proc("p", "H")
    );
    let simp = "update_at, update_same, arith_assoc";
    for (at, op) in &body.ops {
        match op {
            Inst::Frame(n) => {
                writeln!(out, r#"  apply xenter "{n}" {{ assumption }} {{ arith }} {{ simp }} {{ arith }}
  intro
  have entry "pel_{name}_requires{}" {{ assumption }}
  simp_at entry [pel_{name}_requires_def, view_def]
  have bytes "!i. H i < 256" {{ assumption }}
  have nums "!i. r i < WORD" {{ have f "fine r h" {{ assumption }}; unfold_at f [fine_def]; assumption }}"#, contract.args("r", "H")).unwrap();
                for (b, _) in contract.registers() {
                    writeln!(out, "  note arg{b} nums \"{b}\"").unwrap();
                }
            }
            Inst::Fill(r, i) | Inst::Save(r, i) => {
                let (rule, guard) = if matches!(op, Inst::Fill(..)) {
                    ("xfill", " { simp [xvolatile_def] }")
                } else {
                    ("xsave", "")
                };
                writeln!(
                    out,
                    r#"  apply {rule} "{r}" "{i}" {{ simp }} {{ arith }} {{ simp }}{guard}"#
                )
                .unwrap();
            }
            Inst::Call(child) => {
                let callee = Contract::new(child, sigs);
                let (pre, post) = callee.predicates("H");
                let q = body.target(child);
                let n = callee.sig.need;
                writeln!(
                    out,
                    r#"  apply xcall "{q}" "{n}" "{pre}" "{post}"
  {{ assumption }} {{ arith }} {{ arith }} {{ assumption }}
  {{ simp [xargument_def, {simp}, pel_{child}_requires_def, view_def]; {SOLVE} }}
  intro1; take "result{at}"
  simp_at result{at} [{simp}, pel_{child}_ensures_def, view_def]"#
                )
                .unwrap();
            }
            Inst::Move(d, s) => {
                out += &put("XMov", *d, 3, &s.to_string(), &format!("k {s}"));
            }
            Inst::Literal(d, n) => {
                let value = n.to_string();
                out += &put(op.mov(), *d, op.bytes().len(), &value, &value);
            }
            Inst::Binary(kind @ ("+" | "-")) => {
                let (rule, times) = if *kind == "+" {
                    ("xplus", 1)
                } else {
                    ("xminus", 2)
                };
                writeln!(out, r#"  apply {rule} "0" "2" {{ assumption }} {{ arith }} {{ simp [xvolatile_def] }}"#).unwrap();
                for _ in 0..times {
                    writeln!(out, "  {{ simp [{simp}]; {SOLVE} }}").unwrap();
                }
            }
            Inst::Binary(kind) => {
                let (_, name, op) = binary(kind);
                out += &put(name, 0, 3, "2", &format!("{op} (k 0) (k 2)"));
            }
            Inst::Release(_) => {
                writeln!(out, r#"  apply xleave {{ assumption }} {{ rewrite [arith_assoc]; assumption }} {{ arith }}
  {{ simp [{simp}, pel_{name}_ensures_def, view_def]; {SOLVE} }}
qed"#).unwrap();
                break;
            }
            Inst::Ret => unreachable!(),
        }
        if !matches!(op, Inst::Frame(_)) {
            writeln!(out, "  simp [{simp}]").unwrap();
        }
    }
    out
}

fn placed(body: &Body, sigs: &Signatures, offsets: &HashMap<String, usize>) -> String {
    let root = format!("xunit_{}", body.name);
    let mut conditions = vec![
        format!("xtext W H p {root}_machine"),
        "(!j. H j < 256)".into(),
    ];
    let mut args = String::new();
    for name in &body.imports {
        let delta = offsets[name] - body.start;
        conditions.push(format!("p + {delta} < WORD"));
        conditions.push(Contract::new(name, sigs).proc(&pc("p", delta), "H"));
        args += &format!(" \"p + {delta}\"");
    }
    let mut decoded = Vec::new();
    let mut steps = String::new();
    for (at, op) in &body.ops {
        let check = "{ unfold [xop_def]; intro; use decode \"h\"; assumption }";
        let term = if let Inst::Call(name) = op {
            let d = offsets[name] - (body.start + at + 5);
            writeln!(
                steps,
                "  {{ apply xsite_forward \"{d}\" {check} {{ arith }} {{ assumption }} }}"
            )
            .unwrap();
            format!("XCall {d}")
        } else {
            writeln!(steps, "  {check}").unwrap();
            op.term()
        };
        decoded.push(format!("xread g {} = {term}", pc("p", *at)));
    }
    let bytes = body
        .bytes
        .iter()
        .map(|b| format!("Byte {b} ("))
        .collect::<String>()
        + "End"
        + &")".repeat(body.bytes.len());
    let mut out = format!(
        r#"define {root}_machine = {bytes};

evaluate {root}_size {root}_sized = blen {root}_machine [{root}_machine_def];

theorem {root}_placed: !R W H p.
  {} ==>
  {}
proof
  intro
  note limit xtext_bound "W" "H" "p" "{root}_machine"
  unfold_at limit [{root}_sized, {root}_size_def]
  have decode "!g. xsame W H g ==> {}"
  {{ intro; note ld xtext_loaded "W" "H" "p" "{root}_machine" "g"
    simp_at ld [{root}_machine_def, loaded_def, arith_assoc]
    conjs >> simp [xread_def, xextra_def, xoff_def, xfetch_base, xfetch_def, xdecode_def, arith_assoc] }}
  apply {root}_correct "R" "W" "H" "p"{args}
  {{ assumption }} {{ assumption }}
"#,
        conditions.join(" /\\\n  "),
        Contract::new(&body.name, sigs).proc("p", "H"),
        decoded.join(" /\\ ")
    );
    for _ in &body.imports {
        out += "  { assumption }\n";
    }
    out += &steps;
    out += "qed\n\n";
    out
}

pub(super) fn link(
    bodies: &[Body],
    sigs: &Signatures,
    offsets: &HashMap<String, usize>,
    bytes: &[u8],
) -> String {
    let mut out = String::new();
    let mut image = String::new();
    let mut machines = Vec::new();
    let mut lengths = Vec::new();
    let mut connect = String::new();
    for body in bodies {
        let root = format!("xunit_{}", body.name);
        let rule = if body.ops.is_empty() {
            "correct"
        } else {
            out += &placed(body, sigs, offsets);
            "placed"
        };
        let machine = format!("{root}_machine");
        image = if image.is_empty() {
            machine.clone()
        } else {
            format!("(join {machine} {image})")
        };
        machines.push(format!("{machine}_def"));
        lengths.extend([format!("{root}_sized"), format!("{root}_size_def")]);
        let claim = Contract::new(&body.name, sigs).proc(&pc("p", body.start), "h");
        writeln!(connect, "  have {root}_linked \"{claim}\"\n  {{ apply {root}_{rule} >> {{ assumption | arith | {{ rewrite [arith_assoc]; assumption }} }} }}").unwrap();
    }
    let main = Contract::new("main", sigs);
    let (pre, post) = main.predicates("h");
    writeln!(out, r#"define xprogram_image = {image};

evaluate xprogram_machine xprogram_made = xprogram_image [xprogram_image_def, {}];

define xprogram_size = {};

define xprogram_stack = {};

theorem xprogram_sized: blen xprogram_machine = xprogram_size
proof
  have image "xprogram_machine = xprogram_image" {{ rewrite [xprogram_made]; simp }}
  simp [image, xprogram_image_def, xjoin_size, {}, xprogram_size_def]
qed

theorem xprogram_machine_code: !R W h p r z c nf vf.
  loaded xprogram_machine h p /\ p + xprogram_size < WORD /\ fine r h /\
  untouched W p (p + xprogram_size) /\ xstack R W (r 4) xprogram_stack /\
  {} ==>
  ?u. xtrail R W (Mach r z c p h nf vf) u /\
      pel_main_ensures{} (regs u 0) /\ xwrites (r 4) xprogram_stack h (memory u) /\
      mpc u = load 8 h (r 4) /\ regs u 4 = r 4 + 8 /\
      regs u 3 = r 3 /\ regs u 5 = r 5 /\ regs u 12 = r 12 /\ regs u 13 = r 13 /\ regs u 14 = r 14 /\ regs u 15 = r 15
proof
  unfold [xprogram_stack_def]; intro
  have image "xprogram_machine = xprogram_image" {{ rewrite [xprogram_made]; simp }}
  have all "xtext W h p xprogram_machine" {{ unfold [xtext_def, xprogram_sized]; conjs >> assumption }}
  simp_at all [image, xprogram_image_def, xtext_join, {}, arith_assoc]
  have bound "p + xprogram_size < WORD" {{ assumption }}
  unfold_at bound [xprogram_size_def]
  have bytes "!j. h j < 256" {{ have fi "fine r h" {{ assumption }}; unfold_at fi [fine_def]; assumption }}
{connect}  apply xrun "{pre}" "{post}" >> assumption
qed"#, machines.join(", "), bytes.len(), main.sig.need, lengths.join(", "), main.pre("r", "h"), main.args("r", "h"), lengths.join(", ")).unwrap();
    out
}
