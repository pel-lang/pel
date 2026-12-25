use super::{mark, place, plain, word, Choice, End, Known, Node, Place, Simulation, Term};
use super::{Writer, TRY};
use crate::arm::scalar::{At, Scalar, Second};
use crate::arm::{Insn, Reg};
use crate::flow::Logic;
use std::fmt::Write as _;

const JUMP: &str = "{ apply wadd_small >> arith }";
const POWER: &str = "{ simp [pow2_num] }";
const OPEN: &str = "this form of an instruction has no proof here";

struct Form {
    all: Vec<String>,
}

impl Form {
    fn new(op: Insn) -> Self {
        let text = op.term().replace("Ext (", "").replace(')', "");
        let all = text.split_whitespace().skip(1);
        Self {
            all: all.map(str::to_string).collect(),
        }
    }

    fn pick(&self, at: &[usize]) -> String {
        let part = |i: usize| self.all.get(i).map_or("", String::as_str);
        at.iter()
            .fold(String::new(), |out, &i| out + " \"" + part(i) + "\"")
    }
}

fn quoted(all: &[&str]) -> String {
    all.iter()
        .fold(String::new(), |out, x| out + " \"" + x + "\"")
}

fn limit(wide: bool) -> u128 {
    if wide {
        1 << 64
    } else {
        1 << 32
    }
}

struct Tested {
    off: i64,
    rule: &'static str,
    given: String,
    reads: String,
    cond: String,
    direct: bool,
    test: String,
}

impl Tested {
    fn read(&self, positive: bool, takes: bool) -> (String, String, String) {
        if self.test.is_empty() {
            let logic = "{ assumption | arith | { split >> arith } | { intro; arith } | simp }";
            let given = self.given.clone() + &quoted(&[if takes { "T" } else { "F" }]);
            let read = format!("{{ simp [aholds_def]; {logic} }}");
            return (given, read, "{ simp }".to_string());
        }
        let zero = if positive { "T" } else { "F" };
        let truth = format!(
            "{{ have zero \"({}) = {zero}\" {{ simp }}; rewrite [zero]; simp }}",
            self.cond
        );
        (self.given.clone(), self.reads.clone(), truth)
    }
}

fn condition(test: u8, a: &str, b: &str) -> Result<(String, bool), String> {
    Ok(match test {
        0 | 1 => (format!("{a} = {b}"), test == 0),
        2 | 3 => (format!("{b} <= {a}"), test == 2),
        8 | 9 => (format!("{b} < {a}"), test == 8),
        _ => return Err("a signed test has no proof here".into()),
    })
}

pub(super) fn equal(name: &str, out: &str, want: &str) -> String {
    let turns =
        ["band_comm", "bor_comm", "bxor_comm", "arith_mult_comm"].map(|x| format!("apply {x}"));
    format!(
        "have {name} \"{out} = {want}\" {{ {} | {TRY} }}",
        turns.join(" | ")
    )
}

fn settled(raw: &str, out: &str, rule: &str, want: &str) -> String {
    let (left, right) = (out.trim_matches(['(', ')']), want.trim_matches(['(', ')']));
    let raw = format!("have raw \"{raw} = {out}\" {{ {rule} }}");
    match left == right {
        true => format!("{{ {raw}; assumption }}"),
        false => format!(
            "{{ {raw}; {}; rewrite [raw, same] }}",
            equal("same", out, want)
        ),
    }
}

impl Writer<'_> {
    fn small(&self, wide: bool, x: &str) -> String {
        match wide {
            true => format!("{{ apply low_word; {} }}", self.near_end(x)),
            false => format!("{{ apply low_half; {TRY} }}"),
        }
    }

    fn looked(&self, m: &Simulation) -> String {
        let rules = m.rules();
        format!("{{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }}")
    }

    fn fetched(&self, m: &Simulation, wide: bool, n: Reg, x: &str) -> String {
        if n == 31 {
            return "{ apply take_none }".into();
        }
        let (a, sf) = (m.read(n), u8::from(wide));
        let cut = match (wide, a == x) {
            _ if x.contains("alim") => "simp".into(),
            (true, true) => format!("apply keep_word; {}", self.near_end(&a)),
            (true, false) => format!("rewrite [cut_word]; {}", self.near_end(x)),
            (false, true) => format!("apply keep_low; {TRY}"),
            _ => format!("{{ apply cut_low | {{ rewrite [cut_low]; {TRY} }} }}"),
        };
        let read = self.looked(m);
        format!(
            "{{ apply take_reg \"{sf}\" \"{n}\" \"{a}\" \"{x}\" {read} {{ simp }} {{ {cut} }} }}"
        )
    }

    fn based(&self, m: &Simulation, wide: bool, n: Reg, x: &str) -> String {
        let (a, sf) = (m.read(n), u8::from(wide));
        let cut = match (wide, a == x) {
            (true, true) => format!("apply keep_word; {}", self.near_end(&a)),
            (true, false) => format!("rewrite [cut_word]; {}", self.near_end(x)),
            (false, true) => format!("apply keep_low; {TRY}"),
            _ => format!("{{ apply cut_low | {{ rewrite [cut_low]; {TRY} }} }}"),
        };
        let read = self.looked(m);
        format!("{{ apply take_sp \"{sf}\" \"{n}\" \"{a}\" \"{x}\" {read} {{ {cut} }} }}")
    }

    fn swung(&self, wide: bool, (kind, by): (u8, u8), y: &str, w: Term) -> Result<String, String> {
        let (sf, size) = (u8::from(wide), 1u128 << by);
        let want = self.flow.show(w, &plain);
        let raw = format!("ashift {sf} {kind} {y} {by}");
        let cut = matches!(self.flow.node(w), Node::Mod(..) | Node::Wrap(_));
        let product = format!("({y} * {size})");
        Ok(match kind {
            0 if by == 0 => format!("{{ apply shift_none; {} }}", self.small(wide, y)),
            0 if cut => {
                let rule = if wide { "shift_word" } else { "shift_low" };
                let out = format!("(MOD {product} {})", limit(wide));
                settled(&raw, &out, &format!("apply {rule} {POWER}"), &want)
            }
            0 => {
                let small = self.small(wide, &product);
                let rule = format!("apply shift_fits {POWER} {small}");
                settled(&raw, &product, &rule, &want)
            }
            1 => {
                let rule = format!("apply shift_down {POWER}");
                settled(&raw, &format!("(DIV {y} {size})"), &rule, &want)
            }
            2 if matches!(self.flow.node(w), Node::Bits(Logic::Slide, ..)) => {
                "{ apply shift_slid }".into()
            }
            2 => {
                let rule = format!("rewrite [shift_slid]; apply slid_plain {POWER} {{ simp [alim_def, WORD_def]; {TRY} }}");
                settled(&raw, &format!("(DIV {y} {size})"), &rule, &want)
            }
            _ => return Err(OPEN.into()),
        })
    }

    fn widened(
        &self,
        wide: bool,
        (kind, by): (u8, u8),
        raw: &str,
        want: &str,
    ) -> Result<String, String> {
        let size = 1u64 << by;
        let small = self.small(wide, want);
        Ok(match kind {
            3 => format!("{{ apply wide_whole \"{}\" \"{raw}\" \"{by}\" \"{size}\" \"{want}\" {TRY} {POWER} {TRY} {small} }}", u8::from(wide)),
            0..=2 => {
                let part = 1u64 << (8 << kind);
                let low = format!("(MOD {raw} {part})");
                let inner = [low, raw.to_string()];
                let inner = inner.map(|u| format!("{{ apply wide_part \"{}\" \"{kind}\" \"{raw}\" \"{part}\" \"{u}\" \"{by}\" \"{size}\" \"{want}\" {{ arith }} {POWER} {TRY} {POWER} {TRY} {small} }}", u8::from(wide)));
                format!("{{ {} }}", inner.join(" | "))
            }
            6 => format!("{{ apply wide_signed \"{}\" \"{raw}\" \"{by}\" \"{size}\" \"{want}\" {POWER} {TRY} {small} }}", u8::from(wide)),
            _ => return Err(OPEN.into()),
        })
    }

    fn summed(&self, wide: bool, minus: bool, x: &str, w: &str, value: Term, turn: &str) -> String {
        let (sf, want) = (u8::from(wide), self.flow.show(value, &plain));
        let raw = format!(
            "MOD (asum {sf} {} {x} {w} {turn}) (alim {sf})",
            u8::from(minus)
        );
        let sum = format!("({x} + {w})");
        let half = 1u64 << 32;
        let whole = match minus {
            false => {
                let rule = format!("apply sum_fits; {}", self.small(wide, &sum));
                settled(&raw, &sum, &rule, &want)
            }
            true => {
                let rule = format!("apply minus_fits {TRY} {}", self.small(wide, x));
                settled(&raw, &format!("(DIFF {x} {w})"), &rule, &want)
            }
        };
        let (rule, out) = match (minus, wide) {
            (false, true) => ("sum_word", format!("(MOD {sum} {})", limit(true))),
            (false, false) => ("sum_low", format!("(MOD {sum} {half})")),
            (true, true) => ("minus_word", format!("(WSUB {x} {w})")),
            (true, false) => (
                "minus_low",
                format!("(MOD (DIFF ({x} + {half}) {w}) {half})"),
            ),
        };
        let more = if minus {
            format!(" >> {}", self.near_end(&sum))
        } else {
            String::new()
        };
        let cut = settled(&raw, &out, &format!("apply {rule}{more}"), &want);
        let flat = matches!(self.flow.node(value), Node::Mod(..) | Node::Wrap(_))
            || matches!(self.flow.node(value), Node::Bits(Logic::Minus, ..));
        match flat {
            true => format!("{{ {cut} | {whole} }}"),
            false => format!("{{ {whole} | {cut} }}"),
        }
    }

    fn logical(&self, wide: bool, kind: u8, x: &str, w: &str, want: &str) -> String {
        let sf = u8::from(wide);
        let raw = format!("MOD (alog {kind} {x} {w}) (alim {sf})");
        let (one, two) = (self.small(wide, x), self.small(wide, w));
        match kind {
            1 if x == "0" => settled(&raw, w, &format!("apply or_none; {two}"), want),
            1 => settled(
                &raw,
                &format!("(BOR {x} {w})"),
                &format!("apply or_same {one} {two}"),
                want,
            ),
            2 => settled(
                &raw,
                &format!("(BXOR {x} {w})"),
                &format!("apply xor_same {one} {two}"),
                want,
            ),
            _ => {
                let out = format!("(BAND {x} {w})");
                let rule = format!("apply and_same {{ simp }} {{ simp }} {one}");
                let low = self.masked(x, w, &out, want);
                format!("{{ have raw \"{raw} = {out}\" {{ {rule} }}; rewrite [raw]; {low} }}")
            }
        }
    }

    fn masked(&self, x: &str, w: &str, out: &str, want: &str) -> String {
        let size = w.parse::<u64>().ok().and_then(|w| w.checked_add(1));
        match size.filter(|size| size.is_power_of_two()) {
            _ if out == want => "rewrite [reflexive]".into(),
            Some(size) => {
                let bits = size.trailing_zeros();
                format!("{{ have low \"{out} = MOD {x} {size}\" {{ apply mask_low \"{x}\" \"{bits}\" >> simp [pow2_num] }}; have same \"MOD {x} {size} = {want}\" {TRY}; rewrite [low, same] }}")
            }
            None => TRY.into(),
        }
    }

    fn apply(&mut self, rule: &str, given: &str, next: &str, all: &[String]) {
        let all = all.join(" ");
        self.line(format!(
            "apply {rule}{given} \"{next}\" {{ assumption }} {all} {JUMP}"
        ));
    }

    pub(super) fn general(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        at: usize,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let op = segment.code[i];
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let text = plan.iter().map(|&x| self.flow.show(x, &plain));
        let text = text.collect::<Vec<_>>();
        let (form, next) = (Form::new(op), place(at + 4));
        let far = "{ simp }".to_string();
        let value = text.last().cloned().unwrap_or_default();
        let last = plan.last().copied();
        let own = |d: Reg| format!("{d}");
        match step {
            Scalar::Jump(4) => {
                self.line("apply enter \"Branch 4\" { assumption }");
                self.advance(at, at + 4, "", m);
                return Ok(());
            }
            Scalar::Const(d, _) => {
                let given = form.pick(&[0, 1, 3, 4]) + &quoted(&[&own(d), &value]);
                let made = "{ simp [anot_def, alim_def, WORD_def, pow2_num] }".to_string();
                self.apply("step_const", &given, &next, &[far, made]);
                m.write(d, value);
            }
            Scalar::Insert(wide, d, ..) => {
                let x = m.read(d);
                let given = form.pick(&[0, 3, 4]) + &quoted(&[&x, &own(d), &value]);
                let read = self.fetched(m, wide, d, &x);
                let made =
                    "{ simp [ains_def, afield_def, alim_def, WORD_def, pow2_num, pow2_def] }";
                self.apply("step_insert", &given, &next, &[far, read, made.into()]);
                m.write(d, value);
            }
            Scalar::Sum(wide, minus, set, d, n, second) => {
                let (x, w, last) = (&text[0], &text[1], last.ok_or(OPEN)?);
                if set && !minus {
                    return Err(OPEN.into());
                }
                let turn = if minus { "T" } else { "F" };
                let mut sum = self.summed(wide, minus, x, w, last, turn);
                let ends = [self.small(wide, x), self.small(wide, w)];
                let (rule, mut given, mut all) = match second {
                    Second::Const(_) => {
                        let given = form.pick(&[0, 1, 4]) + &quoted(&[w, x]);
                        ("small", given, vec![self.based(m, wide, n, x)])
                    }
                    Second::Reg(r, kind, by) => {
                        let y = &text[2];
                        let turned = self.swung(wide, (kind, by), y, plan[1])?;
                        let given = form.pick(&[0, 1, 3, 5, 6, 7]) + &quoted(&[x, y]);
                        let mut all =
                            vec![self.fetched(m, wide, n, x), self.fetched(m, wide, r, y)];
                        if set {
                            all.push(turned);
                        } else {
                            let sf = u8::from(wide);
                            sum = format!("{{ have by \"ashift {sf} {kind} {y} {by} = {w}\" {turned}; rewrite [by]; {sum} }}");
                        }
                        ("sum", given, all)
                    }
                    Second::Wide(r, kind, by) => {
                        let raw = if r == 31 { "0".into() } else { m.read(r) };
                        let given = form.pick(&[0, 1, 4, 5, 6, 7]) + &quoted(&[x, &raw, w]);
                        let all = vec![
                            self.based(m, wide, n, x),
                            self.fetched(m, true, r, &raw),
                            self.widened(wide, (kind, by), &raw, w)?,
                        ];
                        ("wide", given, all)
                    }
                };
                if !set {
                    given += &quoted(&[turn, &own(d), &value]);
                    all.insert(0, far.clone());
                    all.extend([far, sum]);
                    self.apply(&format!("step_{rule}"), &given, &next, &all);
                    m.write(d, value);
                } else {
                    let tail = match rule {
                        "small" => "_small",
                        "wide" => "_wide",
                        _ => "",
                    };
                    given = match second {
                        Second::Const(_) => form.pick(&[0, 4]) + &quoted(&[x, w]),
                        Second::Reg(..) => form.pick(&[0, 3, 5, 6, 7]) + &quoted(&[x, &text[2], w]),
                        Second::Wide(r, ..) => {
                            let raw = if r == 31 { "0".into() } else { m.read(r) };
                            form.pick(&[0, 4, 5, 6, 7]) + &quoted(&[x, &raw, w])
                        }
                    };
                    all.extend(ends);
                    if d == 31 {
                        self.apply(&format!("step_compare{tail}"), &given, &next, &all);
                    } else {
                        given += &quoted(&[&own(d), &value]);
                        all.extend([far, sum]);
                        self.apply(&format!("step_minus{tail}"), &given, &next, &all);
                    }
                    self.line("intro");
                    m.flags = Some((x.clone(), w.clone()));
                    if d != 31 {
                        m.write(d, value);
                    }
                }
            }
            Scalar::Logic(wide, kind, not, d, n, second) => {
                let (x, w) = (&text[0], &text[1]);
                let sf = u8::from(wide);
                let read = self.fetched(m, wide, n, x);
                let (mut reads, given, shape, tail) = match second {
                    Second::Reg(r, turn, by) => {
                        let y = &text[2];
                        let turned = self.swung(wide, (turn, by), y, plan[1])?;
                        let given = form.pick(&[3, 5, 6, 7]) + &quoted(&[x, y]);
                        let raw = format!("ashift {sf} {turn} {y} {by}");
                        (
                            vec![read, self.fetched(m, wide, r, y)],
                            given,
                            (raw, turned),
                            "",
                        )
                    }
                    _ => {
                        let given = form.pick(&[3, 4, 5, 6]);
                        let shape = "{ simp [amask_def, arep_def, arot_def, aesize_def, alim_def, WORD_def, pow2_num, pow2_def] }";
                        (vec![read], given, (String::new(), shape.into()), "_small")
                    }
                };
                if kind == 3 {
                    if not {
                        return Err(OPEN.into());
                    }
                    let out = format!("(BAND {x} {w})");
                    let band = format!("{{ {} }}", self.masked(x, w, &out, &value));
                    let given = match second {
                        Second::Reg(..) => format!(" \"{sf}\"{given}"),
                        _ => format!(" \"{sf}\"{given}{}", quoted(&[x])),
                    };
                    let mut given = given + &quoted(&[w, &value]);
                    reads.extend([shape.1, band]);
                    if d == 31 {
                        self.apply(&format!("step_bits{tail}"), &given, &next, &reads);
                    } else {
                        given += &quoted(&[&own(d)]);
                        let rule = if wide { "keep_word" } else { "keep_low" };
                        reads.extend([far, format!("{{ apply {rule}; {TRY} }}")]);
                        self.apply(&format!("step_bits{tail}_put"), &given, &next, &reads);
                    }
                    self.line("intro");
                    m.flags = Some((value.clone(), "0".into()));
                    if d != 31 {
                        m.write(d, value);
                    }
                } else if let Second::Const(_) = second {
                    let given = form.pick(&[0, 1]) + &given + &quoted(&[w, x, &own(d), &value]);
                    let all = [
                        far.clone(),
                        far,
                        shape.1,
                        reads.remove(0),
                        self.logical(wide, kind, x, w, &value),
                    ];
                    self.apply("step_mask", &given, &next, &all);
                    m.write(d, value);
                } else {
                    let given = form.pick(&[0, 1]) + &given + &quoted(&[&own(d), &value]);
                    let most = (limit(wide) - 1).to_string();
                    let turned = format!("(DIFF {most} {w})");
                    let (rule, by, flip) = match not {
                        false => ("step_mix", w, String::new()),
                        true => {
                            let small = self.small(wide, w);
                            let flip = format!("have flip \"anot {sf} {w} = {turned}\" {{ apply not_same {{ simp [alim_def, WORD_def] }} {small} }}; rewrite [flip]; ");
                            ("step_unmix", &turned, flip)
                        }
                    };
                    let result = self.logical(wide, kind, x, by, &value);
                    let made = format!(
                        "{{ have by \"{} = {w}\" {}; rewrite [by]; {flip}{result} }}",
                        shape.0, shape.1
                    );
                    let mut all = vec![far.clone(), far];
                    all.append(&mut reads);
                    all.push(made);
                    self.apply(rule, &given, &next, &all);
                    m.write(d, value);
                }
            }
            Scalar::Field(wide, kind, d, n, r, s) => {
                let x = &text[0];
                let y = match kind {
                    1 => text[1].clone(),
                    _ => format!("(MOD {} (alim {}))", m.read(d), u8::from(wide)),
                };
                let given = form.pick(&[0, 1, 3, 4, 5]) + &quoted(&[x, &y, &own(d), &value]);
                let slid = matches!(
                    last.map(|x| self.flow.node(x)),
                    Some(Node::Bits(Logic::Slide, ..))
                );
                let (out, rule) = self.part(wide, (kind, slid), (r, s), x, &y)?;
                let raw = format!(
                    "MOD (abfm {} {kind} {r} {s} {y} {x}) (alim {0})",
                    u8::from(wide)
                );
                let all = [
                    far,
                    self.fetched(m, wide, n, x),
                    self.fetched(m, wide, d, &y),
                    settled(&raw, &out, &rule, &value),
                ];
                self.apply("step_part", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Two(wide, kind, d, n, r) => {
                let (x, y) = (&text[0], &text[1]);
                let given = form.pick(&[0, 1, 3, 4]) + &quoted(&[x, y, &own(d), &value]);
                let sf = u8::from(wide);
                let raw = format!("MOD (atwo {sf} {kind} {x} {y}) (alim {sf})");
                let small = self.small(wide, x);
                let bits = if wide { 64 } else { 32 };
                let ways = [y.clone(), format!("(MOD {y} {bits})")];
                let ways = ways.map(|by| match (kind, wide) {
                    (2, _) => settled(
                        &raw,
                        &format!("(DIV {x} {y})"),
                        &format!("apply two_div {TRY} {small}"),
                        &value,
                    ),
                    (8, _) => settled(
                        &raw,
                        &format!("(MOD ({x} * (pow2 {by})) {})", limit(wide)),
                        &format!(
                            "apply {} {TRY}",
                            if wide {
                                "two_left_word"
                            } else {
                                "two_left_low"
                            }
                        ),
                        &value,
                    ),
                    _ => settled(
                        &raw,
                        &format!("(DIV {x} (pow2 {by}))"),
                        &format!("apply two_right {{ simp [abits_def]; {TRY} }} {small}"),
                        &value,
                    ),
                });
                let made = format!("{{ {} }}", ways.join(" | "));
                let all = [
                    far,
                    self.fetched(m, wide, n, x),
                    self.fetched(m, wide, r, y),
                    made,
                ];
                self.apply("step_two", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Product(wide, kind, minus, d, n, r, a) => {
                let half = kind == 5;
                let raw = |r: Reg| if r == 31 { "0".into() } else { m.read(r) };
                let (x, y) = match half {
                    true => (raw(n), raw(r)),
                    false => (text[0].clone(), text[1].clone()),
                };
                let w = &text[2];
                let given = form.pick(&[0, 1, 2, 4, 5, 6]) + &quoted(&[&x, &y, w, &own(d), &value]);
                let sf = u8::from(wide);
                let raw = format!(
                    "MOD (adp3 {sf} {kind} {} {w} {x} {y}) (alim {sf})",
                    u8::from(minus)
                );
                let product = format!("({} * {})", text[0], text[1]);
                let sum = format!("({w} + {product})");
                let less = format!("(DIFF {w} {product})");
                let ways = match (kind, minus) {
                    (0, false) => {
                        let fits = format!("apply three_fits; {}", self.small(wide, &sum));
                        let (rule, size) = match wide {
                            true => ("three_word", limit(true)),
                            false => ("three_low", limit(false)),
                        };
                        vec![
                            settled(&raw, &sum, &fits, &value),
                            settled(
                                &raw,
                                &format!("(MOD {sum} {size})"),
                                &format!("apply {rule}"),
                                &value,
                            ),
                        ]
                    }
                    (0, true) => {
                        let rule = format!("apply three_minus {TRY} {}", self.small(wide, w));
                        vec![settled(&raw, &less, &rule, &value)]
                    }
                    (5, false) => {
                        let rule = format!("apply half_any {TRY} {TRY} {TRY}");
                        vec![settled(&raw, &sum, &rule, &value)]
                    }
                    (5, true) => {
                        let rule = format!("apply half_minus {TRY} {TRY} {TRY} {TRY}");
                        vec![settled(&raw, &less, &rule, &value)]
                    }
                    (6, false) if a == 31 => {
                        let half = 1u64 << 32;
                        let out = format!("(DIV (DIV {product} {half}) {half})");
                        let rule = format!("apply high_same {TRY} {TRY}");
                        vec![settled(&raw, &out, &rule, &value)]
                    }
                    _ => return Err(OPEN.into()),
                };
                let all = [
                    far,
                    self.fetched(m, wide, n, &x),
                    self.fetched(m, wide, r, &y),
                    self.fetched(m, wide, a, w),
                    format!("{{ {} }}", ways.join(" | ")),
                ];
                self.apply("step_three", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Memory(size, kind, t, n, spot) => {
                self.touch(m, i, &next, (&plan, &form), (size, kind, t, n, spot))?;
            }
            Scalar::Choice(.., d, _, test) => {
                let way = plan.get(3).and_then(|&x| self.flow.number(x)).ok_or(OPEN)?;
                let holds = way % 2 == 1;
                let (a, b) = m.flags.clone().ok_or("missing compare")?;
                let (cond, yes) = condition(test, &a, &b)?;
                let parts = [&text[0], &text[1], &text[2]].map(String::as_str);
                let (given, mut all) = self.decided(m, op, parts, holds)?;
                let sign = if holds == yes { "" } else { "~" };
                if way < 2 {
                    self.line(format!(
                        "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} | {{ simp >> arith }} }}"
                    ));
                } else {
                    let (_, mut others) = self.decided(m, op, parts, !holds)?;
                    let (one, two) = (all.pop().ok_or(OPEN)?, others.pop().ok_or(OPEN)?);
                    let (from, to) = match holds {
                        true => (parts[2], parts[0]),
                        false => (parts[0], parts[2]),
                    };
                    let two =
                        format!("{{ have same \"{to} = {from}\" {TRY}; rewrite [same]; {two} }}");
                    let (first, second) = if holds == yes { (one, two) } else { (two, one) };
                    all.push(format!("{{ cases \"{cond}\" {first} {second} }}"));
                }
                self.apply("step_pick", &given, &next, &all);
                m.write(d, value);
            }
            _ => return Err(OPEN.into()),
        }
        if !step.written().is_empty() {
            self.line("rewrite [UPDATE_def]");
        }
        if let Some(x) = last.filter(|x| matches!(self.flow.node(*x), Node::Bits(..))) {
            for axiom in self.flow.axioms(x, true) {
                if axiom.guards.is_empty() {
                    let text = self.flow.state(axiom.fact, &plain);
                    let proof = self.flow.topped(x, axiom.proof);
                    self.line(format!("have typed \"{text}\" {{ {proof} }}"));
                }
            }
        }
        Ok(())
    }

    fn part(
        &mut self,
        wide: bool,
        (kind, slid): (u8, bool),
        (r, s): (u8, u8),
        x: &str,
        y: &str,
    ) -> Result<(String, String), String> {
        let bits = if wide { 64 } else { 32 };
        let (sf, all) = (u8::from(wide), limit(wide));
        let size = |k: u8| 1u128 << k;
        let shape = |x: &str, y: &str| match (kind, r <= s) {
            (0 | 2, true) if s + 1 == bits && !slid => format!("(DIV {x} {})", size(r)),
            (0, true) if slid => format!("(aasr 1 {x} {r})"),
            (2, true) if r == 0 => format!("(MOD {x} {})", size(s + 1)),
            (2, true) => format!("(MOD (DIV {x} {}) {})", size(r), size(s + 1 - r)),
            (2, false) if s + 1 == r => format!("(MOD ({x} * {}) {all})", size(bits - r)),
            (2, false) => format!("(MOD ({x} * {}) {all})", size(bits - r))
                .replace(x, &format!("(MOD {x} {})", size(s + 1))),
            (0, true) if r == 0 => format!("(asx {} (MOD {x} {}))", s + 1, size(s + 1)),
            (0, true) => format!(
                "(asx {} (MOD (DIV {x} {}) {}))",
                s + 1 - r,
                size(r),
                size(s + 1 - r)
            ),
            (1, _) => {
                let (from, to, k) = match r <= s {
                    true => (r, 0, s + 1 - r),
                    false => (0, bits - r, s + 1),
                };
                format!(
                    "(DIFF {y} (MOD (DIV {y} {1}) {2} * {1}) + MOD (DIV {x} {0}) {2} * {1})",
                    size(from),
                    size(to),
                    size(k)
                )
            }
            _ => String::new(),
        };
        let out = shape(x, y);
        if out.is_empty() || kind == 0 && !slid && s + 1 < bits && !wide {
            return Err(OPEN.into());
        }
        let name = format!("part{sf}{kind}_{r}_{s}{}", if slid { "_slid" } else { "" });
        let least = kind == 0 && s + 1 == bits && !slid;
        let small = if least { all / 2 } else { all };
        if self.parts.insert((sf, kind, r, s, slid)) {
            let value = shape("x", "y");
            let need = if kind == 1 {
                format!(" ==> y < {all}")
            } else {
                String::new()
            };
            let close = match kind {
                0 if slid => {
                    let (power, size) = (size(r), size(64 - r));
                    format!("have whole \"MOD (DIV x {power}) {size} = DIV x {power}\" {{ apply arith_mod \"DIV x {power}\" \"{size}\" \"0\" \"DIV x {power}\" >> arith }}; simp [aasr_def, aneg_def, alim_def, WORD_def, pow2_num, whole]; cases \"9223372036854775808 <= x\" {{ have one \"DIV x 9223372036854775808 = 1\" {{ arith }}; simp [one]; diffs; arith }} {{ have none \"DIV x 9223372036854775808 = 0\" {{ arith }}; simp [none]; diffs; arith }}")
                }
                0 if !least => {
                    let half = size(s - r);
                    let part = format!("MOD (DIV x {}) {}", size(r), size(s + 1 - r));
                    format!("have whole \"DIV x 1 = x\" {{ arith }}; {{ arith | cases \"{part} < {half}\" >> {{ simp [asx_def, WORD_def, pow2_num, pow2_def, whole]; {{ arith | ifs >> arith }} }} }}")
                }
                2 if r > s => {
                    let power = size(bits - r);
                    let low = format!("(MOD x {} * {power})", size(s + 1));
                    format!("have whole \"DIV x 1 = x\" {{ arith }}; rewrite [whole]; {{ arith | {{ have parts \"{value} = {low}\" {{ {{ arith | apply arith_mod \"x * {power}\" \"{all}\" \"DIV x {}\" \"{low}\" >> arith }} }}; rewrite [parts]; {{ arith | apply arith_mod \"{low}\" \"{all}\" \"0\" \"{low}\" >> arith }} }} }}", size(s + 1))
                }
                0 => {
                    let half = size(s);
                    format!("have none \"DIV x {half} = 0\" {{ arith }}; have cut \"MOD {value} {} = {value}\" {{ arith }}; simp [none, cut]; {{ arith | apply arith_mod \"{value} * 1\" \"{all}\" \"0\" \"{value}\" >> arith }}", size(bits - r))
                }
                _ => format!("{{ arith | {{ have whole \"DIV x 1 = x\" {{ arith }}; rewrite [whole]; arith }} | {{ diffs; arith }} | {{ have less \"{value} <= x\" {{ arith }}; apply arith_mod \"{value}\" \"{all}\" \"0\" \"{value}\" >> arith }} }}"),
            };
            mark(&mut self.lemmas, Place::Common);
            writeln!(self.lemmas, "\ntheorem {name}: !x y. x < {small}{need} ==> MOD (abfm {sf} {kind} {r} {s} y x) (alim {sf}) = {value}\nproof\n  intro\n  simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, ains_def, abits_def, alim_def, WORD_def, pow2_num, pow2_def]\n  {close}\nqed").unwrap();
            mark(&mut self.lemmas, Place::Back);
        }
        Ok((out, format!("apply {name} >> {TRY}")))
    }

    fn touch(
        &mut self,
        m: &mut Simulation,
        i: usize,
        next: &str,
        (plan, form): (&[Term], &Form),
        (size, kind, t, n, spot): (u8, u8, Reg, Reg, At),
    ) -> Result<(), String> {
        if self.tall {
            return Err("such an access has no proof with a bounded stack".into());
        }
        let first = *plan.first().ok_or(OPEN)?;
        let (memory, region, index) = match self.flow.node(first) {
            Node::Load(memory, region, index, _) | Node::Store(memory, region, index, ..) => {
                (memory, region, index)
            }
            _ => return Err(OPEN.into()),
        };
        if kind != 0 && t == 31 {
            return Err(OPEN.into());
        }
        let show = |x: Term| self.flow.show(x, &plain);
        let (width, load) = (1u64 << size, kind != 0);
        let (base, len) = (word(region.0), self.law.signature.room(region));
        let (k, a) = (show(index), self.flow.place(region, index, &plain));
        let permit = if load { "R" } else { "W" };
        let held = m.memory.clone();
        let seen = self.flow.heap(memory, region, &plain);
        let fixed = !self.law.signature.writes(region);
        let (mask, outside) = (self.mask(), self.law.signature.excludes(region));
        let mut lines = vec![
            format!("have fits{i} \"{k} + {width} <= {len}\" {TRY}"),
            format!("have end{i} \"{base} + {len} < WORD\" {{ apply span_end \"{base}\" \"{len}\" \"h\"; assumption }}"),
            format!("have allow{i} \"permits {permit} (({base}) + {k}) {width}\" {{ apply access_window \"{permit}\" \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"),
        ];
        if load {
            if held != "h" && !fixed {
                lines.push(format!("have ordinary{i} \"ordinary ({base}) ({len}) {held}\" {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }}"));
            }
            lines.push(match size {
                0 => format!("have bound{i} \"{seen} (({base}) + {k}) < 256\" {{ apply typed_at \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"),
                _ => format!("have bound{i} \"load {width} {seen} (({base}) + {k}) < {}\" {{ apply read_bound \"{base}\" \"{len}\" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}", 1u128 << (8 * width)),
            });
            if held != seen {
                lines.push(match size {
                    0 => format!("have same{i} \"{held} {a} = {seen} {a}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}"),
                    _ => format!("have same{i} \"load {width} {held} {a} = load {width} {seen} {a}\" {{ apply live_packed_read \"{width}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }} }}", super::touched(&mask)),
                });
            }
        }
        if k == "0" {
            lines.push(format!("unfold_at allow{i} [add_zero]"));
            if load {
                lines.push(format!("unfold_at bound{i} [add_zero]"));
            }
        }
        for line in lines {
            self.line(line);
        }
        let from = m.read(n);
        let steps = |b: &str, off: &str, to: &str| {
            match off.parse::<u64>() {
            Ok(off) if off >> 63 == 1 => format!("{{ unfold [WADD_def]; apply arith_mod \"{b} + {off}\" \"WORD\" \"1\" \"{to}\" >> {{ unfold [WORD_def]; {TRY} }} }}"),
            _ if to.starts_with("(MOD") => format!("{{ unfold [WADD_def, WORD_def]; {TRY} }}"),
            _ => format!("{{ apply wadd_small >> {{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }} }}"),
        }
        };
        let moved = match spot {
            At::Near(1 | 2, _) => Some(self.flow.show(plan[1], &plain)),
            _ => None,
        };
        let head = format!("\"{size}\"");
        let kd = if load {
            format!(" \"{kind}\"")
        } else {
            String::new()
        };
        let mut all = vec![self.looked(m), "{ simp }".into(), POWER.to_string()];
        let (way, middle) = match spot {
            At::Near(way, off) => {
                let off = off.to_string();
                let given = format!("{kd} \"{width}\" \"{t}\" \"{n}\" \"{off}\"");
                match way {
                    0 | 1 => {
                        all.push(steps(&from, &off, &a));
                        let rule = if way == 0 { "near" } else { "before" };
                        (rule, given + &quoted(&[&from, &a]))
                    }
                    _ => {
                        let g = moved.clone().ok_or(OPEN)?;
                        all.push(steps(&a, &off, &g));
                        ("after", given + &quoted(&[&a, &g]))
                    }
                }
            }
            At::Far(r, wide, up) => {
                let by = up * size;
                let raw = if r == 31 { "0".into() } else { m.read(r) };
                let y = self.flow.show(plan[1], &plain);
                let turned = self.widened(true, (wide, by), &raw, &y)?;
                all.push(self.fetched(m, true, r, &raw));
                all.push(format!(
                    "{{ have by \"{up} * {size} = {by}\" {{ arith }}; rewrite [by]; {turned} }}"
                ));
                all.push(steps(&from, "", &a));
                let given = format!("{kd} \"{width}\" \"{t}\" \"{n}\"");
                (
                    "far",
                    given + &form.pick(&[4, 5, 6]) + &quoted(&[&raw, &y, &from, &a]),
                )
            }
        };
        let room = format!(
            "{{ {{ arith | {{ unfold [WORD_def]; unfold_at end{i} [WORD_def]; arith }} }} }}"
        );
        all.extend([room, "{ assumption }".to_string()]);
        if load {
            let value = self.flow.show(*plan.last().ok_or(OPEN)?, &plain);
            let word = match size {
                0 => format!("({seen} {a})"),
                _ => format!("(load {width} {seen} {a})"),
            };
            let mut rules = Vec::new();
            if size == 0 {
                rules.push("load_byte".to_string());
            }
            if held != seen {
                rules.push(format!("same{i}"));
            }
            let open = match rules.is_empty() {
                true => String::new(),
                false => format!("rewrite [{}]; ", rules.join(", ")),
            };
            let bits = 8 * width;
            let close = match kind {
                1 => "apply take_plain; simp".to_string(),
                2 if value != word => format!("have low \"MOD {word} {0} = {word}\" {{ apply arith_mod \"{word}\" \"{0}\" \"0\" \"{word}\" >> {{ assumption | arith }} }}; rewrite [low]; simp [aldv_def]", 1u128 << bits),
                _ => format!("simp [aldv_def, asx_def, WORD_def, pow2_num, pow2_def]; {{ {TRY} | ifs >> {TRY} }}"),
            };
            all.extend(["{ simp }".to_string(), "{ simp }".to_string()]);
            all.push(format!("{{ {open}{close} }}"));
            let small = match kind {
                2 if value != word => format!("{{ {TRY} | {{ simp [asx_def, WORD_def, pow2_num, pow2_def]; ifs >> {TRY} }} }}"),
                _ => format!("{{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }}"),
            };
            all.push(small);
            let given = format!(" {head}{middle}{}", quoted(&[&value]));
            self.apply(&format!("step_load_{way}"), &given, next, &all);
            if let Some(moved) = moved {
                m.write(n, moved);
            }
            m.write(t, value);
        } else {
            let Node::Store(_, _, _, kept, _) = self.flow.node(first) else {
                return Err(OPEN.into());
            };
            let show = |x: Term| self.flow.show(x, &plain);
            let (kept, after) = (show(kept), show(first));
            let raw = if t == 31 { "0".into() } else { m.read(t) };
            all.push(self.fetched(m, true, t, &raw));
            all.push(match size {
                0 => format!("{{ apply store_one; {TRY} }}"),
                3 => TRY.to_string(),
                _ if raw == kept => "{ rewrite [reflexive] }".into(),
                _ => format!("{{ apply store_low_{width}; {TRY} }}"),
            });
            let given = format!(" {head}{middle}{}", quoted(&[&raw, &after]));
            self.apply(&format!("step_store_{way}"), &given, next, &all);
            if let Some(moved) = moved {
                m.write(n, moved);
            }
            m.memory = after;
        }
        Ok(())
    }

    fn decided(
        &self,
        m: &Simulation,
        op: Insn,
        [x, y, z]: [&str; 3],
        holds: bool,
    ) -> Result<(String, Vec<String>), String> {
        let Some(Scalar::Choice(wide, not, more, d, [n, r], _)) = op.scalar() else {
            return Err(OPEN.into());
        };
        let (form, sf) = (Form::new(op), u8::from(wide));
        let value = if holds { x } else { z };
        let close = match (holds, not, more) {
            (true, ..) => {
                let rule = if wide { "keep_word" } else { "keep_low" };
                format!("{{ apply {rule}; {TRY} }}")
            }
            (_, false, false) => {
                format!("{{ apply second_same; {} }}", self.small(wide, y))
            }
            (_, false, true) => {
                let sum = format!("({y} + 1)");
                let rule = format!("apply second_next; {}", self.small(wide, &sum));
                settled(
                    &format!("MOD (acs {sf} 0 1 {y}) (alim {sf})"),
                    &sum,
                    &rule,
                    z,
                )
            }
            (_, true, false) => {
                let out = format!("(DIFF {} {y})", limit(wide) - 1);
                let rule = format!(
                    "apply second_not {{ simp [alim_def, WORD_def] }} {}",
                    self.small(wide, y)
                );
                settled(
                    &format!("MOD (acs {sf} 1 0 {y}) (alim {sf})"),
                    &out,
                    &rule,
                    z,
                )
            }
            _ => return Err(OPEN.into()),
        };
        let rule = if holds { "pick_first" } else { "pick_second" };
        let given = form.pick(&[0, 1, 2, 4, 5])
            + &quoted(&[x, y])
            + &form.pick(&[6])
            + &quoted(&[&d.to_string(), value]);
        let all = vec![
            "{ simp }".to_string(),
            self.fetched(m, wide, n, x),
            self.fetched(m, wide, r, y),
            format!("{{ apply {rule} {{ simp [aholds_def]; {{ assumption | arith | {{ split >> arith }} | {{ intro; arith }} }} }} {close} }}"),
        ];
        Ok((given, all))
    }

    pub(super) fn halved(&mut self, k: usize, m: &Simulation) -> Result<(), String> {
        let End::Branch(fact, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected end of a block".into());
        };
        let text = self.flow.state(fact, &plain);
        let other = self.flow.state(fact.invert(), &plain);
        self.line(format!("cases \"{text}\"\n  {{"));
        self.arrive(k, m, yes)?;
        self.line(format!(
            "}}\n  {{ have side \"{other}\" {{ assumption | arith | {{ diffs; arith }} }}"
        ));
        self.arrive(k, m, no)?;
        self.line("}");
        Ok(())
    }

    pub(super) fn favored(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        choice: Choice,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let Some(Scalar::Choice(.., d, _, test)) = op.scalar() else {
            return Err(OPEN.into());
        };
        let plan = segment.plan.get(&i).cloned().ok_or(OPEN)?;
        let turned = self.flow.number(plan[3]) == Some(1);
        let End::Branch(fact, ..) = self.flow.blocks[k].end else {
            return Err("missing test of a choice".into());
        };
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let (cond, yes) = condition(test, &a, &b)?;
        let show = |x: Term| self.flow.show(x, &plain);
        let [x, y, z] = [show(plan[0]), show(plan[1]), show(plan[2])];
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let holds = positive == yes;
            let first = holds != turned;
            let fact = if first { fact } else { fact.invert() };
            let sign = if positive { "" } else { "~" };
            let text = self.flow.state(fact, &plain);
            let value = if holds { x.clone() } else { z.clone() };
            let (given, all) = self.decided(m, op, [&x, &y, &z], holds)?;
            let guard = format!("{{ have guard{i} \"{sign}({cond})\" {{ assumption }}\n  have side{i} \"{text}\" {{ assumption | arith | {{ diffs; arith }} }}");
            self.line(guard);
            self.apply("step_pick", &given, &place(at + 4), &all);
            self.line("rewrite [UPDATE_def]");
            let mut side = m.clone();
            side.write(d, value);
            let arm = choice.arms[usize::from(!first)];
            self.leave_chain(k, &side, i + 1, arm, choice.to)?;
            self.line("}");
        }
        Ok(())
    }

    fn asked(&self, m: &Simulation, step: Scalar, plan: &[Term]) -> Result<Tested, String> {
        let show = |x: Term| self.flow.show(x, &plain);
        let (off, rule, given, reads, cond, direct, test) = match step {
            Scalar::Zero(wide, not, t, off) => {
                let x = show(plan[0]);
                let given = format!(" \"{}\" \"{}\" \"{t}\"", u8::from(wide), u8::from(not));
                let read = self.fetched(m, wide, t, &x);
                let test = format!("(({x} = 0) = ({} = 0))", u8::from(not));
                let cond = format!("{x} = 0");
                let given = given + &quoted(&[&x]);
                (off, "step_zero", given, read, cond, !not, test)
            }
            Scalar::Bit(set, t, bit, off) => {
                let (raw, x) = (m.read(t), show(plan[0]));
                let given = format!(" \"{}\" \"{t}\" \"{bit}\"", u8::from(set));
                let given = given + &quoted(&[&raw, &x]);
                let read = format!(
                    "{} {{ simp [afield_def, pow2_num, pow2_def]; {TRY} }}",
                    self.fetched(m, true, t, &raw)
                );
                let test = format!("(({x} = 0) = ({} = 0))", u8::from(set));
                let cond = format!("{x} = 0");
                (off, "step_bit", given, read, cond, !set, test)
            }
            Scalar::Test(cond, off) => {
                let (a, b) = m.flags.clone().ok_or("missing compare")?;
                let (text, direct) = condition(cond, &a, &b)?;
                let given = format!(" \"{cond}\"");
                (
                    off,
                    "step_cond",
                    given,
                    String::new(),
                    text,
                    direct,
                    String::new(),
                )
            }
            _ => return Err(OPEN.into()),
        };
        Ok(Tested {
            off,
            rule,
            given,
            reads,
            cond,
            direct,
            test,
        })
    }

    pub(super) fn skipped(&mut self, k: usize, m: &Simulation, i: usize) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        if !matches!(op, Insn::Plain(_)) {
            return self.skipped_plainly(m, op, i, at);
        }
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let told = self.asked(m, step, &plan)?;
        let sign = if told.direct { "~" } else { "" };
        let (given, reads, truth) = told.read(!told.direct, false);
        let (rule, cond, jump, to) = (
            told.rule,
            &told.cond,
            told.off.cast_unsigned(),
            place(at + 4),
        );
        self.line(format!("have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} }}\n  apply {rule}{given} \"{jump}\" \"{to}\" {{ assumption }} {reads} {{ apply take_no {truth} {JUMP} }}"));
        Ok(())
    }

    fn skipped_plainly(
        &mut self,
        m: &Simulation,
        op: Insn,
        i: usize,
        at: usize,
    ) -> Result<(), String> {
        let (jump, taken, zero) = match op {
            Insn::Bhs(d) | Insn::Beq(d) => (d, true, None),
            Insn::Blo(d) | Insn::Bne(d) => (d, false, None),
            Insn::Empty(n, d) => (d, true, Some((n, "empty_test", ""))),
            Insn::Filled(n, d) => (d, false, Some((n, "filled_test", " { simp }"))),
            _ => return Err(OPEN.into()),
        };
        let (a, b) = match zero {
            Some((n, ..)) => (m.read(n), "0".into()),
            None => m.flags.clone().ok_or("missing compare")?,
        };
        let cond = match op {
            Insn::Bhs(_) | Insn::Blo(_) => format!("{b} <= {a}"),
            _ => format!("{a} = {b}"),
        };
        let sign = if taken { "~" } else { "" };
        let choose = if taken { "take_no" } else { "take_yes" };
        let (here, near) = (place(at), place(at + 4));
        self.line(format!(
            "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} }}"
        ));
        let choice = format!("{{ apply {choose} {{ assumption }} {JUMP} }}");
        if let Some((n, rule, own)) = zero {
            let small = if own.is_empty() { "" } else { TRY };
            let read = self.looked(m);
            self.line(format!("apply {rule} \"{n}\" \"{a}\" \"{near}\" \"{jump}\" {{ assumption }}{own} {read} {small} {choice}"));
            return Ok(());
        }
        let (yes, no) = if taken { (jump, 4) } else { (4, jump) };
        let extra = match op {
            Insn::Beq(_) => ", ago_def, aholds_def, select_yes, reflexive",
            _ => "",
        };
        self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"(if {cond} then WADD {here} {yes} else WADD {here} {no}) = {near}\" {choice}\n  rewrite [go_def{extra}, pc{at}]", op.term()));
        Ok(())
    }

    pub(super) fn forked(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        facts: &Known,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let jumped = segment.jumped.ok_or("missing jump")?;
        let End::Branch(fact, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected branch".into());
        };
        let swapped = jumped == no;
        let other = if swapped { yes } else { no };
        let told = self.asked(m, step, &plan)?;
        let (off, rule, cond, direct) = (told.off, told.rule, &told.cond, told.direct);
        let far = (at as i64 + off) as usize;
        let jump = off.cast_unsigned();
        if off < 0 {
            let (here, there) = (place(at), place(far));
            self.line(format!("have raw \"WADD {here} {jump} = p + {far}\" {{ apply pc_back >> arith }}\n  have back \"WADD {here} {jump} = {there}\" {{ arith }}"));
        }
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let takes = positive == direct;
            let sign = if positive { "" } else { "~" };
            let to = place(if takes { far } else { at + 4 });
            let go = match takes && off < 0 {
                true => "{ assumption }",
                false => JUMP,
            };
            let choose = if takes { "take_yes" } else { "take_no" };
            let (given, reads, truth) = told.read(positive, takes);
            self.line(format!("{{ have guard{i} \"{sign}({cond})\" {{ assumption }}\n  apply {rule}{given} \"{jump}\" \"{to}\" {{ assumption }} {reads} {{ apply {choose} {truth} {go} }}"));
            let fact = if takes != swapped {
                fact
            } else {
                fact.invert()
            };
            let text = self.flow.state(fact, &plain);
            self.line(format!(
                "have side{i} \"{text}\" {{ assumption | arith | {{ diffs; arith }} }}"
            ));
            let mut side = m.clone();
            match takes {
                true => self.arrive(k, &side, jumped)?,
                false => self.run(k, &mut side, i + 1, other, facts)?,
            }
            self.line("}");
        }
        Ok(())
    }
}
