mod band;
use super::*;
use crate::flow::{spec::Render, Names};

struct Abstraction<'a> {
    flow: &'a Flow,
    input: Term,
}

impl Render for Abstraction<'_> {
    fn flow(&self) -> &Flow {
        self.flow
    }

    fn show(&self, x: Term, names: Names) -> String {
        if x == self.input {
            "x".into()
        } else {
            self.describe(x, names)
        }
    }
}

fn abstracted(flow: &Flow, input: Term, value: Term) -> String {
    Abstraction { flow, input }.show(value, &plain)
}

pub(in crate::flow::proof) const RULES: [&str; 4] = [
    include_str!("../../../../proof/packed.thy"),
    include_str!("../../../../proof/score_maps.thy"),
    include_str!("../../../../proof/score_bands.thy"),
    include_str!("../../../../proof/scores.thy"),
];

pub(in crate::flow::proof) fn needed(flow: &Flow, code: &crate::flow::emit::Code) -> bool {
    !flow.specs.is_empty()
        && code
            .flat
            .iter()
            .any(|op| matches!(op, Insn::Vector(Vector::Sum(Size::Byte, ..))))
}

#[derive(Clone, Copy)]
struct Scale([u8; 256]);

impl Scale {
    fn choices(&self) -> Vec<(&'static str, usize, u8)> {
        let mut runs = Vec::new();
        let mut start = 0;
        let mut gap = false;
        for (i, &b) in self.0.iter().enumerate() {
            if self.0.get(i + 1) == Some(&b) {
                continue;
            }
            if b == 0 {
                gap = true;
            } else {
                if start != i && gap {
                    runs.push(("<=", start - 1, 0));
                    gap = false;
                }
                runs.push((if start == i { "=" } else { "<=" }, i, b));
            }
            start = i + 1;
        }
        runs
    }

    fn value(&self, x: &str) -> String {
        self.choices()
            .iter()
            .rev()
            .fold("0".into(), |rest, (op, i, b)| {
                format!("(if {x} {op} {i} then {b} else {rest})")
            })
    }

    fn cases(&self, x: &str) -> String {
        let done = "simp >> { arith | { ifs; arith } }";
        self.choices()
            .iter()
            .rev()
            .fold(done.into(), |rest, (op, i, _)| {
                format!(r#"cases "{x} {op} {i}" {{ {done} }} {{ {rest} }}"#)
            })
    }

    fn function(&self) -> String {
        format!(r"\b. {}", self.value("b"))
    }

    fn maximum(&self) -> u8 {
        *self.0.iter().max().unwrap()
    }
}

fn packed(word: u64, high: bool) -> String {
    let digits = word.to_le_bytes();
    let args = digits.map(|n| format!(r#""{n}""#)).join(" ");
    let mut result = digits[7].to_string();
    for i in (0..7).rev() {
        result = format!("(if j = {i} then {} else {result})", digits[i]);
    }
    let start = if high {
        format!(
            r#"have high "lane_at 3 (lane_spread 3 {word} 0 0) 1 0 = {word}" {{ apply packed_high; arith }}
      rewrite [high]"#
        )
    } else {
        String::new()
    };
    format!(
        r#"intro
      {start}
      have elements "vbyte {word} j = {result}"
      {{ apply packed_bytes "{word}" {args} >> arith }}
      have at "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" {{ apply below_eight; assumption }}
      rewrite [elements]; cases at >> {{ simp >> arith }}"#
    )
}

enum Row {
    Splat(u8),
    Repeated(u64),
    Pair(u64, u64),
}

impl Row {
    fn read(flow: &Flow, v: Term) -> Option<Self> {
        match flow.node(v) {
            Node::Lane(Act::Spread, Size::Byte, [x, ..]) => {
                Some(Self::Splat(flow.number(x)?.try_into().ok()?))
            }
            Node::Lane(Act::Spread, Size::Double, [word, ..]) => {
                Some(Self::Repeated(flow.number(word)?))
            }
            Node::Lane(Act::Join, Size::Double, [lo, hi, ..]) => {
                let Node::Lane(Act::At, Size::Double, [dup, index, _]) = flow.node(hi) else {
                    return None;
                };
                let Node::Lane(Act::Spread, Size::Double, [high, ..]) = flow.node(dup) else {
                    return None;
                };
                (flow.number(index)? == 1)
                    .then_some(Self::Pair(flow.number(lo)?, flow.number(high)?))
            }
            _ => None,
        }
    }

    fn write(&self, out: &mut [u8]) {
        match *self {
            Self::Splat(b) => out.fill(b),
            Self::Repeated(word) => {
                out[..8].copy_from_slice(&word.to_le_bytes());
                out[8..].copy_from_slice(&word.to_le_bytes());
            }
            Self::Pair(lo, hi) => {
                out[..8].copy_from_slice(&lo.to_le_bytes());
                out[8..].copy_from_slice(&hi.to_le_bytes());
            }
        }
    }

    fn proof(&self, cost: &str) -> String {
        match *self {
            Self::Splat(b) => format!(
                r#"intro
    have val "vbyte (lane_spread 0 {b} 0 0) j = {b}"
    {{ have got "lane_at 0 (lane_spread 0 {b} 0 0) j 0 = {b}" {{ apply block_splat >> arith }}; unfold_at got [look_byte]; assumption }}
    rewrite [val]; {{ arith | {{ ifs; arith }} }}"#
            ),
            Self::Repeated(w) => {
                let part = packed(w, false);
                format!(
                    r#"apply score_repeat "{w}" "\b. {cost}"
    {{ {part} }}
    {{ {part} }}"#
                )
            }
            Self::Pair(lo, hi) => format!(
                r#"apply score_pair "{lo}" "lane_at 3 (lane_spread 3 {hi} 0 0) 1 0" "\b. {cost}"
    {{ {} }}
    {{ {} }}"#,
                packed(lo, false),
                packed(hi, true)
            ),
        }
    }
}

fn spread(flow: &Flow, x: Term) -> Option<u8> {
    let Node::Lane(Act::Spread, Size::Byte, [n, ..]) = flow.node(x) else {
        return None;
    };
    flow.number(n)?.try_into().ok()
}

struct Translation {
    source: Term,
    costs: Scale,
    proof: String,
}

impl Translation {
    fn table(flow: &Flow, value: Term) -> Option<Self> {
        let mut v = value;
        let mut rows = vec![];
        let index_term = loop {
            let (head, tail) = match flow.node(v) {
                Node::Lane(Act::Or, Size::Byte, [a, b, _]) => (Some(a), b),
                _ => (None, v),
            };
            let Node::Lane(Act::Look, Size::Byte, [t, i, _]) = flow.node(tail) else {
                return None;
            };
            if rows.len() >= 4 {
                return None;
            }
            rows.push((v, t, i, Row::read(flow, t)?));
            match head {
                Some(a) => v = a,
                None => break i,
            }
        };
        let (source, origin) = match flow.node(index_term) {
            Node::Lane(Act::Sub, Size::Byte, [x, base, _]) => (x, usize::from(spread(flow, base)?)),
            _ => (index_term, 0),
        };
        if origin + 16 * rows.len() > 256
            || !matches!(flow.node(source), Node::Load(.., Size::Quad))
        {
            return None;
        }
        rows.reverse();
        let mut costs = Scale([0; 256]);
        for (index, (_, _, x, row)) in rows.iter().enumerate() {
            let at = index * 16;
            if at > 0 {
                let Node::Lane(Act::Sub, Size::Byte, [src, off, _]) = flow.node(*x) else {
                    return None;
                };
                if src != index_term || usize::from(spread(flow, off)?) != at {
                    return None;
                }
            }
            row.write(&mut costs.0[at..at + 16]);
        }
        if costs.choices().len() > 24 {
            return None;
        }
        let fun = costs.function();
        let size = 16 * rows.len();
        let mut steps = String::new();
        let mut tail = "apply score_initial; assumption".to_owned();
        let pretty = |x| abstracted(flow, source, x);
        let key = pretty(index_term);
        let mut previous = String::new();
        for (index, (out, t, _, row)) in rows.into_iter().enumerate() {
            let at = index * 16;
            let term = flow.show(t, &plain);
            let arg = |name: &str| {
                if at == 0 {
                    name.to_owned()
                } else {
                    format!("({at} + {name})")
                }
            };
            let label = costs.value(&arg("j"));
            let how = row.proof(&costs.value(&arg("b")));
            steps.push_str(&format!(
                r#"  have row{index} "!j. j < 16 ==> vbyte {term} j = {label}"
  {{ {how} }}
"#
            ));
            if at > 0 {
                tail = format!(
                    r#"apply score_extend "{previous}" "{term}" "{key}" "{fun}" "{at}" "{}"
    {{ {tail} }} {{ arith }} {{ arith }} {{ arith }} {{ assumption }}"#,
                    at + 16
                );
            }
            previous = pretty(out);
        }
        let finish = if origin == 0 {
            format!(
                r#"apply score_use_table "{previous}" "x" "{fun}" "{size}" "{fun}" {{ assumption }}
  {{ intro; cases "b < {size}" >> {{ simp >> {{ arith | {{ ifs; arith }} }} }} }}"#
            )
        } else {
            let steps = costs.cases("j");
            costs.0.rotate_right(origin);
            let mapped = costs.function();
            let inside = costs.cases("b");
            format!(
                r#"apply score_rebase "{previous}" "x" "{fun}" "{origin}" "{size}" "{mapped}"
  {{ assumption }} {{ arith }} {{ arith }} {{ arith }}
  {{ intro; {steps} }}
  {{ intro; have outside "b < {origin} \/ {origin} + {size} <= b" {{ assumption }}; cases outside >> {{ {inside} }} }}"#
            )
        };
        let proof = format!(
            r#"{steps}
  have table "score_table {previous} {key} ({fun}) {size}"
  {{ {tail} }}
  {finish}"#
        );
        Some(Self {
            source,
            costs,
            proof,
        })
    }
}

struct Model {
    shape: String,
    region: Region,
    costs: Scale,
    proof: String,
}

struct Piece {
    start: String,
    end: String,
    bound: String,
    maximum: u16,
    proof: String,
}

impl Piece {
    fn add(self, other: Self, size: Size) -> Option<Self> {
        let maximum = self.maximum.checked_add(other.maximum)?;
        let rule = match size {
            Size::Byte if maximum <= 255 => "score_join",
            Size::Half => "score_combine",
            _ => return None,
        };
        Some(Self {
            start: format!("({} + {})", self.start, other.start),
            end: format!("({} + {})", self.end, other.end),
            bound: format!("({} + {})", self.bound, other.bound),
            maximum,
            proof: format!(
                "apply {rule} {{ {} }} {{ {} }} {{ arith }}",
                self.proof, other.proof
            ),
        })
    }
}

impl Counter<'_> {
    fn priced(&mut self, x: Term, size: Size, model: &mut Option<Model>) -> Option<Piece> {
        self.blocks = self.blocks.checked_sub(1)?;
        if let Node::Lane(Act::Add, width, [a, b, _]) = self.flow.node(x) {
            if width != size {
                return None;
            }
            return self
                .priced(a, size, model)?
                .add(self.priced(b, size, model)?, size);
        }
        if size == Size::Half {
            let Node::Lane(Act::Join, Size::Double, [low, high, _]) = self.flow.node(x) else {
                return None;
            };
            if self.flow.number(high)? != 0 {
                return None;
            }
            let Node::Lane(Act::Sum, Size::Byte, [v, ..]) = self.flow.node(low) else {
                return None;
            };
            let mut piece = self.priced(v, Size::Byte, model)?;
            piece.proof = format!(
                r#"apply score_widen "{}" "{}" "{}" "{}" {{ {} }}"#,
                self.flow.show(v, &plain),
                piece.start,
                piece.end,
                piece.bound,
                piece.proof
            );
            piece.maximum = 4080;
            piece.bound = piece.maximum.to_string();
            return Some(piece);
        }
        let Translation {
            source,
            costs,
            proof,
        } = Translation::select(self.flow, x, 12)?;
        let raw = self.flow.show(source, &plain);
        let value = self.flow.show(x, &plain);
        let shape = abstracted(self.flow, source, x);
        let Node::Load(_, region, ..) = self.flow.node(source) else {
            return None;
        };
        let mut offset = None;
        let (read, fetch) = self.operand(source, &mut offset)?;
        let byte = model.get_or_insert_with(|| Model {
            shape: shape.clone(),
            region,
            costs,
            proof,
        });
        if byte.shape != shape || byte.region != region {
            return None;
        }
        let from = offset?;
        self.offsets.push(from);
        let to = self.prefix_index(from.checked_add(16)?);
        let from = self.prefix_index(from);
        let bound = costs.maximum();
        let f = self.call("j");
        let change = costs.value(&format!("({read})"));
        let map = costs.function();
        Some(Piece {
            start: self.call(&from),
            end: self.call(&to),
            bound: bound.to_string(),
            maximum: u16::from(bound),
            proof: format!(
                r#"apply score_window "{value}" "\j. {f}" "\j. {change}" "{bound}" "{from}" "{to}"
       {{ assumption }} {{ arith }}
       {{ intro; apply score_byte "{value}" "{raw}" "{map}" {{ apply mapped }} {{ assumption }} {{ {fetch} }} }}"#
            ),
        })
    }
}

pub(super) fn score(
    flow: &Flow,
    signature: &Signature,
    known: &Known,
    value: Term,
    op: Cmp,
) -> Option<String> {
    let Node::Add(a, b) = flow.node(value) else {
        return None;
    };
    if !matches!(op, Cmp::Eq | Cmp::Le) {
        return None;
    }
    let extract = |x, y| {
        let (v, size) = match flow.node(x) {
            Node::Lane(Act::Sum, Size::Byte, [v, ..]) => (v, Size::Byte),
            Node::Lane(Act::At, Size::Half, [v, i, _]) if flow.number(i) == Some(0) => {
                (v, Size::Half)
            }
            _ => return None,
        };
        Some((v, size, x, carried(flow, known, y)?))
    };
    let (v, size, sum, summary) = extract(a, b).or_else(|| extract(b, a))?;
    let Node::Spec(function, list) = flow.node(summary) else {
        return None;
    };
    let def = &flow.specs[function];
    let index = def.descent?;
    let cursor = flow.actual_word(list, index)?;
    let mut counter = Counter {
        flow,
        signature,
        function,
        args: flow.words(list, &plain),
        index,
        origin: Some(cursor),
        predicate: None,
        complement: false,
        blocks: 11,
        offsets: vec![],
    };
    let mut model = None;
    let whole = counter.priced(v, size, &mut model)?;
    counter.offsets.sort_unstable();
    let width = 16 * counter.offsets.len() as u64;
    if !counter.offsets.iter().copied().eq((0..width).step_by(16)) {
        return None;
    }
    let bytes = model?;
    let name = &def.name;
    let f = counter.call("j");
    let cost = bytes
        .costs
        .value(&format!("({})", Counter::byte(bytes.region, "j")));
    let rate = bytes.costs.maximum();
    let map = bytes.costs.function();
    let cases = bytes
        .costs
        .cases(&format!("({})", Counter::byte(bytes.region, "n")));
    let shape = bytes.shape;
    let found = bytes.proof;
    let at = counter.prefix_index(0);
    let begin = counter.call(&at);
    let end = counter.call(&counter.prefix_index(width));
    let v = flow.show(v, &plain);
    let sum = flow.show(sum, &plain);
    let rule = if size == Size::Byte {
        "score_result"
    } else {
        "score_total"
    };
    let Piece {
        start,
        end: stop,
        bound,
        proof,
        ..
    } = whole;
    Some(format!(
        r#"  have tally "scores (\j. {f}) (\j. {cost}) {rate}"
  {{ unfold [scores_def]; split
    {{ rewrite [{name}_unfold] }}
    {{ intro; rewrite [{name}_unfold]; {cases} }} }}
  have mapped "!x. score_map {shape} x ({map})"
  {{ intro; {found} }}
  have step "{begin} + {sum} = {end}"
  {{ apply {rule} "{v}" "{start}" "{stop}" "{begin}" "{end}" "{bound}"
    {{ {proof} }} {{ arith }} }}
  have bounds "{begin} <= {end} /\ {end} <= {begin} + {width} * {rate}"
  {{ apply score_interval "\j. {f}" "\j. {cost}" "{rate}" "{at}" {{ assumption }} }}
  cases bounds; arith
"#
    ))
}

#[test]
fn byte_decisions_preserve_gaps_between_points_and_ranges() {
    let validate = |costs: Scale| {
        let choices = costs.choices();
        for (index, expected) in costs.0.iter().enumerate() {
            let actual = choices.iter().find_map(|&(op, limit, value)| {
                let matches = match op {
                    "=" => index == limit,
                    "<=" => index <= limit,
                    _ => unreachable!(),
                };
                matches.then_some(value)
            });
            assert_eq!(actual.unwrap_or(0), *expected);
        }
    };
    for start in 0..=251 {
        let mut costs = Scale([0; 256]);
        costs.0[start] = 1;
        costs.0[start + 1..=start + 3].fill(255);
        costs.0[start + 4] = 3;
        validate(costs);
        costs.0.rotate_right(1);
        validate(costs);
    }
}
