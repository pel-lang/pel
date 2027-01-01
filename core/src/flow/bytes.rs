use super::{Flow, Logic, Node, Term};
use crate::model::Size;
use std::fmt::Write;

const PREFIX: &str = "bytes_";
const HOLES: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Shape {
    Load(usize),
    Number(u64),
    Join(Logic, Box<Shape>, Box<Shape>),
    Plus(Box<Shape>, Box<Shape>),
    Shift(usize, Box<Shape>),
    Low(usize, Box<Shape>),
}

pub(super) enum Rule {
    Whole,
    Parts,
    Group(usize),
}

pub(super) enum Single {
    Known(u64),
    Read(String),
}

impl Single {
    fn text(&self) -> String {
        match self {
            Self::Known(n) => n.to_string(),
            Self::Read(text) => text.clone(),
        }
    }
}

struct Lane {
    from: Option<usize>,
    values: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Class {
    pub least: u64,
    pub most: u64,
    pub never: Vec<u64>,
}

pub(super) struct Group {
    pub first: usize,
    pub last: usize,
    pub class: Class,
    pub name: String,
}

impl Class {
    fn new(values: &[u64], wanted: u64) -> Option<Self> {
        let zero = |b: &u64| values[*b as usize] == wanted;
        let least = (0..256).find(zero)?;
        let most = (0..256).rfind(zero)?;
        let never = (least..most).filter(|b| !zero(b));
        let never = never.collect::<Vec<_>>();
        let plain = never.is_empty() && (least, most) == (0, 255);
        (!plain && never.len() <= HOLES).then_some(Self { least, most, never })
    }

    pub(super) fn text(&self, x: &str) -> String {
        let mut out = format!("{} <= {x} /\\ {x} <= {}", self.least, self.most);
        for n in &self.never {
            write!(out, " /\\ ~({x} = {n})").unwrap();
        }
        out
    }
}

pub(super) fn operator(op: Logic) -> Option<(char, &'static str, &'static str)> {
    match op {
        Logic::And => Some(('a', "BAND", "and")),
        Logic::Or => Some(('o', "BOR", "or")),
        Logic::Xor => Some(('x', "BXOR", "xor")),
        _ => None,
    }
}

impl Shape {
    fn lane(&self, j: usize) -> Option<Lane> {
        let join = |a: &Self, b: &Self, with: &dyn Fn(u64, u64) -> u64| {
            let (a, b) = (a.lane(j)?, b.lane(j)?);
            if a.from.is_some() && b.from.is_some() && a.from != b.from {
                return None;
            }
            let values = a.values.iter().zip(&b.values).map(|(&a, &b)| with(a, b));
            Some(Lane {
                from: a.from.or(b.from),
                values: values.collect(),
            })
        };
        match self {
            Self::Load(n) if j < *n => Some(Lane {
                from: Some(j),
                values: (0..256).collect(),
            }),
            Self::Number(n) => Some(Lane {
                from: None,
                values: vec![n >> (8 * j) & 255; 256],
            }),
            Self::Join(op, a, b) => match op {
                Logic::And => join(a, b, &|a, b| a & b),
                Logic::Or => join(a, b, &|a, b| a | b),
                Logic::Xor => join(a, b, &|a, b| a ^ b),
                _ => None,
            },
            Self::Plus(a, b) => {
                let sum = join(a, b, &|a, b| a + b)?;
                let still = sum.from.is_none_or(|k| k == j);
                (still && sum.values.iter().all(|&v| v < 256)).then_some(sum)
            }
            Self::Shift(q, a) if j + q < 8 => a.lane(j + q),
            Self::Low(n, a) if j < *n => a.lane(j),
            Self::Load(_) | Self::Shift(..) | Self::Low(..) => Some(Lane {
                from: None,
                values: vec![0; 256],
            }),
        }
    }

    fn tokens(&self, out: &mut String) {
        match self {
            Self::Load(n) => write!(out, "l{n}_").unwrap(),
            Self::Number(n) => write!(out, "n{n:x}_").unwrap(),
            Self::Join(op, a, b) => {
                a.tokens(out);
                b.tokens(out);
                write!(out, "{}_", operator(*op).expect("a joined word").0).unwrap();
            }
            Self::Plus(a, b) => {
                a.tokens(out);
                b.tokens(out);
                out.push_str("p_");
            }
            Self::Shift(q, a) => {
                a.tokens(out);
                write!(out, "s{q}_").unwrap();
            }
            Self::Low(n, a) => {
                a.tokens(out);
                write!(out, "r{n}_").unwrap();
            }
        }
    }

    fn parse(text: &str) -> Option<(Self, u64, Rule)> {
        let mut stack = Vec::new();
        let mut tokens = text.strip_prefix(PREFIX)?.split('_').peekable();
        let mut wanted = 0;
        while let Some(token) = tokens.next() {
            if tokens.peek().is_none() {
                let rule = match token {
                    "w" => Rule::Whole,
                    "p" => Rule::Parts,
                    _ => Rule::Group(token.strip_prefix('z')?.parse().ok()?),
                };
                return (stack.len() == 1).then(|| (stack.remove(0), wanted, rule));
            }
            let (kind, rest) = token.split_at_checked(1)?;
            let next = match kind {
                "e" => {
                    wanted = u64::from_str_radix(rest, 16).ok()?;
                    continue;
                }
                "l" => Self::Load(rest.parse().ok()?),
                "n" => Self::Number(u64::from_str_radix(rest, 16).ok()?),
                "s" => Self::Shift(rest.parse().ok()?, Box::new(stack.pop()?)),
                "r" => Self::Low(rest.parse().ok()?, Box::new(stack.pop()?)),
                _ => {
                    let b = Box::new(stack.pop()?);
                    let a = Box::new(stack.pop()?);
                    match kind {
                        "a" => Self::Join(Logic::And, a, b),
                        "o" => Self::Join(Logic::Or, a, b),
                        "x" => Self::Join(Logic::Xor, a, b),
                        "p" => Self::Plus(a, b),
                        _ => return None,
                    }
                }
            };
            stack.push(next);
        }
        None
    }

    fn word(&self) -> String {
        match self {
            Self::Load(n) => format!("(load {n} h a)"),
            Self::Number(n) => n.to_string(),
            Self::Join(op, a, b) => {
                let name = operator(*op).expect("a joined word").1;
                format!("({name} {} {})", a.word(), b.word())
            }
            Self::Plus(a, b) => format!("(MOD ({} + {}) 18446744073709551616)", a.word(), b.word()),
            Self::Shift(q, a) => format!("(DIV {} {})", a.word(), 1u64 << (8 * q)),
            Self::Low(n, a) => format!("(MOD {} {})", a.word(), 1u64 << (8 * n)),
        }
    }

    pub(super) fn at(&self, j: &str, load: &dyn Fn(&str) -> String) -> String {
        match self {
            Self::Load(8) => load(j),
            Self::Load(n) => format!("(if {j} < {n} then {} else 0)", load(j)),
            Self::Number(n) => format!("(octave {n} {j})"),
            Self::Join(op, a, b) => {
                let name = operator(*op).expect("a joined word").1;
                format!("({name} {} {})", a.at(j, load), b.at(j, load))
            }
            Self::Plus(a, b) => format!("({} + {})", a.at(j, load), b.at(j, load)),
            Self::Shift(q, a) => {
                let inner = a.at(&format!("({j} + {q})"), load);
                format!("(if {j} + {q} < 8 then {inner} else 0)")
            }
            Self::Low(n, a) => format!("(if {j} < {n} then {} else 0)", a.at(j, load)),
        }
    }

    pub(super) fn width(&self) -> usize {
        match self {
            Self::Load(n) => *n,
            Self::Number(_) => 0,
            Self::Join(_, a, b) | Self::Plus(a, b) => a.width().max(b.width()),
            Self::Shift(_, a) | Self::Low(_, a) => a.width(),
        }
    }

    pub(super) fn single(&self, j: usize, load: &mut dyn FnMut(usize) -> String) -> Single {
        match self {
            Self::Load(n) if j < *n => Single::Read(load(j)),
            Self::Shift(q, a) if j + q < 8 => a.single(j + q, load),
            Self::Low(n, a) if j < *n => a.single(j, load),
            Self::Load(_) | Self::Shift(..) | Self::Low(..) => Single::Known(0),
            Self::Number(n) => Single::Known(n >> (8 * j) & 255),
            Self::Plus(a, b) => match (a.single(j, load), b.single(j, load)) {
                (Single::Known(a), Single::Known(b)) => Single::Known(a + b),
                (a, b) => Single::Read(format!("({} + {})", a.text(), b.text())),
            },
            Self::Join(op, a, b) => match (a.single(j, load), b.single(j, load)) {
                (Single::Known(a), Single::Known(b)) => Single::Known(match op {
                    Logic::And => a & b,
                    Logic::Or => a | b,
                    _ => a ^ b,
                }),
                (a, b) => {
                    let name = operator(*op).expect("a joined word").1;
                    Single::Read(format!("({name} {} {})", a.text(), b.text()))
                }
            },
        }
    }

    pub(super) fn low_mask(&self, j: usize) -> Option<String> {
        let Self::Join(Logic::And, _, rhs) = self else {
            return None;
        };
        let Self::Number(mask) = **rhs else {
            return None;
        };
        let byte = mask >> (8 * j) & 255;
        let size = byte + 1;
        size.is_power_of_two().then(|| format!("have narrow \"!x. BAND x {byte} = MOD x {size}\" {{ intro; apply mask_low \"x\" \"{}\" >> simp [pow2_num] }}; ", size.trailing_zeros()))
    }

    pub(super) fn comparison(&self, wanted: u64, rule: Rule) -> String {
        let mut name = PREFIX.to_string();
        self.tokens(&mut name);
        write!(name, "e{wanted:x}_").unwrap();
        match rule {
            Rule::Parts => name.push('p'),
            Rule::Whole => name.push('w'),
            Rule::Group(index) => write!(name, "z{index}").unwrap(),
        }
        name
    }

    fn numbers(&self, out: &mut std::collections::BTreeSet<u64>) {
        match self {
            Self::Load(_) => {}
            Self::Number(n) => {
                out.insert(*n);
            }
            Self::Join(_, a, b) | Self::Plus(a, b) => {
                a.numbers(out);
                b.numbers(out);
            }
            Self::Shift(_, a) | Self::Low(_, a) => a.numbers(out),
        }
    }

    fn spot(&self, j: &str) -> Option<String> {
        match self {
            Self::Load(_) => Some(j.to_string()),
            Self::Number(_) => None,
            Self::Join(_, a, b) | Self::Plus(a, b) => a.spot(j).or_else(|| b.spot(j)),
            Self::Shift(q, a) => a.spot(&format!("({j} + {q})")),
            Self::Low(_, a) => a.spot(j),
        }
    }

    fn gap(&self) -> usize {
        match self {
            Self::Load(_) | Self::Number(_) => 0,
            Self::Join(_, a, b) | Self::Plus(a, b) => a.gap().max(b.gap()),
            Self::Shift(q, a) => q + a.gap(),
            Self::Low(_, a) => a.gap(),
        }
    }

    pub(super) fn groups(&self, wanted: u64) -> Option<Vec<Group>> {
        let mut out = Vec::<Group>::new();
        for j in 0..8 {
            let lane = self.lane(j)?;
            let (Some(from), Some(class)) =
                (lane.from, Class::new(&lane.values, wanted >> (8 * j) & 255))
            else {
                continue;
            };
            match out.last_mut() {
                Some(last) if last.last + 1 == from && last.class == class => last.last = from,
                _ => {
                    let name = self.comparison(wanted, Rule::Group(out.len()));
                    out.push(Group {
                        first: from,
                        last: from,
                        class,
                        name,
                    });
                }
            }
        }
        Some(out)
    }

    fn steps(&self, name: &str, before: &mut String, out: &mut String, count: &mut usize) -> usize {
        let read = |j: &str| format!("(h (a + {j}))");
        let form = |x: &Self| format!("(\\j. {})", x.at("j", &read));
        let (parts, rule) = match self {
            Self::Load(8) => (Vec::new(), "apply fan_load".to_string()),
            Self::Load(n) => (Vec::new(), format!("apply fan_load{n}")),
            Self::Number(_) => (Vec::new(), "apply lane_number; simp".to_string()),
            Self::Join(op, a, b) => {
                let rule = operator(*op).expect("a joined word").2;
                (vec![a, b], format!("apply word_{rule}"))
            }
            Self::Plus(a, b) => (vec![a, b], "apply word_add".into()),
            Self::Shift(q, a) => (vec![a], format!("apply word_shift{q}")),
            Self::Low(n, a) => (vec![a], format!("apply word_rest{n}")),
        };
        let below = parts.iter().map(|p| p.steps(name, before, out, count));
        let below = below.collect::<Vec<_>>();
        let own = *count;
        *count += 1;
        let low = match self {
            Self::Load(8) => "assumption".into(),
            Self::Load(n) => format!(
                "intro; cases \"j < {n}\" {{ simp; apply small; assumption }} {{ simp; arith }}"
            ),
            Self::Number(_) => "intro; apply octave_byte".into(),
            Self::Join(op, ..) => {
                let rule = operator(*op).expect("a joined word").2;
                let [x, y] = [&below[0], &below[1]];
                let [p, q] = [parts[0].at("j", &read), parts[1].at("j", &read)];
                format!("intro; note left low{x} \"j\"; note right low{y} \"j\"; have p \"{p} < 256\" {{ apply left; assumption }}; have q \"{q} < 256\" {{ apply right; assumption }}; apply byte_{rule} >> assumption")
            }
            Self::Plus(a, b) => {
                let byte = |_: &str| "b".to_string();
                let sum = format!("{} + {}", a.at("j", &byte), b.at("j", &byte));
                grid(before, &format!("{name}_sum{own}"), &format!("{sum} < 256"));
                let none = |_: &str| "0".to_string();
                let still = format!("{} + {} < 256", a.at("j", &none), b.at("j", &none));
                let sum = format!("{name}_sum{own}");
                let main = format!("have held \"{sum} j (h (a + j))\" {{ apply {sum}_all {{ assumption }} {{ apply small; assumption }} }}; unfold_at held [{sum}_def]; assumption");
                match self.width() {
                    0 | 8 => format!("intro; {main}"),
                    n => format!("intro; cases \"j < {n}\" {{ {main} }} {{ have held \"{sum} j 0\" {{ apply {sum}_all {{ assumption }} {{ simp }} }}; have open \"{still}\" {{ unfold_at held [{sum}_def]; assumption }}; simp_at open; simp; {{ assumption | arith }} }}"),
                }
            }
            Self::Shift(q, _) => {
                let x = below[0];
                format!("intro; cases \"j + {q} < 8\" {{ note one low{x} \"j + {q}\"; simp; apply one; assumption }} {{ simp; arith }}")
            }
            Self::Low(n, _) => {
                let x = below[0];
                format!("intro; cases \"j < {n}\" {{ note one low{x} \"j\"; simp; apply one; assumption }} {{ simp; arith }}")
            }
        };
        writeln!(
            out,
            "  have low{own} \"!j. j < 8 ==> {} < 256\" {{ {low} }}",
            self.at("j", &read)
        )
        .unwrap();
        let mut given = parts.iter().map(|p| p.word()).collect::<Vec<_>>();
        given.extend(parts.iter().map(|p| form(p)));
        given.push(form(self));
        let given = given.iter().map(|x| format!("\"{x}\""));
        let given = given.collect::<Vec<_>>().join(" ");
        let same = "{ intro; rewrite [reflexive] }";
        let exact = |_: &usize| "{ assumption }".to_string();
        let words = below.iter().map(|_| "{ assumption }".to_string());
        let words = words.collect::<Vec<_>>().join(" ");
        let proof = match self {
            Self::Load(_) | Self::Number(_) => rule,
            Self::Plus(..) => format!("{rule} {given} {words} {} {same}", exact(&own)),
            _ => {
                let lows = below.iter().map(exact).collect::<Vec<_>>().join(" ");
                format!("{rule} {given} {words} {lows} {same}")
            }
        };
        writeln!(
            out,
            "  have word{own} \"{} = fan {}\" {{ {proof} }}",
            self.word(),
            form(self)
        )
        .unwrap();
        own
    }
}

fn grid(out: &mut String, name: &str, body: &str) {
    writeln!(out, "define {name} j b = {body};
define {name}_row j n = sweep n ({name} j);
theorem {name}_if: !j n. {name}_row j n = (n = 0 \\/ {name} j (DIFF n 1) /\\ {name}_row j (DIFF n 1))
proof intro; unfold [{name}_row_def]; note next sweep_if \"n\" \"{name} j\"; apply next qed
theorem {name}_all: !j b. j < 8 ==> b < 256 ==> {name} j b
proof
  intro
  have each \"j = 0 \\/ j = 1 \\/ j = 2 \\/ j = 3 \\/ j = 4 \\/ j = 5 \\/ j = 6 \\/ j = 7\" {{ apply below_eight; assumption }}
  have whole \"{name}_row j 256\" {{ cases each >> {{ rewrite [h3]; compute [{name}_if, {name}_def, octave_def, octave_place_def, and_byte, or_byte, xor_byte, anded_if, ored_if, xored_if, and_bit_def, or_bit_def, xor_bit_def] }} }}
  unfold_at whole [{name}_row_def]
  note all sweep_all \"256\" \"{name} j\"
  apply all >> assumption
qed").unwrap();
}

fn joined(name: &str, tree: &Shape, wanted: u64) -> String {
    let mut out = String::new();
    let mut steps = String::new();
    let top = tree.steps(name, &mut out, &mut steps, &mut 0);
    let read = |j: &str| format!("(h (a + {j}))");
    let last = |j: &str| tree.at(j, &read);
    let mut numbers = std::collections::BTreeSet::from([wanted]);
    tree.numbers(&mut numbers);
    let (mut given, mut lanes, mut rules) = (String::new(), String::new(), Vec::new());
    for (k, n) in numbers.iter().enumerate() {
        for i in 0..8 {
            let octave = n >> (8 * i) & 255;
            writeln!(lanes, "  have one{k}_{i} \"octave {n} {i} = {octave}\" {{ compute [octave_def, octave_place_def] }}").unwrap();
            rules.push(format!("one{k}_{i}"));
        }
    }
    let rules = rules.join(", ");
    let mut held = 0;
    for j in 0..8 {
        let mut load = |k: usize| match k {
            0 => "(h a)".to_string(),
            k => format!("(h (a + {k}))"),
        };
        if let Single::Read(text) = tree.single(j, &mut load) {
            let value = wanted >> (8 * j) & 255;
            write!(given, "{text} = {value} ==> ").unwrap();
            held += 1;
        }
    }
    let spot = held + 3;
    let width = tree.width();
    writeln!(out, "theorem {name}: !(h:num -> num) a. (!j. j < {width} ==> h (a + j) < 256) ==> {given}{} = {wanted}
proof
  intro
  have small \"!j. j < {width} ==> h (a + j) < 256\" {{ assumption }}
{steps}{lanes}  have goal \"{wanted} = fan (\\j. octave {wanted} j)\" {{ apply lane_number; simp }}
  have same \"fan (\\j. {}) = fan (\\j. octave {wanted} j)\" {{ apply fan_same; intro; have each \"j = 0 \\/ j = 1 \\/ j = 2 \\/ j = 3 \\/ j = 4 \\/ j = 5 \\/ j = 6 \\/ j = 7\" {{ apply below_eight; assumption }}; cases each >> {{ rewrite [h{spot}]; simp [{rules}] >> {{ assumption | arith | compute [and_byte, or_byte, xor_byte, anded_if, ored_if, xored_if, and_bit_def, or_bit_def, xor_bit_def] }} }} }}
  note word word{top}
  arith
qed", tree.word(), last("j")).unwrap();
    out
}

fn theorem(name: &str) -> Option<String> {
    let (tree, wanted, rule) = Shape::parse(name)?;
    let width = tree.width();
    let read = |j: &str| format!("(h (a + {j}))");
    let last = tree.at("j", &read);
    let mut out = String::new();
    let (claim, finish) = match rule {
        Rule::Whole => return Some(joined(name, &tree, wanted)),
        Rule::Parts => (
            format!("k < 8 ==> {} = octave {wanted} k", tree.at("k", &read)),
            "  apply clear; assumption".to_string(),
        ),
        Rule::Group(index) => {
            let group = tree.groups(wanted)?.into_iter().nth(index)?;
            let gap = tree.gap();
            let (first, end) = (group.first, group.last + 1);
            let byte = |_: &str| "b".to_string();
            let facts = group.class.text("b");
            let (low, high) = (first - gap, end - gap);
            let body = format!(
                "~({} = octave {wanted} j) \\/ j < {low} \\/ {high} <= j \\/ {facts}",
                tree.at("j", &byte)
            );
            grid(&mut out, name, &body);
            let place = tree.spot("j").unwrap_or_default();
            let fact = |x: &str| group.class.text(x);
            let claim = format!("{first} <= k ==> k < {end} ==> {}", fact("h (a + k)"));
            let finish = format!("  have spot \"?j. k = j + {gap}\" {{ exists \"DIFF k {gap}\"; diffs; arith }}
  cases spot
  have near \"j < 8\" {{ arith }}
  have held \"{name} j (h (a + {place}))\" {{ apply {name}_all {{ assumption }} {{ apply small; arith }} }}
  have gone \"{last} = octave {wanted} j\" {{ apply clear; assumption }}
  have open \"~({last} = octave {wanted} j) \\/ j < {low} \\/ {high} <= j \\/ {}\" {{ unfold_at held [{name}_def]; assumption }}
  have same \"k = {place}\" {{ arith }}
  rewrite [same]
  cases open >> {{ absurd | assumption | arith }}", fact(&format!("h (a + {place})")));
            (claim, finish)
        }
    };
    let mut steps = String::new();
    let top = tree.steps(name, &mut out, &mut steps, &mut 0);
    writeln!(out, "theorem {name}: !(h:num -> num) a k. (!j. j < {width} ==> h (a + j) < 256) ==> {} = {wanted} ==> {claim}
proof
  intro
  have small \"!j. j < {width} ==> h (a + j) < 256\" {{ assumption }}
{steps}  have goal \"{wanted} = fan (\\j. octave {wanted} j)\" {{ apply lane_number; simp }}
  have none \"fan (\\j. {last}) = fan (\\j. octave {wanted} j)\" {{ note same word{top}; arith }}
  have octets \"!j. j < 8 ==> octave {wanted} j < 256\" {{ intro; apply octave_byte }}
  have clear \"!j. j < 8 ==> {last} = octave {wanted} j\" {{ note each fan_equal \"\\j. {last}\" \"\\j. octave {wanted} j\"; apply each >> assumption }}
{finish}
qed", tree.word()).unwrap();
    Some(out)
}

pub(super) fn theorems(text: &str) -> String {
    let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
    let names = text.split(word).filter(|w| w.starts_with(PREFIX));
    let names = names.collect::<std::collections::BTreeSet<_>>();
    names.into_iter().filter_map(theorem).collect()
}

impl Flow {
    pub(super) fn tree(&self, x: Term, load: &mut Option<Term>) -> Option<Shape> {
        let both = |a: Term, b: Term, load: &mut Option<Term>| {
            let a = Box::new(self.tree(a, load)?);
            Some((a, Box::new(self.tree(b, load)?)))
        };
        Some(match self.node(x) {
            Node::Load(.., size) if size != Size::Byte && load.is_none_or(|y| y == x) => {
                *load = Some(x);
                Shape::Load(usize::try_from(size.bytes()).ok()?)
            }
            Node::Num(n) => Shape::Number(n),
            Node::Bits(op, a, b) => {
                operator(op)?;
                let (a, b) = both(a, b, load)?;
                Shape::Join(op, a, b)
            }
            Node::Wrap(y) => {
                let Node::Add(a, b) = self.node(y) else {
                    return None;
                };
                let (a, b) = both(a, b, load)?;
                Shape::Plus(a, b)
            }
            Node::Div(a, b) => {
                let n = self.number(b).filter(|n| n.is_power_of_two())?;
                let k = n.trailing_zeros() as usize;
                if k == 0 || !k.is_multiple_of(8) {
                    return None;
                }
                Shape::Shift(k / 8, Box::new(self.tree(a, load)?))
            }
            Node::Mod(a, b) => {
                let n = self.number(b).filter(|n| n.is_power_of_two())?;
                let k = n.trailing_zeros() as usize;
                if k == 0 || !k.is_multiple_of(8) {
                    return None;
                }
                Shape::Low(k / 8, Box::new(self.tree(a, load)?))
            }
            _ => return None,
        })
    }
}
