use super::super::{Simulation, Writer, CLOSE, TRY};
use super::{place, plain, quoted, Node, Term, JUMP, OPEN};
use crate::arm::scalar::{At, Group};
use crate::arm::{Double, Reg, Single, Trio, Vector, SLOT};
use crate::model::Size;

pub(in crate::flow::proof) const RULES: &str = include_str!("../../../../proof/halves.thy");

const APART: usize = 1_000_000;

struct Access {
    own: usize,
    first: String,
    value: String,
    bytes: String,
    same: String,
}

fn widened(size: Size, high: bool, value: &str, a: &str) -> String {
    let (s, k, limit) = (size as u8, size.bytes(), size.limit());
    let (t, w) = (s + 1, 2 * k);
    let sizes = "{ simp [pow2_num] } { simp [pow2_num] }";
    if value.starts_with("(lane_spread ") {
        let x = value.split(' ').nth(2).unwrap_or_default();
        if let Some(own) = a.strip_prefix("(lane_join 3 ") {
            let c = own.split(' ').next().unwrap_or_default();
            let each = |p: String| {
                format!("\"\\q. {p}\" \"q\" >> {{ assumption | {{ simp [octet_pow, pow2_num] }} }}")
            };
            let inside = each(format!("{k} * DIV q {k} + {k} <= 16"));
            let digit = each(format!(
                "MOD (DIV {c} (octet_limit q)) 256 = MOD (DIV {x} (octet_limit (MOD q {k}))) 256"
            ));
            return format!("intro; apply join_grown \"{s}\" \"{t}\" \"{k}\" \"{w}\" \"{c}\" \"{x}\" {sizes} {{ arith }} {{ arith }} {{ assumption }} {{ simp [pow2_num] }} {{ simp [pow2_num] }} {{ intro; apply each_half {inside} }} {{ intro; apply each_half {digit} }}");
        }
        return format!("intro; apply spread_grown \"{s}\" \"{t}\" {sizes} {{ assumption }} {{ arith }} {{ simp [pow2_num] }} {{ simp [pow2_num] }}");
    }
    let name = if high { "ziphigh_any" } else { "ziplow_any" };
    let want = if high {
        format!("(DIV 8 {k} + i)")
    } else {
        "i".into()
    };
    format!("intro; have small \"pow2 {s} = {k}\" {{ simp [pow2_num] }}; have big \"pow2 {t} = {w}\" {{ simp [pow2_num] }}; have turn \"{w} * i = i * {w}\" {{ arith }}; have raw \"lane_at {t} {value} i 0 = lane_at {s} {a} {want} 0\" {{ apply {name} \"{s}\" \"{s}\" \"{t}\" \"{k}\" \"{w}\" \"{limit}\" >> {{ assumption | {{ simp [pow2_num] }} | arith }} }}; unfold_at raw [lane_at_def, small, big]; {{ assumption | {{ have near \"0 + i = i\" {{ arith }}; rewrite [near]; assumption }} }}")
}

fn inputs(text: &str) -> Vec<String> {
    let (mut all, mut deep) = (vec![String::new()], 0);
    for c in text.chars() {
        match c {
            '(' => deep += 1,
            ')' => deep -= 1,
            _ => {}
        }
        if deep < 0 {
            break;
        }
        match all.last_mut() {
            _ if c == ' ' && deep == 0 => all.push(String::new()),
            Some(own) => own.push(c),
            None => {}
        }
    }
    all
}

impl Writer<'_> {
    pub(super) fn quads(
        &mut self,
        m: &mut Simulation,
        (i, at): (usize, usize),
        plan: &[Term],
        text: &str,
        (size, load, regs): (Size, bool, [Option<Reg>; 2]),
        (n, spot): (Reg, At),
    ) -> Result<(), String> {
        if self.tall {
            return Err("such an access has no proof with a bounded stack".into());
        }
        let regs = regs.into_iter().flatten().collect::<Vec<_>>();
        let (rest, plan) = plan.split_at(plan.len() - regs.len());
        let mut all = Vec::new();
        for (&x, i) in plan.iter().zip([i, i + APART]) {
            all.push(match load {
                true => self.quad_taken(m, i, x, size)?,
                false => self.quad_given(i, x, size)?,
            });
        }
        let moved = match spot {
            At::Near(1 | 2, _) => Some(self.flow.show(*rest.first().ok_or(OPEN)?, &plain)),
            _ => None,
        };
        let (k, next) = (size.bytes(), place(at + 4));
        let seats = regs.iter().map(|r| (r - SLOT).to_string());
        let seats = seats.collect::<Vec<_>>();
        let mut given = vec![text.to_string(), k.to_string()];
        given.extend(seats.iter().cloned());
        given.push(n.to_string());
        given.push(all[0].first.clone());
        given.extend(moved.clone());
        given.extend(all.iter().skip(1).map(|one| one.first.clone()));
        let mut told = if all.len() == 2 {
            vec![
                "{ arith }",
                "{ assumption }",
                "{ assumption }",
                "{ assumption }",
            ]
        } else {
            vec!["{ assumption }", "{ assumption }"]
        };
        let mut last = Vec::new();
        let rule = match (load, all.len(), &moved) {
            (true, 1, None) => "step_mem_in",
            (true, _, None) => "step_two_in",
            (false, 1, None) => "step_mem_out",
            (_, _, None) => "step_two_out",
            (true, 1, _) => "step_moved_in",
            (true, ..) => "step_both_in",
            (false, 1, _) => {
                given.insert(3, "0".into());
                "step_moved_out"
            }
            _ => "step_both_out",
        };
        let word = self.addressed(m, text, (n, spot), rest, &all[0].first)?;
        if load {
            for one in &all {
                given.push(match size {
                    Size::Quad => one.value.clone(),
                    _ => format!("(lane_join 3 {} 0 0)", one.value),
                });
                let rule = if size == Size::Quad {
                    "whole_vload"
                } else {
                    "half_vload"
                };
                last.push(format!(
                    "{{ apply {rule} {{ {} }} {{ {} }} }}",
                    one.bytes, one.same
                ));
            }
        } else {
            let memory = all.iter().fold(m.memory.clone(), |memory, one| {
                format!("(store {k} {memory} {} {})", one.first, one.value)
            });
            given.push(memory);
            last.push(self.put_down(m, size, &regs, &all)?);
        }
        given.push(next);
        let given = given.iter().map(String::as_str).collect::<Vec<_>>();
        told.extend(last.iter().map(String::as_str));
        self.line(format!(
            "apply {rule}{} {{ assumption }} {JUMP} {word} {{ arith }} {}",
            quoted(&given),
            told.join(" ")
        ));
        for ((one, &x), r) in all.iter().zip(plan).zip(regs) {
            match (load, size) {
                (true, Size::Quad) => m.write(r, format!("(vall {})", one.value)),
                (true, _) => m.write(r, format!("(vall (lane_join 3 {} 0 0))", one.value)),
                (false, Size::Quad) => self.cut(m, x, one)?,
                _ => m.memory = format!("(store {k} {} {} {})", m.memory, one.first, one.value),
            }
        }
        if let Some(moved) = moved {
            m.write(n, moved);
        }
        Ok(())
    }

    pub(super) fn store_lane(
        &mut self,
        m: &mut Simulation,
        (i, at): (usize, usize),
        plan: &[Term],
        lane: u8,
        [t, n, by]: [Reg; 3],
    ) -> Result<(), String> {
        if self.tall {
            return Err("such an access has no proof with a bounded stack".into());
        }
        let &[next, stored] = plan else {
            return Err(OPEN.into());
        };
        let one = self.quad_given(i, stored, Size::Double)?;
        let a = one.first;
        let memory = format!("(store 8 {} {a} {})", m.memory, one.value);
        let base = m.read(n);
        let offset = if by == 31 { "8".into() } else { m.read(by) };
        let moved = self.flow.show(next, &plain);
        let (read, put) = (self.looked(m), self.lookup(m));
        let (v, pc) = (t - SLOT, place(at + 4));
        let sum = format!("{{ {{ apply wadd_small >> {{ {CLOSE} }} }} | {{ unfold [WADD_def, WORD_def]; arith }} }}");
        let term = format!("Wide (Wstlane {lane} {by} {v} {n})");
        self.line(format!(
            "apply step_moved_out \"{term}\" \"8\" \"{v}\" \"{lane}\" \"{n}\" \"{a}\" \"{moved}\" \"{memory}\" \"{pc}\" {{ assumption }} {JUMP} {{ apply word_stlane \"{lane}\" \"{by}\" \"{v}\" \"{n}\" \"{base}\" \"{offset}\" \"{a}\" \"{moved}\" {read} {{ simp >> {read} }} {{ arith }} {sum} }} {{ arith }} {{ assumption }} {{ assumption }} {{ apply half_vstore {put} {{ arith }} }}"
        ));
        m.memory = memory;
        m.write(n, moved);
        Ok(())
    }

    pub(super) fn group(
        &mut self,
        m: &mut Simulation,
        (i, at): (usize, usize),
        plan: &[Term],
        text: &str,
        group: Group,
        (n, spot): (Reg, At),
    ) -> Result<(), String> {
        if self.tall {
            return Err("such an access has no proof with a bounded stack".into());
        }
        let count = usize::from(group.count);
        let (rest, made) = plan.split_at(plan.len() - count);
        let moved = usize::from(matches!(spot, At::Near(2, _)));
        let loads = &rest[moved..];
        let (z, all, wide) = (group.width(), group.bytes(), group.size.bytes());
        let part = all / loads.len() as u64;
        let first = self.gathered(m, i, loads, (part, format!("{z} * {count}")))?;
        let next = match moved {
            0 => first.clone(),
            _ => self.flow.show(rest[0], &plain),
        };
        let word = self.grouped(m, text, group, n, [&first, &next])?;
        let shown = |flow: &super::super::Flow, x: Term| flow.show(x, &plain);
        let mut given = vec![text.to_string()];
        if group.mixed {
            given.extend([(group.size as u8).to_string(), (8 / wide).to_string()]);
        }
        let t = usize::from(group.first);
        given.extend([wide.to_string(), z.to_string()]);
        given.extend((0..count).map(|j| ((t + j) % 32).to_string()));
        given.extend([n.to_string(), first, next.clone()]);
        let load = |j: usize| match j {
            0 => "{ apply load_front { assumption } { arith } { assumption } }".to_string(),
            _ => "{ apply load_spot { assumption } { arith } { assumption } }".to_string(),
        };
        let mut last = vec![load(0)];
        let rule = match (group.mixed, count) {
            (true, 2) => {
                given.push(shown(self.flow, loads[0]));
                given.push(loads.get(1).map_or("0".into(), |&x| shown(self.flow, x)));
                last.push(match loads.len() {
                    1 => "{ apply none_spot; arith }".into(),
                    _ => load(1),
                });
                "deal_two".to_string()
            }
            (true, _) => {
                given.extend(loads[..2].iter().map(|&x| shown(self.flow, x)));
                for &x in &made[..2] {
                    let Node::Lane(_, _, [_, high, _]) = self.flow.node(x) else {
                        return Err(OPEN.into());
                    };
                    given.push(shown(self.flow, high));
                }
                last.push(load(1));
                last.extend((0..2).map(|u| match loads.len() {
                    2 => "{ apply none_high; arith }".into(),
                    _ => format!("{{ apply high_{u} \"{}\" \"{wide}\" \"{}\" {{ simp [pow2_num] }} {{ simp }} {{ simp }} {{ simp }} {} {} }}", group.size as u8, 8 / wide, load(2), load(3)),
                }));
                "deal_four".to_string()
            }
            _ => {
                given.extend(made.iter().map(|&x| shown(self.flow, x)));
                let name = if group.whole { "whole" } else { "half" };
                last = (0..count as u64).map(|j| {
                    let from = match j {
                        0 => given[given.len() - 2 - count].clone(),
                        _ => format!("({} + {})", given[given.len() - 2 - count], z * j),
                    };
                    let held = &m.memory;
                    let first = &given[given.len() - 2 - count];
                    format!("{{ apply row_{name} \"{j}\" \"{count}\" \"{held}\" \"{first}\" \"{from}\" {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} }}")
                }).collect();
                format!("row_{count}")
            }
        };
        given.push(place(at + 4));
        let given = given.iter().map(String::as_str).collect::<Vec<_>>();
        let sizes = match group.mixed {
            true => "{ simp [pow2_num] } { simp } { simp } { simp } { simp }",
            false => "",
        };
        self.line(format!(
            "apply step_{rule}{} {{ assumption }} {JUMP} {word} {} {{ arith }} {{ arith }} {{ intro; apply every{i}; arith }} {sizes} {}",
            quoted(&given),
            vec!["{ simp }"; count - 1].join(" "),
            last.join(" ")
        ));
        for (r, &x) in group.regs().zip(made) {
            m.write(r, format!("(vall {})", self.flow.show(x, &plain)));
        }
        m.write(n, next);
        Ok(())
    }

    fn gathered(
        &mut self,
        m: &Simulation,
        i: usize,
        loads: &[Term],
        (part, all): (u64, String),
    ) -> Result<String, String> {
        let place = |flow: &super::super::Flow, x: Term| match flow.node(x) {
            Node::Load(_, region, index, _) => Ok((region, flow.show(index, &plain))),
            _ => Err(OPEN),
        };
        let (region, k) = place(self.flow, loads[0])?;
        let first = self.window(i, loads[0], "R", part * loads.len() as u64)?;
        let (base, len) = (crate::arm::word(region.0), self.law.signature.room(region));
        let (held, mask) = (m.memory.clone(), self.mask());
        let turn = match k == "0" {
            true => String::new(),
            false => format!(
                "have spot \"{first} + j = {base} + ({k} + j)\" {{ arith }}; rewrite [spot]; "
            ),
        };
        self.line(format!("have ordinary{i} \"ordinary ({base}) ({len}) {held}\" {{ assumption | {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }} }}\n  have bytes{i} \"!j. j < {all} ==> {held} ({first} + j) < 256\" {{ intro; {turn}apply typed_at \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"));
        for (j, &x) in loads.iter().enumerate() {
            let from = match j {
                0 => first.clone(),
                _ => format!("({first} + {})", part * j as u64),
            };
            let (value, (_, k)) = (self.flow.show(x, &plain), place(self.flow, x)?);
            let own = match (j, k == "0") {
                (0, _) => first.clone(),
                (_, true) => format!("({base})"),
                (_, false) => format!("(({base}) + {k})"),
            };
            let plainly = format!("(load {part} {held} {own})");
            let outside = self.law.signature.excludes(region);
            let kept = match plainly == value {
                true => "{ rewrite [reflexive] }".to_string(),
                false => format!("{{ apply live_packed_read \"{part}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }} }}", super::super::touched(&mask)),
            };
            let turn = match own == from {
                true => String::new(),
                false => format!("have there \"{from} = {own}\" {{ arith }}; rewrite [there]; "),
            };
            self.line(format!(
                "have value{i}x{j} \"load {part} {held} {from} = {value}\" {{ {turn}{kept} }}"
            ));
        }
        Ok(first)
    }

    fn grouped(
        &self,
        m: &Simulation,
        text: &str,
        group: Group,
        n: Reg,
        [first, next]: [&String; 2],
    ) -> Result<String, String> {
        let form = text.split(['(', ')', ' ']).filter(|x| !x.is_empty());
        let form = form.skip(1).collect::<Vec<_>>();
        let (name, own) = form.split_first().ok_or(OPEN)?;
        let count = group.count.to_string();
        let wide = group.size.bytes().to_string();
        let width = group.width().to_string();
        let simple = "{ simp [wmixed_def, wcount_def, wregs_def, wbyte_def, pow2_num] }";
        let (read, base) = (self.looked(m), m.read(n));
        let read = match base == *first {
            true => read,
            false => format!("{{ have own \"{base} = {first}\" {{ arith }}; have seat \"r {n} = {base}\" {read}; rewrite [seat, own] }}"),
        };
        let mut given = own.to_vec();
        let mixed = if group.mixed { "1" } else { "0" };
        let (rule, tail) = if *name == "Wmany" {
            given.remove(0);
            given.extend([count.as_str(), &wide, first, next]);
            (
                "wmany",
                format!(
                    "{simple} {simple} {{ arith }} {{ simp }} {{ simp }} {{ rewrite [reflexive] }}"
                ),
            )
        } else {
            given.extend([mixed, &count, &wide, &width, first, next]);
            let sum = "{ simp; { { apply wadd_small >> arith } | { unfold [WADD_def, WORD_def]; arith } } }";
            (
                "wmore",
                format!("{simple} {simple} {simple} {{ arith }} {sum}"),
            )
        };
        Ok(format!(
            "{{ apply word_{rule}{} {{ {read} | arith }} {tail} }}",
            quoted(&given)
        ))
    }

    fn addressed(
        &self,
        m: &Simulation,
        text: &str,
        (n, spot): (Reg, At),
        rest: &[Term],
        first: &str,
    ) -> Result<String, String> {
        let form = text.split(['(', ')', ' ']).filter(|x| !x.is_empty());
        let form = form.skip(1).collect::<Vec<_>>();
        let (name, own) = form.split_first().ok_or(OPEN)?;
        let (base, read) = (m.read(n), self.looked(m));
        let sum = format!("{{ {{ apply wadd_small >> {{ {CLOSE} }} }} | {{ simp [wsign_def, wtop_def, pow2_num, WORD_def]; unfold [WADD_def, WORD_def]; arith }} }}");
        let power = "{ simp [pow2_num] }";
        let from = match (*name, own.first()) {
            ("Ws" | "Wsnear" | "Wsfar", _) => &own[1..],
            _ => own,
        };
        let mut given = from.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
        let mut rule = format!("word_{}", name.to_lowercase());
        let tail = match spot {
            At::Near(way @ (1 | 2), _) => {
                let twins = *name == "Wtwins";
                let size = own[0].parse::<u32>().map_err(|_| OPEN)? + 2 * u32::from(twins);
                let next = self.flow.show(*rest.first().ok_or(OPEN)?, &plain);
                given.remove(2);
                given.insert(1, (1u32 << size).to_string());
                given.push(base);
                rule += if way == 1 { "_before" } else { "_after" };
                if way == 2 {
                    given.push(first.to_string());
                }
                given.push(next);
                let given = given.iter().map(String::as_str).collect::<Vec<_>>();
                let last = if way == 1 { "" } else { "{ arith }" };
                return Ok(format!(
                    "{{ apply {rule}{} {read} {power} {sum} {last} }}",
                    quoted(&given)
                ));
            }
            At::Near(..) if *name == "Wtwin" => {
                let k = if own[0] == "2" { "16" } else { "8" };
                given.insert(1, k.into());
                format!("{read} {power} {sum}")
            }
            At::Near(..) => format!("{read} {sum}"),
            At::Far(r, ..) => {
                let raw = m.read(r);
                given.push(raw.clone());
                let index = self.flow.show(*rest.get(2).ok_or(OPEN)?, &plain);
                if index != raw {
                    return Err(OPEN.into());
                }
                match *name {
                    "Vldr" => format!("{read} {read} {sum} {{ arith }} {{ assumption }} {{ assumption }}"),
                    _ => format!("{read} {} {{ simp [pow2_num]; {{ apply wadd_small >> arith | {{ unfold [WADD_def, WORD_def]; arith }} }} }}", self.fetched(m, true, r, &raw)),
                }
            }
        };
        given.extend([base, first.to_string()]);
        let given = given.iter().map(String::as_str).collect::<Vec<_>>();
        Ok(format!("{{ apply {rule}{} {tail} }}", quoted(&given)))
    }

    fn put_down(
        &self,
        m: &Simulation,
        size: Size,
        regs: &[Reg],
        all: &[Access],
    ) -> Result<String, String> {
        let read = self.lookup(m);
        let reads = vec![read.as_str(); regs.len()].join(" ");
        let shown = all.iter().map(|one| one.value.as_str());
        if size == Size::Quad {
            return Ok(match regs.len() {
                1 => format!("{{ apply vstore; {read} }}"),
                _ => format!(
                    "{{ apply whole_puts{} {reads} }}",
                    quoted(&shown.collect::<Vec<_>>())
                ),
            });
        }
        let held = regs.iter().map(|&r| {
            let text = m.read(r);
            let own = text
                .strip_prefix("(vall ")
                .and_then(|v| v.strip_suffix(')'));
            own.map(str::to_string).ok_or(OPEN)
        });
        let held = held.collect::<Result<Vec<_>, _>>()?;
        let given = held
            .iter()
            .map(String::as_str)
            .chain(shown)
            .collect::<Vec<_>>();
        let low = format!("{{ {{ rewrite [reflexive] }} | {{ apply at_join_low; {{ assumption | apply lane_word | {{ unfold [WORD_def]; {TRY} }} | {TRY} }} }} }}");
        let lows = vec![low; regs.len()].join(" ");
        let rule = if regs.len() == 1 {
            "half_put"
        } else {
            "half_puts"
        };
        Ok(format!(
            "{{ apply {rule}{} {reads} {lows} }}",
            quoted(&given)
        ))
    }

    pub(in crate::flow::proof) fn lane_fits(&mut self, at: usize, value: &str, size: Size) {
        let limit = size.limit();
        self.line(format!("have lane{at} \"{value} < {limit}\" {{ apply lane_limit; simp [pow2_num] }}\n  have word{at} \"{value} < WORD\" {{ unfold [WORD_def]; arith }}"));
    }

    pub(in crate::flow::proof) fn single(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        text: &str,
        op: Single,
    ) -> Result<(), String> {
        let value = self.flow.show(x, &plain);
        let (next, read) = (place(at + 4), self.lookup(m));
        let vector = |r: Reg| {
            let text = m.read(r);
            let own = text
                .strip_prefix("(vall ")
                .and_then(|v| v.strip_suffix(')'));
            own.map(str::to_string).ok_or(OPEN)
        };
        let close = "{ assumption } { apply wadd_small >> arith }";
        let seat = |r: Reg| r - SLOT;
        let line = match op {
            Single::Not(whole, d, n) => {
                let (d, n, a) = (seat(d), seat(n), vector(n)?);
                let step =
                    format!("apply step_not \"{d}\" \"{n}\" \"{a}\" \"{next}\" {close} {read}");
                if whole {
                    step
                } else {
                    let whole = format!("(lane_sub 0 (lane_spread 0 255 0 0) {a} 0)");
                    let forms = [
                        format!("Wide (Wlow 2 0 0 0 {d} {n} 0)"),
                        format!("Wnot {d} {n}"),
                        d.to_string(),
                        whole,
                        next.clone(),
                    ];
                    let forms = forms.each_ref().map(String::as_str);
                    format!("apply step_low{} {close} {{ apply below_2 }} {{ intro; {step}; assumption }}", quoted(&forms))
                }
            }
            Single::Neg(size, d, n) => {
                let (d, n, a) = (seat(d), seat(n), vector(n)?);
                let (s, k) = (size as u8, size.bytes());
                format!("apply step_neg \"{s}\" \"{d}\" \"{n}\" \"{k}\" \"{}\" \"{a}\" \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {read}", 16 / k)
            }
            Single::Cnt(d, n) => {
                let (d, n, a) = (seat(d), seat(n), vector(n)?);
                format!("apply step_cnt \"{d}\" \"{n}\" \"{a}\" \"{next}\" {close} {read}")
            }
            Single::Orr(size, d, bits) => {
                let (a, d) = (vector(d)?, seat(d));
                let (s, k) = (size as u8, size.bytes());
                let mask = format!("(lane_spread {s} {bits} 0 0)");
                let mut form = text.split_whitespace().skip(2);
                let (kind, imm) = (form.next().ok_or(OPEN)?, form.next().ok_or(OPEN)?);
                let digit = format!("MOD (DIV {bits} (octet_limit (MOD i {k}))) 256");
                let each = quoted(&[&format!("\\i. wconst 0 {kind} {imm} i = {digit}"), "i"]);
                let sum = "{ simp [wconst_def, wkind_def, pow2_num, octet_pow] }";
                format!("apply step_orr \"{kind}\" \"{imm}\" \"{d}\" \"{mask}\" \"{a}\" \"{next}\" {close} {{ intro; have own \"vbyte {mask} i = {digit}\" {{ apply spread_digit \"{s}\" >> {{ simp [pow2_num] | arith }} }}; rewrite [own]; apply each_byte{each} >> {{ assumption | {sum} }} }} {read}")
            }
            Single::Halves(d, n) => {
                let (d, n, a) = (seat(d), seat(n), vector(n)?);
                let node = |flow: &super::super::Flow, x: Term| match flow.node(x) {
                    Node::Lane(_, _, [a, ..]) => Some(a),
                    _ => None,
                };
                let sum = self.flow.show(node(self.flow, x).ok_or(OPEN)?, &plain);
                let part = |k: usize| match a.strip_prefix("(lane_join 3 ") {
                    Some(own) => inputs(own)[k].clone(),
                    None => format!("(lane_at 3 {a} {k} 0)"),
                };
                let (low, high) = (part(0), part(1));
                let from = |k: usize| {
                    format!("{{ {{ rewrite [reflexive] }} | {{ apply at_join_{}; {{ assumption | apply lane_word | {{ unfold [WORD_def]; {TRY} }} | {TRY} }} }} }}", ["low", "high"][k])
                };
                let made = format!("{{ {{ rewrite [reflexive] }} | {{ apply table_small; unfold [WORD_def]; {TRY} }} | {{ unfold [WORD_def]; {TRY} }} }}");
                format!("apply step_halves \"{d}\" \"{n}\" \"{a}\" \"{low}\" \"{high}\" \"{sum}\" \"{next}\" {close} {read} {} {} {made}", from(0), from(1))
            }
            Single::Fixed(size, whole, d, _) => {
                let form = text.split(['(', ')', ' ']).filter(|x| !x.is_empty());
                let form = form.skip(2).collect::<Vec<_>>();
                let d = seat(d);
                let (s, k) = (size as u8, size.bytes());
                let x = value.split(' ').nth(2).ok_or(OPEN)?;
                let (made, own) = match whole {
                    true => (
                        format!("MOD (DIV {x} (octet_limit (MOD i {k}))) 256"),
                        format!("apply spread_digit \"{s}\" >> {{ simp [pow2_num] | arith }}"),
                    ),
                    false => (
                        format!("(if i < 8 then vbyte {x} i else vbyte 0 (DIFF i 8))"),
                        "apply join_byte; assumption".into(),
                    ),
                };
                let &[half, turned, kind, bits, ..] = form.as_slice() else {
                    return Err(OPEN.into());
                };
                let end = if whole { 16 } else { 8 };
                let all = format!("(if i < {end} then wconst {turned} {kind} {bits} i else 0)");
                let each = quoted(&[&format!("\\i. {all} = {made}"), "i"]);
                let sum = "{ simp [wconst_def, wkind_def, pow2_num, vbyte_def, octet_pow] }";
                let d = d.to_string();
                let form = quoted(&[half, turned, kind, bits, &d]);
                format!("apply step_fixed{form} \"{value}\" \"{next}\" {close} {{ intro; have own \"vbyte {value} i = {made}\" {{ {own} }}; rewrite [own]; apply each_byte{each} >> {{ assumption | {sum} }} }}")
            }
            Single::Out(size, d, n) => {
                let (n, a) = (seat(n), vector(n)?);
                let rule = match size {
                    Size::Word => "step_out_word",
                    Size::Double => "step_out",
                    _ => return Err(OPEN.into()),
                };
                let dest = if size == Size::Word { " { arith }" } else { "" };
                format!("apply {rule} \"{d}\" \"{n}\" \"{a}\" \"{next}\" {close} {read}{dest}")
            }
            Single::In(d, n) => {
                let (d, a) = (seat(d), m.read(n));
                format!("apply step_in \"{d}\" \"{n}\" \"{a}\" \"{next}\" {close} {read}")
            }
            Single::Set(d, n) => {
                let (old, a, d) = (vector(d)?, m.read(n), seat(d));
                format!("apply step_set \"{d}\" \"{n}\" \"{a}\" \"{old}\" \"{next}\" {close} {read} {{ arith }} {read}")
            }
            Single::Long(op, size, high, all @ [d, n, m]) => {
                let (a, b) = (vector(n)?, vector(m)?);
                let parts = |flow: &super::super::Flow, x: Term| match flow.node(x) {
                    Node::Lane(_, _, [a, b, _]) => Ok([a, b]),
                    _ => Err(OPEN),
                };
                let mut sides = parts(self.flow, x)?;
                if op == Double::Gather {
                    sides = parts(self.flow, sides[1])?;
                }
                let [left, right] = sides.map(|x| self.flow.show(x, &plain));
                let (s, k) = (size as u8, size.bytes());
                let (g, w) = (u8::from(high), 2 * k);
                let j = if high { 8 / k } else { 0 };
                let mut given = vec![g.to_string(), s.to_string()];
                given.extend(all.map(|r| seat(r).to_string()));
                given.extend([s, s + 1].map(|n| n.to_string()));
                given.extend([k, w, 16 / w, j].map(|n| n.to_string()));
                given.extend([a.clone(), b.clone()]);
                let mut last = String::new();
                if op == Double::Gather {
                    given.push(vector(d)?);
                    last = read.clone();
                }
                let first = widened(size, high, &left, &a);
                let first = if op == Double::Onto {
                    String::new()
                } else {
                    given.push(left);
                    format!("{{ {first} }}")
                };
                let second = widened(size, high, &right, &b);
                given.extend([right, next.clone()]);
                let given = given.iter().map(String::as_str).collect::<Vec<_>>();
                let name = match op {
                    Double::Sum => "add",
                    Double::Onto => "onto",
                    Double::Product => "mul",
                    Double::Gather => "add_mul",
                };
                format!("apply step_long_{name}{} {close} {{ simp [wbyte_def, pow2_num] }} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ arith }} {{ simp }} {{ intro; arith }} {read} {read} {first} {{ {second} }} {last}", quoted(&given))
            }
            Single::Narrow(turned, size, high, all @ [_, n, m]) => {
                let (a, b) = (vector(n)?, vector(m)?);
                let Node::Lane(_, _, [low, sum, _]) = self.flow.node(x) else {
                    return Err(OPEN.into());
                };
                let sum = if high { sum } else { low };
                let (sum, low) = (self.flow.show(sum, &plain), self.flow.show(low, &plain));
                let (s, k) = (size as u8, size.bytes());
                let mut given = vec![u8::from(turned).to_string(), "4".into(), s.to_string()];
                given.extend(all.map(|r| seat(r).to_string()));
                given.extend([s.to_string(), k.to_string(), (2 * k).to_string()]);
                given.extend([(8 / k).to_string(), sum]);
                let mut last = String::new();
                if high {
                    given.push(low);
                    last = read.clone();
                }
                given.push(next.clone());
                let given = given.iter().map(String::as_str).collect::<Vec<_>>();
                let none = b.starts_with("(lane_spread ") && b.ends_with(" 0 0 0)");
                let (t, sizes) = (s + 1, "{ simp [pow2_num] } { arith }");
                let half = 1u64 << (8 * k - 1);
                let ends = "{ simp [pow2_num] } { simp [pow2_num] }";
                let made = match (turned, none) {
                    (false, _) => format!("narrow_plain \"{t}\" {sizes} {read} {read} {{ assumption }}"),
                    (true, true) => format!("narrow_half \"{t}\" \"{}\" {sizes} {read} {read} {{ assumption }} {ends}", b.split(' ').nth(1).unwrap_or("0")),
                    _ => format!("narrow_rounded \"{t}\" \"{k}\" \"{}\" \"{a}\" \"{b}\" \"{half}\" {sizes} {read} {read} {{ assumption }} {ends}", 2 * k),
                };
                let name = if high { "high" } else { "low" };
                format!("apply step_narrow_{name}{} {close} {{ simp [wbyte_def, pow2_num] }} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ simp }} {{ simp }} {{ intro; apply {made} }} {last}", quoted(&given))
            }
            Single::Grow(size, high, shift, d, n) => {
                let (d, n, a) = (seat(d), seat(n), vector(n)?);
                let (s, k) = (size as u8, size.bytes());
                let w = 2 * k;
                let g = u8::from(high);
                let j = if high { 8 / k } else { 0 };
                let v = 8 * k + u64::from(shift);
                let (step, z, by) = if shift == 0 {
                    (
                        format!("step_grow \"{g}\" \"{s}\" \"{s}\""),
                        value.clone(),
                        String::new(),
                    )
                } else {
                    let Node::Lane(_, _, [z, ..]) = self.flow.node(x) else {
                        return Err(OPEN.into());
                    };
                    (
                        format!("step_grow_shift \"{g}\" \"{}\"", s + 1),
                        self.flow.show(z, &plain),
                        format!(" \"{shift}\""),
                    )
                };
                let own = widened(size, high, &z, &a);
                format!("apply {step} \"{k}\" \"{w}\" \"{}\" \"{v}\" \"{d}\" \"{n}\" \"{a}\" \"{j}\" \"{z}\"{by} \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ arith }} {{ simp [wsize_def] }} {{ diffs; arith }} {{ simp }} {{ intro; arith }} {{ {own} }} {read}", 16 / w)
            }
        };
        self.line(line);
        let d = op.written();
        if d < SLOT {
            let Single::Out(size, ..) = op else {
                return Err(OPEN.into());
            };
            self.lane_fits(at, &value, size);
            m.write(d, value);
        } else {
            m.write(d, format!("(vall {value})"));
        }
        Ok(())
    }

    pub(super) fn below(
        &mut self,
        m: &mut Simulation,
        (i, at): (usize, usize),
        plan: &[Term],
        text: &str,
        op: Vector,
    ) -> Result<(), String> {
        let &[whole, x] = plan else {
            return Err(OPEN.into());
        };
        let form = text.split(['(', ')', ' ']).filter(|x| !x.is_empty());
        let form = form.skip(2).collect::<Vec<_>>();
        let &[group, u, o, e, d, n, r] = form.as_slice() else {
            return Err(OPEN.into());
        };
        let name = match (group, op) {
            ("0", _) => format!("Wthree {u} {o} {e} {d} {n} {r}"),
            ("1", Vector::Three(Trio::And | Trio::Or | Trio::Xor | Trio::Pick, ..)) => {
                format!("Wlogic {u} {e} {d} {n} {r}")
            }
            ("6", _) => format!("Wshift {u} {o} {e} {d} {n}"),
            _ => return Err(OPEN.into()),
        };
        let made = self.flow.show(whole, &plain);
        let next = place(at + 4);
        self.line(format!(
            "apply step_low{} {{ assumption }} {{ apply wadd_small >> arith }} {{ apply below_{group} }} {{ intro",
            quoted(&[text, &name, d, &made, &next])
        ));
        let mut own = m.clone();
        own.made.insert(i, whole);
        self.below = true;
        let done = self.vector(&mut own, i, at, op);
        self.below = false;
        done?;
        self.line("assumption }");
        let Node::Lane(_, _, [low, ..]) = self.flow.node(x) else {
            return Err(OPEN.into());
        };
        let raw = format!("(lane_at 3 {made} 0 0)");
        let low = self.flow.show(low, &plain);
        if raw != low {
            self.line(format!("have below{at} \"{raw} = {low}\" {{ apply at_join_low; {{ assumption | apply lane_word | {{ unfold [WORD_def]; {TRY} }} | {TRY} }} }}\n  rewrite [below{at}]"));
        }
        m.write(
            op.written().ok_or(OPEN)?,
            format!("(vall {})", self.flow.show(x, &plain)),
        );
        Ok(())
    }

    fn quad_taken(
        &mut self,
        m: &Simulation,
        i: usize,
        x: Term,
        size: Size,
    ) -> Result<Access, String> {
        let Node::Load(_, region, index, _) = self.flow.node(x) else {
            return Err(OPEN.into());
        };
        let width = size.bytes();
        let first = self.window(i, x, "R", width)?;
        let (base, len) = (crate::arm::word(region.0), self.law.signature.room(region));
        let k = self.flow.show(index, &plain);
        let (held, mask) = (m.memory.clone(), self.mask());
        let value = self.flow.show(x, &plain);
        let turn =
            format!("have spot \"{first} + j = {base} + ({k} + j)\" {{ arith }}; rewrite [spot]; ");
        let turn = if k == "0" { String::new() } else { turn };
        self.line(format!("have ordinary{i} \"ordinary ({base}) ({len}) {held}\" {{ assumption | {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }} }}\n  have bytes{i} \"!j. j < {width} ==> {held} ({first} + j) < 256\" {{ intro; {turn}apply typed_at \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"));
        let plainly = format!("(load {width} {held} {first})");
        let kept = match plainly == value {
            true => "simp".to_string(),
            false => {
                let outside = self.law.signature.excludes(region);
                format!("apply live_packed_read \"{width}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }}", super::super::touched(&mask))
            }
        };
        self.line(format!(
            "have value{i} \"{plainly} = {value}\" {{ {kept} }}"
        ));
        Ok(Access {
            own: i,
            first,
            value,
            bytes: "assumption".into(),
            same: "assumption".into(),
        })
    }

    fn quad_given(&mut self, i: usize, x: Term, whole_size: Size) -> Result<Access, String> {
        let Node::Store(before, _, _, value, size) = self.flow.node(x) else {
            return Err(OPEN.into());
        };
        let (first, value) = match (size, self.flow.node(before)) {
            _ if size == whole_size => (x, value),
            (Size::Double, Node::Store(.., low, Size::Double)) => {
                let Node::Load(from, own, at, _) = self.flow.node(low) else {
                    return Err(OPEN.into());
                };
                let whole = Node::Load(from, own, at, Size::Quad);
                (before, *self.flow.ids.get(&whole).ok_or(OPEN)?)
            }
            _ => return Err(OPEN.into()),
        };
        let first = self.window(i, first, "W", whole_size.bytes())?;
        Ok(Access {
            own: i,
            first,
            value: self.flow.show(value, &plain),
            bytes: String::new(),
            same: String::new(),
        })
    }

    fn cut(&mut self, m: &mut Simulation, x: Term, one: &Access) -> Result<(), String> {
        let Node::Store(before, region, index, high, size) = self.flow.node(x) else {
            return Err(OPEN.into());
        };
        let (held, first, value) = (m.memory.clone(), &one.first, &one.value);
        if size == Size::Quad {
            m.memory = format!("(store 16 {held} {first} {value})");
            return Ok(());
        }
        let Node::Store(_, _, _, low, _) = self.flow.node(before) else {
            return Err(OPEN.into());
        };
        let (Node::Load(_, from, at, _), Node::Load(_, _, far, _)) =
            (self.flow.node(low), self.flow.node(high))
        else {
            return Err(OPEN.into());
        };
        let [low, high] = [low, high].map(|x| self.flow.show(x, &plain));
        let next = self.flow.place(region, index, &plain);
        let [start, end] = [at, far].map(|k| self.flow.place(from, k, &plain));
        let (base, len) = (crate::arm::word(from.0), self.law.signature.room(from));
        let k = self.flow.show(at, &plain);
        let seen = low.trim_start_matches("(load 8 ").to_string();
        let seen = seen
            .strip_suffix(&format!(" {start})"))
            .ok_or(OPEN)?
            .to_string();
        let turned = |sum: String, to: &str| match sum == to {
            true => "assumption".to_string(),
            false => {
                format!("have far \"{sum} = {to}\" {{ arith }}; unfold_at raw [far]; assumption")
            }
        };
        let whole = turned(format!("{} + 8", inner(&start)), inner(&end));
        let place = turned(format!("{} + 8", inner(first)), inner(&next));
        let least = format!("have room \"{k} + 8 <= {len}\" {TRY}; have raw \"load 8 {seen} ({base} + {k}) < 18446744073709551616\" {{ apply read_bound \"{base}\" \"{len}\" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}; {{ assumption | {{ unfold_at raw [add_zero]; unfold [WORD_def]; assumption }} | {{ unfold [WORD_def]; assumption }} }}");
        let stored = format!("(store 8 (store 8 {held} {first} {low}) {next} {high})");
        self.line(format!("have cut{} \"store 16 {held} {first} {value} = {stored}\" {{ have raw \"store 16 {held} {first} {value} = store 8 (store 8 {held} {first} {low}) ({} + 8) {high}\" {{ apply quad_store_halves {{ have raw \"{value} = {low} + WORD * load 8 {seen} ({} + 8)\" {{ apply quad_load_halves }}; {whole} }} {{ {least} }} }}; {place} }}", one.own, inner(first), inner(&start)));
        self.line(format!("rewrite [cut{}]", one.own));
        m.memory = stored;
        Ok(())
    }
}

fn inner(text: &str) -> &str {
    text.strip_prefix('(')
        .and_then(|t| t.strip_suffix(')'))
        .unwrap_or(text)
}
