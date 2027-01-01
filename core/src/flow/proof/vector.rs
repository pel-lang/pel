use super::{place, touched, Simulation, Writer, TRY};
use crate::arm::{Double, Insn, Reg, Single, Trio, Vector, SLOT};
use crate::contract::address;
use crate::flow::act::Act;
use crate::flow::solve::lane::{limited, masked};
use crate::flow::{plain, Node, Term};
use crate::model::Size;
use std::fmt::Write;

pub(super) fn drawn(op: Option<&Insn>) -> Option<Reg> {
    match op {
        Some(&Insn::Vector(Vector::Take(Size::Double, d, _, 0))) => Some(d),
        Some(op @ Insn::Plain(_)) => match op.scalar()? {
            crate::arm::scalar::Scalar::Single(Single::Out(Size::Double, d, _)) => Some(d),
            _ => None,
        },
        _ => None,
    }
}

pub(super) const RULES: &str = include_str!("../../../proof/vectors.thy");

pub(super) const OWN: &str = "vget_own, vget_below, vget_above, vget_upd, vget_hbelow, vget_habove";

impl Trio {
    fn act(self) -> Option<(&'static str, &'static str, &'static str)> {
        Some(match self {
            Self::Add => ("add", "0 16", "x + y"),
            Self::Sub => ("sub", "1 16", "x + DIFF (pow2 (8 * K)) y"),
            Self::Mul => ("mul", "0 19", "x * y"),
            Self::Equal => (
                "equal",
                "1 17",
                "if x = y then DIFF (pow2 (8 * K)) 1 else 0",
            ),
            Self::Min => ("min", "1 13", "if x < y then x else y"),
            Self::Max => ("max", "1 12", "if x < y then y else x"),
            Self::Above => ("above", "1 6", "if y < x then DIFF (pow2 (8 * K)) 1 else 0"),
            Self::Least => (
                "least",
                "1 7",
                "if y <= x then DIFF (pow2 (8 * K)) 1 else 0",
            ),
            _ => return None,
        })
    }
}

impl Writer<'_> {
    pub(super) fn derived_lane(&self, answer: &[Term]) -> Option<String> {
        let test = self.law.derived?;
        let crate::model::Value::Num(limit) = self.law.value(test.2) else {
            return None;
        };
        let &[x] = answer else {
            return None;
        };
        let Node::Lane(act @ (Act::At | Act::Sum), size, _) = self.flow.node(x) else {
            return None;
        };
        if !test.1.test(act.most(size), u128::from(limit)) {
            return None;
        }
        limited(self.flow, x)
    }

    pub(super) fn seat(&self, state: &str, x: Term, r: Reg) -> (String, String) {
        let value = self.flow.show(x, &plain);
        match self.flow.wide.contains(&x) {
            true => (
                format!("vget {state} {}", r - SLOT),
                format!("vall {value}"),
            ),
            false => (crate::arm::cell(state, r), value),
        }
    }

    pub(super) fn lookup(&self, m: &Simulation) -> String {
        let rules = m.rules();
        let plain = format!("rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}]");
        format!("{{ assumption | {{ {plain} >> {{ assumption | arith }} }} | {{ simp [UPDATE_def{rules}] >> arith }} }}")
    }

    pub(super) fn vector(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        op: Vector,
    ) -> Result<(), String> {
        let x = m.made.get(&i).copied();
        match (op, x) {
            (Vector::Read(d, n, off), Some(x)) => self.reached(m, i, at, x, (d, n, Err(off))),
            (Vector::Reach(d, n, r), Some(x)) => self.reached(m, i, at, x, (d, n, Ok(r))),
            (Vector::Write(d, n, off), Some(x)) => self.placed(m, i, at, x, (d, n, Err(off))),
            (Vector::Put(d, n, r), Some(x)) => self.placed(m, i, at, x, (d, n, Ok(r))),
            (Vector::Product(high, size, d, n, r), Some(x)) => self.single(
                m,
                at,
                x,
                &op.term(),
                Single::Long(Double::Product, size, high, [d, n, r]),
            ),
            (Vector::Three(op, size, d, n, r), Some(x)) => {
                self.three(m, at, x, (op, size), [d, n, r])
            }
            (Vector::Table(_, d, n, r), Some(x)) => self.spread_table(m, at, x, [d, n, r]),
            (Vector::By(_, d, n, r, i), Some(x)) => self.parted(m, at, x, [d, n, r], i),
            (Vector::Spread(size, d, n), Some(x)) => self.splat(m, at, x, size, [d, n]),
            (Vector::Left(size, d, n, k), Some(x)) => {
                self.shifted(m, at, x, (size, k, true), [d, n])
            }
            (Vector::Right(size, d, n, k), Some(x)) => {
                self.shifted(m, at, x, (size, k, false), [d, n])
            }
            (
                Vector::Largest(size, d, n)
                | Vector::AddAcross(size, d, n)
                | Vector::Sum(size, d, n),
                Some(x),
            ) => self.reduction(m, at, x, size, [d, n]),
            (Vector::Take(size, d, n, k), Some(x)) => self.taken(m, at, x, (size, k), [d, n]),
            (Vector::Three(Trio::Or, Size::Byte, d, n, r), None) if n == r => {
                self.doubled(m, at, d, n)
            }
            _ => Err(crate::VECTORS.into()),
        }
    }

    fn three(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        (op, size): (Trio, Size),
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(_, _, [a, b, _]) = self.flow.node(x) else {
            return Err("missing operation on vectors".into());
        };
        if let Trio::And | Trio::Or | Trio::Xor = op {
            return self.logic(m, at, x, (op, size), [d, n, r]);
        }
        if let Trio::Pick = op {
            return self.chosen(m, at, x, [d, n, r]);
        }
        if let Trio::Look = op {
            return self.table_read(m, at, x, [d, n, r]);
        }
        if op.tied() {
            return self.multiplied(m, at, x, size, [d, n, r]);
        }
        if let Trio::Even | Trio::Odd | Trio::ZipLow | Trio::ZipHigh = op {
            return self.mixed(m, at, x, (op, size), [d, n, r]);
        }
        let [a, b, value] = [a, b, x].map(|x| self.flow.show(x, &plain));
        let (s, k) = (size as u8, size.bytes());
        let (next, read) = (place(at + 4), self.lookup(m));
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        let close = "{ assumption } { apply wadd_small >> arith }";
        self.line(match (op, size) {
            (Trio::Equal, Size::Byte) if !self.below => format!("apply step_ceq \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{next}\" {close} {read} {read}"),
            (Trio::Above, Size::Byte) if !self.below => format!("apply step_hi \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{next}\" {close} {read} {read}"),
            (Trio::Min, Size::Byte) if !self.below => format!("apply step_min8 \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{next}\" {close} {read} {read}"),
            (Trio::Add, Size::Word) if !self.below => format!("apply step_add4 \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{next}\" {close} {read} {read}"),
            (Trio::Pairs, _) => format!("apply step_pairs \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{k}\" \"{}\" \"{}\" \"{a}\" \"{b}\" \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ simp }} {{ arith }} {read} {read}", 16 / k, 8 / k),
            (Trio::Ushl, _) => format!("apply step_ushl \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{k}\" \"{}\" \"{a}\" \"{b}\" \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {read} {read}", 16 / k),
            _ => {
                let (name, form, body) = op.act().ok_or(crate::VECTORS)?;
                let form = form.split(' ').map(|x| format!(" \"{x}\"")).collect::<String>();
                let body = body.replace('K', &k.to_string());
                format!("apply step_three{form} \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{k}\" \"{}\" \"\\x y. {body}\" \"{a}\" \"{b}\" \"{value}\" \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ intro; {{ simp [wthree_def, wmask_def, wless_def] | {{ cases \"y <= x\" >> {{ cases \"x < y\" >> {{ simp [wthree_def, wmask_def, wless_def] | arith }} }} }} }} }} {read} {read} {{ have size \"pow2 {s} = {k}\" {{ simp [pow2_num] }}; unfold [lane_{name}_def]; rewrite [size] }}", 16 / k)
            }
        });
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn spread_table(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let (tables, index) = self.flow.lookups.get(&x).ok_or(crate::VECTORS)?;
        let [index, value] = [*index, x].map(|x| self.flow.show(x, &plain));
        let read = self.lookup(m);
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        let (mut names, mut seats, mut sums) = (String::new(), String::new(), String::new());
        for (j, &table) in tables.iter().enumerate() {
            write!(names, " \"{}\"", self.flow.show(table, &plain)).unwrap();
            if j > 0 {
                write!(seats, " \"{}\"", n + j as u16).unwrap();
                sums.push_str(" { arith }");
            }
        }
        let reads = format!(" {read}").repeat(tables.len() + 1);
        self.line(format!("apply step_table_{} \"{t}\" \"{n}\" \"{r}\"{seats}{names} \"{index}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }}{sums}{reads}", tables.len(), place(at + 4)));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn table_read(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(_, _, [a, b, _]) = self.flow.node(x) else {
            return Err("missing operation on vectors".into());
        };
        let [a, b, value] = [a, b, x].map(|x| self.flow.show(x, &plain));
        let read = self.lookup(m);
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        self.line(format!("apply step_look \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }} {read} {read}", place(at + 4)));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn mixed(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        (op, size): (Trio, Size),
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(_, _, [a, b, _]) = self.flow.node(x) else {
            return Err("missing operation on vectors".into());
        };
        let [a, b, value] = [a, b, x].map(|x| self.flow.show(x, &plain));
        let (s, k, read) = (size as u8, size.bytes(), self.lookup(m));
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        let (name, form, j) = match op {
            Trio::Even => ("even", 1, 0),
            Trio::Odd => ("odd", 5, 1),
            Trio::ZipLow => ("ziplow", 3, 0),
            _ => ("ziphigh", 7, 8 / k),
        };
        let step = match op {
            Trio::Even | Trio::Odd => "step_mix",
            _ => "step_zip",
        };
        self.line(format!("apply {step} \"{form}\" \"{j}\" \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{k}\" \"{}\" \"{}\" \"{a}\" \"{b}\" \"{value}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ intro; apply mix_{name}_{s} }} {{ intro; arith }} {{ intro; diffs; arith }} {read} {read} {{ have size \"pow2 {s} = {k}\" {{ simp [pow2_num] }}; have half \"DIV 8 {k} = {}\" {{ simp }}; unfold [lane_{name}_def]; rewrite [size, half]; {{ rewrite [reflexive] | simp }} }}", 16 / k, 8 / k, place(at + 4), 8 / k));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn multiplied(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        size: Size,
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(act, _, [a, b, _]) = self.flow.node(x) else {
            return Err("missing operation on vectors".into());
        };
        let product = |x: Term| match self.flow.node(x) {
            Node::Lane(Act::Mul, own, [a, b, _]) if own == size => Some([a, b]),
            _ => None,
        };
        let (name, own, [a, b]) = match (act, product(a), product(b)) {
            (Act::Add, _, Some(all)) => ("add_mul", a, all),
            (Act::Add, Some(all), _) => ("mul_add", b, all),
            (Act::Sub, _, Some(all)) => ("sub_mul", a, all),
            _ => return Err(crate::VECTORS.into()),
        };
        let [own, a, b, value] = [own, a, b, x].map(|x| self.flow.show(x, &plain));
        let (s, k, read) = (size as u8, size.bytes(), self.lookup(m));
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        self.line(format!("apply step_{name} \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{k}\" \"{}\" \"{a}\" \"{b}\" \"{own}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {read} {read} {read}", 16 / k, place(at + 4)));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn parted(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
        lane: u8,
    ) -> Result<(), String> {
        let product = |x: Term| match self.flow.node(x) {
            Node::Lane(Act::Mul, Size::Word, [a, b, _]) => Some((x, [a, b])),
            _ => None,
        };
        let parts = match self.flow.node(x) {
            Node::Lane(Act::Mul, ..) => product(x).map(|all| ("mul", None, all)),
            Node::Lane(act, Size::Word, [a, b, _]) => match (act, product(a), product(b)) {
                (Act::Add, _, Some(all)) => Some(("add", Some(a), all)),
                (Act::Add, Some(all), _) => Some(("plus", Some(b), all)),
                (Act::Sub, _, Some(all)) => Some(("sub", Some(a), all)),
                _ => None,
            },
            _ => None,
        };
        let (name, own, (whole, [a, b])) = parts.ok_or(crate::VECTORS)?;
        let single = |x: Term| match self.flow.node(x) {
            Node::Lane(Act::Spread, Size::Word, [x, ..]) => match self.flow.node(x) {
                Node::Lane(Act::At, Size::Word, [from, i, _]) => {
                    (self.flow.number(i) == Some(u64::from(lane))).then_some(from)
                }
                _ => None,
            },
            _ => None,
        };
        let (a, from, turned) = match (single(a), single(b)) {
            (_, Some(from)) => (a, from, false),
            (Some(from), _) => (b, from, true),
            _ => return Err(crate::VECTORS.into()),
        };
        let show = |x: Term| self.flow.show(x, &plain);
        let own = own.map(|x| format!(" \"{}\"", show(x)));
        let tie = if own.is_some() {
            self.lookup(m)
        } else {
            String::new()
        };
        let own = own.unwrap_or_default();
        let [a, from, value, whole] = [a, from, x, whole].map(show);
        let read = self.lookup(m);
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        let last = match turned {
            true => {
                let spread = format!("(lane_spread 2 (lane_at 2 {from} {lane} 0) 0 0)");
                format!("have turn \"lane_mul 2 {a} {spread} 0 = {whole}\" {{ apply mul_other }}; rewrite [turn]")
            }
            false => "rewrite [reflexive]".into(),
        };
        self.line(format!("apply step_part_{name} \"{}\" \"{}\" \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{from}\"{own} \"{lane}\" \"{value}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }} {{ arith }} {read} {read} {tie} {{ {last} }}", lane & 1, lane >> 1, place(at + 4)));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    pub(super) fn joins(&self, m: &Simulation, i: usize, op: Vector) -> bool {
        let made = m.made.get(&i).map(|&x| self.flow.node(x));
        matches!(op, Vector::Spread(..) | Vector::Three(Trio::Xor, ..))
            && matches!(made, Some(Node::Lane(Act::Join, ..)))
    }

    pub(super) fn joined(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        first: Vector,
        second: Option<&Insn>,
    ) -> Result<(), String> {
        let x = m.made[&i];
        let Node::Lane(Act::Join, size, [a, b, _]) = self.flow.node(x) else {
            return Err("missing halves of a vector".into());
        };
        let own = [a, b].map(|x| self.flow.show(x, &plain));
        let value = self.flow.show(x, &plain);
        let (s, read) = (size as u8, self.lookup(m));
        let next = |j: usize| place(at + 4 * j);
        let step = "{ apply wadd_small >> arith }";
        let d = first.written().ok_or(crate::VECTORS)?;
        let t = d - SLOT;
        if let (Vector::Spread(_, _, n), Some(&Insn::Stash(_, r))) = (first, second) {
            self.line(format!("apply step_join \"{s}\" \"{t}\" \"{n}\" \"{r}\" \"{}\" \"{}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {step} {step} {{ arith }} {read} {read} {{ arith }}", own[0], own[1], next(1), next(2)));
        } else if let Some(&Insn::Vector(Vector::Set(_, n))) = second {
            self.line(format!("apply step_join_one \"{s}\" \"{t}\" \"{n}\" \"{}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {step} {step} {{ arith }} {read} {{ arith }}", own[0], next(1), next(2)));
        } else {
            return Err(crate::VECTORS.into());
        }
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    pub(super) fn totalled(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        size: Size,
        [t, n, d]: [Reg; 3],
    ) -> Result<(), String> {
        let x = m.made[&i];
        let Node::Lane(act @ (Act::Sum | Act::SumSigned), _, [v, ..]) = self.flow.node(x) else {
            return Err("missing sum of a vector".into());
        };
        let v = self.flow.show(v, &plain);
        let (s, k, read) = (size as u8, size.bytes(), self.lookup(m));
        if act == Act::SumSigned {
            self.line(format!("apply step_signed \"{}\" \"{d}\" \"{}\" \"{v}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {{ apply wadd_small >> arith }} {{ apply wadd_small >> arith }} {read} {{ arith }}", t - SLOT, n - SLOT, place(at + 4), place(at + 8)));
            m.write(t, format!("(dget u {})", t - SLOT));
            m.write(d, self.flow.show(x, &plain));
            return Ok(());
        }
        let limit = 1u128 << (16 * k);
        let step = "{ apply wadd_small >> arith }";
        self.line(format!("apply step_total \"{s}\" \"{k}\" \"{limit}\" \"{}\" \"{d}\" \"{}\" \"{v}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {step} {step} {{ simp [pow2_num] }} {{ simp [pow2_num] }} {{ arith }} {read} {{ note near sum_most_{s} \"{v}\"; arith }} {{ unfold [WORD_def]; arith }} {{ arith }}", t - SLOT, n - SLOT, place(at + 4), place(at + 8)));
        m.write(t, format!("(dget u {})", t - SLOT));
        m.write(d, self.flow.show(x, &plain));
        Ok(())
    }

    fn reduction(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        size: Size,
        [d, n]: [Reg; 2],
    ) -> Result<(), String> {
        let Node::Lane(Act::Join, Size::Double, [low, ..]) = self.flow.node(x) else {
            return Err(crate::VECTORS.into());
        };
        let (v, step, limit) = match self.flow.node(low) {
            Node::Lane(Act::Largest, _, [v, ..]) => (v, "step_largest", None),
            Node::Lane(Act::Sum, _, [v, ..]) => {
                (v, "step_widen_sum", Some(1u128 << (16 * size.bytes())))
            }
            Node::Mod(sum, _) => {
                let Node::Lane(Act::Sum, _, [v, ..]) = self.flow.node(sum) else {
                    return Err(crate::VECTORS.into());
                };
                (v, "step_add_across", Some(size.limit()))
            }
            _ => return Err(crate::VECTORS.into()),
        };
        let (limit, proof) = match limit {
            Some(cap) => (format!(" \"{cap}\""), " { simp [pow2_num] }"),
            None => (String::new(), ""),
        };
        let [a, value] = [v, x].map(|x| self.flow.show(x, &plain));
        let (s, k, read, next) = (size as u8, size.bytes(), self.lookup(m), place(at + 4));
        let [t, n] = [d, n].map(|r| r - SLOT);
        self.line(format!("apply {step} \"{s}\" \"{k}\"{limit} \"{t}\" \"{n}\" \"{a}\" \"{next}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [pow2_num] }}{proof} {{ arith }} {read}"));
        if matches!(self.flow.node(low), Node::Lane(Act::Sum, ..)) {
            let bound = limited(self.flow, low).ok_or(crate::VECTORS)?;
            self.line(format!("{{ {bound} }}"));
        }
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn shifted(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        (size, by, left): (Size, u8, bool),
        [d, n]: [Reg; 2],
    ) -> Result<(), String> {
        let Node::Lane(_, _, [a, ..]) = self.flow.node(x) else {
            return Err("missing shift of a vector".into());
        };
        let [a, value] = [a, x].map(|x| self.flow.show(x, &plain));
        let (s, k, next, read) = (size as u8, size.bytes(), place(at + 4), self.lookup(m));
        let bits = 8 * k;
        let by = u64::from(by);
        let [t, n] = [d, n].map(|r| r - SLOT);
        let close = "{ assumption } { apply wadd_small >> arith }";
        let (name, word) = match left {
            true => ("left", bits + by),
            false => ("right", 2 * bits - by),
        };
        self.line(match (left, size) {
            (true, Size::Word) if !self.below => format!("apply step_shift4 \"{t}\" \"{n}\" \"{by}\" \"{a}\" \"{next}\" {close} {read}"),
            _ => format!("apply step_{name} \"{s}\" \"{k}\" \"{}\" \"{by}\" \"{word}\" \"{t}\" \"{n}\" \"{a}\" \"{next}\" {close} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ simp [wsize_def] }} {{ diffs; arith }} {read}", 16 / k),
        });
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn taken(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        (size, i): (Size, u8),
        [d, n]: [Reg; 2],
    ) -> Result<(), String> {
        let value = self.flow.show(x, &plain);
        let (v, reduced) = match self.flow.node(x) {
            Node::Lane(Act::At, _, [v, ..]) => (self.flow.show(v, &plain), None),
            Node::Mod(_, cap)
                if i == 0 && self.flow.number(cap).map(u128::from) == Some(size.limit()) =>
            {
                (
                    format!("(lane_join 3 {value} 0 0)"),
                    Some("apply mod_under; arith".into()),
                )
            }
            Node::Lane(Act::Sum, from, _) if i == 0 && Act::Sum.most(from) < size.limit() => {
                let bound = limited(self.flow, x).ok_or(crate::VECTORS)?;
                (format!("(lane_join 3 {value} 0 0)"), Some(bound))
            }
            _ => return Err("missing lane of a vector".into()),
        };
        let (s, k, next, read) = (size as u8, size.bytes(), place(at + 4), self.lookup(m));
        let step = "{ apply wadd_small >> arith }";
        let t = n - SLOT;
        self.line(match (size, i) {
            (Size::Byte, 0) => format!("apply step_take_byte \"{d}\" \"{t}\" \"{v}\" \"{next}\" {{ assumption }} {step} {read}"),
            (Size::Double, 0) => format!("apply step_take_low \"{d}\" \"{t}\" \"{v}\" \"{next}\" {{ assumption }} {step} {read} {{ arith }}"),
            (Size::Double, _) => format!("apply step_take_high \"{d}\" \"{t}\" \"{v}\" \"{next}\" {{ assumption }} {step} {read}"),
            _ => format!("apply step_take \"{s}\" \"{k}\" \"{i}\" \"{}\" \"{d}\" \"{t}\" \"{v}\" \"{next}\" {{ assumption }} {step} {{ arith }} {{ simp [pow2_num] }} {{ simp [wunit_def] }} {{ arith }} {{ arith }} {{ arith }} {read}", (2 * i + 1) << s),
        });
        if let Some(bound) = reduced {
            let cap = size.limit();
            self.line(format!("have residue{at} \"{value} < {cap}\" {{ {bound} }}\n  have first{at} \"lane_at {s} {v} 0 0 = {value}\" {{ apply join_first \"{s}\" \"{k}\" \"{cap}\" >> {{ assumption | simp [pow2_num] | arith }} }}\n  rewrite [first{at}]"));
        } else if !self.code.flat.is_empty() {
            self.lane_fits(at, &value, size);
        }
        m.write(d, value);
        Ok(())
    }

    fn doubled(&mut self, m: &mut Simulation, at: usize, d: Reg, n: Reg) -> Result<(), String> {
        let value = m.read(n);
        let own = value
            .strip_prefix("(vall ")
            .and_then(|v| v.strip_suffix(')'));
        let own = own.ok_or(crate::VECTORS)?.to_string();
        let read = self.lookup(m);
        let [t, n] = [d, n].map(|r| r - SLOT);
        self.line(format!("apply step_copy \"{t}\" \"{n}\" \"{own}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {read}", place(at + 4)));
        m.write(d, format!("(vall {own})"));
        Ok(())
    }

    fn chosen(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(Act::Select, size, all) = self.flow.node(x) else {
            return Err("missing choice between vectors".into());
        };
        let [mask, a, b] = all.map(|x| self.flow.show(x, &plain));
        let (value, read) = (self.flow.show(x, &plain), self.lookup(m));
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        self.line(format!("apply step_select \"{}\" \"{t}\" \"{n}\" \"{r}\" \"{mask}\" \"{a}\" \"{b}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {read} {read} {read}", size as u8, place(at + 4)));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn logic(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        (op, _): (Trio, Size),
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let Node::Lane(_, size, [a, b, _]) = self.flow.node(x) else {
            return Err("missing operation on vectors".into());
        };
        let name = match op {
            Trio::And => "and",
            Trio::Or => "or",
            _ => "xor",
        };
        let rule = match (self.below, op) {
            (true, Trio::And) => "land",
            (true, Trio::Xor) => "lxor",
            _ => name,
        };
        let [a, b, value] = [a, b, x].map(|x| self.flow.show(x, &plain));
        let held = [n, r].map(|r| m.read(r));
        let turned = a != b && held == [format!("(vall {b})"), format!("(vall {a})")];
        let (a, b) = if turned { (b, a) } else { (a, b) };
        let (s, k, read) = (size as u8, size.bytes(), self.lookup(m));
        let [t, n, r] = [d, n, r].map(|r| r - SLOT);
        self.line(format!("apply step_{rule} \"{s}\" \"{k}\" \"{}\" \"{t}\" \"{n}\" \"{r}\" \"{a}\" \"{b}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {read} {read}", 16 / k, place(at + 4)));
        if turned {
            self.line(format!("have turn{at} \"lane_{name} {s} {a} {b} 0 = {}\" {{ apply lane_{name}_turn }}; rewrite [turn{at}]", &value[1..value.len() - 1]));
        }
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn splat(
        &mut self,
        m: &mut Simulation,
        at: usize,
        x: Term,
        size: Size,
        [d, n]: [Reg; 2],
    ) -> Result<(), String> {
        let Node::Lane(_, _, [a, ..]) = self.flow.node(x) else {
            return Err("missing splat".into());
        };
        let [a, value] = [a, x].map(|x| self.flow.show(x, &plain));
        let (s, k, read) = (size as u8, size.bytes(), self.lookup(m));
        let held = m.read(n);
        let cut = !self.code.flat.is_empty() && held != a;
        let first = if cut { &held } else { &a };
        self.line(format!("apply step_dup \"{k}\" \"{}\" \"{n}\" \"{s}\" \"{first}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }} {{ simp [wunit_def, pow2_num] }} {read} {{ assumption | arith | {{ unfold [WORD_def]; arith }} | {TRY} }}", d - SLOT, place(at + 4)));
        if cut {
            let whole = format!("lane_spread {s} {held} 0 0 = lane_spread {s} {a} 0 0");
            let limit = size.limit();
            self.line(format!("have low{at} \"{whole}\" {{ have cut \"MOD {held} {limit} = {a}\" {{ assumption | arith | simp }}; have raw \"lane_spread {s} {held} 0 0 = lane_spread {s} (MOD {held} {limit}) 0 0\" {{ apply spread_low \"{s}\" \"{k}\" \"{}\" {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ simp [pow2_num] }} }}; unfold_at raw [cut]; assumption }}; rewrite [low{at}]", 16 / k));
        }
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    pub(super) fn counted(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        [t, n, d]: [Reg; 3],
    ) -> Result<usize, String> {
        let x = m.made[&i];
        let Node::Lane(act, size, [mask, ..]) = self.flow.node(x) else {
            return Err("missing count of lanes".into());
        };
        let (s, k) = (size as u8, size.bytes());
        let v = self.flow.show(mask, &plain);
        let whole = masked(self.flow, mask).ok_or(crate::VECTORS)?;
        let next = |j: usize| place(at + 4 * j);
        let step = "{ apply wadd_small >> arith }";
        let read = self.lookup(m);
        self.line(format!("apply step_bits \"{s}\" \"{k}\" \"{}\" \"{}\" \"{d}\" \"{}\" \"{v}\" \"{}\" \"{}\" {{ assumption }} {{ {{ left; assumption }} | {{ right; assumption }} }} {step} {step} {read} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ {whole} }} {{ arith }}", 16 / k, t - SLOT, n - SLOT, next(1), next(2)));
        m.write(t, format!("(dget u {})", t - SLOT));
        self.line(format!(
            "have packed{at} \"lane_bits {s} {v} 0 0 < WORD\" {{ apply packed_predicate_word }}"
        ));
        m.write(d, format!("(lane_bits {s} {v} 0 0)"));
        match act {
            Act::First => self.placed_first(m, x, at + 8, [d, d]).map(|()| i + 5),
            _ => Ok(i + 2),
        }
    }

    pub(super) fn placed_first(
        &mut self,
        m: &mut Simulation,
        x: Term,
        at: usize,
        [d, n]: [Reg; 2],
    ) -> Result<(), String> {
        let Node::Lane(Act::First, size, [mask, ..]) = self.flow.node(x) else {
            return Err("missing first lane".into());
        };
        let (s, k) = (size as u8, size.bytes());
        let v = self.flow.show(mask, &plain);
        let whole = masked(self.flow, mask).ok_or(crate::VECTORS)?;
        let next = |j: usize| place(at + 4 * j);
        let step = "{ apply wadd_small >> arith }";
        let read = self.lookup(m);
        let left = 2 + s;
        self.field(left, 63);
        self.line(format!("apply step_first \"{s}\" \"{k}\" \"{}\" \"{left}\" \"{d}\" \"{n}\" \"{v}\" \"{}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {{ assumption }} {step} {step} {step} {{ arith }} {{ arith }} {read} {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ {whole} }} {{ intro; have e \"4 * {k} = {}\" {{ arith }}; rewrite [e]; apply field_{left}_63; assumption }}", 16 / k, next(1), next(2), next(3), 4 * k));
        m.write(d, self.flow.show(x, &plain));
        Ok(())
    }
    pub(super) fn along(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        [d, n, r]: [Reg; 3],
        by: u8,
    ) -> Result<(), String> {
        let x = *m.made.get(&i).ok_or("missing address")?;
        let value = self.flow.show(x, &plain);
        let read = self.lookup(m);
        let (from, step) = (m.read(n), m.read(r));
        let power = 1u64 << by;
        let (rule, scale) = match by {
            0 => (format!("step_sum \"{d}\" \"{n}\" \"{r}\""), ""),
            _ => (
                format!("step_along \"{d}\" \"{n}\" \"{r}\" \"{by}\" \"{power}\""),
                " { arith } { arith } { arith } { simp [pow2_num] }",
            ),
        };
        self.line(format!("apply {rule} \"{from}\" \"{step}\" \"{value}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }}{scale} {read} {read} {{ arith }} {{ {} }}", place(at + 4), self.inside(x)?));
        m.write(d, value);
        Ok(())
    }

    fn inside(&self, x: Term) -> Result<String, String> {
        let Node::Add(base, index) = self.flow.node(x) else {
            return Err("missing address".into());
        };
        let Node::Arg(j) = self.flow.node(base) else {
            return Err("missing base of an address".into());
        };
        let region = crate::model::Region(j);
        let len = self.law.signature.room(region);
        let rbase = crate::arm::word(j);
        let index = self.flow.show(index, &plain);
        Ok(format!("have end \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}; have near \"{index} <= {len}\" {TRY}; arith"))
    }

    pub(super) fn window(
        &mut self,
        i: usize,
        x: Term,
        right: &str,
        width: u64,
    ) -> Result<String, String> {
        let (region, index) = match self.flow.node(x) {
            Node::Load(_, region, index, _) | Node::Store(_, region, index, ..) => (region, index),
            _ => return Err("missing vector in memory".into()),
        };
        let (base, len) = (region.0, self.law.signature.room(region));
        let rbase = crate::arm::word(base);
        let k = self.flow.show(index, &plain);
        let first = address(base, &k);
        let zero = match k == "0" {
            true => format!("; unfold_at allow{i} [add_zero]"),
            false => String::new(),
        };
        self.line(format!("have fits{i} \"{k} + {width} <= {len}\" {TRY}\n  have end{i} \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}\n  have edge{i} \"{first} + {width} <= WORD\" {{ arith }}\n  have allow{i} \"permits {right} ({rbase} + {k}) {width}\" {{ apply access_window \"{right}\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}{zero}\n  have every{i} \"!j. j < {width} ==> {right} ({first} + j)\" {{ have ok \"permits {right} {first} {width}\" {{ assumption }}; unfold_at ok [permits_def]; assumption }}"));
        Ok(first)
    }

    fn moved(
        &self,
        m: &Simulation,
        load: bool,
        step: Result<Reg, u16>,
        [d, n]: [Reg; 2],
        rest: [&str; 3],
    ) -> String {
        let read = self.lookup(m);
        let (rule, last, side) = match (step, load) {
            (Err(off), true) => ("step_read", off / 16, " { arith }"),
            (Err(off), false) => ("step_write", off / 16, " { arith }"),
            (Ok(r), true) => ("step_reach", r, ""),
            (Ok(r), false) => ("step_put", r, " { arith } { arith }"),
        };
        let words = [d - SLOT, n, last].map(|x| x.to_string());
        let held = [Some(n), step.ok()].into_iter().flatten();
        let held = held.map(|r| m.read(r)).collect::<Vec<_>>();
        let reads = format!(" {read}").repeat(held.len());
        let all = words.into_iter().chain(held);
        let all = all.chain(rest.map(str::to_string));
        let all = all.map(|x| format!(" \"{x}\"")).collect::<String>();
        format!("apply {rule}{all} {{ assumption }} {{ apply wadd_small >> arith }}{side}{reads} {{ arith }} {{ assumption }} {{ assumption }}")
    }

    fn reached(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        x: Term,
        (d, n, step): (Reg, Reg, Result<Reg, u16>),
    ) -> Result<(), String> {
        let Node::Load(_, region, index, _) = self.flow.node(x) else {
            return Err("missing read of a vector".into());
        };
        let first = self.window(i, x, "R", 16)?;
        let (base, len) = (region.0, self.law.signature.room(region));
        let rbase = crate::arm::word(base);
        let k = self.flow.show(index, &plain);
        let (memory, mask) = (m.memory.clone(), self.mask());
        let value = self.flow.show(x, &plain);
        let turn = match k == "0" {
            true => String::new(),
            false => format!(
                "have spot \"{first} + j = {rbase} + ({k} + j)\" {{ arith }}; rewrite [spot]; "
            ),
        };
        self.line(format!("have ordinary{i} \"ordinary ({rbase}) ({len}) {memory}\" {{ assumption | {{ apply live_span \"{mask}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }} }}\n  have bytes{i} \"!j. j < 16 ==> {memory} ({first} + j) < 256\" {{ intro; {turn}apply typed_at \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"));
        let plainly = format!("(load 16 {memory} {first})");
        let kept = match plainly == value {
            true => "simp".to_string(),
            false => {
                let outside = self.law.signature.excludes(region);
                format!("apply live_packed_read \"16\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }}", touched(&mask))
            }
        };
        self.line(format!(
            "have value{i} \"{plainly} = {value}\" {{ {kept} }}"
        ));
        let (mut bytes, mut same) = ("assumption".to_string(), "assumption".to_string());
        if self.tall {
            let rule = self.unveil(m, i, base, &len, &k, Size::Quad, None);
            let deep = m.deep.clone();
            bytes = format!("intro; have clean \"veil H {deep} {memory} ({first} + j) = {memory} ({first} + j)\" {{ apply veil_out; apply clear_at \"H\" \"{first}\" \"16\" >> assumption }}; rewrite [clean]; apply bytes{i}; assumption");
            same = format!("rewrite [{}, value{i}]", rule.trim_start_matches(", "));
        }
        let step = self.moved(m, true, step, [d, n], [&first, &value, &place(at + 4)]);
        self.line(format!("{step} {{ {bytes} }} {{ {same} }}"));
        m.write(d, format!("(vall {value})"));
        Ok(())
    }

    fn placed(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        x: Term,
        (d, n, step): (Reg, Reg, Result<Reg, u16>),
    ) -> Result<(), String> {
        let Node::Store(_, region, index, value, _) = self.flow.node(x) else {
            return Err("missing write of a vector".into());
        };
        let first = self.window(i, x, "W", 16)?;
        let (base, len) = (region.0, self.law.signature.room(region));
        let value = self.flow.show(value, &plain);
        let mut rule = String::new();
        if self.tall {
            let k = self.flow.show(index, &plain);
            rule = self.unveil(m, i, base, &len, &k, Size::Quad, Some(value.clone()));
        }
        let read = self.lookup(m);
        let step = self.moved(m, false, step, [d, n], [&first, &value, &place(at + 4)]);
        self.line(format!("{step} {read}"));
        if !rule.is_empty() {
            self.line(format!("rewrite [{}]", rule.trim_start_matches(", ")));
        }
        m.memory = format!("(store 16 {} {first} {value})", m.memory);
        Ok(())
    }
}
