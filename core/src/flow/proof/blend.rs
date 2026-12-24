use super::{mark, Gate, Insn, Place, Reg, Simulation, Writer, TRY};
use crate::arm::Mesh;
use std::fmt::Write;

const SIZE: &str = "18446744073709551616";

fn join(mesh: Mesh, x: &str, y: &str) -> String {
    match mesh {
        Mesh::Add => format!("({x} + {y})"),
        Mesh::Gate(Gate::And) => format!("(BAND {x} {y})"),
        Mesh::Gate(Gate::Or) => format!("(BOR {x} {y})"),
        Mesh::Gate(Gate::Xor) => format!("(BXOR {x} {y})"),
    }
}

fn names(mesh: Mesh) -> (&'static str, &'static str) {
    match mesh {
        Mesh::Add => ("blend_add", "blend_sum"),
        Mesh::Gate(Gate::And) => ("blend_band", "blend_and"),
        Mesh::Gate(Gate::Or) => ("blend_bor", "blend_or"),
        Mesh::Gate(Gate::Xor) => ("blend_bxor", "blend_xor"),
    }
}

impl Writer<'_> {
    pub(super) fn blend(
        &mut self,
        m: &Simulation,
        i: usize,
        op: Insn,
    ) -> Result<(Reg, String, String), String> {
        let Insn::Blend(mesh, d, n, r, right, by) = op else {
            return Err("expected a shifted operand".into());
        };
        let turned = *m.turns.get(&i).ok_or("missing shifted operand")?;
        self.turn(right, by);
        let (a, c, power) = (m.read(n), m.read(r), 1u64 << by);
        let (side, kind) = if right { ("right", 1) } else { ("left", 0) };
        let full = match right {
            true => format!("(DIV {c} {power})"),
            false => format!("(MOD ({c} * {power}) {SIZE})"),
        };
        let part = match right || turned.cut {
            true => full.clone(),
            false => format!("({c} * {power})"),
        };
        self.line(format!("have plain{i} \"MOD {a} WORD = {a}\" {{ apply within_word; {TRY} }}\n  have turn{i} \"ashift 1 {kind} (MOD {c} WORD) {by} = {full}\" {{ apply turn_{side}_{by}; {TRY} }}"));
        let mut from = format!("plain{i}");
        if part != full {
            self.line(format!("have part{i} \"{full} = {part}\" {{ apply arith_mod \"{part}\" \"{SIZE}\" \"0\" \"{part}\" >> {TRY} }}"));
            write!(from, ", part{i}").unwrap();
        }
        let sum = match turned.first {
            true => join(mesh, &part, &a),
            false => join(mesh, &a, &part),
        };
        let (step, rule) = names(mesh);
        let (rule, value) = match m.wraps.contains(&i) {
            true => ("blend_wide", format!("(MOD {sum} {SIZE})")),
            false => (rule, sum),
        };
        let turn = if turned.first { "_turned" } else { "" };
        let raw = |a: &str, c: &str| {
            let (a, c) = (format!("(MOD {a} WORD)"), format!("(MOD {c} WORD)"));
            join(mesh, &a, &format!("(ashift 1 {kind} {c} {by})"))
        };
        self.line(format!("have blend{i} \"MOD {} WORD = {value}\" {{ rewrite [turn{i}]; rewrite [{from}]; apply {rule}{turn} >> {TRY} }}", raw(&a, &c)));
        let (term, first, second) = (op.term(), format!("(r {n})"), format!("(r {r})"));
        let term = term.trim_start_matches("Ext ");
        self.line(format!("have mesh{i} \"!R W (r:num -> num) z c p (h:num -> num) nf vf. ago {term} R W r z c p h nf vf = Mach (UPDATE r {d} (MOD {} WORD)) z c (WADD p 4) h nf vf\" {{ intro; apply {step} >> arith }}", raw(&first, &second)));
        Ok((d, value, format!(", mesh{i}, blend{i}")))
    }

    fn turn(&mut self, right: bool, by: u8) {
        if !self.shifts.insert((right, by)) {
            return;
        }
        let power = 1u64 << by;
        let (side, kind, value) = match right {
            true => ("right", 1, format!("(DIV x {power})")),
            false => ("left", 0, format!("(MOD (x * {power}) {SIZE})")),
        };
        mark(&mut self.lemmas, Place::Common);
        writeln!(self.lemmas, "\ntheorem turn_{side}_{by}: !x. x < WORD ==> ashift 1 {kind} (MOD x WORD) {by} = {value}\nproof\n  intro\n  have small \"MOD x WORD = x\" {{ apply within_word; assumption }}\n  rewrite [small]; simp [ashift_def, alim_def, WORD_def, pow2_num]\nqed").unwrap();
        mark(&mut self.lemmas, Place::Back);
    }
}
