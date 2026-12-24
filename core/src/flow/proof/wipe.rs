use super::super::wipe;
use super::{answer, place, word, Data, Writer, TRY};
use crate::arm::Insn;
use std::fmt::Write as _;

pub(super) const RULES: &str = include_str!("../../../proof/wipe.thy");
pub(super) const CLEARED: &str = "primrec cleared: (!r z c p h nf vf k s n. cleared (Mach r z c p h nf vf) k s n <=> z /\\ c /\\ ~nf /\\ ~vf /\\ (!i. k <= i ==> i < 16 \\/ scratch i ==> r i = 0) /\\ (!x. byte_in (DIFF s n) n x ==> h x = 0));\n";

pub(super) struct Front {
    pub turns: u16,
    pub answers: usize,
    pub size: usize,
}

impl Front {
    pub fn list(&self, rest: &str) -> String {
        format!("wipe{} {} {rest}", self.answers, self.turns)
    }

    pub fn theorem(&self) -> String {
        let (k, n, at) = (self.answers, self.turns, place(self.size));
        format!("\ntheorem hushed: !f p. installed code_image f p ==> wiping{k} f p {n} /\\ installed tail0 f {at}\nproof intro; unfold_at h1 [code_image_def]; apply wipe_cut{k}; assumption qed\n\ntheorem located0: !f p. installed code_image f p ==> installed tail0 f {at}\nproof intro; note both hushed \"f\" \"p\"; cases both; assumption qed\n")
    }
}

impl Data {
    pub(super) fn front(&self) -> Option<Front> {
        let turns = self.entry.iter().find_map(|op| match op {
            Insn::Movz(2, n) => Some(*n),
            _ => None,
        });
        Some(Front {
            turns: turns?,
            answers: 2 - usize::from(self.entry.contains(&Insn::Movz(1, 0))),
            size: 4 * self.entry.len(),
        })
    }
}

impl Writer<'_> {
    pub(super) fn hush(&mut self, bound: u64, front: &Front) {
        let tag = self.private.expect("a stack proof has a tag");
        let given = self.accepted();
        let (lead, tables, opened) = (self.lead(), self.addresses(), self.unlocked());
        let (base, back) = (place(self.code.base), place(wipe::RETURN));
        let (n, count, turns) = (self.code.size, front.answers, front.turns);
        let area = format!("(byte_in (DIFF (r 31) {bound}) {bound})");
        let names = (0..count).map(answer).collect::<Vec<_>>();
        let mut clears = String::new();
        for b in &self.outer.signature.buffers {
            let (a, len) = (b.region.0, self.outer.signature.room(b.region));
            let ra = word(a);
            writeln!(clears, "  have clear{a} \"clear {area} ({ra}) ({len})\" {{ apply below_clear; assumption }}").unwrap();
        }
        let ends = self.ended("u", "q").join(" /\\ ");
        let shown = names.join(" ");
        let taken = names.iter().map(|v| format!("exists \"{v}\"; "));
        let taken = taken.collect::<String>();
        let after = format!("(veil {area} g m)");
        let same =
            (0..16).map(|r| format!("    have q{r} \"q {r} = r {r}\" {{ apply calm >> arith }}\n"));
        let same = same.collect::<String>();
        let every = (0..16)
            .map(|r| format!("q{r}"))
            .collect::<Vec<_>>()
            .join(", ");
        let (second, open) = match count {
            1 => ("", "expected_def, promises_def"),
            _ => (
                "      split { rewrite [second_def]; arith }\n",
                "expected_def",
            ),
        };
        let kept = (0..count).map(|k| format!("w {k} = u {k} ==> "));
        let kept = kept.collect::<String>();
        let finish = format!("(!i. {count} <= i ==> i < 16 \\/ scratch i ==> w i = 0) ==> {kept}(!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. {area} x ==> e x = 0) ==> (!x. ~{area} x ==> e x = m x)");
        let text = format!(
            r#"
theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> {given} R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  have allowed "{given} R W r h" {{ assumption }}
  unfold_at allowed [{opened}]
{clears}  have full "roomy {area} R W (r 31) {bound}"
  {{ unfold [roomy_def]; split {{ assumption }} {{ split {{ assumption }} {{ split {{ assumption }} {{ apply below_usable >> assumption }} }} }} }}
  have mild "tame {area} h" {{ apply below_tame; assumption }}
  have room "DIFF {bound} 16 = {rest}" {{ diffs; arith }}
  have parts "meets{tag} {lead}f {base}" {{ apply placed{tag} >> assumption }}
  unfold_last [meets{tag}_def]
  have starts "!q old. q 31 = DIFF (r 31) 16 ==> q 30 = {back} ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame {area} old ==> roomy {area} R W (q 31) (DIFF {bound} 16) ==> returns f R W (Mach q z c {base} (veil {area} old h) nf vf) (done{tag} {area} old q h)"
  {{ intro
    have calm "!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i" {{ assumption }}
{same}    have less "roomy {area} R W (q 31) {depth}" {{ apply roomy_less "{area}" "R" "W" "q 31" "DIFF {bound} 16" {{ assumption }} {{ arith }} }}
    have ready "need{tag} {area} old{tables} R W q h" {{ unfold [need{tag}_def]; rewrite [{every}]; conjs >> {TRY} }}
    apply parts >> assumption }}
  have ends "!q old x. q 31 = DIFF (r 31) 16 ==> q 30 = {back} ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame {area} old ==> done{tag} {area} old q h x ==> ?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 {back} (veil {area} a m) b3 b4 /\ still {area} (q 31) a old /\ (!i. 16 <= i ==> ~scratch i ==> u i = q i) /\ (!w e. {finish} ==> expected r h (Mach w T T (r 30) e F F))"
  {{ intro
    have calm "!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i" {{ assumption }}
{same}    have link "q 30 = {back}" {{ assumption }}
    have over "done{tag} {area} old q h x" {{ assumption }}
    unfold_at over [done{tag}_def]
    have down "?u x1 x2 x3 x4. x = Mach u x1 x2 (q 30) {after} x3 x4 /\ {ends}" {{ apply landed "x" "\u. {ends}" "{after}" "q 30"; assumption }}
    cases down
    have shape "x = Mach u x1 x2 (q 30) {after} x3 x4" {{ assumption }}
    have gave "give{tag} q h {shown} m" {{ assumption }}
    unfold_at gave [give{tag}_def, {every}]
    exists "u"; exists "x1"; exists "x2"; exists "m"; exists "x3"; exists "x4"; exists "g"
    split {{ rewrite [shape, link, reflexive] }}
    split {{ assumption }}
    split {{ assumption }}
    intro
    unfold [{open}]
    split
    {{ {taken}exists "e"
      split {{ rewrite [observed_def]; conjs >> {{ assumption | arith | simp }} }}
{second}      unfold [agreed_def]; exists "m"
      split {{ assumption }}
      conjs >> {{ assumption | arith | simp | {{ apply live_frame; assumption }} | {TRY} }} }}
    {{ rewrite [cleared_def]; conjs >> {{ assumption | simp }} }} }}
  apply wipe_join{count} "f" "R" "W" "p" "r" "z" "c" "h" "nf" "vf" "expected r h" "\q old. done{tag} {area} old q h" "{bound}" "{fewer}" "{turns}"
  {{ note both hushed "f" "p"; cases both; assumption }} {{ arith }} {{ arith }} {{ arith }} {{ assumption }} {{ assumption }} {{ assumption }}
  {{ assumption }} {{ assumption }}
qed"#,
            rest = bound - wipe::room(&self.outer.signature),
            depth = self.depth(),
            fewer = turns - 1,
        );
        let text = self.data.filled(&text);
        writeln!(self.out, "{text}").unwrap();
        self.image_holds();
    }
}
