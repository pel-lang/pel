mod array;
mod batches;
mod blend;
mod call;
pub(super) mod calm;
pub(super) mod compact;
pub(super) mod crew;
pub mod events;
mod fields;
mod foreign;
mod frame;
mod glide;
mod inherit;
pub(super) mod library;
mod local;
mod manner;
mod pattern;
mod position;
pub mod process;
mod reduction;
mod rooms;
mod span;
mod sparse;
mod split;
mod system;
mod turn;
mod vector;
mod wipe;

use manner::Manner;
pub use split::File;
use split::{mark, Place};

use super::alone::{Lean, Reach};
use super::behavior;
use super::cache::{self, Question};
use super::data::Data;
use super::emit::{Chain, Choice, Code, Joined, Segment, Table};
use super::rounds::{Board, Left};
use super::signed::up;
use super::solve::{touched, Known, Solver, TRY};
use super::spec::{Proved, Reasoning, FORMAL};
use super::{
    plain, Claim, End, Fact, Flow, Goal, Item, Names, Node, Part, Slot, Term, Unit, CLOSE,
};
use crate::arm::{
    cell, input, mask, state_index, word, Gate, Insn, Lanes, Reg, FRAME, FUEL, HIGH, SLOT, TOP,
};
use crate::contract::address;
use crate::heap;
use crate::model::{Declaration, Reason, Region, Size};
use crate::module::rename;
use crate::parse::place::excerpt;
use crate::parse::Function;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

const ADDRESSES: &str = include_str!("../../proof/addresses.thy");
const DIGITS: &str = include_str!("../../proof/digits.thy");
const FOREIGN: &str = include_str!("../../proof/foreign.thy");
const BATCHES: &str = concat!(include_str!("../../proof/batches.thy"), "\n");
const NUMBERS: usize = 1_000_000;

const CROWD: usize = 32;

const EVEN: &str =
    "{ assumption | simp | { apply seated_at >> { assumption | arith | { intro; arith } } } }";

pub(crate) const SPILL: &str =
    "put_apply, setv_low, dget_upd, dget_dput, dget_below, dget_above, calm_low, calm_high";

const UPPER: &str = "hput_put, hget_upd, hget_hput, dget_hput, hget_below, hget_above, hget_hbelow, hget_habove, hcalm_low, hcalm_high";

fn same(a: &str, b: &str, r: Reg) -> String {
    format!("{} = {}", cell(a, r), cell(b, r))
}

const BITS: &str = r#"
theorem shift_right: !x y. x < WORD ==> y < 64 ==> MOD (atwo 1 9 (MOD x WORD) (MOD y WORD)) WORD = DIV x (pow2 y)
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  have low "MOD y WORD = y" { apply within_word; unfold [WORD_def]; arith }
  have six "MOD y 64 = y" { apply arith_mod "y" "64" "0" "y" >> arith }
  rewrite [small, low]; simp [atwo_def, ashift_def, abits_def, six]
  apply within_word
  have pos "0 < pow2 y" { apply pow2_pos }
  note d div_mod "x" "pow2 y"
  have le "DIV x (pow2 y) <= x" { apply div_le; assumption }
  arith
qed
theorem word_quotient: !a b. 0 < b ==> WDIV a b = DIV a b
proof intro; unfold [WDIV_def]; apply take_no { arith } { rewrite [reflexive] } qed
theorem mod_under: !a b. 0 < b ==> MOD a b < b
proof intro; note parts div_mod "a" "b"; arith qed
theorem quotient_bounds: !a b. 0 < b ==> DIV a b <= a /\ b * DIV a b <= a /\ a < b * DIV a b + b
proof intro; note d div_mod "a" "b"; conjs { apply div_le; assumption } { arith } { arith } qed
theorem or_step: !x y. x < 2 ==> y < 2 ==> x <= or_bit x y /\ or_bit x y <= x + y
proof
  intro; unfold [or_bit_def]
  have cx "x = 0 \/ x = 1" { arith }
  have cy "y = 0 \/ y = 1" { arith }
  cases cx { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } } { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } }
qed
theorem xor_step: !x y. x < 2 ==> y < 2 ==> xor_bit x y <= x + y
proof
  intro; unfold [xor_bit_def]
  have cx "x = 0 \/ x = 1" { arith }
  have cy "y = 0 \/ y = 1" { arith }
  cases cx { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } } { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } }
qed
theorem or_wide: !n a b. a < pow2 n ==> a <= bitw or_bit n a b /\ bitw or_bit n a b <= a + b
proof
  apply num_induct
  { intro; rewrite [bitw_def]; unfold_at h1 [pow2_zero]; conjs >> arith }
  { intro; rewrite [bitw_def]; have two "0 < 2" { arith }
    note da div_mod "a" "2"
    note db div_mod "b" "2"
    have ma "MOD a 2 < 2" { arith }; have mb "MOD b 2 < 2" { arith }
    note s or_step "MOD a 2" "MOD b 2"
    have rest "DIV a 2 <= bitw or_bit n (DIV a 2) (DIV b 2) /\ bitw or_bit n (DIV a 2) (DIV b 2) <= DIV a 2 + DIV b 2"
    { apply h1; unfold_at h2 [pow2_suc]; arith }
    conjs { arith } { arith } }
qed
theorem or_bounds: !a b. a < WORD ==> a <= BOR a b /\ BOR a b <= a + b
proof intro; unfold [BOR_def]; apply or_wide; rewrite [pow2_64]; unfold_at h1 [WORD_def]; assumption qed
theorem xor_wide: !n a b. bitw xor_bit n a b <= a + b
proof
  apply num_induct
  { intro; rewrite [bitw_def]; arith }
  { intro; rewrite [bitw_def]; have two "0 < 2" { arith }
    note da div_mod "a" "2"
    note db div_mod "b" "2"
    have ma "MOD a 2 < 2" { arith }; have mb "MOD b 2 < 2" { arith }
    note s xor_step "MOD a 2" "MOD b 2"
    note rest h1 "DIV a 2" "DIV b 2"
    arith }
qed
theorem xor_bounds: !a b. BXOR a b <= a + b
proof intro; unfold [BXOR_def]; apply xor_wide qed
theorem shift_left: !x y. x < WORD ==> y < 64 ==> MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = MOD (x * pow2 y) 18446744073709551616
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  have low "MOD y WORD = y" { apply within_word; unfold [WORD_def]; arith }
  have six "MOD y 64 = y" { apply arith_mod "y" "64" "0" "y" >> arith }
  rewrite [small, low]; simp [atwo_def, ashift_def, abits_def, six, alim_def]
  have inner "MOD (MOD (x * pow2 y) WORD) WORD = MOD (x * pow2 y) WORD" { apply within_word; unfold [WORD_def]; arith }
  rewrite [inner]; rewrite [WORD_def]
qed
theorem shift_right_spared: !x y. x < WORD ==> MOD (atwo 1 9 (MOD x WORD) (MOD y WORD)) WORD = DIV x (pow2 (MOD y 64))
proof
  intro
  have low "MOD (MOD y WORD) 64 = MOD (MOD (MOD y 64) WORD) 64" { unfold [WORD_def]; arith }
  have same "!z. atwo 1 9 z (MOD y WORD) = atwo 1 9 z (MOD (MOD y 64) WORD)" { intro; simp [atwo_def, abits_def, low] }
  rewrite [same]; apply shift_right >> { assumption | arith }
qed
theorem shift_left_spared: !x y. x < WORD ==> MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = MOD (x * pow2 (MOD y 64)) 18446744073709551616
proof
  intro
  have low "MOD (MOD y WORD) 64 = MOD (MOD (MOD y 64) WORD) 64" { unfold [WORD_def]; arith }
  have same "!z. atwo 1 8 z (MOD y WORD) = atwo 1 8 z (MOD (MOD y 64) WORD)" { intro; simp [atwo_def, abits_def, low] }
  rewrite [same]; apply shift_left >> { assumption | arith }
qed
theorem length_most: !n x. alen n x <= n
proof
  apply num_induct
  { intro; rewrite [alen_def]; arith }
  { intro; rewrite [alen_def]
    note rest h1 "DIV x 2"
    cases "x = 0"
    { have none "(if x = 0 then 0 else 1 + alen n (DIV x 2)) = 0" { apply take_yes >> { assumption | simp } }
      rewrite [none]; arith }
    { have some "(if x = 0 then 0 else 1 + alen n (DIV x 2)) = 1 + alen n (DIV x 2)" { apply take_no >> { assumption | simp } }
      rewrite [some]; arith } }
qed
theorem zeros_bounds: !x. aone 1 4 x <= 64
proof
  intro; simp [aone_def, aclz_def, abits_def]
  note most length_most "64" "x"
  have whole "64 = alen 64 x + DIFF 64 (alen 64 x)" { apply diff_spec; assumption }
  arith
qed
theorem trailing_some: !x. x < 18446744073709551616 ==> 0 < x ==>
  aone 1 4 (MOD (aone 1 0 x) 18446744073709551616) <= 63
proof
  intro
  cases "64 <= aone 1 4 (MOD (aone 1 0 x) 18446744073709551616)"
  { have none "MOD x 18446744073709551616 = 0"
    { apply trailing_rest "x" "18446744073709551616" "64" { simp [pow2_num] } { arith } { assumption } { assumption } }
    have full "MOD x 18446744073709551616 = x"
    { apply arith_mod "x" "18446744073709551616" "0" "x" >> arith }
    arith }
  { arith }
qed
theorem length_some: !n x. 0 < x ==> alen (SUC n) x = 1 + alen n (DIV x 2)
proof intro; rewrite [alen_def]; apply take_no { intro; arith } { rewrite [reflexive] } qed
theorem zeros_some: !x. 0 < x ==> aone 1 4 x <= 63
proof
  intro; simp [aone_def, aclz_def, abits_def]
  have next "SUC 63 = 64" { simp }
  have some "alen (SUC 63) x = 1 + alen 63 (DIV x 2)"
  { apply length_some; assumption }
  unfold_at some [next]
  note most length_most "64" "x"
  have whole "64 = alen 64 x + DIFF 64 (alen 64 x)" { apply diff_spec; assumption }
  arith
qed
theorem length_none: !n. alen n 0 = 0
proof
  apply num_induct
  { rewrite [alen_def]; simp }
  { intro; rewrite [alen_def]; simp }
qed
theorem power_step: !a. pow2 (a + 1) = pow2 a * 2
proof intro; have e "a + 1 = SUC a" { arith }; rewrite [e, pow2_suc]; arith qed
theorem power_next: !a. pow2 (1 + a) = 2 * pow2 a
proof intro; have e "1 + a = SUC a" { arith }; rewrite [e, pow2_suc] qed
theorem length_cover: !n x. x < pow2 n ==> 0 < x ==> x < pow2 (alen n x) /\ pow2 (alen n x) <= 2 * x
proof
  apply num_induct
  { intro; have one "pow2 0 = 1" { simp }; unfold_at h1 [one]; arith }
  { intro
    have some "alen (SUC n) x = 1 + alen n (DIV x 2)" { apply length_some; assumption }
    have two "0 < 2" { arith }
    note parts div_mod "x" "2"
    have twice "pow2 (SUC n) = 2 * pow2 n" { simp }
    note next power_next "alen n (DIV x 2)"
    rewrite [some, next]
    cases "DIV x 2 = 0"
    { have none "alen n (DIV x 2) = 0" { rewrite [h4]; apply length_none }
      have one "pow2 (alen n (DIV x 2)) = 1" { rewrite [none]; simp }
      rewrite [one]; split >> arith }
    { have half "DIV x 2 < pow2 n" { arith }
      have more "0 < DIV x 2" { arith }
      have rest "DIV x 2 < pow2 (alen n (DIV x 2)) /\ pow2 (alen n (DIV x 2)) <= 2 * DIV x 2" { apply h1 >> assumption }
      split >> arith } }
qed
theorem power_sum: !a b. pow2 (a + b) = pow2 a * pow2 b
proof
  apply num_induct
  { intro; simp; arith }
  { intro; have e "SUC n + b = SUC (n + b)" { arith }; rewrite [e, pow2_suc, h1]; simp [arith_mult_assoc] }
qed
theorem cover_scale: !x p q. x < p ==> p <= 2 * x ==> 0 < q ==> x * q < p * q /\ p * q <= 2 * (x * q)
proof
  intro; note step arith_le_mul "q" "p" "2 * x"
  have over "q * p <= q * (2 * x)" { apply step; assumption }
  split >> close
qed
theorem zeros_cover: !x. x < 18446744073709551616 ==> 0 < x ==> x * pow2 (aone 1 4 x) < 18446744073709551616 /\ 9223372036854775808 <= x * pow2 (aone 1 4 x)
proof
  intro; simp [aone_def, aclz_def, abits_def]
  have size "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  have cover "x < pow2 (alen 64 x) /\ pow2 (alen 64 x) <= 2 * x" { apply length_cover { rewrite [size]; assumption } { assumption } }
  note most length_most "64" "x"
  have whole "64 = alen 64 x + DIFF 64 (alen 64 x)" { apply diff_spec; assumption }
  have both "pow2 (alen 64 x + DIFF 64 (alen 64 x)) = pow2 (alen 64 x) * pow2 (DIFF 64 (alen 64 x))" { apply power_sum }
  have full "pow2 (alen 64 x) * pow2 (DIFF 64 (alen 64 x)) = 18446744073709551616" { have same "pow2 (alen 64 x + DIFF 64 (alen 64 x)) = pow2 64" { apply pow2_same; arith }; arith }
  note some pow2_pos "DIFF 64 (alen 64 x)"
  note sides cover_scale "x" "pow2 (alen 64 x)" "pow2 (DIFF 64 (alen 64 x))"
  have ready "x * pow2 (DIFF 64 (alen 64 x)) < pow2 (alen 64 x) * pow2 (DIFF 64 (alen 64 x)) /\ pow2 (alen 64 x) * pow2 (DIFF 64 (alen 64 x)) <= 2 * (x * pow2 (DIFF 64 (alen 64 x)))" { apply sides >> { assumption | arith } }
  split >> arith
qed
theorem zeros_width: !x. x < 18446744073709551616 ==> 0 < x ==> ?n. n + 1 + aone 1 4 x = 64 /\ x < pow2 (n + 1) /\ pow2 (n + 1) <= 2 * x
proof
  intro; simp [aone_def, aclz_def, abits_def]
  have size "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  have cover "x < pow2 (alen 64 x) /\ pow2 (alen 64 x) <= 2 * x" { apply length_cover { rewrite [size]; assumption } { assumption } }
  note most length_most "64" "x"
  have whole "64 = alen 64 x + DIFF 64 (alen 64 x)" { apply diff_spec; assumption }
  have next "SUC 63 = 64" { simp }
  have some "alen (SUC 63) x = 1 + alen 63 (DIV x 2)" { apply length_some; assumption }
  unfold_at some [next]
  have same "alen 63 (DIV x 2) + 1 = alen 64 x" { arith }
  exists "alen 63 (DIV x 2)"
  rewrite [same]; split >> { assumption | arith }
qed
theorem zeros_exact: !x k n. x < 18446744073709551616 ==> pow2 k <= x ==> x < 2 * pow2 k ==> k + 1 + n = 64 ==> aone 1 4 x = n
proof
  intro
  note some pow2_pos "k"
  have w "?m. m + 1 + aone 1 4 x = 64 /\ x < pow2 (m + 1) /\ pow2 (m + 1) <= 2 * x" { apply zeros_width >> { assumption | arith } }
  cases w
  note next power_step "m"
  note other power_step "k"
  cases "m < k"
  { have less "pow2 (m + 1) <= pow2 k" { apply pow2_mono; arith }; arith }
  { cases "k < m"
    { have more "pow2 (k + 1) <= pow2 m" { apply pow2_mono; arith }; arith }
    { have same "m = k" { arith }; arith } }
qed
theorem zeros_63: !x. x < 18446744073709551616 ==> 0 < x ==> pow2 (DIFF 63 (aone 1 4 x)) <= x /\ x < pow2 (DIFF 63 (aone 1 4 x)) * 2
proof
  intro; have w "?n. n + 1 + aone 1 4 x = 64 /\ x < pow2 (n + 1) /\ pow2 (n + 1) <= 2 * x" { apply zeros_width >> assumption }
  cases w; have e "DIFF 63 (aone 1 4 x) = n" { diffs; arith }; note next power_step "n"; rewrite [e]; split >> arith
qed
theorem zeros_64: !x. x < 18446744073709551616 ==> 0 < x ==> pow2 (DIFF 64 (aone 1 4 x)) <= x * 2 /\ x < pow2 (DIFF 64 (aone 1 4 x))
proof
  intro; have w "?n. n + 1 + aone 1 4 x = 64 /\ x < pow2 (n + 1) /\ pow2 (n + 1) <= 2 * x" { apply zeros_width >> assumption }
  cases w; have e "DIFF 64 (aone 1 4 x) = n + 1" { diffs; arith }; note next power_step "n"; rewrite [e]; split >> arith
qed
theorem zeros_65: !x. x < 18446744073709551616 ==> 0 < x ==> pow2 (DIFF 65 (aone 1 4 x)) <= x * 4 /\ x * 2 < pow2 (DIFF 65 (aone 1 4 x))
proof
  intro; have w "?n. n + 1 + aone 1 4 x = 64 /\ x < pow2 (n + 1) /\ pow2 (n + 1) <= 2 * x" { apply zeros_width >> assumption }
  cases w; have e "DIFF 65 (aone 1 4 x) = n + 1 + 1" { diffs; arith }; note next power_step "n + 1"; rewrite [e]; split >> arith
qed
theorem zeros_step: !x. x < WORD ==> MOD (aone 1 4 (MOD x WORD)) WORD = aone 1 4 x
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  rewrite [small]; apply within_word
  note most zeros_bounds "x"
  unfold [WORD_def]; arith
qed
theorem mirror_step: !x. x < WORD ==> MOD (aone 1 0 (MOD x WORD)) WORD = MOD (aone 1 0 x) 18446744073709551616
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  rewrite [small]; rewrite [WORD_def]
qed
theorem power_pair: !c z. z <= c ==> pow2 (DIFF c z) * pow2 z = pow2 c
proof
  intro
  have whole "c = z + DIFF c z" { apply diff_spec; assumption }
  have both "pow2 (DIFF c z + z) = pow2 (DIFF c z) * pow2 z" { apply power_sum }
  have same "pow2 (DIFF c z + z) = pow2 c" { apply pow2_same; arith }
  arith
qed
theorem mul_same: !a b c. a = b ==> a * c = b * c
proof intro; rewrite [h1] qed
theorem ones_shift: !c k a. k <= c ==> a + 1 = pow2 c ==> DIV a (pow2 k) = DIFF (pow2 (DIFF c k)) 1
proof
  intro
  note pair power_pair "c" "k"
  have both "pow2 (DIFF c k) * pow2 k = pow2 c" { apply pair; assumption }
  note low pow2_pos "k"
  note high pow2_pos "DIFF c k"
  have one "pow2 (DIFF c k) = DIFF (pow2 (DIFF c k)) 1 + 1" { diffs; arith }
  have less "pow2 k = DIFF (pow2 k) 1 + 1" { diffs; arith }
  have parts "(DIFF (pow2 (DIFF c k)) 1 + 1) * pow2 k = DIFF (pow2 (DIFF c k)) 1 * pow2 k + pow2 k" { note add mult_add "DIFF (pow2 (DIFF c k)) 1" "1" "pow2 k"; arith }
  have same "(DIFF (pow2 (DIFF c k)) 1 + 1) * pow2 k = pow2 (DIFF c k) * pow2 k" { apply mul_same; arith }
  apply arith_div "a" "pow2 k" "DIFF (pow2 (DIFF c k)) 1" "DIFF (pow2 k) 1" >> arith
qed
theorem ones_kept: !c k a. k <= c ==> a + 1 = pow2 c ==> DIV a (pow2 (DIFF c k)) = DIFF (pow2 k) 1
proof
  intro
  note gone ones_shift "c" "DIFF c k" "a"
  have back "DIFF c (DIFF c k) = k" { diffs; arith }
  unfold_at gone [back]
  apply h3 >> { diffs; arith }
qed
theorem power_bounds: !b. b <= 63 ==> pow2 b <= 9223372036854775808
proof intro; note m pow2_mono "b" "63"; have top "pow2 63 = 9223372036854775808" { simp [pow2_num] }; arith qed
theorem shift_one: !x y. x = 1 ==> x < WORD ==> y < 64 ==> MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = pow2 y
proof
  intro
  have whole "MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = MOD (x * pow2 y) 18446744073709551616" { apply shift_left >> assumption }
  have high "pow2 y <= 9223372036854775808" { apply power_bounds; arith }
  have one "x = 1" { assumption }
  have single "1 * pow2 y = pow2 y" { arith }
  rewrite [whole]; rewrite [one, single]
  apply arith_mod "pow2 y" "18446744073709551616" "0" "pow2 y" >> arith
qed
theorem shift_one_spared: !x y. x = 1 ==> x < WORD ==> MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = pow2 (MOD y 64)
proof
  intro
  have low "MOD (MOD y WORD) 64 = MOD (MOD (MOD y 64) WORD) 64" { unfold [WORD_def]; arith }
  have same "!z. atwo 1 8 z (MOD y WORD) = atwo 1 8 z (MOD (MOD y 64) WORD)" { intro; simp [atwo_def, abits_def, low] }
  rewrite [same]; apply shift_one >> { assumption | arith }
qed
"#;

const WORDS: &str = r#"
theorem not_word: !d n. d < 31 ==> n < 31 ==> !R W (r:num -> num) z c p (h:num -> num) nf vf.
  ago (LogR 1 1 1 0 d 31 n 0) R W r z c p h nf vf = Mach (UPDATE r d (DIFF 18446744073709551615 (MOD (r n) WORD))) z c (WADD p 4) h nf vf
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have single "!x. x * 1 = x" { intro; arith }
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  have low "MOD (r n) 18446744073709551616 < 18446744073709551616" { arith }
  have fits "DIFF 18446744073709551615 (MOD (r n) 18446744073709551616) < WORD" { rewrite [WORD_def]; diffs; arith }
  have none "BOR 0 (DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)) = DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)" { apply or_nothing; assumption }
  have whole "MOD (DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)) 18446744073709551616 = DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)" { unfold_at fits [WORD_def]; apply arith_mod "DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)" "18446744073709551616" "0" "DIFF 18446744073709551615 (MOD (r n) 18446744073709551616)" >> arith }
  simp [ago_def, alogic_def, alog_def, ashift_def, anot_def, aget_def, aput_def, alim_def, WORD_def, pow2_num, single, twice, dn, nn, none, whole]
qed
theorem swap_grow: !k x a. arev k 256 x a < pow2 (8 * k) * (a + 1)
proof
  apply num_induct
  { intro; simp [arev_def, pow2_num]; arith }
  { intro; rewrite [arev_def]
    note rest h1 "DIV x 256" "a * 256 + MOD x 256"
    have low "a * 256 + MOD x 256 + 1 <= 256 * (a + 1)" { arith }
    have more "pow2 (8 * n) * (a * 256 + MOD x 256 + 1) <= pow2 (8 * n) * (256 * (a + 1))" { apply arith_le_mul; assumption }
    have step "8 * SUC n = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (8 * n))))))))" { arith }
    have power "pow2 (8 * SUC n) = pow2 (8 * n) * 256" { rewrite [step, pow2_suc]; arith }
    have turn "(pow2 (8 * n) * 256) * (a + 1) = pow2 (8 * n) * (256 * (a + 1))" { note m arith_mult_assoc "pow2 (8 * n)" "256" "a + 1"; rewrite [m] }
    rewrite [power, turn]; arith }
qed
theorem swap_bounds: !x. aone 1 3 x <= 18446744073709551615
proof
  intro; note m swap_grow "8" "x" "0"
  have same "aone 1 3 x = arev 8 256 x 0" { simp [aone_def, abits_def] }
  have power "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  unfold_at m [power]; rewrite [same]; arith
qed
theorem swap_peel: !k n x a. n = SUC k ==> arev n 256 x a = arev k 256 (DIV x 256) (a * 256 + MOD x 256)
proof intro; rewrite [h1, arev_def] qed
theorem swap_spread: !x. aone 1 3 x = (((((((0 * 256 + MOD x 256) * 256 + MOD (DIV x 256) 256) * 256 + MOD (DIV (DIV x 256) 256) 256) * 256 + MOD (DIV (DIV (DIV x 256) 256) 256) 256) * 256 + MOD (DIV (DIV (DIV (DIV x 256) 256) 256) 256) 256) * 256 + MOD (DIV (DIV (DIV (DIV (DIV x 256) 256) 256) 256) 256) 256) * 256 + MOD (DIV (DIV (DIV (DIV (DIV (DIV x 256) 256) 256) 256) 256) 256) 256) * 256 + MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV x 256) 256) 256) 256) 256) 256) 256) 256
proof
  intro
  have same "aone 1 3 x = arev 8 256 x 0" { simp [aone_def, abits_def] }
  have s8 "!x a. arev 8 256 x a = arev 7 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s7 "!x a. arev 7 256 x a = arev 6 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s6 "!x a. arev 6 256 x a = arev 5 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s5 "!x a. arev 5 256 x a = arev 4 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s4 "!x a. arev 4 256 x a = arev 3 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s3 "!x a. arev 3 256 x a = arev 2 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s2 "!x a. arev 2 256 x a = arev 1 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s1 "!x a. arev 1 256 x a = arev 0 256 (DIV x 256) (a * 256 + MOD x 256)" { intro; apply swap_peel; simp }
  have s0 "!x a. arev 0 256 x a = a" { intro; rewrite [arev_def] }
  rewrite [same, s8, s7, s6, s5, s4, s3, s2, s1, s0]
qed
theorem swap_step: !x. x < WORD ==> MOD (aone 1 3 (MOD x WORD)) WORD = aone 1 3 x
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  rewrite [small]; apply within_word
  note most swap_bounds "x"
  unfold [WORD_def]; arith
qed
theorem minus_bounds: !a b. WSUB a b <= 18446744073709551615
proof intro; note m difference_below "a" "b"; unfold_at m [WORD_def]; arith qed
theorem minus_plain: !a b. b <= a ==> a <= 18446744073709551615 ==> WSUB a b = DIFF a b
proof intro; apply checked_sub { assumption } { unfold [WORD_def]; arith } qed
theorem minus_round: !a b. a < b ==> b <= 18446744073709551615 ==> WSUB a b + b = a + 18446744073709551615 + 1
proof
  intro; unfold [WSUB_def, WORD_def]
  have whole "MOD (a + DIFF 18446744073709551616 b) 18446744073709551616 = a + DIFF 18446744073709551616 b"
  { apply arith_mod "a + DIFF 18446744073709551616 b" "18446744073709551616" "0" "a + DIFF 18446744073709551616 b" >> { arith | { diffs; arith } } }
  rewrite [whole]; diffs; arith
qed
theorem minus_reverse: !a b. a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  WSUB 0 (WSUB a b) = WSUB b a
proof
  intro
  by_cases "a = b"
  { have ab "WSUB a b = DIFF a b" { apply minus_plain >> arith }
    have ba "WSUB b a = DIFF b a" { apply minus_plain >> arith }
    have zero "WSUB 0 (WSUB a b) = DIFF 0 (WSUB a b)" { apply minus_plain >> { diffs; arith } }
    diffs; arith }
  { have sum "WSUB a b + WSUB b a = 18446744073709551616"
    { by_cases "a < b"
      { have first "WSUB a b + b = a + 18446744073709551615 + 1" { apply minus_round >> arith }
        have second "WSUB b a = DIFF b a" { apply minus_plain >> arith }
        diffs; arith }
      { have first "WSUB b a + a = b + 18446744073709551615 + 1" { apply minus_round >> arith }
        have second "WSUB a b = DIFF a b" { apply minus_plain >> arith }
        diffs; arith } }
    note left minus_bounds "a" "b"
    note right minus_bounds "b" "a"
    have back "WSUB 0 (WSUB a b) + WSUB a b = 0 + 18446744073709551615 + 1" { apply minus_round >> arith }
    arith }
qed
theorem minus_short: !m a b. m = 256 \/ m = 65536 \/ m = 4294967296 ==> a < b ==> b < m ==> MOD (WSUB a b) m + b = a + m
proof
  intro; unfold [WSUB_def, WORD_def]
  cases h1 >> { rewrite [h1]; unfold_at h3 [h1]; diffs; arith }
qed
theorem minus_level: !m a b. m = 256 \/ m = 65536 \/ m = 4294967296 ==> b <= a ==> a < m ==> MOD (WSUB a b) m + b = a
proof
  intro; unfold [WSUB_def, WORD_def]
  cases h1 >> { rewrite [h1]; unfold_at h3 [h1]; diffs; arith }
qed
theorem carry_over: !n m d k a b x v q s f R W r z c p h nf vf P.
  f p = Ext (AddR 1 0 1 0 31 n m 0) ==> f q = Ext (Csel 1 0 1 d k k 3) ==> WADD p 4 = q ==> WADD q 4 = s ==>
  n < 31 ==> m < 31 ==> d < 31 ==> r n = a ==> r m = b ==> (if k = 31 then 0 else r k) = x ==>
  a < WORD ==> b < WORD ==> x + DIV (a + b) 18446744073709551616 = v ==> v < WORD ==>
  (!y t g o. returns f R W (Mach (UPDATE r d v) y t s h g o) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have mn "~(m = 31)" { arith }
  unfold_at h11 [WORD_def]; unfold_at h12 [WORD_def]; unfold_at h14 [WORD_def]
  have small "!w. w < 18446744073709551616 ==> MOD w 18446744073709551616 = w" { intro; apply arith_mod "w" "18446744073709551616" "0" "w" >> arith }
  have own "MOD a 18446744073709551616 = a" { apply small; assumption }
  have other "MOD b 18446744073709551616 = b" { apply small; assumption }
  have one "r n = a" { assumption }
  have two "r m = b" { assumption }
  have base "(if k = 31 then 0 else r k) = x" { assumption }
  have near "WADD p 4 = q" { assumption }
  have far "WADD q 4 = s" { assumption }
  have low "x <= v" { arith }
  have start "MOD x 18446744073709551616 = x" { apply small; arith }
  have done "MOD v 18446744073709551616 = v" { apply small; assumption }
  have zero "b * 1 = b" { arith }
  have plain "a + b + 0 = a + b" { arith }
  apply enter "Ext (AddR 1 0 1 0 31 n m 0)" { assumption }
  simp [go_def, ago_def, aadd_def, asum_def, ashift_def, aget_def, aput_def, alim_def, WORD_def, nn, mn, one, two, own, other, near, pow2_num, zero, plain]
  apply enter "Ext (Csel 1 0 1 d k k 3)" { assumption }
  cases "18446744073709551616 <= a + b"
  { have over "18446744073709551616 <= a + b" { assumption }
    have full "DIV (a + b) 18446744073709551616 = 1" { arith }
    have next "x + 1 = v" { arith }
    simp [go_def, ago_def, acs_def, aget_def, aput_def, alim_def, aholds_def, WORD_def, dn, base, far, start, over, next, done]; assumption }
  { have under "~(18446744073709551616 <= a + b)" { assumption }
    have none "DIV (a + b) 18446744073709551616 = 0" { arith }
    have next "x = v" { arith }
    simp [go_def, ago_def, acs_def, aget_def, aput_def, alim_def, aholds_def, WORD_def, dn, base, far, start, under, next, done]; assumption }
qed
"#;

const PRODUCTS: &str = r#"
theorem scaled_product_below: !x y d. 0 < x ==> y < d ==> DIV (x * y) d < x
proof
  intro
  have one "x * 1 = x" { arith }
  have step "x * (y + 1) <= x * d" { apply arith_le_mul; arith }
  have expanded "x * (y + 1) = x * y + x" { rewrite [arith_mult_add, one] }
  have positive "0 < d" { arith }
  have parts "x * y = d * DIV (x * y) d + MOD (x * y) d /\ MOD (x * y) d < d" { apply div_mod; assumption }
  have turn "x * d = d * x" { apply arith_mult_comm }
  cases "DIV (x * y) d < x"
  { assumption }
  { have more "d * x <= d * DIV (x * y) d" { apply arith_le_mul; arith }; arith }
qed

theorem high_left_strict: !x y. 0 < x ==> y < WORD ==> DIV (DIV (x * y) 4294967296) 4294967296 < x
proof
  intro; rewrite [high_halves]; apply scaled_product_below >> assumption
qed

theorem high_right_strict: !x y. 0 < y ==> x < WORD ==> DIV (DIV (x * y) 4294967296) 4294967296 < y
proof
  intro
  have turn "x * y = y * x" { apply arith_mult_comm }
  rewrite [turn]; apply high_left_strict >> assumption
qed
"#;

const GAP: &str = r#"
define gap a b = if b <= a then DIFF a b else 0;
theorem gap_less: !a b c d. b < a ==> c + b < a + d ==> gap c d < gap a b
proof
  intro; unfold [gap_def]
  have low "b <= a" { arith }
  have top "(if b <= a then DIFF a b else 0) = DIFF a b" { apply take_yes >> { assumption | simp } }
  rewrite [top]
  have whole "a = b + DIFF a b" { apply diff_spec; assumption }
  cases "d <= c"
  { have less "(if d <= c then DIFF c d else 0) = DIFF c d" { apply take_yes >> { assumption | simp } }
    rewrite [less]
    have part "c = d + DIFF c d" { apply diff_spec; assumption }
    arith }
  { have none "(if d <= c then DIFF c d else 0) = 0" { apply take_no >> { assumption | simp } }
    rewrite [none]; arith }
qed
"#;

fn lowest(a: &str, r: u8, last: u8) -> String {
    match last + 1 == r {
        true => a.to_string(),
        false => format!("(MOD {a} {})", 1u64 << (last + 1)),
    }
}

fn field_value(a: &str, r: u8, last: u8) -> String {
    if last == 63 {
        format!("(DIV {a} {})", 1u64 << r)
    } else if r == 0 {
        format!("(MOD {a} {})", 1u64 << (last + 1))
    } else if r <= last {
        format!("(MOD (DIV {a} {}) {})", 1u64 << r, 1u64 << (last + 1 - r))
    } else {
        let low = lowest(a, r, last);
        format!("(MOD ({low} * {}) 18446744073709551616)", 1u64 << (64 - r))
    }
}

fn nested(inner: &[Vec<super::Path>]) -> String {
    let mut out = String::new();
    for paths in inner {
        for (i, path) in paths.iter().enumerate() {
            let turn = if i + 1 == paths.len() { "" } else { "left; " };
            let skip = "right; ".repeat(i);
            write!(out, " | {{ {skip}{turn}conjs >> {} }}", nested(&path.inner)).unwrap();
        }
    }
    match out.is_empty() {
        true => TRY.into(),
        false => format!("{{ {TRY}{out} }}"),
    }
}

pub(super) fn answer(k: usize) -> String {
    match k {
        0 => "v".into(),
        k => format!("also{}", state_index(k)),
    }
}

pub(super) struct Outcome {
    pub(super) formals: String,
    pub(super) expected: String,
    pub(super) laws: String,
    meaning: String,
    settle: String,
}

pub(super) fn outcome(before: &mut String, count: usize, promise: &str) -> Outcome {
    if count <= 1 {
        return Outcome {
            formals: String::new(),
            expected: "promises 16 agreed r h t".into(),
            laws: promise.into(),
            meaning: "agreed r h answer after".into(),
            settle: "{ assumption } { rewrite [same]; assumption }".into(),
        };
    }
    let answers = (1..count).map(answer).collect::<Vec<_>>();
    let names = answers.join(" ");
    let replies = (1..count)
        .map(|k| plain(Slot::Answer(k)))
        .collect::<Vec<_>>();
    let results = replies.join(" ");
    let registers = answers
        .iter()
        .enumerate()
        .map(|(i, x)| format!("r {} = {x}", i + 1))
        .collect::<Vec<_>>()
        .join(" /\\ ");
    writeln!(before, "primrec second: (!r z c p h nf vf {names}. second (Mach r z c p h nf vf) {names} <=> {registers});").unwrap();
    let formals = replies
        .iter()
        .map(|result| format!("({result}:num) "))
        .collect::<String>();
    let expected = format!(
        "?v {names} m. observed t 16 r v m /\\ second t {names} /\\ agreed r h v {names} m"
    );
    let laws = format!("?{results}. {promise}");
    let meaning = format!("(?{results}. agreed r h answer {results} after)");
    let provide = answers
        .iter()
        .map(|name| format!("exists \"{name}\"; "))
        .collect::<String>();
    let settle = format!("{{ assumption }} {{ rewrite [same]; {provide}assumption }}");
    Outcome {
        formals,
        expected,
        laws,
        meaning,
        settle,
    }
}

fn place(offset: usize) -> String {
    let offset = super::adopt::through().map_or(offset, |t| t.address(offset));
    if offset == 0 {
        "p".into()
    } else {
        format!("(p + {offset})")
    }
}

struct Writer<'a> {
    positions: &'a position::Positions,
    flow: &'a mut Flow,
    law: &'a Declaration,
    code: &'a Code,
    goals: Vec<(usize, usize)>,
    told: Told,
    scope: BTreeMap<usize, Vec<usize>>,
    behavior: behavior::Execution,
    out: String,
    lemmas: String,
    guarded: Vec<(usize, String)>,
    spans: Vec<usize>,
    doubtful: BTreeMap<usize, usize>,
    origins: String,
    count: usize,
    fields: BTreeSet<(u8, u8)>,
    shifts: BTreeSet<(bool, u8)>,
    parts: BTreeSet<(u8, u8, u8, u8, bool)>,
    solve: bool,
    feedback: bool,
    unsure: Vec<usize>,
    jobs: Vec<Job>,
    callees: &'a [Part],
    private: Option<usize>,
    data: &'a Data,
    tall: bool,
    below: bool,
    top: bool,
    outer: &'a Declaration,
    arrays: bool,
    manner: Manner,
    spent: bool,
    crowded: bool,
}

impl Flow {
    pub(super) fn repeats(&self, h: usize) -> bool {
        self.blocks[h].rank.is_some() || self.blocks[h].endless
    }

    fn rank(&self, h: usize, names: Names) -> String {
        if let (true, Some(tank)) = (self.blocks[h].endless, self.blocks[h].fuel()) {
            return self.show(tank, names);
        }
        let (high, low) = self.blocks[h].rank.unwrap();
        format!("(gap {} {})", self.show(high, names), self.show(low, names))
    }

    fn scopes(&self, code: &Code) -> BTreeMap<usize, Vec<usize>> {
        if self.rich {
            return behavior::bindings(self);
        }
        let mut out = BTreeMap::<usize, BTreeSet<usize>>::new();
        for (&k, segment) in &code.segments {
            let block = &self.blocks[k];
            let mut used = BTreeSet::new();
            for &x in segment.entry.keys() {
                self.mentions(x, &mut used);
            }
            for claim in block.items.iter().filter_map(Item::claim) {
                used.extend(self.claim_scope(&claim));
            }
            for memory in block.memory.iter().chain(&block.left) {
                self.mentions(*memory, &mut used);
            }
            match &block.end {
                End::Open => {}
                End::Return(_, all) => all.iter().for_each(|&x| self.mentions(x, &mut used)),
                End::Branch(fact, _, _) => used.extend(self.scope(*fact)),
                End::Jump(_, args) | End::Call(_, args, _) => {
                    args.iter().for_each(|&x| self.mentions(x, &mut used))
                }
            }
            for &h in &block.loops {
                used.extend(self.blocks[h].owned());
                if let Some((high, low)) = self.blocks[h].rank {
                    self.mentions(high, &mut used);
                    self.mentions(low, &mut used);
                }
            }
            out.insert(k, used);
        }
        loop {
            let mut changed = false;
            for &k in self.order.iter().rev() {
                let mut used = out[&k].clone();
                for to in self.blocks[k].targets().iter().chain(&self.blocks[k].loops) {
                    used.extend(
                        out[to]
                            .iter()
                            .filter(|&&p| *to == k || !self.blocks[*to].owned().any(|q| q == p)),
                    );
                }
                if used != out[&k] {
                    out.insert(k, used);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        out.into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect()
    }

    pub(super) fn known(&self, k: usize, scope: &[usize]) -> Known {
        let mut out = Known::default();
        let mut push = |claim: Claim| {
            let used = self.claim_scope(&claim);
            let fresh = !used.is_empty() || !self.globals.contains(&claim.goal);
            let visible = used.iter().all(|p| scope.contains(p));
            if fresh && visible && !out.claims.contains(&claim) {
                out.claims.push(claim);
            }
        };
        for fact in self.facts_before(k) {
            push(fact.into());
        }
        let mut chain = Vec::new();
        let mut at = Some(k);
        while let Some(j) = at {
            chain.push(j);
            at = self.blocks[j].above;
        }
        for &j in chain.iter().rev() {
            let block = &self.blocks[j];
            for (_, claim) in block.stated.iter().filter(|c| !c.1.is_plain()) {
                push(claim.clone());
            }
            if j != k {
                for item in block.items.iter().filter(|i| i.fact().is_none()) {
                    item.claim().into_iter().for_each(&mut push);
                }
            }
        }
        if self.rich {
            out.cases = chain
                .iter()
                .rev()
                .map(|&j| self.blocks[j].cases.clone())
                .filter(|c| !c.is_empty())
                .collect();
        }
        out
    }
}

pub(super) fn unproven(parts: &[Part], data: &super::data::Data) -> Unit {
    let list = data.list(parts);
    Unit {
        kernel: None,
        touched: parts
            .iter()
            .flat_map(|p| p.code.touched.iter().copied())
            .chain(list.iter().flat_map(|op| op.written()))
            .collect(),
        image: data.image(parts),
        listing: list.iter().map(|i| i.term() + "\n").collect(),
        reference: String::new(),
        demands: String::new(),
        source: String::new(),
        candidate: String::new(),
        files: Vec::new(),
        origins: String::new(),
        reasons: String::new(),
        failed: Vec::new(),
        unsolved: 0,
        partial: false,
        lacking: Vec::new(),
        finer: false,
        found: String::new(),
        checks: String::new(),
        left: String::new(),
        facts: String::new(),
    }
}

pub(super) struct Probe<'a> {
    pub separate: &'a super::separate::Plan,
    pub typed: &'a BTreeSet<String>,
    pub limit: Option<usize>,
    pub grown: Option<&'a super::grow::Asked>,
    pub purse: usize,
    pub fine: bool,
    pub memo: &'a cache::Memo,
    pub src: &'a str,
    pub bare: &'a std::cell::RefCell<BTreeSet<String>>,
    pub reuse: Option<&'a std::cell::RefCell<super::Helpers>>,
}

pub(super) fn gap(src: &str, line: usize, e: String) -> String {
    let inner = ["missing ", "unexpected ", "unsupported "];
    let told = e.split_once(": ").map_or(e.as_str(), |t| t.1);
    match e.starts_with("line ") {
        true => e,
        false
            if inner
                .iter()
                .any(|i| told.starts_with(i) || e.starts_with(i)) =>
        {
            format!(
                "line {line}: internal error, please report: {e} at {}",
                excerpt(src, line)
            )
        }
        false => format!("line {line}: {e}"),
    }
}

fn placed(lemmas: &[std::sync::Arc<super::spec::Proved>]) -> Vec<usize> {
    let mut all = (0..lemmas.len()).collect::<Vec<_>>();
    all.sort_by_key(|&i| lemmas[i].keeps.is_none());
    all
}

fn failing(
    lemmas: &[std::sync::Arc<super::spec::Proved>],
    spans: &[usize],
    unsolved: &[(usize, usize)],
    whole: bool,
) -> Vec<String> {
    let bytes = crate::parse::Kind::Slice(crate::model::Unit::BYTE);
    let found = unsolved.iter();
    let found = found.map(|&(_, at)| spans.partition_point(|&end| end <= at));
    let found = found.collect::<BTreeSet<_>>().into_iter();
    let order = placed(lemmas);
    let found = found.map(|i| &lemmas[order[i]]);
    let found = found.filter(|l| whole || l.kinds.contains(&bytes));
    found.map(|l| l.name.clone()).collect()
}

fn heads(text: &str) -> impl Iterator<Item = &str> {
    let lines = text.lines().filter_map(|l| l.strip_prefix("theorem "));
    lines.filter_map(|l| Some(l.split_once(':')?.0))
}

fn calls(out: &str, shelf: &str) -> bool {
    let names = heads(shelf).collect::<BTreeSet<_>>();
    let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
    let own = heads(out).collect::<BTreeSet<_>>();
    out.split(word)
        .any(|w| names.contains(w) && !own.contains(w))
}

pub(super) fn unit(
    parts: &mut [Part],
    data: &Data,
    function: &Function,
    mut declarations: Option<&mut Flow>,
    words: usize,
    goal: Goal,
    probe: &Probe,
) -> Result<Unit, String> {
    let (solve, apart) = (goal != Goal::Outline, goal == Goal::Apart);
    let feedback = goal == Goal::Feedback;
    let mut missing = Vec::new();
    let only = super::only::index(function)?;
    let search = Search {
        memo: probe.memo,
        purse: probe.purse,
        heard: None,
        only: only.map(|_| usize::MAX),
        limits: None,
    };
    let isolated = declarations.is_some();
    let mut out = String::new();
    let stack = parts.last().and_then(|p| p.law.signature.stack);
    let kernel = system::kernel(parts)?;
    let mut execution = None;
    let recorded = goal.records();
    let launch = match goal {
        Goal::Process(entry) => Some(entry),
        Goal::Prefixes(entry) => entry,
        _ => None,
    };
    let (event_proof, mut paths, retained) = if recorded {
        let (proof, paths, retained) =
            events::select(probe.src, Some(parts), launch, goal.prefixes())?;
        (Some(proof), paths, retained)
    } else {
        (None, Vec::new(), Vec::new())
    };
    let number = |index: usize| {
        if recorded {
            retained[index] + 1
        } else {
            index + 1
        }
    };
    let mut source = if goal == Goal::Execution {
        let selected = super::prefix::source(probe.src)?;
        Some(behavior::Source::new(&selected)?)
    } else {
        None
    };
    if goal == Goal::Execution && (kernel.is_some() || data.front().is_some()) {
        return Err("expected functions without stack clearing or system calls".into());
    }
    if parts.iter().any(|p| p.flow.turned_twice()) {
        out.push_str(turn::TURNS);
    }
    super::signed::rules(parts.iter().map(|p| &p.flow), &mut out);
    let ranked = |p: &Part| p.flow.blocks.iter().any(|b| b.rank.is_some());
    if parts.iter().any(ranked) {
        out.push_str(GAP);
    }
    let still =
        stack.is_some() && kernel.is_none() && crew::shapes(parts).iter().all(Option::is_none);
    let still = still && data.front().is_none();
    for part in parts.iter_mut() {
        part.calm = still;
    }
    let last = parts.len() - 1;
    let named = stack.is_some() || kernel.is_some();
    let tags = (0..=last).map(|i| local::tag(i, last, named));
    let tags = tags.collect::<Vec<_>>();
    let manners = parts.iter().map(Part::manner).collect::<Vec<_>>();
    let crews = crew::shapes(parts);
    if probe.fine && kernel.is_none() && crews.iter().all(Option::is_none) {
        call::supply_bounds(parts);
    }
    if goal == Goal::Execution && !named {
        call::live_across_calls(parts);
    }
    let positions = position::Positions::for_root(parts, data, goal, named);
    let codes = (0..=last).filter(|_| !feedback).map(|i| {
        (
            local::code(parts, i, tags[i], &tags, &positions),
            local::sites(parts, i),
        )
    });
    let codes = codes.collect::<Vec<_>>();
    let mut joined = String::new();
    if !feedback {
        local::image(&mut joined, parts, data, &tags, kernel, &positions);
        joined.push_str(&data.fixed(&parts[last].flow));
        joined.push_str(&local::join(parts, data, &tags, &positions.value()));
    }
    let bare = match data.blocks.is_empty() {
        true => None,
        false => {
            let mut law = if goal == Goal::Execution || recorded {
                behavior::literals::public(function, &parts[last].law)?
            } else {
                crate::model::declare(&function.bare())?
            };
            law.library.candidates = parts[last].law.library.candidates.clone();
            Some(law)
        }
    };
    let public = bare.as_ref().unwrap_or(&parts[last].law);
    let mut entry = String::new();
    if !feedback {
        if let Some(t) = super::adopt::through() {
            out.push_str(&public.frame_entry(t.room)?);
        } else if super::adopt::window().is_some() {
            out.push_str(&public.witness("inhabited", "available", "admitted", 0)?);
            for (_, steps) in public.input_obligations() {
                out.push_str(&steps);
            }
        } else {
            entry = public.witness("inhabited", "possible", "admitted", 0)?;
        }
        if words > 0 {
            entry += &public.incoming(words, goal == Goal::Execution)?;
        }
    }
    if public.library.definitions.is_empty() {
        out.push_str(&parts[last].flow.library());
    }
    let laned = parts.iter().any(|p| p.flow.laned());
    out.push_str(&parts[last].flow.rules(laned));
    let classes = parts.iter().flat_map(|p| &p.flow.classes);
    let classes = classes.map(glide::definition).collect::<BTreeSet<_>>();
    out.extend(classes);
    let mut operations = Vec::new();
    if laned || parts.iter().any(|p| !p.flow.spots.is_empty()) {
        out.push('\n');
        operations.push(ADDRESSES);
    }
    if laned {
        operations.push(vector::RULES);
        if parts.iter().any(|p| reduction::needed(&p.flow, &p.code)) {
            operations.push(reduction::RULES);
            let scores = parts
                .iter()
                .any(|p| reduction::score::needed(&p.flow, &p.code));
            let marks = parts
                .iter()
                .any(|p| reduction::marks::needed(&p.flow, &p.code));
            if scores || marks {
                operations.push(reduction::PACKED);
            }
            if scores {
                operations.extend(reduction::score::RULES);
            }
            if marks {
                operations.push(reduction::marks::RULES);
            }
        }
        let ratios = parts.iter().any(|p| !p.flow.lane_steps.is_empty());
        if ratios || parts.iter().any(|p| !p.code.flat.is_empty()) {
            operations.push(foreign::vector::RULES);
        }
        if ratios {
            operations.push(include_str!("../../proof/ratios.thy"));
        }
    }
    let operations_at = out.len();
    let front = data.front();
    if front.is_some() {
        out.push('\n');
        out.push_str(wipe::RULES);
    }
    let shared = out.len();
    if !data.blocks.is_empty() {
        let granted = parts[last].law.admitted();
        writeln!(out, "define granted{} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {granted};", local::spots(&parts[last].law)).unwrap();
    }
    let mut origins = String::new();
    let mut fields = BTreeSet::new();
    let mut shifts = BTreeSet::new();
    let mut pieces = BTreeSet::new();
    let mut drafts = Vec::new();
    let mut told = Told::new();
    let mut places = Vec::new();
    let (mut spans, mut failed) = (Vec::new(), Vec::new());
    let stubs = parts.iter().filter(|p| p.system.is_some()).count();
    let turns = if solve { parts.len() + 1 } else { 0 };
    let spot = |key: &str, line: usize, name: &str| {
        let text = excerpt(probe.src, line);
        format!("{key}\u{1f}{line}\u{1f}{name}\u{1f}{text}\n")
    };
    if solve && !feedback {
        for (i, part) in function.helpers.iter().chain([function]).enumerate() {
            places.push(spot(&format!("fn{}", i + 1), part.line, &part.name));
        }
        places.push(spot("fn", function.line, &function.name));
        let exits = parts.iter().map(|p| (&p.law.name, &p.flow.titles.exits));
        let exits = exits.flat_map(|(name, all)| all.iter().map(move |e| (name, e)));
        for (i, (name, &(from, end))) in exits.enumerate() {
            places.push(spot(&format!("exit{i}"), from, name));
            places.push(spot(&format!("end{i}"), end, name));
        }
        for spec in &parts[last].flow.specs {
            let name = spec.name.trim_start_matches("spec_");
            places.push(spot(&spec.name, spec.line, name));
        }
        for lemma in &parts[last].flow.lemmas {
            places.push(spot(
                &format!("lemma_{}", lemma.name),
                lemma.line,
                &lemma.name,
            ));
        }
    }
    for turn in 0..turns {
        if feedback && turn != only.unwrap_or(last) + 1 {
            continue;
        }
        let index = turn.checked_sub(1).unwrap_or(last);
        let (before, rest) = parts.split_at_mut(index);
        let Part {
            flow,
            law,
            inner,
            code,
            system,
            spent,
            ..
        } = &mut rest[0];
        let outer = &*law;
        let law = inner.as_ref().unwrap_or(outer);
        let manner = manners[index];
        let scope = if turn == 0 {
            BTreeMap::new()
        } else if goal == Goal::Execution {
            behavior::bindings(flow)
        } else {
            flow.scopes(code)
        };
        let flow = if turn == 0 {
            declarations.take().unwrap_or(flow)
        } else {
            flow
        };
        let mut local = positions
            .byte
            .filter(|_| turn > 0)
            .map(|b| b.generalized(flow));
        let flow = local.as_mut().unwrap_or(flow);
        let doubtful = flow.doubtful();
        let mut w = Writer {
            positions: &positions,
            flow,
            law,
            code,
            solve,
            feedback,
            unsure: Vec::new(),
            jobs: Vec::new(),
            goals: Vec::new(),
            told: std::mem::take(&mut told),
            scope,
            behavior: behavior::Execution::default(),
            out: String::new(),
            lemmas: String::new(),
            guarded: Vec::new(),
            spans: Vec::new(),
            doubtful,
            origins: std::mem::take(&mut origins),
            count: turn * NUMBERS,
            fields: std::mem::take(&mut fields),
            shifts: std::mem::take(&mut shifts),
            parts: std::mem::take(&mut pieces),
            callees: before,
            private: (index < last || stack.is_some() || kernel.is_some()).then_some(index + 1),
            tall: stack.is_some(),
            below: false,
            crowded: false,
            top: index == last,
            outer,
            arrays: inner.is_some(),
            manner,
            spent: *spent,
            data,
        };
        if feedback {
            let left = w.feedback(probe)?;
            return Ok(Unit {
                left,
                unsolved: 1,
                ..unproven(parts, data)
            });
        }
        if turn == 0 {
            w.lemmas()?;
            spans = std::mem::take(&mut w.spans);
        } else if let Some(system) = system {
            w.behavior.events = recorded;
            w.behavior.prefixes = goal.prefixes();
            mark(&mut w.out, Place::Common);
            w.contract(index + 1, number(index));
            w.meets();
            mark(&mut w.out, Place::Own(tags[index]));
            w.out.push_str(&codes[index].0);
            w.stub(index + 1, number(index), system, stubs)?;
            w.unit(&codes[index].1, &tags);
        } else if let Some(shape) = crews[index] {
            mark(&mut w.out, Place::Common);
            w.contract(index + 1, number(index));
            w.meets();
            mark(&mut w.out, Place::Own(tags[index]));
            w.out.push_str(&codes[index].0);
            w.team(index + 1, shape, &codes[index].1)?;
            w.unit(&codes[index].1, &tags);
        } else {
            mark(&mut w.out, Place::Common);
            if recorded {
                if !w.code.raw.is_empty() {
                    return Err("an event proof needs direct inputs".into());
                }
                w.behavior = std::mem::take(&mut paths[index]);
                w.behavior.prefixes = goal.prefixes();
            }
            if let Some(source) = &mut source {
                if !w.code.raw.is_empty() {
                    return Err("execution proof needs direct inputs".into());
                }
                w.behavior = source.compiled(&outer.name, w.flow, &fused(w.code))?;
                if index == last {
                    let finish = w.behavior.project(bare.as_ref().unwrap_or(outer), w.flow)?;
                    execution = Some((std::mem::take(&mut w.behavior.rules), finish));
                }
            }
            if let Some(tag) = w.private {
                w.contract(tag, number(index));
            }
            if super::adopt::window().is_some() {
                if index != 0 || last != 0 || w.private.is_some() || w.code.frame != 0 {
                    return Err("expected one straight-line window".into());
                }
            } else {
                w.meets();
            }
            mark(&mut w.out, Place::Own(tags[index]));
            w.out.push_str(&codes[index].0);
            if probe.fine {
                w.keep_snapshots();
            }
            w.states();
            w.slides()?;
            w.spans()?;
            let fused = fused(w.code);
            for k in w.sequence().into_iter().filter(|k| !fused.contains(k)) {
                let tag = w.private.map_or(String::new(), |t| format!("{t}_"));
                let line = w.flow.blocks[k].line;
                places.push(spot(&format!("go{tag}{k}"), line, &w.law.name));
                heap::at(line);
                let failed = w.block(k);
                let called = w.flow.called(k).unwrap_or(line);
                failed.map_err(|e| gap(probe.src, called, e))?;
                if w.flow.repeats(k) {
                    w.repeat(k);
                }
            }
            if super::adopt::window().is_some() {
                w.close_window();
            } else {
                match w.private.filter(|_| w.tall) {
                    Some(tag) if w.sunk() => w.plunge(tag)?,
                    Some(tag) => w.start(tag)?,
                    None => w.close(),
                }
                w.unit(&codes[index].1, &tags);
                if index == last {
                    mark(&mut w.out, Place::Join);
                    w.out.push_str(&joined);
                }
                if let (Some(bound), true) = (stack, index == last) {
                    mark(&mut w.out, Place::Join);
                    match kernel {
                        Some(_) => w.embark(bound),
                        None if manner == Manner::Weaving => {
                            let spot = crews.iter().flatten().next();
                            w.muster(bound, *spot.ok_or(crate::THREADS)?);
                        }
                        None => match &front {
                            Some(front) => w.hush(bound, front),
                            None if still => w.settle_calm(bound, index + 1),
                            None => w.settle(bound),
                        },
                    }
                }
                if index == last {
                    match (kernel, stack) {
                        (Some(kernel), _) => {
                            w.receive(if stack.is_some() { 0 } else { index + 1 }, kernel)
                        }
                        (None, None) => w.implement(),
                        _ => {}
                    }
                }
            }
        }
        let used = w.code.touched.iter().chain(&w.code.kept).max();
        if system.is_none() && w.spills() {
            let rules = match used {
                _ if w.flow.laned() => format!("{SPILL}, {UPPER}, {}", vector::OWN),
                Some(HIGH..) => format!("{SPILL}, {UPPER}"),
                _ => SPILL.to_string(),
            };
            w.out = w.out.replace("UPDATE_def", &rules);
            let plain = "rewrite [select_yes, select_no, reflexive";
            let folded = format!("rewrite [{rules}, select_yes, select_no, reflexive");
            w.out = w.out.replace(plain, &folded);
        }
        if let (Manner::Acting, Some(kernel)) = (manner, kernel) {
            let watch = recorded.then(|| {
                let pay = events::payment(goal.prefixes());
                let tag = number(index);
                if index == last {
                    format!("{pay} (waiting r h)")
                } else if system.is_some() {
                    format!("{pay} (waiting_{tag} r h log)")
                } else {
                    format!("{pay} (waiting_{tag} r h prior)")
                }
            });
            w.out = system::acted(&w.out, kernel, watch.as_deref());
        }
        if manner == Manner::Weaving {
            w.out = crew::woven(&w.out);
        }
        if manner == Manner::Calm {
            w.out = calm::calmed(&w.out);
        }
        let text = match w.private {
            Some(tag) => w.tagged(tag),
            None => std::mem::take(&mut w.out),
        };
        origins = w.origins;
        fields = w.fields;
        shifts = w.shifts;
        pieces = w.parts;
        told = w.told;
        if only.is_none_or(|k| k + 1 == turn) {
            missing.append(&mut w.unsure);
        }
        w.flow.memory = std::cell::RefCell::default();
        let mut own = w.flow.clone();
        own.keeping = true;
        if turn == 0 {
            let made = own.lemmas.iter().filter(|l| l.keeps.is_some()).count();
            own.quiet = made.checked_sub(1).map_or(0, |last| spans[last]);
        }
        own.climbing = probe.grown.is_some();
        own.share = probe.grown.map_or(0, super::grow::Asked::share);
        drafts.push((text, w.jobs, own, w.goals));
        if turn == 0 {
            let numbers = Numbers::of_all(&drafts);
            let limits = cache::session()
                .filter(|_| isolated)
                .and_then(|s| s.limits(&drafts[0].2, probe.purse));
            let search = Search {
                limits: limits.as_ref(),
                ..search
            };
            let (text, unsolved) = expand(std::mem::take(&mut drafts), &mut told, &search);
            out.push_str(&text);
            missing.extend(numbers.of(&unsolved));
            failed = failing(
                &parts[last].flow.lemmas,
                &spans,
                &unsolved,
                probe.limit.is_none(),
            );
            let fresh = failed.iter().any(|n| !probe.typed.contains(n));
            let limit = probe.limit.unwrap_or(usize::MAX);
            if unsolved.len() >= limit || probe.limit.is_some() && fresh {
                return Ok(Unit {
                    failed,
                    unsolved: unsolved.len(),
                    partial: true,
                    ..unproven(parts, data)
                });
            }
        }
    }
    let numbers = Numbers::of_all(&drafts);
    let heard = |n: usize, text: &str| super::drive::announce(probe.src, &origins, n, text);
    let first = probe.grown.is_none() && probe.purse < usize::MAX && crate::switch::early();
    let search = Search {
        heard: first.then_some(&heard),
        only,
        ..search
    };
    let (rest, unsolved) = expand(drafts, &mut told, &search);
    missing.extend(numbers.of(&unsolved));
    let text = |n: &usize| told.get(n).and_then(|t| t.split('\u{1f}').next());
    let lacking = missing.iter();
    let lacking = lacking.map(|n| (*n, text(n).unwrap_or_default().to_string()));
    let lacking = lacking.collect::<Vec<_>>();
    out.push_str(&rest);
    let sifted = super::bytes::theorems(&out);
    out.insert_str(shared, &sifted);
    if !operations.is_empty() {
        let imports = library::imports(&operations, [&out[operations_at..]]);
        out.insert_str(operations_at, &imports);
    }
    let row = |(n, text): (&usize, &String)| format!("{n}\u{1f}{text}\n");
    let reasons = told.iter().map(row).chain(places).collect();
    let mut out = super::spec::prune(&std::mem::take(&mut out));
    let law = bare.as_ref().unwrap_or(&parts[last].law);
    let kind = if bare.is_some() { "_data" } else { "" };
    if bare.is_some() && kernel.is_none() {
        mark(&mut out, Place::Join);
        out.push_str(&data.finish(
            law,
            parts[last].code.size,
            (still && stack.is_some()).then_some(parts[last].flow.answers),
        ));
    }
    if let Some((steps, _)) = &execution {
        library::local_definitions(&mut out, steps);
    }
    let arithmetic = library::imports(&[BITS, WORDS, PRODUCTS], [out.as_str()]);
    out.insert_str(0, &arithmetic);
    let flat = parts.iter().any(|p| !p.code.flat.is_empty());
    if flat || calls(&out, FOREIGN) {
        let batches = if super::adopt::batched() { BATCHES } else { "" };
        let imports = library::imports(&[FOREIGN, foreign::ADDS, batches, DIGITS], [out.as_str()]);
        out.insert_str(0, &imports);
    }
    let arguments = launch.and_then(|entry| entry.arguments);
    if let Some(args) = arguments {
        args.wrap(&mut out);
    }
    if event_proof.is_some() {
        out.insert_str(0, events::proofs(!data.blocks.is_empty()));
    }
    let (files, out) = split::split(out, parts.len(), apart);
    let count = parts[last].flow.answers;
    let pair = count > 1;
    let mut before = law.library.definitions.clone();
    let mut promise = law.published(&law.clauses());
    if let Some((steps, final_state)) = execution {
        before.push_str(&steps);
        promise = behavior::promise(law, &final_state);
    }
    let result = outcome(
        &mut before,
        if kernel.is_some() { 1 } else { count },
        &promise,
    );
    let mut extra = result.formals.as_str();
    let mut expected = result.expected.as_str();
    let mut laws = result.laws;
    let mut meaning = result.meaning.as_str();
    let settle = result.settle;
    let hushed;
    if let (Some(front), Some(bound)) = (&front, stack) {
        before.push_str(wipe::CLEARED);
        hushed = format!(
            "({expected}) /\\ cleared t {} (r 31) {bound}",
            front.answers
        );
        expected = &hushed;
    }
    let list = data.list(parts);
    let mut asked = format!("conforms{kind} admitted expected image");
    let mut given = format!("certified{kind} 16 admitted expected laws image");
    let mut valid = format!("apply certify{kind} {{ intro; unfold [entails_def, expected_def, promises_def]; intro; exists \"v\"; exists \"m\"; split {settle} }} {{ assumption }}");
    let mut systems = String::new();
    let (mut replies, mut fair) = (String::new(), String::new());
    let (mut met, mut sound) = ("", "");
    let ended = system::published(&parts[last].flow);
    if let (Manner::Weaving, Some(shape)) = (manners[last], crews.iter().flatten().next()) {
        let room = law.signature.crew().ok_or(crate::THREADS)?.0;
        asked = format!("conforms_crew {} {room} admitted expected image", shape.at);
        given = "request image".into();
        valid = "assumption".into();
    }
    let far = !law.signature.beside.all.is_empty();
    if let (true, Some(room)) = (still, stack) {
        asked = behavior::covered(room, pair, far);
        given = "request image".into();
        valid = if far { "apply h1" } else { "assumption" }.into();
    }
    if let Some(kernel) = kernel {
        systems = system::reference(parts);
        extra = &ended.formals;
        expected = &ended.expected;
        meaning = &ended.meaning;
        if !extra.is_empty() {
            laws = format!("?{}. {laws}", ended.formals.trim_end());
        }
        asked = kernel.request(kind);
        given = "request image".into();
        valid = "assumption".into();
        let rows;
        (replies, rows) = system::answers(parts, number, kernel, (parts.len() + 1) * NUMBERS);
        if recorded {
            replies.push_str(&events::ready(
                kernel,
                parts,
                number,
                events::payment(goal.prefixes()),
            ));
            valid = if let Some(entry) = launch {
                replies.push_str(&process::proofs(entry, events::payment(goal.prefixes()), function));
                if arguments.is_some() {
                    "exists \"tail\"; split { assumption }; unfold_at h2 [application_def]; split { apply h2; apply event_ready } { apply processes; apply h2; apply event_ready }"
                } else {
                    "split { apply h1; apply event_ready } { apply processes; apply h1; apply event_ready }"
                }
            } else {
                "apply h1; apply event_ready"
            }.into();
        }
        origins.push_str(&rows);
        met = " /\\ answered";
        sound = ", answered_valid";
        fair = format!(
            "define answered = answerable legal reply {};\n",
            kernel.answer()
        );
    }
    let finer = parts[last].flow.finely(&lacking);
    let mut unit = Unit {
        kernel,
        touched: Default::default(),
        image: data.image(parts),
        listing: list.iter().map(|i| i.term() + "\n").collect(),
        reference: format!(
            "{before}{systems}define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\n{}\ndefine agreed (r:num -> num) (h:num -> num) (answer:num) {extra}(after:num -> num) = {};\ndefine expected (r:num -> num) (h:num -> num) t = {expected};\ndefine request image = {asked};\n",
            law.admitted(),
            match far {
                true => law.signature.beside.defined("", "admitted"),
                false => String::new(),
            },
            promise
        ),
        demands: format!(
            "define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {laws};\ndefine possible = ?r h. admitted (\\i. T) (\\i. T) r h;\ndefine guaranteed image = {given};\ndefine offered = !image. request image ==> guaranteed image;\n{fair}define safe_steps = possible{met};\ndefine definition_ok = safe_steps /\\ offered;\n",
        ),
        source: entry
            + &replies
            + &format!(
                r#"
theorem same: !r h answer after. laws r h answer after = {meaning}
proof intro; rewrite [laws_def, agreed_def, reflexive] qed

theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  {valid}
qed

theorem source_valid: definition_ok
proof simp [definition_ok_def, safe_steps_def, inhabited, public_valid{sound}] qed
"#
            ),
        candidate: out,
        files,
        origins,
        reasons,
        failed,
        unsolved: 0,
        partial: false,
        lacking,
        finer,
        found: String::new(),
        checks: String::new(),
        left: String::new(),
        facts: String::new(),
    };
    if let Some(statement) = event_proof {
        unit.reference = statement.reference;
        unit.demands = statement.demands;
    }
    if parts.iter().any(|p| p.flow.signs()) {
        super::signed::named(&mut unit);
    }
    Ok(unit)
}

type Job = (Known, Vec<Fact>, Claim);
type Draft = (String, Vec<Job>, Flow, Vec<(usize, usize)>);
type Told = BTreeMap<usize, String>;

pub fn workers() -> usize {
    let asked = std::env::var("PEL_WORKERS").ok();
    let asked = asked.and_then(|n| n.parse::<NonZeroUsize>().ok());
    let cores = || std::thread::available_parallelism().ok();
    asked.or_else(cores).map_or(1, usize::from)
}

fn owners(text: &str) -> Vec<String> {
    let mut out = BTreeMap::new();
    let mut owner = "";
    let mut pieces = text.split('\0').peekable();
    while let Some(piece) = pieces.next() {
        let begins = |at: &usize| {
            piece[..*at].is_empty() || piece[..*at].ends_with(['\n', '\u{2}', '\u{3}'])
        };
        let mut all = piece.rmatch_indices("theorem ").map(|m| m.0);
        let found = all.find(begins).map(|at| &piece[at + 8..]);
        owner = found
            .and_then(|rest| rest.split([':', ' ']).next())
            .unwrap_or(owner);
        if let Some((at, _)) = pieces.peek().and_then(|p| p.split_once('\n')) {
            out.insert(at.parse::<usize>().expect("proof job"), owner.to_string());
        }
    }
    out.into_values().collect()
}

type Answers = Vec<Vec<Option<String>>>;

const WAYS: usize = 4096;
const SPENT: &str = "the search used all its steps here, so this may hold; prove a part of it in a lemma, or state a part before it with `assert`";

const HINTED: usize = 3;

struct Report {
    rows: Told,
    spent: BTreeMap<usize, String>,
    extra: Vec<(usize, String)>,
}

struct Open {
    jobs: Vec<Job>,
    flow: Mutex<Flow>,
    goals: Vec<(usize, usize)>,
    owners: Vec<String>,
    specs: OnceLock<HashMap<String, [u8; 32]>>,
    bare: OnceLock<HashMap<String, [u8; 32]>>,
}

fn missed(answer: Option<&str>) -> bool {
    answer.is_none_or(|a| a == super::solve::STOPPED || a == super::solve::FULL)
}

impl Open {
    fn quiet(&self, at: usize) -> bool {
        at < self.flow.lock().expect("solver").quiet
    }

    fn flow(&self, at: usize) -> Flow {
        let mut flow = self.flow.lock().expect("solver").clone();
        flow.keeping &= at >= flow.quiet;
        flow
    }

    fn doubt(&self, at: usize) -> Option<(usize, String)> {
        let n = self.goals.iter().find(|g| g.0 == at)?.1;
        let (known, base, goal) = &self.jobs[at];
        let mut flow = self.flow.lock().expect("solver");
        flow.titles.formal = flow.titles.steps.get(&n).cloned().unwrap_or_default();
        let text = flow.explain(known, base, goal);
        Some((n, text.split('\u{1f}').next()?.to_string()))
    }

    fn tell(&self, answers: &mut [Option<String>], edits: Option<&cache::Edits>) -> Report {
        let mut spent = BTreeMap::new();
        for (at, answer) in answers.iter_mut().enumerate() {
            let why = match answer.as_deref() {
                Some(super::solve::STOPPED) => SPENT.to_string(),
                Some(super::solve::FULL) => stopped(),
                _ => continue,
            };
            *answer = None;
            let number = self.owners[at].rsplit('_').next();
            let number = number.and_then(|n| n.parse::<usize>().ok());
            spent.extend(number.map(|n| (n, why)));
        }
        let mut flow = self.flow.lock().expect("solver");
        let doubtful = flow.doubtful();
        let mut asked = 0;
        let rows = self.goals.iter().map(|&(at, n)| {
            let (known, base, goal) = &self.jobs[at];
            flow.titles.formal = flow.titles.steps.get(&n).cloned().unwrap_or_default();
            let solved = answers[at].is_some();
            let doubt = flow.doubt(&doubtful, (known, base, goal), solved);
            let plain = || match solved {
                true => flow.restated(known, goal),
                false => flow.explain(known, base, goal),
            };
            let mut text = doubt.unwrap_or_else(plain);
            if !solved {
                asked += 1;
                if asked <= HINTED {
                    flow.narrower(known, base, goal, &mut text, edits);
                }
                flow.role(at, &mut text);
                text.push_str("\u{1f}open");
            }
            (n, text)
        });
        let rows = rows.collect::<Told>();
        let mut extra = Vec::new();
        for (at, answer) in answers.iter().enumerate() {
            let number = self.owners[at].rsplit('_').next();
            let number = number.and_then(|n| n.parse::<usize>().ok());
            let Some(n) = number.filter(|n| answer.is_none() && !rows.contains_key(n)) else {
                continue;
            };
            let Some(formal) = flow.titles.steps.get(&n).cloned() else {
                continue;
            };
            asked += 1;
            if asked > HINTED {
                break;
            }
            flow.titles.formal = formal;
            let (known, base, goal) = &self.jobs[at];
            let mut text = format!("\u{1f}hint: `{}` is open", flow.voiced(known, goal));
            flow.role(at, &mut text);
            flow.narrower(known, base, goal, &mut text, edits);
            extra.push((n, text));
        }
        Report { rows, spent, extra }
    }
}

fn stopped() -> String {
    let size = heap::gigabytes();
    format!("the search needs more than {size} GB of memory here and was stopped; {} sets another limit", heap::NAME)
}

fn help(board: &Board, opens: &[Mutex<Option<Arc<Open>>>], left: &Left) {
    while left.any() {
        let Some((task, at)) = (!heap::tight()).then(|| board.next()).flatten() else {
            std::thread::sleep(std::time::Duration::from_millis(5));
            continue;
        };
        let (d, job) = task.job;
        task.help(at, |halt| {
            let open = opens[d].lock().expect("solver").clone();
            let Some(open) = open else {
                return (None, false, 0);
            };
            let flow = open.flow(job);
            let (known, base, goal) = &open.jobs[job];
            let asked = (known, &base[..], goal);
            let flow = {
                let lean = Lean::new(&flow);
                Reach::of(&lean, asked).flow(&lean)
            };
            Solver::helped(&flow, halt, asked, at)
        });
    }
}

type Heard<'a> = &'a (dyn Fn(usize, &str) + Sync);
type Doubt = Option<(usize, String)>;

#[derive(Default)]
struct First {
    next: usize,
    waiting: BTreeMap<usize, Doubt>,
}

impl First {
    fn told(&mut self, turn: usize, doubt: Doubt) -> Doubt {
        self.waiting.insert(turn, doubt);
        while let Some(doubt) = self.waiting.remove(&self.next) {
            self.next += 1;
            if doubt.is_some() {
                self.next = usize::MAX;
                return doubt;
            }
        }
        None
    }
}

struct Search<'a> {
    memo: &'a cache::Memo,
    limits: Option<&'a cache::Limits<'a>>,
    purse: usize,
    heard: Option<Heard<'a>>,
    only: Option<usize>,
}

fn solved(drafts: Vec<Draft>, told: &mut Told, search: &Search) -> (Vec<String>, Answers) {
    let (mut texts, mut opens) = (Vec::new(), Vec::new());
    for (text, jobs, flow, goals) in drafts {
        opens.push(Open {
            jobs,
            flow: Mutex::new(flow),
            goals,
            owners: owners(&text),
            specs: OnceLock::new(),
            bare: OnceLock::new(),
        });
        texts.push(text);
    }
    let jobs = opens.iter().enumerate();
    let jobs = jobs.filter(|(d, _)| search.only.is_none_or(|k| k == *d));
    let jobs = jobs.flat_map(|(d, open)| (0..open.jobs.len()).map(move |at| (d, at)));
    let jobs = jobs.collect();
    let (answers, _) = searched(opens, jobs, told, search);
    (texts, answers)
}

fn searched(
    opens: Vec<Open>,
    jobs: Vec<(usize, usize)>,
    told: &mut Told,
    &Search {
        memo,
        purse,
        heard,
        limits,
        ..
    }: &Search,
) -> (Answers, Told) {
    let counts = opens.iter().map(|o| o.jobs.len()).collect::<Vec<_>>();
    let next = AtomicUsize::new(0);
    let first = Mutex::new(First::default());
    let answers = counts.iter().map(|&n| vec![None; n]).collect::<Vec<_>>();
    let answers = Mutex::new((answers, counts));
    let opens = opens.into_iter().map(|o| Mutex::new(Some(Arc::new(o))));
    let opens = opens.collect::<Vec<_>>();
    let found = Mutex::new((std::mem::take(told), BTreeMap::new()));
    let own = jobs.len().div_ceil(16);
    let board = Board::default();
    let left = Left::new(jobs.len());
    std::thread::scope(|scope| {
        for worker in 0..workers() {
            let (next, answers, jobs, opens) = (&next, &answers, &jobs, &opens);
            let (found, board, left) = (&found, &board, &left);
            let first = &first;
            scope.spawn(move || {
                let mut held = None::<(usize, Arc<Open>, Flow, Lean, bool)>;
                let take = || {
                    let turn = (worker < own && left.any())
                        .then(|| next.fetch_add(1, Ordering::Relaxed))?;
                    Some((turn, *jobs.get(turn)?))
                };
                while let Some((turn, (d, at))) = take() {
                    let _done = left.job();
                    let known = held.as_ref().filter(|h| h.0 == d);
                    if known.is_none_or(|(_, open, .., quiet)| *quiet != open.quiet(at)) {
                        drop(held.take());
                        let open = opens[d].lock().expect("solver").clone();
                        let open = open.expect("an open goal");
                        let flow = open.flow(at);
                        let lean = Lean::new(&flow);
                        let quiet = open.quiet(at);
                        held = Some((d, open, flow, lean, quiet));
                    }
                    let (_, open, flow, lean, quiet) = held.as_ref().expect("solver");
                    let (known, base, goal) = &open.jobs[at];
                    let shared = (purse == usize::MAX).then_some((board, (d, at)));
                    let stored = memo.edits.is_none().then(cache::session).flatten();
                    let salt = stored.as_ref().map_or(&[][..], |c| c.salt());
                    let specs = if *quiet { &open.bare } else { &open.specs };
                    let specs = specs.get_or_init(|| cache::definitions(flow));
                    let asked = (known, &base[..], goal);
                    let prepare = || {
                        let reach = Reach::of(lean, asked);
                        let order = reach.order(lean);
                        let question = Question::new(salt, specs, flow, asked, &order);
                        (reach, order, question)
                    };
                    let (existing, fresh);
                    let (reach, order, question) = match &memo.edits {
                        Some(edits) => {
                            existing = edits.question(at, &open.jobs[at], prepare);
                            &*existing
                        }
                        None => {
                            fresh = prepare();
                            &fresh
                        }
                    };
                    let paid = |purse: usize, (cost, answer): cache::Answer| match cost > purse {
                        true => Some(super::solve::STOPPED.to_string()),
                        false => answer,
                    };
                    let recalled = |question: &Question, purse: usize| {
                        let far = || {
                            let far = stored.as_ref()?;
                            let found = far.recall(question, &open.owners[at])?;
                            memo.learn(question, (found.0, found.1.as_deref()));
                            Some(found)
                        };
                        let found = memo.recall(question).or_else(far)?;
                        Some(paid(purse, found))
                    };
                    let learned = |question: &Question, answer: (usize, Option<&str>)| {
                        if let Some(cache) = &stored {
                            cache.learn(question, answer);
                        }
                        memo.learn(question, answer);
                    };
                    let before = flow.keeps().then(|| {
                        let specs = open.bare.get_or_init(|| {
                            let mut flow = flow.clone();
                            flow.keeping = false;
                            cache::definitions(&flow)
                        });
                        let question = Question::new(salt, specs, flow, asked, order);
                        memo.recall(&question).map(|found| paid(purse, found))
                    });
                    let before = before.flatten().filter(|a| !missed(a.as_deref()));
                    let mut answer =
                        before
                            .or_else(|| recalled(question, purse))
                            .unwrap_or_else(|| {
                                if memo.poor(question, purse) {
                                    return Some(super::solve::STOPPED.to_string());
                                }
                                let full = |text: &Option<String>| {
                                    text.as_deref() == Some(super::solve::FULL)
                                };
                                let run = || {
                                    let whole = &reach.flow(lean);
                                    let (mut answer, mut cost) =
                                        Solver::limited(whole, asked, purse, shared);
                                    let again = missed(answer.as_deref()) && cost <= purse;
                                    let again = again && !full(&answer);
                                    if let Some(plain) = again.then(|| reach.plain(lean)).flatten()
                                    {
                                        let left = purse - cost;
                                        let (found, more) =
                                            Solver::limited(&plain, asked, left, None);
                                        cost = cost.saturating_add(more);
                                        answer = found.filter(|t| !missed(Some(t))).or(answer);
                                    }
                                    (cost, answer)
                                };
                                let (cost, answer) = match (&memo.edits, limits) {
                                    (Some(edits), _) => {
                                        edits.search(question, &reach.terms(lean), purse, run)
                                    }
                                    (_, Some(limits)) => {
                                        limits.search(question, &reach.terms(lean), run)
                                    }
                                    _ => run(),
                                };
                                if full(&answer) {
                                    return answer;
                                }
                                match cost > purse {
                                    true => {
                                        memo.tire();
                                        memo.spend(question, purse);
                                    }
                                    false => learned(question, (cost, answer.as_deref())),
                                }
                                paid(purse, (cost, answer))
                            });
                    let full = answer.as_deref() == Some(super::solve::FULL);
                    if full {
                        memo.tire();
                    }
                    if flow.climbing && missed(answer.as_deref()) && !full {
                        let salt = [salt, b"climb"].concat();
                        let question = Question::new(&salt, specs, flow, asked, order);
                        let share = flow.share.min(purse);
                        let found = recalled(&question, share).unwrap_or_else(|| {
                            if memo.poor(&question, share) {
                                return None;
                            }
                            let (found, cost) = Solver::climbs(&reach.flow(lean), asked, share);
                            memo.spend(&question, share);
                            if cost > share {
                                memo.tire();
                            }
                            let found = found.filter(|_| cost <= share)?;
                            learned(&question, (cost, Some(&found)));
                            Some(found)
                        });
                        let found = found.filter(|text| !missed(Some(text)));
                        answer = found.or(answer);
                    }
                    if let Some(heard) = heard {
                        let doubt = missed(answer.as_deref()).then(|| open.doubt(at));
                        let word = first.lock().expect("solver").told(turn, doubt.flatten());
                        if let Some((n, text)) = word {
                            heard(n, &text);
                        }
                    }
                    let own = {
                        let (answers, left) = &mut *answers.lock().expect("solver");
                        answers[d][at] = answer;
                        left[d] -= 1;
                        (left[d] == 0).then(|| std::mem::take(&mut answers[d]))
                    };
                    if let Some(mut own) = own {
                        let Report { rows, spent, extra } =
                            open.tell(&mut own, memo.edits.as_deref());
                        let mut found = found.lock().expect("solver");
                        found.0.extend(rows);
                        for (n, more) in extra {
                            if let Some(text) = found.0.get_mut(&n) {
                                text.push_str(&more);
                            }
                        }
                        found.1.extend(spent);
                        drop(found);
                        answers.lock().expect("solver").0[d] = own;
                        opens[d].lock().expect("solver").take();
                        held = None;
                    }
                }
                drop(held);
                help(board, opens, left);
            });
        }
    });
    let (known, spent) = found.into_inner().expect("solver");
    *told = known;
    for (n, why) in &spent {
        if let Some(text) = told.get_mut(n).filter(|t| !t.contains(why)) {
            write!(text, "\u{1f}hint: {why}").unwrap();
        }
    }
    (answers.into_inner().expect("solver").0, spent)
}

struct Numbers(BTreeMap<(usize, usize), usize>);

impl Numbers {
    fn of_all(drafts: &[Draft]) -> Self {
        let rows = drafts.iter().enumerate();
        let rows = rows.flat_map(|(d, draft)| draft.3.iter().map(move |&(at, n)| ((d, at), n)));
        Self(rows.collect())
    }

    fn of(&self, unsolved: &[(usize, usize)]) -> Vec<usize> {
        let number = |at| self.0.get(at).copied().unwrap_or(0);
        unsolved.iter().map(number).collect()
    }
}

fn expand(drafts: Vec<Draft>, told: &mut Told, search: &Search) -> (String, Vec<(usize, usize)>) {
    let mut out = String::new();
    let (texts, answers) = solved(drafts, told, search);
    let rows = answers.iter().enumerate();
    let rows = rows.filter(|(d, _)| search.only.is_none_or(|k| k == *d));
    let rows = rows.flat_map(|(d, own)| own.iter().enumerate().map(move |(at, a)| (d, at, a)));
    let unsolved = rows.filter(|r| r.2.is_none()).map(|r| (r.0, r.1));
    let unsolved = unsolved.collect::<Vec<_>>();
    for (text, answers) in texts.into_iter().zip(answers) {
        let mut pieces = text.split('\0');
        out.push_str(pieces.next().unwrap_or_default());
        for piece in pieces {
            let (at, rest) = piece.split_once('\n').expect("proof job");
            match &answers[at.parse::<usize>().expect("proof job")] {
                Some(script) => settle(&mut out, script),
                None => writeln!(out, "  {TRY}").unwrap(),
            }
            out.push_str(rest);
        }
    }
    out.retain(|c| !matches!(c, '\u{4}' | '\u{5}'));
    (out, unsolved)
}

fn settle(out: &mut String, script: &str) {
    let named = |line: &str| {
        let rest = line.trim_start().strip_prefix("have ")?;
        let (name, rest) = rest.split_once(" \"")?;
        let text = rest.strip_suffix("\" { assumption }")?;
        let listed = name.starts_with("rule") || name.starts_with("path");
        listed.then(|| (name.to_string(), text.to_string()))
    };
    let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
    let mut count = HashMap::<&str, usize>::new();
    for name in script.split(word) {
        *count.entry(name).or_default() += 1;
    }
    let (mut lines, mut idle) = (String::new(), BTreeSet::new());
    for line in script.split_inclusive('\n') {
        match named(line.trim_end()) {
            Some((name, text)) if count.get(&name[..]) == Some(&1) => {
                idle.insert(text);
            }
            _ => lines.push_str(line),
        }
    }
    if let Some(at) = out.rfind("\ntheorem ").filter(|_| !idle.is_empty()) {
        let own = out.split_off(at);
        let mut rest = own.as_str();
        while let Some((before, after)) = rest.split_once('\u{4}') {
            let (text, after) = after.split_once('\u{5}').expect("a premise");
            out.push_str(before);
            let kept = !idle.contains(text) || lines.contains(text) || after.contains(text);
            rest = after;
            if kept {
                out.push_str(text);
            } else {
                rest = rest.strip_prefix(" ==> ").expect("a goal");
            }
        }
        out.push_str(rest);
    }
    out.push_str(&lines);
}

impl Part {
    pub(super) fn list(&self) -> impl Iterator<Item = Insn> + '_ {
        let flat = !self.code.flat.is_empty();
        let segments = self.code.placed.iter().filter(move |_| !flat);
        let segments = segments.map(|k| &self.code.segments[k]);
        let own = segments.flat_map(|segment| segment.code.iter().copied());
        self.code.flat.iter().copied().chain(own)
    }

    fn left(&self, now: &str, then: &str) -> Vec<String> {
        let left = self.code.left.iter();
        left.map(|(&j, &r)| format!("{} = {}", cell(now, r), cell(then, input(j))))
            .collect()
    }

    fn kept(&self) -> impl Iterator<Item = Reg> + '_ {
        self.code.kept.iter().copied()
    }
}

fn fused(code: &Code) -> BTreeSet<usize> {
    let segments = code.segments.values();
    let links = segments.flat_map(|s| {
        let arms = s.choice.iter().flat_map(|c| c.arms);
        let links = s.chain.iter().flat_map(|c| c.links.iter().copied());
        let tests = s.table.iter().flat_map(|t| t.links.iter().copied());
        links
            .chain(arms)
            .chain(tests)
            .chain(s.following)
            .collect::<Vec<_>>()
    });
    links.chain(code.dead.iter().copied()).collect()
}

impl Writer<'_> {
    fn line(&mut self, text: impl AsRef<str>) {
        self.out.push_str("  ");
        self.out.push_str(text.as_ref());
        self.out.push('\n');
    }

    fn start_execution(&self) -> &str {
        &self.behavior.entry
    }

    fn link_address(&self, k: usize) -> Option<String> {
        let t = super::adopt::through()?;
        let start = self.code.segments[&k].offset;
        (start >= t.split).then(|| place(t.call + 4))
    }

    fn transfer_link(&mut self, at: usize) -> bool {
        let Some(t) = super::adopt::through() else {
            return false;
        };
        let next = place(t.call + 4);
        if at == t.call {
            let pc = t.address(at);
            let distance = (t.other as u64).wrapping_sub(pc as u64);
            let target = place(t.split);
            self.line(format!("apply transfer_call \"{distance}\" \"{next}\" \"{target}\" {{ assumption }} {{ apply wadd_small >> arith }}"));
            if pc < t.other {
                self.line("{ apply wadd_small >> arith }");
            } else {
                self.line(format!("{{ unfold [WADD_def, WORD_def]; apply arith_mod \"p + {pc} + {distance}\" \"18446744073709551616\" \"1\" \"{target}\" >> arith }}"));
            }
            return true;
        }
        if t.resumes.contains(&at) {
            self.line(format!(
                "apply return_home \"{next}\" {{ assumption }} {{ simp [UPDATE_def] }}"
            ));
            return true;
        }
        false
    }

    fn comparison(&self, k: usize) -> Option<[String; 3]> {
        let prior = self.code.segments[&k].comparison?;
        let [a, b] = [prior.a, prior.b].map(|x| self.flow.show(x, &plain));
        let sf = u8::from(prior.wide);
        Some([
            format!("z = ({a} = {b})"),
            format!("c = ({b} <= {a})"),
            format!("(nf <=> vf) = (turned_up {sf} {b} <= turned_up {sf} {a})"),
        ])
    }

    fn states(&mut self) {
        for k in self.flow.order.clone() {
            let segment = &self.code.segments[&k];
            let (vars, typed) = (self.vars(k, &plain), self.typed(k));
            let mut facts = Vec::new();
            if let Some(link) = self.link_address(k) {
                facts.push(format!("u 30 = {link}"));
            }
            if let Some(anchor) = self.behavior.anchors.get(&k) {
                facts.push(anchor.clone());
            }
            if let Some(at) = self.behavior.at.get(&k) {
                facts.push(at.clone());
            }
            for (x, r) in self.entries(k) {
                facts.push(match self.flow.wide.contains(&x) {
                    true => {
                        let (left, right) = self.seat("u", x, r);
                        format!("{left} = {right}")
                    }
                    false => format!("{} = {}", self.held(r), self.flow.show(x, &plain)),
                });
            }
            facts.extend(self.kept().iter().map(|&r| same("u", "r", r)));
            if let Some(flags) = self.comparison(k) {
                facts.extend(flags);
            }
            if self.gliding(k) {
                facts.extend(self.lits("u").into_iter().map(|l| l.1));
            }
            facts.push(format!("({})", self.saved(self.lowered(k))));
            if self.tall {
                facts.push(format!("u 31 = {}", self.low(k)));
                facts.push("still H (r 31) deep G".into());
            }
            let (ghost, given, more) = (self.ghosts(), self.ghost(), self.more());
            let lead = match ghost.as_str() {
                "" => String::new(),
                ghost => format!("{} ", ghost.trim_start()),
            };
            let at = self.positions.address(segment.offset + 4 * self.begins(k));
            let memory = self.memory(self.flow.blocks[k].memory, &plain);
            let memory = self.veiled("deep", &memory);
            writeln!(
                self.out,
                r#"
define at{k}{ghost} p (r:num -> num) (h:num -> num){typed} s =
  ?u z c nf vf{more}. s = Mach u z c {at} {memory} nf vf /\ {};
theorem arrive{k}: !{lead}p r h{typed} u z c nf vf{more}. {} ==> at{k}{given} p r h{vars} (Mach u z c {at} {memory} nf vf)
proof
  intro; unfold [at{k}_def]; exists "u"; exists "z"; exists "c"; exists "nf"; exists "vf"{}
  conjs >> {{ assumption | simp }}
qed"#,
                facts.join(" /\\ "),
                facts.join(" ==> "),
                if self.tall { "; exists \"deep\"" } else { "" },
            )
            .unwrap();
        }
    }

    fn tagged(&self, tag: usize) -> String {
        let mut names = HashMap::new();
        names.insert("prefix_store".into(), format!("prefix_store{tag}"));
        for k in 0..self.flow.blocks.len() {
            for stem in [
                "at",
                "arrive",
                "go",
                "step",
                "cross",
                "part",
                "pick",
                "sift",
                "slide",
                "climb",
                "primea",
                "primeb",
                "primec",
                "primed",
                "primee",
                "span",
                "span_path",
            ] {
                names.insert(format!("{stem}{k}"), format!("{stem}{tag}_{k}"));
            }
        }
        let names = names.iter().map(|(a, b)| (a.as_str(), b.clone())).collect();
        rename(&names, &self.out)
    }

    fn kept(&self) -> Vec<Reg> {
        match self.private {
            Some(_) => self.code.kept.clone(),
            None => Vec::new(),
        }
    }

    fn saved(&self, lowered: bool) -> String {
        let link = if self.code.linked {
            "~(j = 30) ==> "
        } else {
            ""
        };
        let low = if lowered { "~(j = 31) ==> " } else { "" };
        let extra = super::adopt::window()
            .into_iter()
            .flat_map(|w| &w.clobbers)
            .map(|r| format!("~(j = {r}) ==> "))
            .collect::<String>();
        format!("!j. 16 <= j ==> ~scratch j ==> {link}{low}{extra}u j = r j")
    }

    fn admitted(&self) -> String {
        match self.private {
            Some(tag) if self.arrays || self.sunk() => format!("hold{tag}{}", self.ghost()),
            Some(tag) => format!("need{tag}{}", self.ghost()),
            None => self.accepted(),
        }
    }

    fn goal(&self) -> String {
        match self.private {
            Some(tag) if self.arrays => format!("(over{tag}{} r h)", self.frames()),
            Some(tag) if self.behavior.private_history => format!("(done{tag} prior r h)"),
            Some(tag) if self.behavior.events && !self.top => format!("(done{tag} log r h)"),
            Some(tag) => format!("(done{tag}{} r h)", self.frames()),
            None if super::adopt::window().is_some() => "(window_end p r h)".into(),
            None if self.positions.byte.is_some() => "(search_expected a0 r h)".into(),
            None => "(expected r h)".into(),
        }
    }

    fn bindings(&self, k: usize, names: Names) -> String {
        self.scope[&k]
            .iter()
            .map(|&p| format!(" {}", names(Slot::Param(p))))
            .collect::<String>()
            + self.prior()
    }

    fn vars(&self, k: usize, names: Names) -> String {
        self.bindings(k, names) + self.journal()
    }

    fn typed(&self, k: usize) -> String {
        let short = !self.tall && self.scope[&k].len() < 20 && self.flow.blocks[k].state.is_empty();
        let heaps = self.heaps();
        let vars = self.scope[&k].iter().map(|&p| plain(Slot::Param(p)));
        vars.map(|v| match heaps.contains(&v) {
            true => format!(" ({v}:num -> num)"),
            false if short => format!(" {v}"),
            false => format!(" ({v}:num)"),
        })
        .collect::<String>()
            + self.prior_type()
            + self.journal_type()
    }

    fn sequence(&self) -> Vec<usize> {
        fn visit(flow: &Flow, k: usize, seen: &mut BTreeSet<usize>, out: &mut Vec<usize>) {
            if !seen.insert(k) {
                return;
            }
            for to in flow.blocks[k].targets() {
                visit(flow, to, seen, out);
            }
            out.push(k);
        }
        let mut out = Vec::new();
        visit(
            self.flow,
            self.flow.order[0],
            &mut BTreeSet::new(),
            &mut out,
        );
        out
    }

    fn memory(&self, x: Option<Term>, names: Names) -> String {
        x.map_or_else(|| "h".into(), |x| self.flow.show(x, names))
    }

    fn mask(&self) -> String {
        self.law.signature.write_set().unwrap_or_default()
    }

    fn known(&self, k: usize) -> Known {
        let mut known = self.flow.known(k, &self.scope[&k]);
        known.mask = self.mask();
        known.live = self.flow.blocks[k]
            .memory
            .into_iter()
            .filter(|&m| self.flow.node(m) != Node::Memory)
            .collect();
        known.fixed = self
            .law
            .signature
            .placed()
            .filter(|b| !self.law.signature.writes(b.region))
            .map(|b| (b.region, self.law.signature.excludes(b.region)))
            .collect();
        known
    }

    fn renaming<'b>(&'b self, h: usize, letter: char) -> impl Fn(Slot) -> String + 'b {
        move |slot| match slot {
            Slot::Param(p) if self.flow.blocks[h].owned().any(|q| q == p) => {
                format!("{letter}{p}")
            }
            slot => plain(slot),
        }
    }

    fn own(&self, h: usize, names: Names) -> String {
        self.flow.blocks[h]
            .owned()
            .map(|p| names(Slot::Param(p)) + " ")
            .collect()
    }

    fn again(&self, h: usize, letter: char, state: &str, limit: Option<&str>) -> String {
        let names = self.renaming(h, letter);
        let mut terms = Vec::new();
        match limit {
            Some(limit) => terms.push(format!("{} = {limit}", self.flow.rank(h, &names))),
            None => terms.push(format!(
                "{} < {}",
                self.flow.rank(h, &names),
                self.flow.rank(h, &plain)
            )),
        }
        terms.extend(self.known(h).texts(self.flow, &names));
        let (history, run) = match (self.behavior.events, limit) {
            (false, _) => ("", "returns f R W"),
            (true, Some(_)) => ("history ", "resume_events history"),
            (true, None) => ("resumed ", "resume_events resumed"),
        };
        terms.push(format!(
            "at{h}{} p r h{} {history}{state}",
            self.ghost(),
            self.bindings(h, &names)
        ));
        format!(
            "!{}{history}{state}. {} ==> {run} {state} {}",
            self.own(h, &names),
            terms.join(" ==> "),
            self.goal()
        )
    }

    fn premises(&self, k: usize, inside: bool) -> Vec<String> {
        let mut out = vec![
            format!("{} R W r h", self.admitted()),
            self.whole(),
            self.positions.limit(self.code.own),
        ];
        out.extend(self.positions.bound());
        out.extend(self.past());
        let known = self.known(k);
        let mut texts = known.texts(self.flow, &plain);
        if self.merged(k) {
            texts[known.claims.len() + known.cases.len() - 1] = format!("merge{k} r");
        }
        out.extend(texts);
        out.push(format!(
            "at{k}{} p r h{} s",
            self.ghost(),
            self.vars(k, &plain)
        ));
        for &h in &self.flow.blocks[k].loops {
            if h != k || inside {
                out.push(format!("({})", self.again(h, 'y', "q", None)));
            }
        }
        out
    }

    fn applied(&mut self, index: usize, list: usize, j: usize) -> String {
        let name = format!("{}_{j} \"h\"", self.flow.lemmas[index].name);
        self.using(&name, index, list, j, "")
    }

    fn repeated(&mut self, index: usize, list: usize, j: usize) -> String {
        let word = self.flow.lemmas[index].induction.expect("checked");
        let first = self.flow.actual_word(list, word).expect("a word");
        let first = self.flow.show(first, &plain);
        let name = format!("again_{j} \"{first}\"");
        self.using(&name, index, list, j, &format!(" {TRY}"))
    }

    fn using(&mut self, name: &str, index: usize, list: usize, j: usize, first: &str) -> String {
        let near = self.guarded.iter().rev().take(8).cloned();
        let near = near.collect::<Vec<_>>();
        self.flow.using(name, (index, list, j), first, &near)
    }

    fn lemmas(&mut self) -> Result<(), String> {
        for index in placed(&self.flow.lemmas) {
            let lemma = self.flow.lemmas[index].clone();
            let first = self.flow.nodes.len();
            heap::at(lemma.line);
            let ways = Reasoning::ways(&lemma.steps);
            if ways > WAYS {
                let (line, name) = (lemma.line, lemma.name.trim_start_matches("lemma_"));
                return Err(format!("line {line}: the lemma '{name}' has more than {WAYS} ways through its `if`s, and each is proved on its own; put some of them into a lemma of their own"));
            }
            if lemma.keeps.is_some() {
                write!(self.out, "\u{2}{}_0\u{2}", lemma.name).unwrap();
            }
            if lemma.locates() {
            } else if let Some(rule) = lemma.rule {
                self.closed(&lemma, rule);
            } else if lemma.steps.iter().any(|s| s.calls(index)) {
                self.joint(index, &lemma);
            } else if lemma.induction.is_some() && lemma.ensures.len() > 1 {
                self.shared(index, &lemma);
            } else {
                for j in 0..lemma.ensures.len() {
                    self.lemma(index, &lemma, j);
                }
            }
            if lemma.keeps.is_some() {
                self.out.push('\u{3}');
            }
            self.spans.push(self.jobs.len());
            if lemma.joins.is_some() {
                let last = self.flow.nodes.len();
                self.flow.apart.push((first, last));
            }
        }
        Ok(())
    }

    fn closed(&mut self, lemma: &Proved, rule: (usize, usize)) {
        let all = (0..lemma.words).map(|w| format!(" a{w}"));
        writeln!(
            self.out,
            "theorem {}_0: !(h:num -> num){}. {}\nproof\n  {}\n{}qed",
            lemma.name,
            all.collect::<String>(),
            self.statement(lemma, 0),
            "intro1; "
                .repeat(1 + lemma.words + lemma.requires.len())
                .trim_end(),
            self.flow.derived(rule),
        )
        .unwrap();
    }

    fn statement(&self, lemma: &Proved, j: usize) -> String {
        let mut parts = lemma
            .requires
            .iter()
            .map(|c| self.flow.announce(c, &plain))
            .collect::<Vec<_>>();
        parts.push(self.flow.announce(&lemma.ensures[j], &plain));
        parts.join(" ==> ")
    }

    fn enter(lemma: &Proved, j: usize, outer: usize) -> String {
        let claim = &lemma.ensures[j];
        match claim.bound {
            Some(_) if claim.goal.1 == crate::model::Cmp::Ne => {
                let count = outer + lemma.requires.len();
                vec!["intro1"; count].join("; ")
            }
            _ => "intro".into(),
        }
    }

    fn binders(&self, index: usize, skip: Option<usize>, text: &str) -> String {
        let kinds = &self.flow.lemmas[index].kinds;
        let named = text
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .collect::<BTreeSet<_>>();
        let words = super::spec::typed(kinds).into_iter().enumerate();
        words
            .filter(|(w, _)| Some(*w) != skip)
            .map(
                |(w, typed)| match named.contains(format!("a{w}").as_str()) {
                    true => format!(" a{w}"),
                    false => format!(" {typed}"),
                },
            )
            .collect()
    }

    fn joint(&mut self, index: usize, lemma: &Proved) {
        let n = self.count;
        self.count += 1;
        let word = lemma.induction.expect("checked");
        let name = &lemma.name;
        let texts = |flow: &Flow| {
            let ends = lemma.ensures.iter().map(|c| flow.announce(c, &plain));
            ends.collect::<Vec<_>>()
        };
        let ends = texts(self.flow);
        for end in &ends {
            writeln!(self.origins, "{n}\t{}\tLemma\t{end}", lemma.line).unwrap();
        }
        let needs = lemma
            .requires
            .iter()
            .map(|c| self.flow.announce(c, &plain) + " ==> ")
            .collect::<String>();
        let tail = |k: usize| {
            let parts = ends[k..].iter().map(|e| format!("({e})"));
            parts.collect::<Vec<_>>().join(" /\\ ")
        };
        let rest = (0..lemma.words).filter(|w| *w != word);
        let others = self.binders(index, Some(word), &format!("{needs}{}", tail(0)));
        let given = rest.map(|w| format!(" \"a{w}\"")).collect::<String>();
        let whole = format!("(!{}. {needs}({}))", others.trim_start(), tail(0));
        let at = |text: &str, value: &str| {
            let bindings = HashMap::from([(format!("a{word}"), value.to_string())]);
            let bindings = bindings.iter().map(|(k, v)| (k.as_str(), v.clone()));
            rename(&bindings.collect(), text)
        };
        let zero = self.flow.constant(0);
        let one = self.flow.constant(1);
        let before = self.flow.term(Node::Arg(FORMAL + word));
        let next = self.flow.term(Node::Add(before, one));
        let mut again = String::new();
        let open = if ends.len() > 1 { "cases tail0; " } else { "" };
        for (j, end) in ends.iter().enumerate() {
            let others = self.binders(index, Some(word), &format!("{needs}{end}"));
            writeln!(
                again,
                "    have again_{j} \"!m0{others}. m0 <= a{word} ==> {}\"\n    {{ intro; have inner \"{}\" {{ apply past {{ assumption }} }}; have tail0 \"{}\" {{ apply inner{given} >> assumption }}; {open}have piece \"{}\" {{ assumption }}; {{ assumption | {{ apply piece >> assumption }} }} }}",
                at(&format!("{needs}{end}"), "m0"),
                at(&whole, "m0"),
                at(&tail(0), "m0"),
                at(end, "m0"),
            )
            .unwrap();
        }
        let mut cases = Vec::new();
        for (descent, step) in [((word, zero), false), ((word, next), true)] {
            let mut out = String::new();
            for j in 0..ends.len() {
                let split = if j + 1 < ends.len() {
                    "    split\n"
                } else {
                    ""
                };
                let script = self.situation(index, lemma, j, Some(descent), step);
                writeln!(out, "{split}    {{\n{script}    }}").unwrap();
            }
            cases.push(out);
        }
        writeln!(
            self.out,
            "theorem checked_{n}: !(h:num -> num). !a{word}. {whole}\nproof\n  intro1\n  have zero \"{}\"\n  {{ intro\n{}  }}\n  have step \"!a{word}. (!m0. m0 <= a{word} ==> {}) ==> {}\"\n  {{ intro1; intro1; have past \"!m0. m0 <= a{word} ==> {}\" {{ assumption }}\n{again}    intro\n{}  }}\n  apply strong_up >> assumption\nqed",
            at(&whole, "0"),
            cases[0],
            at(&whole, "m0"),
            at(&whole, &format!("(a{word} + 1)")),
            at(&whole, "m0"),
            cases[1],
        )
        .unwrap();
        for (j, end) in ends.iter().enumerate() {
            let all = self.binders(index, None, &format!("{needs}{end}"));
            writeln!(
                self.out,
                "theorem {name}_{j}: !(h:num -> num){all}. {needs}{end}\nproof intro; have tail0 \"{}\" {{ apply checked_{n} \"h\" \"a{word}\"{given} >> assumption }}; {open}have piece \"{end}\" {{ assumption }}; {{ assumption | {{ apply piece >> assumption }} }} qed",
                tail(0),
            )
            .unwrap();
        }
    }

    fn shared(&mut self, index: usize, lemma: &Proved) {
        let word = lemma.induction.expect("checked");
        let name = &lemma.name;
        let rest = (0..lemma.words).filter(|w| *w != word);
        let given = rest.map(|w| format!(" \"a{w}\"")).collect::<String>();
        let at = |text: &str, value: &str| {
            let bindings = HashMap::from([(format!("a{word}"), value.to_string())]);
            let bindings = bindings.iter().map(|(k, v)| (k.as_str(), v.clone()));
            rename(&bindings.collect(), text)
        };
        let count = lemma.ensures.len();
        let texts = (0..count).map(|j| self.statement(lemma, j));
        let texts = texts.collect::<Vec<_>>();
        let wholes = texts
            .iter()
            .map(|t| match self.binders(index, Some(word), t) {
                others if others.is_empty() => format!("({t})"),
                others => format!("(!{}. {t})", others.trim_start()),
            });
        let wholes = wholes.collect::<Vec<_>>();
        let zero = self.flow.constant(0);
        let one = self.flow.constant(1);
        let before = self.flow.term(Node::Arg(FORMAL + word));
        let next = self.flow.term(Node::Add(before, one));
        let more = format!("(a{word} + 1)");
        let past = wholes.iter().map(|w| format!("{w} ==> "));
        let past = past.collect::<String>();
        let intros = "intro1; ".repeat(lemma.words + 1);
        let enter = "intro1; ".repeat(lemma.requires.len());
        let mut numbers = Vec::new();
        for (j, text) in texts.iter().enumerate() {
            let n = self.count;
            self.count += 1;
            numbers.push(n);
            let others = self.binders(index, Some(word), text);
            let end = self.flow.announce(&lemma.ensures[j], &plain);
            writeln!(self.origins, "{n}\t{}\tLemma\t{end}", lemma.line).unwrap();
            let known = Known {
                claims: lemma.requires.clone(),
                ..Known::default()
            };
            let held = std::mem::replace(&mut self.flow.titles.formal, lemma.titles.clone());
            let shown = self
                .flow
                .warn(&self.doubtful, &known, &[], &lemma.ensures[j]);
            self.flow.titles.formal = held;
            self.told.insert(n, shown);
            self.flow.titles.steps.insert(n, lemma.titles.clone());
            let first = self.situation(index, lemma, j, Some((word, zero)), false);
            let step = self.situation(index, lemma, j, Some((word, next)), true);
            let mut held = String::new();
            for (i, whole) in wholes.iter().enumerate() {
                writeln!(held, "  intro1; have past{i} \"{whole}\" {{ assumption }}").unwrap();
            }
            writeln!(
                self.out,
                "theorem extract_{n}: !(h:num -> num){others}. {}\nproof\n  {}{enter}\n{first}qed\ntheorem checked_{n}: !(h:num -> num) a{word}{others}. {past}{}\nproof\n  {}\n{held}  {enter}\n{step}qed",
                at(text, "0"),
                "intro1; ".repeat(lemma.words),
                at(text, &more),
                intros.trim_end(),
            )
            .unwrap();
        }
        let join = |value: &str| {
            let parts = wholes.iter().map(|w| at(w, value));
            parts.collect::<Vec<_>>().join(" /\\ ")
        };
        let whole = join(&format!("a{word}"));
        let (mut zeros, mut steps) = (String::new(), String::new());
        for (j, (n, whole)) in numbers.iter().zip(&wholes).enumerate() {
            let enter = Self::enter(lemma, j, lemma.words - 1);
            writeln!(
                zeros,
                "    have part \"{}\" {{ {enter}; apply extract_{n} \"h\"{given} >> assumption }}",
                at(whole, "0")
            )
            .unwrap();
            writeln!(steps, "    have part \"{}\" {{ {enter}; apply checked_{n} \"h\" \"a{word}\"{given} >> assumption }}", at(whole, &more)).unwrap();
        }
        let own = numbers[0];
        writeln!(
            self.out,
            "theorem {name}_whole{own}: !(h:num -> num) a{word}. {whole}\nproof\n  intro1\n  have zero \"{}\"\n  {{\n{zeros}    conjs >> assumption }}\n  have step \"!a{word}. {whole} ==> {}\"\n  {{ intro1; intro1\n{steps}    conjs >> assumption }}\n  cases zero; apply count_up >> assumption\nqed",
            join("0"),
            join(&more),
        )
        .unwrap();
        for (j, (text, whole)) in texts.iter().zip(&wholes).enumerate() {
            let all = self.binders(index, None, text);
            writeln!(
                self.out,
                "theorem {name}_{j}: !(h:num -> num){all}. {text}\nproof {}; note both {name}_whole{own} \"h\" \"a{word}\"; cases both; have part \"{whole}\" {{ assumption }}; apply part{given} >> assumption qed",
                Self::enter(lemma, j, 1 + lemma.words)
            )
            .unwrap();
        }
    }

    fn lemma(&mut self, index: usize, lemma: &Proved, j: usize) {
        let n = self.count;
        self.count += 1;
        let Proved { name, words, .. } = lemma;
        let text = self.statement(lemma, j);
        let all = self.binders(index, None, &text);
        writeln!(
            self.origins,
            "{n}\t{}\tLemma\t{}",
            lemma.line,
            self.flow.announce(&lemma.ensures[j], &plain)
        )
        .unwrap();
        let known = Known {
            claims: lemma.requires.clone(),
            ..Known::default()
        };
        let held = std::mem::replace(&mut self.flow.titles.formal, lemma.titles.clone());
        let shown = self
            .flow
            .warn(&self.doubtful, &known, &[], &lemma.ensures[j]);
        self.flow.titles.formal = held;
        self.told.insert(n, shown);
        self.flow.titles.steps.insert(n, lemma.titles.clone());
        let quote = |w: usize| format!(" \"a{w}\"");
        let Some(word) = lemma.induction else {
            let given = (0..*words).map(quote).collect::<String>();
            let script = self.situation(index, lemma, j, None, false);
            writeln!(self.out, "theorem checked_{n}: !(h:num -> num){all}. {text}\nproof\n  {}\n{script}qed\ntheorem {name}_{j}: !(h:num -> num){all}. {text}\nproof {}; apply checked_{n} \"h\"{given} >> assumption qed", "intro1; ".repeat(1 + words + lemma.requires.len()), Self::enter(lemma, j, 1 + lemma.words)).unwrap();
            return;
        };
        let others = self.binders(index, Some(word), &text);
        let given = (0..*words)
            .filter(|w| *w != word)
            .map(quote)
            .collect::<String>();
        let zero = self.flow.constant(0);
        let one = self.flow.constant(1);
        let before = self.flow.term(Node::Arg(FORMAL + word));
        let next = self.flow.term(Node::Add(before, one));
        let first = self.situation(index, lemma, j, Some((word, zero)), false);
        let step = self.situation(index, lemma, j, Some((word, next)), true);
        let enter = "intro1; ".repeat(lemma.requires.len());
        let swap = |value: &str| {
            let bindings = HashMap::from([(format!("a{word}"), value.to_string())]);
            let bindings = bindings
                .iter()
                .map(|(k, v)| (k.as_str(), v.clone()))
                .collect();
            rename(&bindings, &text)
        };
        writeln!(
            self.out,
            "theorem checked_{n}: !(h:num -> num){others}. !a{word}. {text}\nproof\n  {}\n  have zero \"{}\"\n  {{ {enter}\n{first}  }}\n  have step \"!a{word}. ({text}) ==> ({})\"\n  {{ intro1; intro1; {enter}\n{step}  }}\n  apply count_up >> assumption\nqed\ntheorem {name}_{j}: !(h:num -> num){all}. {text}\nproof {}; apply checked_{n} \"h\"{given} \"a{word}\" >> assumption qed",
            "intro1; ".repeat(*words).trim_end(),
            swap("0"),
            swap(&format!("(a{word} + 1)")),
            Self::enter(lemma, j, 1 + lemma.words),
        )
        .unwrap();
    }

    fn situation(
        &mut self,
        index: usize,
        lemma: &Proved,
        j: usize,
        descent: Option<(usize, Term)>,
        step: bool,
    ) -> String {
        let joint = lemma.steps.iter().any(|s| s.calls(index));
        self.flow.titles.turn = descent.map(|(word, _)| {
            let own = &lemma.titles[word];
            match step {
                true => format!("this is the step of the induction, from {own} to {own} + 1"),
                false => format!("this is the start of the induction, where {own} is 0"),
            }
        });
        let same = self.flow.identity(&lemma.kinds);
        let mut known = Known::default();
        let mut out = String::new();
        for claim in &lemma.requires {
            let claim = self.flow.rebase_claim(claim, same, descent);
            let text = self.flow.announce(&claim, &plain);
            writeln!(out, "    have given \"{text}\" {TRY}").unwrap();
            known.claims.push(claim);
        }
        if step && !joint {
            let several = lemma.ensures.len() > 1;
            if !several {
                let past = self.statement(lemma, j);
                writeln!(out, "    have past \"{past}\" {{ assumption }}").unwrap();
            }
            let mut guards = Vec::new();
            for need in &lemma.requires {
                if need.is_plain() {
                    guards.push(need.goal);
                    continue;
                }
                let text = self.flow.announce(need, &plain);
                let script = self
                    .search(&known, &[], need)
                    .unwrap_or_else(|| format!("  {TRY}\n"));
                writeln!(
                    out,
                    "    have prior \"{text}\"\n    {{ intro\n{script}    }}"
                )
                .unwrap();
            }
            let word = lemma.induction.expect("checked");
            let given = (0..lemma.words).filter(|w| *w != word);
            let given = given.map(|w| format!(" \"a{w}\"")).collect::<String>();
            let others = (0..lemma.ensures.len()).filter(|&i| i != j);
            for i in std::iter::once(j).chain(others) {
                let past = match several {
                    true => format!("past{i}{given}"),
                    false => "past".to_string(),
                };
                let mut claim = lemma.ensures[i].clone();
                let mut own = guards.clone();
                own.append(&mut claim.guards);
                claim.guards = own;
                let text = self.flow.announce(&claim, &plain);
                let unlike = match claim.goal.1 {
                    crate::model::Cmp::Ne => {
                        let count = claim.guards.len() + if claim.bound.is_some() { 3 } else { 0 };
                        let open = "intro1; ".repeat(count);
                        format!(" | {{ {open}apply {past} >> {TRY} }}")
                    }
                    _ => String::new(),
                };
                writeln!(
                    out,
                    "    have before \"{text}\" {{ assumption | {{ intro; apply {past} >> {TRY} }} | {{ apply {past} >> {TRY} }}{unlike} }}"
                )
                .unwrap();
                match i == j {
                    true => known.claims.push(claim),
                    false => known.late.push(claim),
                }
            }
        }
        let goal = self.flow.rebase_claim(&lemma.ensures[j], same, descent);
        let base = descent.is_some() && !step && self.solve && !lemma.steps.is_empty();
        let brief = base
            .then(|| Solver::new(&mut self.flow.clone()).briefly(&known, &goal))
            .flatten();
        if let Some(script) = brief {
            self.conclude(&goal, &script, &mut out);
        } else {
            out.push_str(&self.reason(index, known, &lemma.steps, &goal, descent, step));
        }
        self.flow.titles.turn = None;
        out
    }

    fn conclude(&self, goal: &Claim, script: &str, out: &mut String) {
        let text = self.flow.announce(goal, &plain);
        let open = if goal.is_plain() { "" } else { "  intro\n" };
        writeln!(
            out,
            "    have done \"{text}\"\n    {{\n{open}{script}    }}\n    {{ {TRY} | {{ simp [add_assoc] >> {TRY} }} | {{ intro; apply done >> {TRY} }} }}"
        )
        .unwrap();
    }

    fn reason(
        &mut self,
        index: usize,
        mut known: Known,
        steps: &[Reasoning],
        goal: &Claim,
        descent: Option<(usize, Term)>,
        step: bool,
    ) -> String {
        let same = self.flow.identity(&self.flow.lemmas[index].kinds.clone());
        let mut out = String::new();
        let Some((first, rest)) = steps.split_first() else {
            let script = self
                .search(&known, &[], goal)
                .unwrap_or_else(|| format!("  {TRY}\n"));
            self.conclude(goal, &script, &mut out);
            return out;
        };
        let (callee, list, bound) = match first {
            Reasoning::State(line, claim) => {
                let claim = self.flow.rebase_claim(claim, same, descent);
                let text = self.flow.announce(&claim, &plain);
                let script = self.search(&known, &[], &claim);
                if script.is_some() {
                    let n = self.count;
                    self.count += 1;
                    writeln!(self.origins, "{n}\t{line}\tStep\t{text}").unwrap();
                    self.goals.push((self.jobs.len() - 1, n));
                    let titles = self.flow.lemmas[index].titles.clone();
                    self.flow.titles.steps.insert(n, titles);
                }
                let script = script.unwrap_or_else(|| format!("  {TRY}\n"));
                let open = if claim.is_plain() { "" } else { "  intro\n" };
                writeln!(
                    out,
                    "    have stated \"{text}\"\n    {{\n{open}{script}    }}"
                )
                .unwrap();
                known.claims.push(claim);
                out.push_str(&self.reason(index, known, rest, goal, descent, step));
                return out;
            }
            Reasoning::Call(callee, list, bound) => (*callee, *list, *bound),
            Reasoning::Case(fact, yes, no) => {
                let mut real = |x: Term| self.flow.rebase(x, same, descent);
                let fact = Fact(real(fact.0), fact.1, real(fact.2));
                let fact = match fact.1 {
                    crate::model::Cmp::Ne => fact.invert(),
                    _ => fact,
                };
                let swapped =
                    matches!(first, Reasoning::Case(f, ..) if f.1 == crate::model::Cmp::Ne);
                let (yes, no) = if swapped { (no, yes) } else { (yes, no) };
                writeln!(out, "    cases \"{}\"", self.flow.state(fact, &plain)).unwrap();
                for (side, own) in [(fact, yes), (fact.invert(), no)] {
                    let text = self.flow.state(side, &plain);
                    let mut known = known.clone();
                    known.claims.push(side.into());
                    let steps = own.iter().chain(rest).cloned().collect::<Vec<_>>();
                    let inner = self.reason(index, known, &steps, goal, descent, step);
                    writeln!(
                        out,
                        "    {{\n    have given \"{text}\" {TRY}\n{inner}    }}"
                    )
                    .unwrap();
                }
                return out;
            }
        };
        let again = callee == index;
        if again && !step {
            return self.reason(index, known, rest, goal, descent, step);
        }
        let list = self.flow.rebase_list(list, same, descent);
        let mut real = |x: Term| self.flow.rebase(x, same, descent);
        let bound = bound.map(|(p, lo, hi)| (p, real(lo), real(hi)));
        let called = self.flow.lemmas[callee].clone();
        let mut needs = called.requires.clone();
        if let Some((word, _)) = descent.filter(|_| again) {
            let less = self.flow.term(Node::Arg(FORMAL + word));
            let more = self.flow.actual_word(list, word).expect("a word");
            needs.insert(0, Fact(more, crate::model::Cmp::Le, less).into());
        }
        for (i, claim) in needs.iter().enumerate() {
            let claim = match again && i == 0 {
                true => claim.clone(),
                false => self.flow.rebase_claim(claim, list, None),
            };
            let claim = self.flow.spread_claim(claim, bound).expect("checked");
            let text = self.flow.announce(&claim, &plain);
            if self.solve {
                let role = self.flow.titles.roles.entry(self.jobs.len());
                let own = called.name.trim_start_matches("lemma_");
                role.or_default()
                    .push(format!("the call of '{own}' needs it"));
            }
            let script = self
                .search(&known, &[], &claim)
                .unwrap_or_else(|| format!("  {TRY}\n"));
            let open = if claim.is_plain() { "" } else { "  intro\n" };
            writeln!(
                out,
                "    have given \"{text}\"\n    {{\n{open}{script}    }}"
            )
            .unwrap();
            known.claims.push(claim);
        }
        for (i, claim) in called.ensures.iter().enumerate() {
            let own = claim.bound.is_none();
            let claim = self.flow.rebase_claim(claim, list, None);
            let claim = self.flow.spread_result(claim, bound).expect("checked");
            let text = self.flow.announce(&claim, &plain);
            let mut proof = match again {
                true => self.repeated(callee, list, i),
                false => self.applied(callee, list, i),
            };
            if own && claim.bound.is_some() {
                proof = format!("intro; {proof}");
            }
            writeln!(out, "    have learned \"{text}\" {{ {proof} }}").unwrap();
            known.claims.push(claim);
        }
        out.push_str(&self.reason(index, known, rest, goal, descent, step));
        out
    }

    fn feedback(mut self, probe: &Probe) -> Result<String, String> {
        self.slides()?;
        let fused = fused(self.code);
        for k in self.sequence().into_iter().filter(|k| !fused.contains(k)) {
            let line = self.flow.blocks[k].line;
            heap::at(line);
            let called = self.flow.called(k).unwrap_or(line);
            self.block(k).map_err(|e| gap(probe.src, called, e))?;
            self.out.clear();
        }
        let rows = self.origins.lines().filter_map(|row| {
            let mut cells = row.split('\t');
            let n = cells.next()?.parse::<usize>().ok()?;
            let line = cells.next()?.parse::<usize>().ok()?;
            Some((n, (line, cells.next()?)))
        });
        let rows = rows.collect::<BTreeMap<_, _>>();
        let places = crate::parse::place::Places::of(probe.src);
        let mut jobs = self.goals.clone();
        jobs.sort_by_key(|&(_, n)| {
            let (line, cause) = rows[&n];
            let site = cause
                .rsplit_once(" on line ")
                .and_then(|(_, s)| s.parse().ok());
            let (line, file) = places.origin(site.unwrap_or(line));
            (file != ".", line)
        });
        let jobs = jobs.into_iter().map(|(at, _)| (0, at)).collect();
        let owners = self
            .goals
            .iter()
            .map(|(_, n)| format!("checked_{n}"))
            .collect();
        self.flow.memory = std::cell::RefCell::default();
        self.flow.keeping = true;
        if let Some(edits) = &probe.memo.edits {
            edits.prepare(self.flow, self.jobs.len());
        }
        let open = Open {
            jobs: self.jobs,
            flow: Mutex::new(self.flow.clone()),
            goals: self.goals,
            owners,
            specs: OnceLock::new(),
            bare: OnceLock::new(),
        };
        let heard =
            |n: usize, text: &str| super::drive::announce(probe.src, &self.origins, n, text);
        let search = Search {
            memo: probe.memo,
            purse: probe.purse,
            heard: crate::switch::early().then_some(&heard),
            only: None,
            limits: None,
        };
        let (_, pending) = searched(vec![open], jobs, &mut self.told, &search);
        let mut out = format!("goals {}\n", rows.len());
        for (n, (line, reason)) in rows {
            let text = self.told.get(&n).map(String::as_str);
            let state = match text {
                None => "pending",
                Some(_) if pending.contains_key(&n) => "pending",
                Some(t) if t.split('\u{1f}').any(|s| s == "open") => "unproved",
                Some(_) => continue,
            };
            let text = text.unwrap_or("needs a full check");
            writeln!(out, "{line}\t{reason}\t{state}\t{text}").unwrap();
        }
        Ok(out)
    }

    fn search(&mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        if !self.solve {
            return None;
        }
        if let Some(turn) = self.flow.titles.turn.clone() {
            let role = self.flow.titles.roles.entry(self.jobs.len());
            role.or_default().push(turn);
        }
        if self.feedback && !known.cases.is_empty() {
            let used = self.flow.claim_scope(goal);
            let guard = known.cases.iter().rev().find_map(|paths| {
                let [yes, no] = paths.as_slice() else {
                    return None;
                };
                let test = *yes.facts.first()?;
                let both = no.facts.contains(&test.invert());
                (both && !used.is_disjoint(&self.flow.scope(test))).then_some(test)
            });
            if let Some(test) = guard {
                let test = self.flow.voiced(known, &test.into());
                let role = self.flow.titles.roles.entry(self.jobs.len());
                role.or_default()
                    .push(format!("check both branches of `{test}`"));
            }
        }
        self.jobs.push((known.clone(), base.to_vec(), goal.clone()));
        Some(format!("\0{}\n", self.jobs.len() - 1))
    }

    fn cause(&self, k: usize, at: usize, why: Reason) -> String {
        let place = (k, at);
        let call = if self.feedback && !self.flow.sources.needs.contains_key(&place) {
            self.flow.sources.inlined.get(&place).copied()
        } else {
            self.flow.called(k)
        };
        match call {
            Some(line) if why == Reason::Precondition => {
                format!("{why:?} of the call on line {line}")
            }
            _ => format!("{why:?}"),
        }
    }

    fn check(
        &mut self,
        line: usize,
        why: String,
        known: &Known,
        goal: &str,
        claim: Option<&Claim>,
    ) -> (usize, String) {
        let n = self.count;
        self.count += 1;
        writeln!(self.origins, "{n}\t{line}\t{why}\t{goal}").unwrap();
        if !self.feedback {
            if let Some(proof) = claim.and_then(|c| inherit::proof(self.flow, known, c)) {
                return (n, proof);
            }
        }
        let hidden = claim.and_then(|claim| self.flow.hidden(known, claim));
        let text = hidden
            .as_ref()
            .map(|(_, claim, ..)| self.flow.announce(claim, &plain));
        let (known, claim, goal) = match &hidden {
            Some((known, own, ..)) => (known, Some(own), text.as_deref().unwrap_or(goal)),
            None => (known, claim, goal),
        };
        if self.feedback {
            if let Some(claim) = claim {
                let globals = self.flow.globals.clone();
                let _ = self.search(known, &globals, claim);
                self.goals.push((self.jobs.len() - 1, n));
            }
            return (n, String::new());
        }
        let mut premises = self.law.domain();
        premises.extend(self.law.requires.iter().map(|&t| self.law.predicate(t)));
        premises.extend(self.positions.bound());
        premises.extend(known.texts(self.flow, &plain));
        let mut seen = BTreeSet::new();
        premises.retain(|p| seen.insert(p.clone()));
        let mut used = BTreeSet::new();
        for text in premises.iter().map(String::as_str).chain([goal]) {
            cache::parameters(text, |_, p| used.extend(p));
        }
        let used = used.into_iter().filter(|&p| p < self.flow.params);
        let vars = used.map(|p| plain(Slot::Param(p))).collect::<Vec<_>>();
        let given = vars.iter().map(|v| match &hidden {
            Some((_, _, p, sum)) if *v == plain(Slot::Param(*p)) => {
                format!(" \"{}\"", self.flow.show(*sum, &plain))
            }
            _ => format!(" \"{v}\""),
        });
        let given = given.collect::<String>();
        let spots = self.spots();
        let tables = self.given().replace(" \"H\" \"G\"", "");
        let heaps = self.heaps();
        let vars = vars
            .iter()
            .map(|v| match heaps.contains(v) {
                true => format!(" ({v}:num -> num)"),
                false => format!(" ({v}:num)"),
            })
            .collect::<String>();
        let ends = self.law.ends();
        let mut script = format!("  {TRY}\n");
        if let Some(direct) = claim.and_then(|goal| {
            reduction::proof(self.flow, self.code, &self.law.signature, known, goal)
        }) {
            script = direct;
        } else if self.flow.rich || self.flow.bitwise() || self.flow.laned() {
            if let Some(claim) = claim {
                let globals = self.flow.globals.clone();
                if let Some(found) = self.search(known, &globals, claim) {
                    script = found;
                    self.goals.push((self.jobs.len() - 1, n));
                }
            }
        } else if let Some(claim) = claim {
            let turns = self.flow.blocks.iter().any(|b| !b.loops.is_empty());
            let base = &self.flow.globals;
            if self.solve && turns && !Solver::quickly(self.flow, known, base, claim) {
                self.unsure.push(n);
            }
            let text = self
                .flow
                .warn(&self.doubtful, known, &self.flow.globals, claim);
            self.told.insert(n, text);
        }
        writeln!(
            self.lemmas,
            r#"
theorem checked_{n}: !(r:num -> num) (h:num -> num){spots}{vars}. {} ==> {goal}
proof
  intro
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
{ends}{script}qed"#,
            premises
                .iter()
                .map(|p| format!("\u{4}{p}\u{5}"))
                .collect::<Vec<_>>()
                .join(" ==> ")
        )
        .unwrap();
        let discharge = if premises.iter().any(|p| p == "T") {
            "{ assumption | simp }"
        } else {
            "assumption"
        };
        (
            n,
            format!("apply checked_{n} \"r\" \"h\"{tables}{given} >> {discharge}"),
        )
    }

    fn repeat(&mut self, h: usize) {
        let premises = self.premises(h, false);
        let all = self.again(h, 'w', "t", Some("n"));
        let names = self.renaming(h, 'w');
        let fresh = self.renaming(h, 'y');
        let known = self.known(h).texts(self.flow, &plain).len();
        let recall = self.again(h, 'w', "t", Some("m"));
        let outer = self.flow.blocks[h].loops.len() - 1;
        let params = self.flow.blocks[h].owned().collect::<Vec<_>>();
        let quoted = |names: Names| {
            params
                .iter()
                .map(|&p| format!("\"{}\" ", names(Slot::Param(p))))
                .collect::<String>()
        };
        let every = self.scope[&h]
            .iter()
            .map(|&p| format!("\"{}\" ", names(Slot::Param(p))))
            .collect::<String>();
        let (ghost, given, typed) = (self.ghosts(), self.given(), self.typed(h));
        let prior = if self.behavior.private_history {
            r#""prior" "#
        } else {
            ""
        };
        let (history, resumed, log) = if self.behavior.events {
            (r#""history" "#, r#""resumed" "#, r#""log" "#)
        } else {
            ("", "", "")
        };
        let text = format!(
            r#"
theorem go{h}: !f R W{ghost} r h p{typed} s. {} ==> returns f R W s {}
proof
  intro
  have every "!n. {all}"
  {{ apply wf_induct; intro
    apply step{h} "f" "R" "W"{given} "r" "h" "p" {every}{prior}{history}"t"{}{} {{ assumption }}{}
    {{ intro
      have smaller "!m. m < n ==> ({})" {{ assumption }}
      have less "{} < n" {{ arith }}
      note next smaller "{}"
      apply next {}{resumed}"q" >> {{ arith | simp | assumption }} }} }}
  apply every "{}" {}{log}"s" {{ only; simp }}{} {{ assumption }}
qed"#,
            premises.join(" ==> "),
            self.goal(),
            self.basics(),
            " { assumption }".repeat(known),
            " { assumption }".repeat(outer),
            recall,
            self.flow.rank(h, &fresh),
            self.flow.rank(h, &fresh),
            quoted(&fresh),
            self.flow.rank(h, &plain),
            quoted(&plain),
            " { assumption }".repeat(known),
        );
        drop(names);
        drop(fresh);
        self.out.push_str(&text);
        self.out.push('\n');
    }

    fn opening(&mut self, k: usize, facts: &mut Known) -> Result<Vec<String>, String> {
        let mut start = Vec::new();
        self.guarded.clear();
        let mut turns = BTreeMap::<usize, [Vec<Claim>; 2]>::new();
        let mut proved = None;
        let mut items = self.flow.blocks[k]
            .items
            .clone()
            .into_iter()
            .enumerate()
            .peekable();
        while let Some((at, item)) = items.next() {
            let turn = match item {
                Item::Need(line, Reason::Invariant, _) => Some(line),
                _ => None,
            };
            for (_, [old, now]) in turns.iter_mut().filter(|t| Some(*t.0) != turn) {
                if !now.is_empty() {
                    facts.claims.retain(|c| !old.contains(c) || now.contains(c));
                    *old = std::mem::take(now);
                }
            }
            let Some(claim) = item.claim() else {
                if let Item::Write(x) = item {
                    start.extend(self.wrote(x)?);
                    facts.live.push(x);
                }
                continue;
            };
            let text = self.flow.announce(&claim, &plain);
            let pair = match &item {
                Item::Need(_, why, _) if super::adopt::batched() && proved != Some(at) => {
                    batches::paired(self.flow, *why, &claim, items.peek().map(|(_, item)| item))
                }
                _ => None,
            };
            match item {
                Item::Need(..) if proved == Some(at) => {}
                Item::Need(..) if pair.is_some() => {
                    start.extend(pair);
                    proved = Some(at + 1);
                }
                Item::Need(line, why, _) => {
                    let cause = self.cause(k, at, why);
                    let (n, proof) = self.check(line, cause, facts, &text, Some(&claim));
                    if let Some((p, ..)) = claim.bound.filter(|_| !claim.guards.is_empty()) {
                        let spot = plain(Slot::Param(p));
                        let goal = self.flow.state(claim.goal, &plain);
                        let spot = match goal.contains(&spot) {
                            true => String::new(),
                            false => format!(" \"{spot}\""),
                        };
                        self.guarded.push((n, spot));
                    }
                    start.push(format!("have need{n} \"{text}\" {{ {proof} }}"));
                }
                Item::Learned(_, index, list, j) => {
                    let own = self.flow.lemmas[index].ensures[j].bound.is_none();
                    let mut proof = self.applied(index, list, j);
                    if own && claim.bound.is_some() {
                        proof = format!("intro; {proof}");
                    }
                    start.push(format!("have learned \"{text}\" {{ {proof} }}"));
                }
                Item::Forward(fact, side) => {
                    start.extend(
                        self.flow
                            .read_rule(fact.0, side, None, &format!("read{at}")),
                    );
                }
                Item::Typed(x, fact)
                    if !matches!(self.flow.node(x), Node::Load(..))
                        || fact.0 == x && fact.1 == crate::model::Cmp::Eq =>
                {
                    let found = self
                        .flow
                        .axioms(x, true)
                        .into_iter()
                        .find(|a| a.fact == fact);
                    let proof = match found {
                        Some(axiom) => self.flow.topped(x, axiom.proof),
                        None if matches!(self.flow.node(x), Node::Lane(..)) => {
                            super::solve::lane::limited(self.flow, x).ok_or(crate::VECTORS)?
                        }
                        None => {
                            let Node::Mod(a, b) = self.flow.node(x) else {
                                let value = self.flow.spelled(x);
                                return Err(format!("missing arithmetic fact for `{value}`"));
                            };
                            let (a, b) = (self.flow.show(a, &plain), self.flow.show(b, &plain));
                            format!("have positive \"0 < {b}\" {{ assumption | arith }}; note parts div_mod \"{a}\" \"{b}\"; apply arith_diff; arith")
                        }
                    };
                    start.push(format!("have typed \"{text}\" {{ {proof} }}"));
                }
                Item::Typed(x, _) => {
                    let Node::Load(memory, region, index, size) = self.flow.node(x) else {
                        return Err("missing typed read".into());
                    };
                    let (base, len) = (region.0, self.law.signature.room(region));
                    let rbase = word(base);
                    let index = self.flow.show(index, &plain);
                    let limit = size.limit();
                    let memory = self.flow.show(memory, &plain);
                    let mask = self.mask();
                    if memory != "h" {
                        start.push(format!("have span \"ordinary ({rbase}) ({len}) {memory}\" {{ apply live_span \"{mask}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }}"));
                    }
                    let name = match index == "0" {
                        true => format!("first{k}x{}", start.len()),
                        false => "typed".to_string(),
                    };
                    if size == Size::Byte {
                        start.push(format!("have {name} \"{memory} ({rbase} + {index}) < 256\" {{ apply typed_at \"{rbase}\" \"{len}\" >> {TRY} }}"));
                    } else {
                        start.push(format!("have {name} \"load {} {memory} ({rbase} + {index}) < {limit}\" {{ apply read_bound \"{rbase}\" \"{len}\" >> {{ assumption | arith | {{ diffs; arith }} | {{ rewrite [read_limits]; simp }} }} }}", size.bytes()));
                    }
                    if index == "0" {
                        start.push(format!("unfold_at {name} [add_zero]"));
                    }
                    start.push(format!("have typed \"{text}\" {{ arith }}"));
                }
                Item::Write(_) | Item::Lane(_) | Item::Test(_) => {}
            }
            if let Some(line) = turn {
                turns.entry(line).or_default()[1].push(claim.clone());
            }
            facts.claims.push(claim);
        }
        Ok(start)
    }

    fn block(&mut self, k: usize) -> Result<(), String> {
        self.merge_rules(k);
        let vars = self.vars(k, &plain);
        let header = self.flow.repeats(k);
        let name = if header { "step" } else { "go" };
        let typed = self.typed(k);
        let premises = self.premises(k, true).join(" ==> ");
        let mut facts = self.known(k);
        let body = std::mem::take(&mut self.out);
        let mut start = Vec::new();
        if matches!(self.flow.blocks[k].end, End::Call(..)) {
            for b in self.law.signature.placed() {
                let (base, len) = (b.region.0, self.law.signature.room(b.region));
                let rbase = word(base);
                start.push(format!("have room \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}"));
            }
        }
        match self.climbed(k) {
            Some(text) => {
                if let Some(state) = self.behavior.at.get(&k) {
                    start.push(format!("have start{k} \"{state}\" {{ have head \"at{k}{} p r h{vars} s\" {{ assumption }}; unfold_at head [at{k}_def]; assumption }}",self.ghost()));
                }
                start.push(text);
                for claim in self.flow.blocks[k].items.iter().filter_map(Item::claim) {
                    let text = self.flow.announce(&claim, &plain);
                    start.push(format!("have held \"{text}\" {TRY}"));
                    facts.claims.push(claim);
                }
            }
            None => start.extend(self.opening(k, &mut facts)?),
        }
        for (line, why, claim) in self.demands(k) {
            let text = self.flow.announce(&claim, &plain);
            let (n, proof) = self.check(line, why.into(), &facts, &text, Some(&claim));
            start.push(format!("have need{n} \"{text}\" {{ {proof} }}"));
            facts.claims.push(claim);
        }
        self.guarded.clear();
        let segment = &self.code.segments[&k];
        let at = self.positions.address(segment.offset + 4 * self.begins(k));
        if self.merged(k) {
            self.line(format!(
                "have paths \"merge{k} r\" {{ assumption }}\n  unfold_at paths [merge{k}_def]"
            ));
        }
        self.line("have maxword \"WORD = 18446744073709551616\" { simp [WORD_def] }\n  have allowed \"ADMITTED R W r h\" { assumption }\n  unfold_at allowed [ADMITTED_def]".replace("ADMITTED_def", &self.opened()).replace("ADMITTED", &self.admitted()));
        for (h, g) in &self.law.signature.twins {
            let [a, b] = [*h, *g].map(|slot| self.flow.ids.get(&Node::Arg(slot)).copied());
            let apart = a.zip(b).map(|(h, g)| Fact(g, crate::model::Cmp::Ne, h));
            if apart.is_some_and(|f| self.flow.facts_before(k).contains(&f)) {
                let (gap, same) = (
                    self.law.signature.gap(*h, *g),
                    format!("({}) = ({})", word(*g), word(*h)),
                );
                self.line(format!("have gap \"{gap}\" {{ have either \"({same}) \\/ {gap}\" {{ assumption }}; cases either >> {{ absurd | assumption }} }}"));
            }
        }
        for text in start {
            self.line(text);
        }
        if !segment.code.is_empty() {
            let calls = |op: &Insn| matches!(op, Insn::Call(_));
            match segment.code.iter().position(calls) {
                None => {
                    let text = self.picked(k);
                    self.line(format!("{text}\n  unfold_at mine [part{k}_def]"));
                }
                Some(i) => {
                    let to = format!("({} + dist)", place(segment.offset + 4 * i));
                    let End::Call(index, ..) = self.flow.blocks[k].end else {
                        return Err("unexpected call".into());
                    };
                    let callee = index + 1;
                    let lead = self.callees.get(index);
                    let lead = lead.map_or_else(|| self.lead(), Part::lead);
                    let given = segment.given();
                    let held = self.trap();
                    self.line(format!("note linked pick{k}{held} \"f\" \"p\"\n  cases linked\n  have inside_far \"{to} < WORD\" {{ assumption }}\n  have callee \"meets{callee} {lead}f {to}\" {{ assumption }}\n  have mine \"part{k} f p{given}\" {{ assumption }}\n  unfold_at mine [part{k}_def]"));
                }
            }
        }
        let memory = self.memory(self.flow.blocks[k].memory, &plain);
        let physical = self.veiled("deep", &memory);
        self.line(format!(
            "have here \"at{k}{} p r h{vars} s\" {{ assumption }}\n  unfold_at here [at{k}_def]\n  have shape \"s = Mach u z c {at} {physical} nf vf\" {{ assumption }}\n  have saved \"{}\" {{ assumption }}",
            self.ghost(),
            self.saved(self.lowered(k))
        ));
        let written = segment.code.iter().flat_map(|op| op.written());
        if self.manner.fueled() && written.into_iter().any(|r| (SLOT..FRAME).contains(&r)) {
            self.line("have idle \"~scratch  1000\" { simp [scratch_def] }");
        }
        for r in self.kept() {
            self.line(format!(
                "have k{r} \"{}\" {{ assumption }}",
                same("u", "r", r)
            ));
        }
        if self.gliding(k) {
            for (t, text) in self.lits("u") {
                self.noted(("u", ""), t, &text);
            }
        }
        let mut machine = Simulation::new(self.flow, segment, memory);
        if super::adopt::aligned() {
            for &x in segment.seats.values() {
                if matches!(self.flow.node(x), Node::Bits(super::Logic::Minus, ..)) {
                    let value = self.flow.show(x, &plain);
                    self.line(format!(
                        "have residue \"{value} <= 18446744073709551615\" {{ apply minus_bounds }}"
                    ));
                }
            }
        }
        if k == self.flow.order[0] {
            for (slot, _) in self.flow.arrays() {
                machine.entry[input(slot) as usize] = false;
            }
        }
        for (r, text) in machine.regs.iter().enumerate() {
            if machine.entry[r] {
                let left = match machine.wide.contains(&(r as Reg)) {
                    true => format!("vget u {}", r as Reg - SLOT),
                    false => cell("u", r as Reg),
                };
                let text = format!("have g{r} \"{left} = {text}\" {{ assumption }}");
                self.out.push_str(&format!("  {text}\n"));
            }
        }
        if self.tall {
            self.ground(k, &mut machine);
        }
        if let Some([z, c, _]) = self.comparison(k) {
            self.line(format!("have zero_flag \"{z}\" {{ assumption }}\n  have carry_flag \"{c}\" {{ assumption }}\n  rewrite [shape, zero_flag, carry_flag]"));
        } else {
            self.line("rewrite [shape]");
        }
        self.hushed(k);
        if let Some(rule) = self.manner.lift() {
            self.line(format!("apply {rule}"));
        }
        let to = self.flow.blocks[k].targets().first().copied().unwrap_or(k);
        self.crowded = facts.claims.len() > CROWD;
        self.run(k, &mut machine, self.begins(k), to, &facts)?;
        self.line("qed");
        let proof = std::mem::replace(&mut self.out, body);
        self.out.push_str(&std::mem::take(&mut self.lemmas));
        let goal = self.goal();
        writeln!(
            self.out,
            "\ntheorem {name}{k}: !f R W{} r h p{typed} s. {premises} ==> returns f R W s {goal}\nproof\n  intro\n{proof}",
            self.ghosts()
        )
        .unwrap();
        Ok(())
    }

    fn compare_small(&mut self, m: &mut Simulation, at: usize, n: Reg, k: u16) {
        let x = m.read(n);
        let rules = m.rules();
        let k = self.positions.immediate(at, k);
        m.flags = Some((x.clone(), k.clone()));
        m.low = false;
        let bound = Self::word_bound(&x).unwrap_or(TRY);
        self.line(format!("apply compare_small \"{k}\" \"{n}\" \"{x}\" \"{}\" {{ assumption }} {{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }} {bound} {{ arith }} {{ {} }}\n  intro", self.positions.address(at + 4), self.positions.travel(at, at + 4)));
    }

    fn run(
        &mut self,
        k: usize,
        m: &mut Simulation,
        mut i: usize,
        to: usize,
        facts: &Known,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let offset = segment.offset;
        let mut code = segment.code.clone();
        if let Some(last) = segment.epilogue {
            let dest = &self.code.segments[&last];
            if dest.offset != offset || !code.is_empty() || dest.code.first() != Some(&Insn::Ret) {
                return Err("missing shared return".into());
            }
            let pick = self.picked(last);
            self.line(format!("{pick}\n  unfold_at mine [part{last}_def]"));
            if self.quiet() {
                self.settled(0, &place(offset), &Insn::Ret.term());
            }
            code.push(Insn::Ret);
        }
        while let Some(&op) = code.get(i) {
            let at = offset + 4 * i;
            if self.code.segments[&k].hops.contains(&i) {
                i = self.leapt(k, m, i)?;
                continue;
            }
            if let Some(proofs) = segment.step_proofs.get(&i) {
                for (j, (fact, proof)) in proofs.iter().enumerate() {
                    let text = self.flow.state(*fact, &plain);
                    self.line(format!("have fact{i}_{j} \"{text}\" {{ {proof} }}"));
                }
            }
            if self.code.segments[&k].passed.contains(&i) {
                self.skipped(k, m, i)?;
                i += 1;
                continue;
            }
            if i + 1 == code.len() && self.decides(k, op) {
                return self.decided_on(k, m, i, to);
            }
            match op {
                Insn::Lanes(Lanes::Narrow(t, n)) if m.made.contains_key(&i) => {
                    let Some(d) = vector::drawn(code.get(i + 1)) else {
                        return Err("missing count of lanes".into());
                    };
                    i = self.counted(m, i, at, [t, n, d])?;
                    continue;
                }
                Insn::Mirror(d, n)
                    if m.made.get(&i).is_some_and(|&x| {
                        matches!(self.flow.node(x), Node::Lane(super::act::Act::First, ..))
                    }) =>
                {
                    let x = m.made[&i];
                    self.placed_first(m, x, at, [d, n])?;
                    i += 3;
                    continue;
                }
                Insn::Lanes(_) => {
                    i = self.sift(k, m, i)?;
                    continue;
                }
                Insn::Vector(
                    crate::arm::Vector::Sum(size, t, n) | crate::arm::Vector::SumSigned(size, t, n),
                ) if m.made.get(&i).is_some_and(|x| !self.flow.wide.contains(x)) => {
                    let Some(d) = vector::drawn(code.get(i + 1)) else {
                        return Err("missing sum of a vector".into());
                    };
                    self.totalled(m, i, at, size, [t, n, d])?;
                    i += 2;
                    continue;
                }
                Insn::Vector(first) if self.joins(m, i, first) => {
                    self.joined(m, i, at, first, code.get(i + 1))?;
                    i += 2;
                    continue;
                }
                Insn::Stash(..) | Insn::Recall(..) if !self.code.flat.is_empty() => {
                    self.general(k, m, i, at)?;
                }
                Insn::Stash(d, _) if self.primes(d) => {
                    i = self.prime(k, m, i)?;
                    continue;
                }
                Insn::Bhs(d) if segment.table.is_some() => {
                    let table = segment.table.clone().expect("a table");
                    return self.scatter(k, m, i, d, &table);
                }
                Insn::Bhs(_) | Insn::Beq(_) if segment.chain.is_some() => {
                    let chain = segment.chain.clone().expect("a chain");
                    return self.meet(k, m, i, op, &chain);
                }
                Insn::Plain(_) | Insn::Select(..)
                    if segment.choice.is_some()
                        && i + 1 == code.len()
                        && segment.plan.contains_key(&i) =>
                {
                    let choice = segment.choice.ok_or("missing choice")?;
                    return self.favored(k, m, i, choice);
                }
                _ if self.strays(m, op) => {
                    self.general(k, m, i, at)?;
                }
                Insn::Plain(_) if i + 1 == code.len() && segment.jumped.is_some() => {
                    return self.forked(k, m, i, facts);
                }
                Insn::Plain(_) => self.general(k, m, i, at)?,
                Insn::Select(..) if segment.choice.is_none() && !self.code.flat.is_empty() => {
                    self.general(k, m, i, at)?;
                }
                Insn::Select(..) => {
                    let choice = segment.choice.ok_or("missing choice")?;
                    return self.choose(k, m, i, op, choice);
                }
                Insn::Empty(n, _) | Insn::Filled(n, _) => {
                    m.flags = Some((m.read(n), "0".into()));
                    return self.fork(k, m, i, op, facts);
                }
                Insn::Bhs(_)
                | Insn::Blo(_)
                | Insn::Bge(_)
                | Insn::Blt(_)
                | Insn::Bne(_)
                | Insn::Beq(_) => {
                    return self.fork(k, m, i, op, facts);
                }
                Insn::RepeatNe(_) | Insn::RepeatHs(_) | Insn::Repeat(_) => {
                    return self.fork(k, m, i, op, facts);
                }
                Insn::Jump(_) | Insn::Back(_) if self.transfer_link(at) => {
                    return self.arrive(k, m, to);
                }
                Insn::Jump(d) => {
                    self.line(format!(
                        "apply enter \"{}\" {{ assumption }}",
                        self.positions.instruction(at, op)
                    ));
                    self.advance(at, at + d as usize, "", m);
                    return self.arrive(k, m, to);
                }
                Insn::Back(d) => {
                    self.rewind(at, d);
                    return self.arrive(k, m, to);
                }
                Insn::Again(d) => {
                    let (far, near) = (at - d as usize, at + 4);
                    let back = 0u64.wrapping_sub(u64::from(d));
                    let (here, there) = (place(at), place(far));
                    self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {here} 4 = {}\" {{ apply wadd_small >> arith }}\n  have raw \"WADD {here} {back} = p + {far}\" {{ apply pc_back >> arith }}\n  have far{at} \"WADD {here} {back} = {there}\" {{ arith }}\n  rewrite [go_def, ago_def, pc{at}, far{at}]", op.term(), place(near)));
                    return self.cross(k, m, facts, None, near);
                }
                Insn::Call(_) => {
                    let near = at + 4;
                    let far = format!("({} + dist)", place(at));
                    self.line(format!("apply enter \"Ext (Bl dist)\" {{ assumption }}\n  have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  have far{at} \"WADD {} dist = {far}\" {{ apply wadd_small >> {{ assumption | arith }} }}\n  rewrite [go_def, ago_def, pc{at}, far{at}]", place(at), place(near), place(at)));
                    return self.cross(k, m, facts, Some(at), near);
                }
                Insn::Ret => {
                    if !self.code.linked {
                        self.line("have link \"u 30 = r 30\" { apply saved >> { arith | simp [scratch_def] } }");
                    }
                    self.line("apply enter \"Ret\" { assumption }");
                    let rules = m.rules();
                    let link = if self.code.linked { "" } else { ", link" };
                    self.line(format!("rewrite [go_def, select_yes, select_no, reflexive, UPDATE_def{link}{rules}]\n  apply leave{}", match self.manner.lift() { Some(_) => format!("\n  apply {}", self.manner.leave()), None => String::new() }));
                    return self.finish(k, m, facts);
                }
                Insn::Near(d, n) => self.near(m, i, at, (d, n)),
                Insn::Lower(n) | Insn::Raise(n) => self.shift(m, i, at, op, n),
                Insn::Cmpi(..) | Insn::Cmp(..)
                    if matches!(
                        code.get(i + 1),
                        Some(Insn::Bge(_) | Insn::Blt(_) | Insn::Select(_, _, _, 10 | 11, _))
                    ) =>
                {
                    m.flags = Some(match op {
                        Insn::Cmp(n, r) => (m.read(n), m.read(r)),
                        Insn::Cmpi(n, k) => (m.read(n), k.to_string()),
                        _ => unreachable!(),
                    });
                }
                Insn::Cmpi(..)
                    if !self.code.flat.is_empty()
                        && (foreign::reads_signed_flags(&code[i + 1..])
                            || self.flow.blocks[k].targets().iter().any(|to| {
                                self.code
                                    .segments
                                    .get(to)
                                    .is_some_and(|s| s.comparison.is_some())
                            })) =>
                {
                    self.general(k, m, i, at)?;
                }
                Insn::Cmpi(n, k) => self.compare_small(m, at, n, k),
                Insn::Orelse(n, _) | Insn::OrelseSame(n, _) => {
                    let x = m.read(n);
                    let im = u8::from(matches!(op, Insn::Orelse(..)));
                    let (v, value) = match op {
                        Insn::OrelseSame(_, r) => (u64::from(r), m.read(r)),
                        Insn::Orelse(_, v) => (u64::from(v), v.to_string()),
                        _ => unreachable!(),
                    };
                    let rules = m.rules();
                    let flat =
                        format!("rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}]");
                    let read = format!("{{ simp [UPDATE_def{rules}, WORD_def] }}");
                    self.line(format!("apply compare_joined \"{im}\" \"{v}\" \"{value}\" \"{n}\" \"{x}\" \"{}\" {{ assumption }} {read} {{ arith }} {{ assumption | {{ {flat} >> {{ assumption | arith }} }} | simp }} {TRY} {{ arith }} {{ {} }}\n  intro", self.positions.address(at + 4), self.positions.travel(at, at + 4)));
                    let past = m.joined.take().unwrap_or_else(|| {
                        let (a, b) = m.flags.clone().unwrap_or_default();
                        format!("{a} = {b}")
                    });
                    m.joined = Some(format!("({past} \\/ {x} = {value})"));
                }
                Insn::Cmp(n, r) => {
                    m.flags = Some((m.read(n), m.read(r)));
                    m.low = false;
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.advance(at, at + 4, "", m);
                }
                _ => self.step(m, i, at, op)?,
            }
            i += 1;
        }
        if super::adopt::window().is_some() && matches!(self.flow.blocks[k].end, End::Return(..)) {
            let pc = offset + 4 * i;
            if !match super::adopt::window().and_then(|w| w.decision) {
                Some(edges) => edges.contains(&pc),
                None => pc == super::adopt::through().map_or(self.code.own, |t| t.leave),
            } {
                return Err("a return path ends outside the window".into());
            }
            self.line("apply leave");
            return self.finish(k, m, facts);
        }
        let Some(sure) = self.code.segments[&k].sure else {
            let segment = &self.code.segments[&k];
            if segment.following == Some(to) {
                let text = self.picked(to);
                self.line(format!("{text}\n  unfold_at mine [part{to}_def]"));
                self.hushed(to);
                return self.run(to, m, 0, to, facts);
            }
            let whole = segment.jumped.is_none() && segment.choice.is_none();
            let split = whole && matches!(self.flow.blocks[k].end, End::Branch(..));
            if split && !self.code.flat.is_empty() {
                return self.halved(k, m);
            }
            return self.arrive(k, m, to);
        };
        let End::Branch(fact, yes, _) = self.flow.blocks[k].end else {
            return Err("unexpected end of a known test".into());
        };
        let fact = if sure == yes { fact } else { fact.invert() };
        let text = self.flow.state(fact, &plain);
        self.line(format!("have side \"{text}\" {{ assumption | arith }}"));
        self.arrive(k, m, sure)
    }

    fn rewind(&mut self, at: usize, d: u32) {
        let start = place(at - d as usize);
        let back = 0u64.wrapping_sub(u64::from(d));
        let here = place(at);
        self.line(format!(
            "apply enter \"{}\" {{ assumption }}",
            Insn::Back(d).term()
        ));
        self.line(format!(
            "have raw \"WADD {here} {back} = p + {}\" {{ apply pc_back >> arith }}\n  have back \"WADD {here} {back} = {start}\" {{ arith }}\n  rewrite [go_def, back]",
            super::adopt::through().map_or(at - d as usize, |t| t.address(at - d as usize))
        ));
    }

    fn choose(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        op: Insn,
        choice: Choice,
    ) -> Result<(), String> {
        let Insn::Select(d, n, r, test, next) = op else {
            return Err("missing select".into());
        };
        let End::Branch(fact, ..) = self.flow.blocks[k].end else {
            return Err("missing test of a choice".into());
        };
        let at = self.code.segments[&k].offset + 4 * i;
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let (zero, carry) = (format!("({a} = {b})"), format!("({b} <= {a})"));
        let cond = if test < 2 { &zero } else { &carry };
        let told = match test % 2 {
            0 => cond.clone(),
            _ => format!("(~{cond})"),
        };
        if test > 3 {
            return self.elect(k, m, i, op, (choice, fact));
        }
        let direct = test == 0 || test == 2;
        let turned = self.flow.arms(k, choice.values).turned;
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let first = positive == direct;
            let holds = first != turned;
            let fact = if holds { fact } else { fact.invert() };
            let text = self.flow.state(fact, &plain);
            let arm = choice.arms[usize::from(!holds)];
            let (source, sign) = if first { (n, "") } else { (r, "~") };
            let zero_source = source == 31;
            let rule = match (first, next, zero_source) {
                (true, _, false) => "chosen_first",
                (true, _, true) => "chosen_first_zero",
                (false, false, false) => "chosen_second",
                (false, false, true) => "chosen_second_zero",
                (false, true, false) => "chosen_next",
                (false, true, true) => "chosen_next_zero",
            };
            let more = next && !first;
            let made = |x: &str| match (more, zero_source) {
                (true, true) => "1".to_string(),
                (false, true) => "0".to_string(),
                (true, false) => format!("(MOD (MOD {x} WORD + 1) WORD)"),
                (false, false) => format!("(MOD {x} WORD)"),
            };
            let guard = if positive {
                cond.clone()
            } else {
                format!("~{cond}")
            };
            let value = match (more, zero_source) {
                (true, true) => "1".to_string(),
                (false, true) => "0".to_string(),
                (true, false) => format!("({} + 1)", m.read(source)),
                (false, false) => m.read(source),
            };
            let raw = match zero_source {
                true => value.clone(),
                false => made(&m.read(source)),
            };
            let shift = u8::from(next);
            let close = match (more, zero_source) {
                (_, true) => "rewrite [reflexive]".to_string(),
                (true, false) => format!("have part{i} \"MOD {0} WORD = {0}\" {{ apply within_word; {TRY} }}; rewrite [part{i}]; apply within_word; {TRY}", m.read(source)),
                (false, false) => "apply within_word; { assumption | arith | { unfold [WORD_def]; arith } | { diffs; { arith | { unfold [WORD_def]; arith } } } }".to_string(),
            };
            let inner = made(&format!("(us {source})"));
            let named = [n, r] == [31; 2] && next && (test == 1 || test == 2);
            let pick = if named {
                let [yes, no] = if test == 1 { [1, 0] } else { [0, 1] };
                let rule = if positive { "take_yes" } else { "take_no" };
                format!("have pick{i} \"(if {cond} then {yes} else {no}) = {value}\" {{ apply {rule} >> {{ assumption | rewrite [reflexive] }} }}")
            } else {
                format!("have pick{i} \"!rs ws (us:num -> num) at hs nf vf. ago (Csel 1 0 {shift} {d} {n} {r} {test}) rs ws us {zero} {carry} at hs nf vf = Mach (UPDATE us {d} {inner}) {zero} {carry} (WADD at 4) hs nf vf\" {{ intro; apply {rule} >> {{ apply holds{i} | arith }} }}")
            };
            let alone = match self.crowded {
                true => format!(" {{ only [side{i}]; simp }} |"),
                false => String::new(),
            };
            self.line(format!("{{ have guard{i} \"{guard}\" {{ assumption }}\n  have side{i} \"{text}\" {{ assumption | arith }}\n  have means{i} \"!nf vf. aholds {test} {zero} {carry} nf vf = {told}\" {{ intro; simp [aholds_def] }}\n  have holds{i} \"!nf vf. {sign}(aholds {test} {zero} {carry} nf vf)\" {{ intro1; intro1; rewrite [means{i}]; {{ assumption |{alone} {{ simp; {{ assumption | arith }} }} | {{ simp [side{i}] }} | {{ only [side{i}]; simp }} }} }}\n  {pick}"));
            let sum = choice.values[usize::from(!holds)];
            if more && !zero_source && !self.flow.fits_after(k, sum) {
                let mut known = self.known(arm);
                for text in self.opening(arm, &mut known)? {
                    self.line(text.replace(">> assumption }", &format!(">> {TRY} }}")));
                }
                self.guarded.clear();
            }
            self.line(format!("have value{i} \"{raw} = {value}\" {{ {close} }}\n  apply enter \"{}\" {{ assumption }}", op.term()));
            self.advance(at, at + 4, &format!(", pick{i}, value{i}"), m);
            let mut side = m.clone();
            side.write(d, value);
            let mut i = i + 1;
            while let Some(&op @ Insn::Stash(..)) = self.code.segments[&k].code.get(i) {
                self.step(&mut side, i, at + 4, op)?;
                i += 1;
            }
            self.leave_chain(k, &side, i, arm, choice.to)?;
            self.line("}");
        }
        Ok(())
    }

    fn spills(&self) -> bool {
        let mut used = self.code.touched.iter().chain(&self.code.kept);
        self.law.signature.slots() > crate::model::DIRECT || used.any(|&r| r >= SLOT)
    }

    fn elect(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        op: Insn,
        (choice, fact): (Choice, Fact),
    ) -> Result<(), String> {
        let Insn::Select(d, n, r, test, false) = op else {
            return Err("missing select".into());
        };
        let at = self.code.segments[&k].offset + 4 * i;
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let cond = format!("{} <= {}", up(&b), up(&a));
        let (first, left) = match self.code.segments[&k].code[i.saturating_sub(1)] {
            Insn::Cmp(x, y) => (format!("elect_{test} \"{x}\" \"{y}\""), true),
            Insn::Cmpi(x, _) => (format!("elect_small_{test} \"{x}\""), false),
            _ => return Err("missing compare".into()),
        };
        let rules = m.rules();
        let read = format!("{{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }}");
        let other = if left { read.as_str() } else { "" };
        let (here, near) = (place(at - 4), place(at));
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let first_arm = positive == (test == 10);
            let fact = if first_arm { fact } else { fact.invert() };
            let text = self.flow.state(fact, &plain);
            let (arm, source) = match first_arm {
                true => (choice.arms[0], n),
                false => (choice.arms[1], r),
            };
            let value = m.read(source);
            let sign = if positive { "" } else { "~" };
            let high = |x: &str| match x.parse::<u64>() {
                Ok(n) => (n ^ 1 << 63).to_string(),
                Err(_) => up(x),
            };
            let choose = if positive { "chosen_yes" } else { "chosen_no" };
            self.line(format!("{{ have guard{i} \"{sign}({cond})\" {{ assumption }}\n  have open{i} \"{sign}({} <= {})\" {{ arith }}\n  have side{i} \"{text}\" {{ assumption | arith }}\n  apply {first} \"{a}\" \"{b}\" \"{d}\" \"{n}\" \"{r}\" \"{value}\" \"{here}\" \"{near}\" \"{}\"", high(&b), high(&a), place(at + 4)));
            self.line(format!("{{ assumption }} {{ assumption }} {{ apply wadd_small >> arith }} {{ apply wadd_small >> arith }} {read} {other} {TRY} {TRY} {{ apply {choose} {{ unfold [up_def]; assumption }} {read} }} {TRY} {{ arith }} {{ arith }} {{ arith }}\n  intro"));
            if !self.spills() {
                self.line(format!("rewrite [UPDATE_def{rules}]"));
            }
            let mut side = m.clone();
            side.write(d, value);
            let mut i = i + 1;
            while let Some(&op @ Insn::Stash(..)) = self.code.segments[&k].code.get(i) {
                self.step(&mut side, i, at + 4, op)?;
                i += 1;
            }
            self.leave_chain(k, &side, i, arm, choice.to)?;
            self.line("}");
        }
        Ok(())
    }

    fn leave_chain(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        from: usize,
        to: usize,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let at = segment.offset + 4 * i;
        match segment.code.get(i).copied() {
            None => {}
            Some(Insn::Jump(_) | Insn::Back(_)) if self.transfer_link(at) => {}
            Some(op @ Insn::Jump(d)) => {
                self.line(format!(
                    "apply enter \"{}\" {{ assumption }}",
                    self.positions.instruction(at, op)
                ));
                self.advance(at, at + d as usize, "", m);
            }
            Some(Insn::Back(d)) => self.rewind(at, d),
            _ => return Err("unexpected end of a chain".into()),
        }
        self.arrive(from, m, to)
    }

    fn advance(&mut self, at: usize, to: usize, extra: &str, m: &Simulation) {
        let rules = m.rules();
        let label = self.positions.label(at);
        self.line(format!(
            "have pc{label} \"WADD {} {} = {}\" {{ {} }}\n  rewrite [go_def, select_yes, select_no, reflexive, UPDATE_def, pc{label}{extra}{rules}]",
            self.positions.address(at),
            self.positions.distance(at, (to - at) as u64),
            self.positions.address(to),
            self.positions.travel(at, to)
        ));
    }

    fn word_bound(value: &str) -> Option<&'static str> {
        match value.strip_prefix('(')?.split_once(' ')?.0 {
            "BAND" => Some("{ apply band_word }"),
            "BOR" => Some("{ apply bor_word }"),
            "BXOR" => Some("{ apply bxor_word }"),
            _ => None,
        }
    }

    fn near_end(&self, sum: &str) -> String {
        let mut out = match Self::word_bound(sum) {
            Some(rule) => format!("{{ {rule} | {TRY}"),
            None if self.code.flat.is_empty() => return TRY.to_string(),
            None => format!("{{ {TRY}"),
        };
        for b in self.law.signature.placed() {
            let (base, len) = (word(b.region.0), self.law.signature.room(b.region));
            if sum.contains(&base) {
                write!(out, " | {{ have room \"{base} + {len} < WORD\" {{ apply span_end \"{base}\" \"{len}\" \"h\"; assumption }}; {{ {CLOSE} }} }}").unwrap();
            }
        }
        out + " }"
    }

    fn step(&mut self, m: &mut Simulation, i: usize, at: usize, op: Insn) -> Result<(), String> {
        let mut extra = String::new();
        let (d, value) = match op {
            Insn::Movz(d, n) => (d, self.positions.immediate(at, n)),
            Insn::Mov(d, n) => (d, m.read(n)),
            Insn::Table(d, k, _) => {
                self.line(format!("have spot{i} \"WADD {} to{at} = table{k}\" {{ assumption }}\n  apply enter \"Adr {d} to{at}\" {{ assumption }}", place(at)));
                self.advance(at, at + 4, &format!(", spot{i}"), m);
                m.write(d, format!("(table{k})"));
                return Ok(());
            }
            Insn::Stash(d, n) => {
                let value = m.read(n);
                let mut proof = TRY.to_string();
                for b in self.law.signature.placed() {
                    let (base, len) = (b.region.0, self.law.signature.room(b.region));
                    let rbase = word(base);
                    if value.contains(&rbase) {
                        write!(proof, " | {{ have room \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}; arith }}").unwrap();
                    }
                }
                self.line(format!("have within{i} \"{value} < WORD\" {{ {proof} }}"));
                if d >= FRAME {
                    self.push(m, i, at, (d, n));
                    return Ok(());
                }
                self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                let rule = if d >= HIGH { ", vgo_hput" } else { ", vgo_def" };
                self.advance(at, at + 4, rule, m);
                m.rooms.push(format!("within{i}"));
                m.write(d, value);
                return Ok(());
            }
            Insn::Recall(d, n) if n >= FRAME => {
                self.pull(m, at, (d, n));
                return Ok(());
            }
            Insn::Recall(d, n) => {
                extra = ", vgo_def".into();
                (d, m.read(n))
            }
            Insn::Movn(d, v) => {
                let y = !u64::from(v);
                let (form, rule) = match self.manner.lift().is_none() && self.spills() {
                    true => (format!("UPDATE r {d} {y}"), "put_word"),
                    false => (format!("(\\y. if y = {d} then {y} else r y)"), "set_word"),
                };
                self.line(format!("have shift{i} \"{v} * pow2 0 = {v}\" {{ simp [pow2_num] }}\n  have literal{i} \"!(r:num -> num). aput 1 r {d} (anot 1 {v}) = {form}\" {{ intro; apply {rule} {{ arith }} {{ simp [anot_def, alim_def, WORD_def] }} }}"));
                extra = format!(", ago_def, shift{i}, literal{i}");
                (d, y.to_string())
            }
            Insn::Movk(d, lane, v) => {
                let x = m
                    .read(d)
                    .parse::<u64>()
                    .map_err(|_| "expected a constant before a wide move")?;
                let shift = 16 * lane;
                let y = (x & !(0xffffu64 << shift)) | (u64::from(v) << shift);
                let at = self.positions.label(at);
                self.line(format!("have literal_at{at} \"MOD (ains (MOD {x} WORD) {shift} 16 {v}) WORD = {y}\" {{ simp [ains_def, afield_def, WORD_def, pow2_num] }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, literal_at{at}");
                (d, y.to_string())
            }
            Insn::Add(d, n, _) | Insn::Addi(d, n, _) | Insn::Mul(d, n, _)
                if m.wraps.contains(&i) =>
            {
                let a = m.read(n);
                let (b, name, sign) = match op {
                    Insn::Add(_, _, r) => (m.read(r), "WADD", "+"),
                    Insn::Addi(_, _, c) => (c.to_string(), "WADD", "+"),
                    Insn::Mul(_, _, r) => (m.read(r), "WMUL", "*"),
                    _ => unreachable!(),
                };
                let value = format!("(MOD ({a} {sign} {b}) 18446744073709551616)");
                self.line(format!("have wrap{i} \"{name} {a} {b} = {value}\" {{ rewrite [{name}_def, WORD_def] }}"));
                extra = format!(", wrap{i}");
                (d, value)
            }
            Insn::Add(d, n, _) | Insn::Addi(d, n, _) => {
                let a = m.read(n);
                let b = match op {
                    Insn::Add(_, _, r) => m.read(r),
                    Insn::Addi(_, _, c) => c.to_string(),
                    _ => unreachable!(),
                };
                let sum = format!("({a} + {b})");
                let near = self.near_end(&sum);
                self.line(format!(
                    "have sum{i} \"WADD {a} {b} = {sum}\" {{ apply wadd_small >> {near} }}"
                ));
                extra = format!(", sum{i}");
                (d, sum)
            }
            Insn::Sub(d, n, _) | Insn::Subi(d, n, _) if m.wraps.contains(&i) => {
                let c = match op {
                    Insn::Sub(_, _, r) => m.read(r),
                    Insn::Subi(_, _, c) => c.to_string(),
                    _ => unreachable!(),
                };
                let value = format!("(WSUB {} {c})", m.read(n));
                self.line(format!(
                    "have below{i} \"{value} < WORD\" {{ apply difference_below }}"
                ));
                if self.flow.others {
                    self.distances(i, Some(&value));
                }
                (d, value)
            }
            Insn::Sub(d, n, _) | Insn::Subi(d, n, _) => {
                let a = m.read(n);
                let b = match op {
                    Insn::Sub(_, _, r) => m.read(r),
                    Insn::Subi(_, _, c) => c.to_string(),
                    _ => unreachable!(),
                };
                let both = a.parse::<u64>().ok().zip(b.parse::<u64>().ok());
                let folded = m
                    .made
                    .get(&i)
                    .filter(|_| !self.code.flat.is_empty() && both.is_none())
                    .and_then(|&x| self.flow.number(x));
                let rest = if let Some((x, y)) = both.filter(|(x, y)| x < y) {
                    let rest = x.wrapping_sub(y).to_string();
                    self.line(format!(
                        "have rest{i} \"WSUB {a} {b} = {rest}\" {{ simp [WSUB_def, WORD_def] }}"
                    ));
                    rest
                } else if let Some(rest) = folded {
                    self.line(format!(
                        r#"have rest{i} "WSUB {a} {b} = {rest}"
  {{ cases "{a} < {b}"
    {{ have high "WSUB {a} {b} + {b} = {a} + 18446744073709551615 + 1" {{ apply minus_round >> {TRY} }}; arith }}
    {{ have low "WSUB {a} {b} = DIFF {a} {b}" {{ apply minus_plain >> {TRY} }}; diffs; arith }} }}"#
                    ));
                    rest.to_string()
                } else {
                    let rest = format!("(DIFF {a} {b})");
                    self.line(format!(
                        "have rest{i} \"WSUB {a} {b} = {rest}\" {{ apply checked_sub >> {TRY} }}"
                    ));
                    rest
                };
                extra = format!(", rest{i}");
                (d, rest)
            }
            Insn::Mul(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let product = format!("({a} * {b})");
                self.line(format!(
                    "have product{i} \"WMUL {a} {b} = {product}\" {{ apply wmul_small >> {TRY} }}"
                ));
                extra = format!(", product{i}");
                (d, product)
            }
            Insn::Div(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let value = format!("(DIV {a} {b})");
                self.line(format!(
                    "have quotient{i} \"WDIV {a} {b} = {value}\" {{ apply word_quotient >> {TRY} }}"
                ));
                extra = format!(", quotient{i}");
                (d, value)
            }
            Insn::High(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let value = format!("(DIV (DIV ({a} * {b}) 4294967296) 4294967296)");
                self.line(format!("have high{i} \"MOD (adp3 1 6 0 (MOD 0 WORD) (MOD {a} WORD) (MOD {b} WORD)) WORD = {value}\" {{ apply high_word >> {{ assumption | {CLOSE} | {{ unfold [WORD_def]; arith }} }} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, high{i}");
                if let Some(scale) = m
                    .made
                    .get(&i)
                    .and_then(|x| self.flow.arithmetic_steps.get(x)?.quotient())
                {
                    let (proof, quotient) = scale.prove(i, &a, &b, &value);
                    self.line(proof);
                    write!(extra, ", scaled{i}").unwrap();
                    (d, quotient)
                } else {
                    (d, value)
                }
            }
            Insn::Spin(d, n, by) => {
                let a = m.read(n);
                let (scale, step) = (1u64 << (32 - by), 1u64 << by);
                let own = format!("(MOD {a} 4294967296)");
                let value = format!("((MOD ({own} * {scale}) 4294967296) + (DIV {own} {step}))");
                self.line(format!("have spin{i} \"MOD (aextr 0 {own} {own} {by}) 4294967296 = {value}\" {{ apply spin_word >> simp [pow2_num] }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, spin{i}");
                (d, value)
            }
            Insn::Fill(d, v) => {
                extra = self.shaped(i, "mask_load", "v", v, op);
                (d, v.to_string())
            }
            Insn::Masked(gate, d, n, v) => {
                let (rule, name) = match gate {
                    Gate::And => ("mask_and", "BAND"),
                    Gate::Or => ("mask_or", "BOR"),
                    Gate::Xor => ("mask_xor", "BXOR"),
                };
                extra = self.shaped(i, rule, &format!("({name} (r {n}) v)"), v, op);
                (d, format!("({name} {} {v})", m.read(n)))
            }
            Insn::And(d, n, r) => (d, format!("(BAND {} {})", m.read(n), m.read(r))),
            Insn::Or(d, n, r) => (d, format!("(BOR {} {})", m.read(n), m.read(r))),
            Insn::Xor(d, n, r) => (d, format!("(BXOR {} {})", m.read(n), m.read(r))),
            Insn::Lsrv(d, n, r) | Insn::Lslv(d, n, r) => {
                let (a, whole) = (m.read(n), m.read(r));
                let (b, tail) = match m.spared.get(&i) {
                    Some(&b) => (self.flow.show(b, &plain), "_spared"),
                    None => (whole.clone(), ""),
                };
                let right = matches!(op, Insn::Lsrv(..));
                let (value, rule, code) = if !right && a == "1" {
                    (format!("(pow2 {b})"), "shift_one", 8)
                } else if right {
                    (format!("(DIV {a} (pow2 {b}))"), "shift_right", 9)
                } else {
                    let value = format!("(MOD ({a} * (pow2 {b})) 18446744073709551616)");
                    (value, "shift_left", 8)
                };
                self.line(format!("have shift{i} \"MOD (atwo 1 {code} (MOD {a} WORD) (MOD {whole} WORD)) WORD = {value}\" {{ apply {rule}{tail} >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, shift{i}");
                (d, value)
            }
            Insn::Not(d, n) => {
                let a = m.read(n);
                self.line(format!("have single{i} \"!R W (r:num -> num) z c p (h:num -> num) nf vf. ago (LogR 1 1 1 0 {d} 31 {n} 0) R W r z c p h nf vf = Mach (UPDATE r {d} (DIFF 18446744073709551615 (MOD (r {n}) WORD))) z c (WADD p 4) h nf vf\" {{ apply not_word >> arith }}\n  have value{i} \"MOD {a} WORD = {a}\" {{ apply within_word; {TRY} }}"));
                extra = format!(", single{i}, value{i}");
                (d, format!("(DIFF 18446744073709551615 {a})"))
            }
            Insn::Cmn(n, r) => {
                m.summed = Some((n, r));
                return Ok(());
            }
            Insn::Carry(d, n) => return self.carry(m, i, at - 4, (d, n)),
            Insn::Spread(d, n, r, last) => {
                let a = m.read(n);
                let (rule, value) = match last {
                    63 => (format!("slide_word_{r}"), format!("(aasr 1 {a} {r})")),
                    _ => {
                        let (bits, size) = (last + 1, 1u64 << (last + 1));
                        let value = format!("(asx {bits} (MOD {a} {size}))");
                        (format!("wide_word_{bits}"), value)
                    }
                };
                self.line(format!("have spread{i} \"!y. MOD (abfm 1 0 {r} {last} y (MOD {a} WORD)) WORD = {value}\" {{ intro; apply {rule}; {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, spread{i}");
                (d, value)
            }
            Insn::Slide(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                self.line(format!("have slid{i} \"MOD (atwo 1 10 (MOD {a} WORD) (MOD {b} WORD)) WORD = aasr 1 {a} {b}\" {{ apply slide_any >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, slid{i}");
                (d, format!("(aasr 1 {a} {b})"))
            }
            Insn::Share(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let value = format!("(MOD (asdiv 1 {a} {b}) 18446744073709551616)");
                self.line(format!("have share{i} \"MOD (atwo 1 3 (MOD {a} WORD) (MOD {b} WORD)) WORD = {value}\" {{ apply share_any >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, share{i}");
                (d, value)
            }
            Insn::Reverse(d, n) => {
                let a = m.read(n);
                self.line(format!("have swap{i} \"MOD (aone 1 3 (MOD {a} WORD)) WORD = aone 1 3 {a}\" {{ apply swap_step >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, swap{i}");
                (d, format!("(aone 1 3 {a})"))
            }
            Insn::Zeros(d, n) | Insn::Mirror(d, n) => {
                let a = m.read(n);
                let (value, rule, code) = match op {
                    Insn::Zeros(..) => (format!("(aone 1 4 {a})"), "zeros_step", 4),
                    _ => {
                        let value = format!("(MOD (aone 1 0 {a}) 18446744073709551616)");
                        (value, "mirror_step", 0)
                    }
                };
                self.line(format!("have count{i} \"MOD (aone 1 {code} (MOD {a} WORD)) WORD = {value}\" {{ apply {rule} >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, count{i}");
                (d, value)
            }
            Insn::Blend(..) => {
                let (d, value, more) = self.blend(m, i, op)?;
                extra = more;
                (d, value)
            }
            Insn::Field(d, n, 8, 63) => (d, format!("(DIV {} 256)", m.read(n))),
            Insn::Field(d, n, r, last) => {
                let a = m.read(n);
                self.field(r, last);
                let value = field_value(&a, r, last);
                self.line(format!("have field{i} \"!y. MOD (abfm 1 2 {r} {last} y (MOD {a} WORD)) WORD = {value}\" {{ apply field_{r}_{last}; {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, field{i}");
                if r <= last || m.wraps.contains(&i) {
                    (d, value)
                } else {
                    let product = format!("({} * {})", lowest(&a, r, last), 1u64 << (64 - r));
                    self.line(format!("have product{i} \"{value} = {product}\" {{ apply arith_mod \"{product}\" \"18446744073709551616\" \"0\" \"{product}\" >> {TRY} }}"));
                    write!(extra, ", product{i}").unwrap();
                    (d, product)
                }
            }
            Insn::Load(..)
            | Insn::Store(..)
            | Insn::Fetch(..)
            | Insn::Place(..)
            | Insn::Take(..)
            | Insn::Give(..) => return self.access(m, i, at, op),
            Insn::Spot(d, n, r) => {
                let (from, k) = (m.read(n), m.read(r));
                let region = self.region(&from)?;
                let len = self.law.signature.room(region);
                let next = m.twins.get(&(i + 1)).ok_or("missing pair")?.1;
                let last = self.flow.show(next, &plain);
                self.line(format!("have fits{i} \"{last} + 8 <= {len}\" {TRY}\n  have addr{i} \"WADD {from} {k} = {from} + {k}\" {{ apply at_offset \"{from}\" \"{len}\" \"h\" >> {{ assumption | arith }} }}"));
                m.spots.insert(d, region);
                extra = format!(", addr{i}");
                (d, format!("({from} + {k})"))
            }
            Insn::LoadTwo(t, u, b, k) => return self.fetch_two(m, i, at, [t, u, b], k),
            Insn::StoreTwo(t, u, b, k) => return self.double(m, i, at, [t, u, b], k),
            Insn::Along(d, n, r, by) => return self.along(m, i, at, [d, n, r], by),
            Insn::Vector(op) => return self.vector(m, i, at, op),
            _ => return Err("unsupported instruction in a control graph".into()),
        };
        let want = m.made.get(&i).filter(|_| !self.code.flat.is_empty());
        let want = want.map(|&x| self.positions.result(self.flow, at, x));
        let value = match want {
            Some(want) if want != value => {
                self.line(foreign::equal(&format!("same{i}"), &value, &want));
                write!(extra, ", same{i}").unwrap();
                want
            }
            _ => value,
        };
        self.line(format!(
            "apply enter \"{}\" {{ assumption }}",
            self.positions.instruction(at, op)
        ));
        self.advance(at, at + 4, &extra, m);
        m.write(d, value);
        Ok(())
    }

    fn carry(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        (d, k): (Reg, Reg),
    ) -> Result<(), String> {
        let (n, r) = m.summed.take().ok_or("missing sum before a carry")?;
        let (a, b) = (m.read(n), m.read(r));
        let carry = format!("(DIV ({a} + {b}) 18446744073709551616)");
        let (x, value) = match k {
            31 => ("0".to_string(), carry),
            _ => (m.read(k), format!("({} + {carry})", m.read(k))),
        };
        let rules = m.rules();
        let read = format!("{{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith | simp }} | simp }}");
        let word = format!("{{ assumption | arith | {{ unfold [WORD_def]; arith }} | {TRY} }}");
        let (start, next, end) = (place(at), place(at + 4), place(at + 8));
        self.line(format!("have next{i} \"WADD {start} 4 = {next}\" {{ apply wadd_small >> arith }}\n  have after{i} \"WADD {next} 4 = {end}\" {{ apply wadd_small >> arith }}\n  apply carry_over \"{n}\" \"{r}\" \"{d}\" \"{k}\" \"{a}\" \"{b}\" \"{x}\" \"{value}\" \"{next}\" \"{end}\" {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} {{ arith }} {read} {read} {read} {word} {word} {{ arith }} {word}\n  intro\n  rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}]"));
        m.write(d, value);
        Ok(())
    }

    fn shaped(&mut self, i: usize, rule: &str, value: &str, v: u64, op: Insn) -> String {
        let shape = mask(v).expect("a mask");
        let (Insn::Fill(d, _) | Insn::Masked(_, d, ..)) = op else {
            unreachable!("a mask instruction");
        };
        let value = value.replace('v', &v.to_string());
        let bits = format!("1 {} {} {}", shape.wide, shape.turn, shape.ones);
        let term = op.term();
        let term = term.trim_start_matches("Ext ");
        self.line(format!("have shape{i} \"amask {bits} = {v}\" {{ simp [amask_def, arep_def, arot_def, aesize_def, alim_def, WORD_def, pow2_num] }}\n  have mask{i} \"!R W (r:num -> num) z c p (h:num -> num) nf vf. ago {term} R W r z c p h nf vf = Mach (UPDATE r {d} {value}) z c (WADD p 4) h nf vf\" {{ intro; apply {rule} >> {{ assumption | {{ simp }} | {{ rewrite [WORD_def]; arith }} }} }}"));
        format!(", mask{i}")
    }

    fn field(&mut self, r: u8, last: u8) {
        if !self.fields.insert((r, last)) {
            return;
        }
        let value = field_value("x", r, last);
        let close = if last == 63 {
            let limit = 1u128 << (64 - r);
            format!("have cut \"MOD {value} {limit} = {value}\" {{ apply arith_mod \"{value}\" \"{limit}\" \"0\" \"{value}\" >> arith }}; have small \"{value} <= x\" {{ apply div_le; arith }}; rewrite [cut]; {{ arith | apply arith_mod \"{value} * 1\" \"18446744073709551616\" \"0\" \"{value}\" >> arith }}")
        } else if r <= last {
            "arith".into()
        } else if last + 1 < r {
            "have whole \"DIV x 1 = x\" { arith }; rewrite [whole]; arith".into()
        } else {
            let power = 1u64 << (64 - r);
            let high = 1u64 << r;
            let part = format!("(MOD x {high} * {power})");
            format!("have parts \"{value} = {part}\" {{ apply arith_mod \"x * {power}\" \"18446744073709551616\" \"DIV x {high}\" \"{part}\" >> arith }}; have whole \"DIV x 1 = x\" {{ arith }}; rewrite [parts, whole]; apply arith_mod \"{part}\" \"18446744073709551616\" \"0\" \"{part}\" >> arith")
        };
        mark(&mut self.lemmas, Place::Common);
        writeln!(self.lemmas, "\ntheorem field_{r}_{last}: !x. x < WORD ==> !y. MOD (abfm 1 2 {r} {last} y (MOD x WORD)) WORD = {value}\nproof\n  intro\n  have small \"MOD x WORD = x\" {{ apply within_word; assumption }}\n  rewrite [small]; simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, abits_def, pow2_num, pow2_def]\n  unfold_at h1 [WORD_def]; unfold [WORD_def]\n  {close}\nqed").unwrap();
        mark(&mut self.lemmas, Place::Back);
    }

    fn byte_sized(&self, x: Term) -> String {
        match self.flow.node(x) {
            Node::Bits(op @ (super::Logic::Xor | super::Logic::Or), a, b) => {
                let rule = if op == super::Logic::Or {
                    "byte_or"
                } else {
                    "byte_xor"
                };
                let [a, b] = [a, b].map(|x| self.byte_sized(x));
                format!("apply {rule} {{ {a} }} {{ {b} }}")
            }
            Node::Bits(super::Logic::And, a, b) => {
                let small = self.byte_sized(a);
                let [a, b] = [a, b].map(|x| self.flow.show(x, &plain));
                format!("have least \"{a} < 256\" {{ {small} }}; note bounds band_facts \"{a}\" \"{b}\"; arith")
            }
            Node::Load(memory, region, index, Size::Byte)
                if self.flow.node(memory) != Node::Memory =>
            {
                let (base, len) = (word(region.0), self.law.signature.room(region));
                let [held, at] = [memory, index].map(|x| self.flow.show(x, &plain));
                let mask = self.mask();
                format!("have whole \"ordinary ({base}) ({len}) {held}\" {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }}; have least \"{held} (({base}) + {at}) < 256\" {{ apply typed_at \"{base}\" \"{len}\" >> {{ assumption | arith }} }}; {{ assumption | {{ unfold_at least [add_zero]; assumption }} }}")
            }
            _ => "arith".into(),
        }
    }

    fn wrote(&self, x: Term) -> Result<Vec<String>, String> {
        let Node::Store(before, region, _, value, size) = self.flow.node(x) else {
            return Err("missing memory update".into());
        };
        let mut out = Vec::new();
        let member = self.law.signature.allows(region)?;
        let (mask, after) = (self.mask(), self.flow.show(x, &plain));
        if self.flow.node(before) == Node::Memory {
            out.push(format!(
                "have living \"live {mask} h h\" {{ apply live_entry }}"
            ));
        }
        let fits = match self.code.flat.is_empty() {
            true => "arith".to_string(),
            false => format!("{{ arith | {{ {} }} }}", self.byte_sized(value)),
        };
        out.push(if size == Size::Byte {
            format!("have living \"live {mask} h {after}\" {{ apply live_put {{ assumption }} {{ {member} }} {{ {fits} }} }}")
        } else {
            format!("have living \"live {mask} h {after}\" {{ apply live_packed {{ assumption }} {{ intro; {member} }} }}")
        });
        Ok(out)
    }

    fn region(&self, base: &str) -> Result<Region, String> {
        let mut buffers = self.law.signature.placed();
        let found = buffers.find(|b| base == format!("({})", word(b.region.0)));
        Ok(found
            .ok_or("expected a slice base for a memory access")?
            .region)
    }

    fn double(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        [t, u, b]: [Reg; 3],
        far: u8,
    ) -> Result<(), String> {
        let region = match m.made.get(&i).map(|&x| self.flow.node(x)) {
            Some(Node::Store(_, region, ..)) => region,
            _ => match m.spots.get(&b) {
                Some(&region) => region,
                None => self.region(&m.read(b))?,
            },
        };
        let off = 8 * u16::from(far);
        let (base, len) = (region.0, self.law.signature.room(region));
        let rbase = word(base);
        let pair = *m.twins.get(&i).ok_or("missing pair")?;
        let index = [pair.0, pair.1].map(|x| self.flow.show(x, &plain));
        let [first, second] = [&index[0], &index[1]].map(|k| address(base, k));
        let (whole, k) = (m.read(b), &index[0]);
        self.line(format!("have span{i} \"{k} + 16 <= {len}\" {{ arith }}\n  have allow{i} \"permits W ({rbase} + {k}) 16\" {{ apply access_window \"W\" \"{rbase}\" \"{len}\" >> assumption }}\n  have end{i} \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}"));
        if k == "0" {
            self.line(format!("unfold_at allow{i} [add_zero]"));
        }
        let place = format!("(WADD (r {b}) {off})");
        self.line(format!("have zero{i} \"WADD {whole} {off} = {first}\" {{ apply wadd_small >> arith }}\n  have next{i} \"{first} + 8 = {second}\" {{ arith }}\n  have open{i} \"({first} + 16 <= WORD /\\ (!j. j < 16 ==> W ({first} + j))) = T\" {{ apply both_true {{ arith }} {{ have ok \"permits W {first} 16\" {{ assumption }}; unfold_at ok [permits_def]; assumption }} }}\n  have pair{i} \"!R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldp 2 0 {t} {u} {b} 0 {off}) R W r z c p h nf vf = (if {place} + 16 <= WORD /\\ (!j. j < 16 ==> W ({place} + j)) then Mach r z c (WADD p 4) (store 8 (store 8 h {place} (MOD (r {t}) WORD)) ({place} + 8) (MOD (r {u}) WORD)) nf vf else Mach r z c p h nf vf)\" {{ apply two_stores >> arith }}"));
        let mut extra = format!(", pair{i}, zero{i}, next{i}, open{i}");
        for (j, (d, k, spot)) in [(t, &index[0], &first), (u, &index[1], &second)]
            .into_iter()
            .enumerate()
        {
            let (value, name) = (m.read(d), format!("{i}n{j}"));
            if self.tall {
                let value = Some(value.clone());
                extra.push_str(&self.unveil(m, &name, base, &len, k, Size::Double, value));
            }
            self.line(format!("have value{name} \"MOD {value} WORD = {value}\" {{ apply within_word; {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }}"));
            write!(extra, ", value{name}").unwrap();
            m.memory = format!("(store 8 {} {spot} {value})", m.memory);
        }
        let op = Insn::StoreTwo(t, u, b, far);
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        self.advance(at, at + 4, &extra, m);
        Ok(())
    }

    fn fetch_two(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        [t, u, b]: [Reg; 3],
        far: u8,
    ) -> Result<(), String> {
        let region = match m.spots.get(&b) {
            Some(&region) => region,
            None => self.region(&m.read(b))?,
        };
        let off = 8 * u16::from(far);
        let (base, len) = (region.0, self.law.signature.room(region));
        let rbase = word(base);
        let pair = *m.twins.get(&i).ok_or("missing pair")?;
        let index = [pair.0, pair.1].map(|x| self.flow.show(x, &plain));
        let [first, second] = [&index[0], &index[1]].map(|k| address(base, k));
        let (whole, k, memory) = (m.read(b), &index[0], m.memory.clone());
        self.line(format!("have span{i} \"{k} + 16 <= {len}\" {TRY}\n  have allow{i} \"permits R ({rbase} + {k}) 16\" {{ apply access_window \"R\" \"{rbase}\" \"{len}\" >> assumption }}\n  have end{i} \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}"));
        if k == "0" {
            self.line(format!("unfold_at allow{i} [add_zero]"));
        }
        let place = format!("(WADD (r {b}) {off})");
        self.line(format!("have zero{i} \"WADD {whole} {off} = {first}\" {{ rewrite [WADD_def, add_zero]; apply within_word; arith }}\n  have next{i} \"{first} + 8 = {second}\" {{ arith }}\n  have open{i} \"({first} + 16 <= WORD /\\ (!j. j < 16 ==> R ({first} + j))) = T\" {{ apply both_true {{ arith }} {{ have ok \"permits R {first} 16\" {{ assumption }}; unfold_at ok [permits_def]; assumption }} }}\n  have pair{i} \"!R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldp 2 1 {t} {u} {b} 0 {off}) R W r z c p h nf vf = (if {place} + 16 <= WORD /\\ (!j. j < 16 ==> R ({place} + j)) then Mach (UPDATE (UPDATE r {t} (MOD (load 8 h {place}) WORD)) {u} (MOD (load 8 h ({place} + 8)) WORD)) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)\" {{ intro; apply two_loads >> arith }}"));
        let mut extra = format!(", pair{i}, zero{i}, next{i}, open{i}");
        let (mask, mut current) = (self.mask(), memory.clone());
        if memory != "h" {
            if self.law.signature.writes(region) {
                self.line(format!("have ordinary{i} \"ordinary ({rbase}) ({len}) {memory}\" {{ apply live_span \"{mask}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }}"));
            } else {
                current = "h".into();
            }
        }
        let mut values = Vec::new();
        for (j, (k, spot)) in [(&index[0], &first), (&index[1], &second)]
            .into_iter()
            .enumerate()
        {
            let name = format!("{i}n{j}");
            if memory != current {
                let outside = self.law.signature.excludes(region);
                self.line(format!("have same{name} \"load 8 {memory} {spot} = load 8 h {spot}\" {{ apply live_packed_read \"8\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }} }}", touched(&mask)));
                write!(extra, ", same{name}").unwrap();
            }
            if self.tall {
                extra = self.unveil(m, &name, base, &len, k, Size::Double, None) + &extra;
            }
            self.line(format!("have bound{name} \"load 8 {current} ({rbase} + {k}) < {}\" {{ apply read_bound \"{rbase}\" \"{len}\" >> {{ assumption | arith | {{ rewrite [read_limits]; simp }} }} }}\n  have loaded{name} \"load 8 {current} ({rbase} + {k}) < WORD\" {{ unfold [WORD_def]; arith }}", Size::Double.limit()));
            if k == "0" {
                self.line(format!(
                    "unfold_at loaded{name} [add_zero]; unfold_at bound{name} [add_zero]"
                ));
            }
            let value = format!("(load 8 {current} {spot})");
            self.line(format!("have value{name} \"MOD {value} WORD = {value}\" {{ apply within_word; {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }}"));
            write!(extra, ", value{name}").unwrap();
            values.push(value);
        }
        let op = Insn::LoadTwo(t, u, b, far);
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        self.advance(at, at + 4, &extra, m);
        for (d, value) in [t, u].into_iter().zip(values) {
            m.write(d, value);
        }
        Ok(())
    }

    fn access(&mut self, m: &mut Simulation, i: usize, at: usize, op: Insn) -> Result<(), String> {
        let (d, n, count, size, read) = match op {
            Insn::Load(d, n, r, size) | Insn::Fetch(d, n, r, size) => (d, n, m.read(r), size, true),
            Insn::Store(d, n, r, size) | Insn::Place(d, n, r, size) => {
                (d, n, m.read(r), size, false)
            }
            Insn::Take(d, n, k, size) => {
                (d, n, (u64::from(k) * size.bytes()).to_string(), size, true)
            }
            Insn::Give(d, n, k, size) => {
                (d, n, (u64::from(k) * size.bytes()).to_string(), size, false)
            }
            _ => return Err("expected a memory access".into()),
        };
        let permit = if read { "R" } else { "W" };
        let from = m.read(n);
        let buffer = self
            .law
            .signature
            .placed()
            .find(|b| from == format!("({})", word(b.region.0)))
            .ok_or("expected a slice base for a memory access")?;
        let (base, len) = (buffer.region.0, self.law.signature.room(buffer.region));
        let rbase = word(base);
        let scaled = matches!(op, Insn::Fetch(..) | Insn::Place(..));
        let k = match scaled {
            true => format!("({count} * {})", size.bytes()),
            false => count.clone(),
        };
        let spot = address(base, &k);
        let width = size.bytes();
        let memory = m.memory.clone();
        let mask = self.mask();
        let fixed = !self.law.signature.writes(buffer.region);
        let outside = self.law.signature.excludes(buffer.region);
        let mut extra = String::new();
        let shown = match m.spared.get(&i) {
            Some(&x) => self.flow.show(x, &plain),
            None => m.read(d),
        };
        let mut current = memory.clone();
        self.line(if size == Size::Byte {
            format!("have fits{i} \"{k} < {len}\" {TRY}")
        } else {
            format!("have fits{i} \"{k} + {width} <= {len}\" {TRY}")
        });
        self.line(format!("have addr{i} \"WADD ({rbase}) {k} = {rbase} + {k}\" {{ apply at_offset \"{rbase}\" \"{len}\" \"h\" >> {{ assumption | arith }} }}"));
        if read && memory != "h" {
            if fixed {
                current = "h".into();
                self.line(if size == Size::Byte {
                    format!("have same{i} \"{memory} {spot} = h {spot}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}")
                } else {
                    format!("have same{i} \"load {width} {memory} {spot} = load {width} h {spot}\" {{ apply live_packed_read \"{width}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }} }}", touched(&mask))
                });
                extra = format!(", same{i}");
            } else {
                self.line(format!("have ordinary{i} \"ordinary ({rbase}) ({len}) {memory}\" {{ apply live_span \"{mask}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }}"));
            }
        }
        if read && !self.code.flat.is_empty() {
            self.line(match size {
                Size::Byte => format!("have bound{i} \"{current} ({rbase} + {k}) < 256\" {{ apply typed_at \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"),
                _ => format!("have bound{i} \"load {width} {current} ({rbase} + {k}) < {}\" {{ apply read_bound \"{rbase}\" \"{len}\" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}", 1u128 << (8 * width)),
            });
            if k == "0" {
                self.line(format!("unfold_at bound{i} [add_zero]"));
            }
        }
        if self.tall {
            let value = (!read).then(|| shown.clone());
            extra = self.unveil(m, i, base, &len, &k, size, value) + &extra;
        }
        if size == Size::Byte {
            self.line(format!("have allow{i} \"{permit} ({rbase} + {k})\" {{ apply may_access \"{permit}\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"));
            if k == "0" {
                self.line(format!("unfold_at allow{i} [add_zero]; have allow{i} \"{permit} ({rbase})\" {{ assumption }}"));
            }
            let zero = if k == "0" { ", add_zero" } else { "" };
            let value = shown.clone();
            if !read && m.spared.contains_key(&i) {
                self.line(format!(
                    "have byte{i} \"MOD {} 256 = {value}\" {{ arith }}",
                    m.read(d)
                ));
                extra = format!(", store_form, byte{i}{extra}");
            } else if !read {
                let mixed = |ways: &str| {
                    format!("{{ arith | {{ apply byte_xor {ways} {ways} }} | {{ apply byte_or {ways} {ways} }} }}")
                };
                let small = match self.code.flat.is_empty() || !value.starts_with("(B") {
                    true => "arith".to_string(),
                    false => mixed(&mixed("{ arith }")),
                };
                self.line(format!(
                    "have byte{i} \"MOD {value} 256 = {value}\" {{ apply byte_value; {small} }}"
                ));
                extra = format!(", store_form, byte{i}{extra}");
            }
            self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
            if read {
                self.advance(at, at + 4, &format!(", addr{i}, allow{i}{zero}{extra}"), m);
                m.write(d, format!("({current} {spot})"));
            } else {
                let rules = m.rules();
                self.line(format!("have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  rewrite [store_form, select_yes, select_no, reflexive, UPDATE_def, pc{at}, addr{i}, allow{i}{zero}, byte{i}{}{rules}]", place(at), place(at + 4), if self.tall { format!(", unveil{i}") } else { String::new() }));
                m.memory = format!("(put {memory} {spot} {value})");
            }
            return Ok(());
        }
        let limit = size.limit();
        let [near, below] = ["arith", "arith [arith_zero_le]"].map(|last| match self.crowded {
            true => {
                format!("{{ {{ only [end{i}, fits{i}]; arith [arith_zero_le] }} | {last} }}")
            }
            false => format!("{{ {last} }}"),
        });
        let turn = match self.crowded {
            true => "{ { only; arith } | arith }",
            false => "{ arith }",
        };
        let window = self.tally(&rbase).unwrap_or_else(|| {
            format!("apply access_window \"{permit}\" \"{rbase}\" \"{len}\" >> assumption")
        });
        self.line(format!("have allow{i} \"permits {permit} ({rbase} + {k}) {width}\" {{ {window} }}\n  have end{i} \"{rbase} + {len} < WORD\" {{ apply span_end \"{rbase}\" \"{len}\" \"h\"; assumption }}\n  have room{i} \"{rbase} + {k} + {width} <= WORD\" {near}\n  have idx{i} \"{k} < WORD\" {below}"));
        if k == "0" {
            self.line(format!(
                "unfold_at allow{i} [add_zero]; unfold_at room{i} [add_zero]"
            ));
        }
        let value = if read {
            self.line(format!("have bound{i} \"load {width} {current} ({rbase} + {k}) < {limit}\" {{ apply read_bound \"{rbase}\" \"{len}\" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}\n  have loaded{i} \"load {width} {current} ({rbase} + {k}) < WORD\" {{ unfold [WORD_def]; arith }}"));
            if k == "0" {
                self.line(format!(
                    "unfold_at loaded{i} [add_zero]; unfold_at bound{i} [add_zero]"
                ));
            }
            format!("(load {width} {current} {spot})")
        } else {
            m.read(d)
        };
        if m.spared.contains_key(&i) {
            self.line(format!("have low{i} \"!m. store {width} m {spot} {value} = store {width} m {spot} {shown}\" {{ intro; apply store_low_{width}; arith }}"));
            extra = format!(", low{i}{extra}");
        }
        let rules = m.rules();
        if scaled && size == Size::Double {
            self.line(format!("have turn{i} \"8 * {count} = {k}\" {turn}\n  have edge{i} \"{spot} + 8 < WORD\" {near}\n  have readable{i} \"!j. j < 8 ==> {permit} ({spot} + j)\" {{ have ok \"permits {permit} {spot} 8\" {{ assumption }}; unfold_at ok [permits_def]; assumption }}\n  have open{i} \"({spot} + 8 < WORD /\\ (!j. j < 8 ==> {permit} ({spot} + j))) = T\" {{ apply both_true >> assumption }}\n  apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, select_yes, select_no, reflexive, UPDATE_def, pc{at}{rules}, turn{i}, open{i}{extra}]", op.term(), place(at), place(at + 4)));
            if read {
                m.write(d, value);
            } else {
                m.memory = format!("(store 8 {memory} {spot} {value})");
            }
            return Ok(());
        }
        let (rule, narrow, more) = if scaled {
            let narrow = format!("  have narrow{i} \"MOD {count} WORD = {count}\" {{ apply within_word; arith [arith_zero_le] }}\n");
            ("scaled_access", narrow, format!(", narrow{i}"))
        } else if matches!(op, Insn::Take(..) | Insn::Give(..)) {
            ("near_access", String::new(), String::new())
        } else {
            ("wide_access", String::new(), String::new())
        };
        let apart = if value.contains("DIFF") {
            "diffs; "
        } else {
            ""
        };
        self.line(format!("have readable{i} \"!j. j < {width} ==> {permit} ({spot} + j)\" {{ have ok \"permits {permit} {spot} {width}\" {{ assumption }}; unfold_at ok [permits_def]; assumption }}\n  have extent{i} \"{spot} + {width} <= WORD\" {{ assumption }}\n  have fine{i} \"!q. aok {permit} q {n} {spot} {width} = T\" {{ intro; apply access_ok {{ arith }} {{ assumption }} {{ assumption }} }}\n  have index{i} \"MOD {k} WORD = {k}\" {{ apply within_word; assumption }}\n{narrow}  have value{i} \"MOD {value} WORD = {value}\" {{ apply within_word; {{ assumption | arith | {{ {apart}unfold [WORD_def]; arith }} }} }}\n  apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, select_yes, select_no, add_zero, reflexive, {rule}, amem_def, aget_def, aldv_def, aput_def, alim_def, UPDATE_def, pc{at}{rules}, addr{i}, fine{i}, index{i}{extra}, value{i}, pow2_1, pow2_2, pow2_three{more}]", op.term(), place(at), place(at + 4)));
        if read {
            m.write(d, value);
        } else {
            m.memory = format!("(store {width} {memory} {spot} {shown})");
        }
        Ok(())
    }

    fn fork(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        op: Insn,
        facts: &Known,
    ) -> Result<(), String> {
        let at = self.code.segments[&k].offset + 4 * i;
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let a_text = a.clone();
        let (taken, jump, equal) = match op {
            Insn::Bhs(d) | Insn::Bge(d) => (true, d, false),
            Insn::Blo(d) | Insn::Blt(d) => (false, d, false),
            Insn::Beq(d) | Insn::Empty(_, d) => (true, d, true),
            Insn::Bne(d) | Insn::Filled(_, d) | Insn::RepeatNe(d) => (false, d, true),
            Insn::RepeatHs(d) => (true, d, false),
            Insn::Repeat(d) => (false, d, false),
            _ => unreachable!(),
        };
        let order = matches!(op, Insn::Bge(_) | Insn::Blt(_));
        let cond = if equal {
            format!("{a} = {b}")
        } else if order {
            format!("{} <= {}", up(&b), up(&a))
        } else {
            format!("{b} <= {a}")
        };
        let End::Branch(fact, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected branch".into());
        };
        let segment = &self.code.segments[&k];
        let jumped = segment.jumped.ok_or("missing jump")?;
        let swapped = jumped == no;
        let other = if swapped { yes } else { no };
        let back = op.climbs().is_some();
        let beyond = i + jump as usize / 4;
        let beyond = (!back && beyond < segment.code.len()).then_some(beyond);
        let far = match back {
            true => at - jump as usize,
            false => at + jump as usize,
        };
        let jump = match back {
            true => 0u64.wrapping_sub(u64::from(jump)),
            false => u64::from(jump),
        };
        let near = at + 4;
        let positions = self.positions;
        let label = positions.label(at);
        let jump = positions.distance(at, jump);
        let jump = jump.as_str();
        let (yes, no) = if taken { (jump, "4") } else { ("4", jump) };
        let test = match op {
            Insn::Empty(n, _) => Some((n, "empty_test", "")),
            Insn::Filled(n, _) => Some((n, "filled_test", " { simp }")),
            _ => None,
        };
        let test = test.map(|(n, rule, own)| {
            let rules = m.rules();
            let small = if own.is_empty() { "" } else { TRY };
            move |to: usize, choice: &str| {
                format!("apply {rule} \"{n}\" \"{}\" \"{}\" \"{jump}\" {{ assumption }}{own} {{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }} {small} {{ {choice} }}", a_text, positions.address(to))
            }
        });
        let rules = m.rules();
        let read = format!("{{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }}");
        let contrast = match (self.code.segments[&k].code[i.saturating_sub(1)], op) {
            (Insn::Cmp(n, r), Insn::Bge(_) | Insn::Blt(_)) => Some((
                format!("order_branch_{} \"{n}\" \"{r}\"", 11 - u8::from(taken)),
                true,
            )),
            (Insn::Cmpi(n, _), Insn::Bge(_) | Insn::Blt(_)) => Some((
                format!("order_small_{} \"{n}\"", 11 - u8::from(taken)),
                false,
            )),
            _ => None,
        };
        if test.is_none() && contrast.is_none() {
            self.line(format!(
                "apply enter \"{}\" {{ assumption }}",
                positions.instruction(at, op)
            ));
        }
        if back {
            let (here, there) = (place(at), place(far));
            self.line(format!("have raw \"WADD {here} {jump} = p + {far}\" {{ apply pc_back >> arith }}\n  have back \"WADD {here} {jump} = {there}\" {{ arith }}"));
        }
        let sure = match (a.parse::<u64>(), b.parse::<u64>()) {
            (Ok(a), Ok(b)) if !order => Some(if equal { a == b } else { b <= a }),
            _ => (equal && a == b).then_some(true),
        };
        if let Some(sure) = sure {
            let jumps = sure == taken;
            let (step, to) = if jumps { (jump, far) } else { ("4", near) };
            let travel = positions.travel(at, to);
            if let Some(test) = &test {
                let choose = if sure { "take_yes" } else { "take_no" };
                self.line(test(
                    to,
                    &format!("apply {choose} {{ simp }} {{ {travel} }}"),
                ));
            } else {
                self.line(format!("have pc{label} \"WADD {} {step} = {}\" {{ {travel} }}\n  rewrite [go_def, ago_def, aholds_def, select_yes, select_no, reflexive, pc{label}]", positions.address(at), positions.address(to)));
            }
            return if jumps {
                match beyond {
                    Some(i) => self.run(k, m, i, jumped, facts),
                    None => self.arrive(k, m, jumped),
                }
            } else {
                self.run(k, m, i + 1, other, facts)
            };
        }
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let to = if positive == taken { far } else { near };
            let guard = if positive {
                cond.clone()
            } else {
                format!("~({cond})")
            };
            let choose = if positive { "take_yes" } else { "take_no" };
            let extra = if matches!(op, Insn::Beq(_)) {
                ", ago_def, aholds_def, select_yes, reflexive"
            } else {
                ""
            };
            let here = positions.address(at);
            let step = match back && positive == taken {
                true => "assumption".into(),
                false => positions.travel(at, to),
            };
            if let Some(test) = &test {
                let choice = format!("apply {choose} {{ assumption }} {{ {step} }}");
                self.line(format!(
                    "{{ have guard{i} \"{guard}\" {{ assumption }}\n  {}",
                    test(to, &choice)
                ));
            } else if let Some((rule, word)) = &contrast {
                let other = if *word { read.as_str() } else { "" };
                let near = place(at - 4);
                let high = |x: &str| match x.parse::<u64>() {
                    Ok(n) => (n ^ 1 << 63).to_string(),
                    Err(_) => up(x),
                };
                let fixed = [&a, &b].iter().any(|x| x.parse::<u64>().is_ok());
                let plain = match (fixed, positive) {
                    (false, _) => String::new(),
                    (_, true) => format!(
                        "\n  have open{i} \"{} <= {}\" {{ arith }}",
                        high(&b),
                        high(&a)
                    ),
                    _ => format!(
                        "\n  have open{i} \"~({} <= {})\" {{ arith }}",
                        high(&b),
                        high(&a)
                    ),
                };
                self.line(format!("{{ have guard{i} \"{guard}\" {{ assumption }}{plain}\n  apply {rule} \"{a}\" \"{b}\" \"{jump}\" \"{}\" \"{here}\" {{ assumption }} {{ assumption }} {{ apply wadd_small \"{near}\" \"4\" >> arith }} {read} {other} {TRY} {TRY} {{ apply {choose} {{ unfold [up_def]; assumption }} {{ apply wadd_small >> arith }} }}\n  intro", place(to)));
            } else {
                self.line(format!("{{ have guard{i} \"{guard}\" {{ assumption }}\n  have pc{label} \"(if {cond} then WADD {here} {yes} else WADD {here} {no}) = {}\" {{ apply {choose} {{ assumption }} {{ {step} }} }}\n  rewrite [go_def{extra}, pc{label}]", positions.address(to)));
            }
            let mut side = m.clone();
            let holds = if (positive == taken) == !swapped {
                fact
            } else {
                fact.invert()
            };
            let text = self.flow.state(holds, &plain);
            if super::adopt::aligned()
                && equal
                && matches!(
                    op.scalar(),
                    Some(crate::arm::scalar::Scalar::Test(0 | 1, _))
                )
            {
                if let Some([x, y]) = self.code.segments[&k].plan.get(&i).map(Vec::as_slice) {
                    let [x, y] = [*x, *y].map(|t| self.flow.show(t, &plain));
                    self.line(format!("have same{i} \"({cond}) <=> ({x} = {y})\" {{ apply chunk_equal >> arith }}\n  unfold_at guard{i} [same{i}]"));
                }
            }
            if text.trim_matches(['(', ')']) != guard {
                let more = match self.code.flat.is_empty() {
                    true => "",
                    false => " | { diffs; arith }",
                };
                self.line(format!(
                    "have side{i} \"{text}\" {{ assumption | arith{more} }}"
                ));
            }
            if positive == taken {
                match beyond {
                    Some(i) => self.run(k, &mut side, i, jumped, facts)?,
                    None => self.arrive(k, &side, jumped)?,
                }
            } else {
                self.run(k, &mut side, i + 1, other, facts)?;
            }
            self.line("}");
        }
        Ok(())
    }

    fn meet(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        op: Insn,
        chain: &Chain,
    ) -> Result<(), String> {
        let at = self.code.segments[&k].offset + 4 * i;
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let (jump, cond, extra) = match op {
            Insn::Beq(d) => {
                let cond = m.joined.clone().ok_or("missing joined compare")?;
                (d, cond, ", ago_def, aholds_def, select_yes, reflexive")
            }
            Insn::Bhs(d) => (d, format!("{b} <= {a}"), ""),
            _ => return Err("unexpected joined branch".into()),
        };
        let blocks = std::iter::once(k).chain(chain.links.iter().copied());
        let blocks = blocks.collect::<Vec<_>>();
        let mut tests = Vec::new();
        for &j in &blocks {
            let End::Branch(fact, yes, _) = self.flow.blocks[j].end else {
                return Err("unexpected end in a chain".into());
            };
            tests.push(if yes == chain.to { fact } else { fact.invert() });
        }
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        let here = place(at);
        let pc = |guard: &str, proof: &str, choose: &str, to: usize| {
            format!("have guard{i} \"{guard}\" {{ {proof} }}\n  have pc{at} \"(if {cond} then WADD {here} {jump} else WADD {here} 4) = {}\" {{ apply {choose} {{ assumption }} {{ apply wadd_small >> arith }} }}\n  rewrite [go_def{extra}, pc{at}]", place(to))
        };
        for (n, (&j, &test)) in blocks.iter().zip(&tests).enumerate() {
            let proof = match chain.test {
                Joined::Any(..) => "{ simp | arith }".to_string(),
                Joined::Outside(x, low, high) => format!(
                    "apply outside_taken \"{}\" \"{low}\" \"{high}\" \"{}\" >> {{ {TRY} | {{ left; arith }} | {{ right; arith }} }}",
                    self.flow.show(x, &plain),
                    high - low
                ),
            };
            let text = self.flow.state(test, &plain);
            let rest = self.flow.state(test.invert(), &plain);
            self.line(format!(
                "cases \"{text}\"\n  {{ have side{n} \"{text}\" {{ assumption }}"
            ));
            self.line(pc(&cond, &proof, "take_yes", at + jump as usize));
            self.arrive(j, m, chain.to)?;
            self.line(format!(
                "}}\n  {{ have side{n} \"{rest}\" {{ assumption | arith }}"
            ));
        }
        let proof = match chain.test {
            Joined::Any(..) => "{ simp | arith }".to_string(),
            Joined::Outside(x, low, high) => format!(
                "apply outside_passed \"{}\" \"{low}\" \"{high}\" \"{}\" >> {TRY}",
                self.flow.show(x, &plain),
                high - low
            ),
        };
        self.line(pc(&format!("~({cond})"), &proof, "take_no", at + 4));
        self.leave_chain(k, m, i + 1, blocks[blocks.len() - 1], chain.out)?;
        self.line("}".repeat(blocks.len()));
        Ok(())
    }

    fn raised(&mut self, claims: &[Claim], map: &BTreeMap<usize, Term>, named: Names) -> String {
        let raw = claims
            .iter()
            .map(|c| (!c.is_plain()).then(|| self.flow.announce(c, named)))
            .collect::<Vec<_>>();
        let mut raised = String::new();
        for (at, (claim, raw)) in claims.iter().zip(raw).enumerate() {
            let Some(raw) = raw else {
                continue;
            };
            let real = self.flow.replace_claim(claim, map);
            let text = self.flow.announce(&real, &plain);
            if text == raw {
                continue;
            }
            let given = real
                .bound
                .map(|(p, ..)| format!(" \"{}\"", plain(Slot::Param(p))))
                .unwrap_or_default();
            let goal = self.flow.state(real.goal, &plain);
            writeln!(raised, "  have folded{at} \"{text}\" {{ assumption }}\n  have raised \"{raw}\" {{ intro; have part \"{goal}\" {{ {{ apply folded{at}{given} >> {TRY} }} | simp }}; {TRY} }}").unwrap();
        }
        raised
    }

    fn arrive(&mut self, k: usize, m: &Simulation, to: usize) -> Result<(), String> {
        let block = &self.flow.blocks[k];
        let map = self
            .flow
            .edges(to)
            .into_iter()
            .find(|e| e.0 == k)
            .map(|e| e.1)
            .unwrap_or_default();
        let looping = self.flow.repeats(to) && block.loops.contains(&to);
        let known = self.known(to);
        let scope = self.scope[&to].clone();
        let shown = scope
            .iter()
            .chain(map.keys())
            .map(|&p| match map.get(&p) {
                Some(&x) => (p, self.flow.show(x, &plain)),
                None => (p, plain(Slot::Param(p))),
            })
            .collect::<BTreeMap<_, _>>();
        let value = |p: usize| match shown.get(&p) {
            Some(text) => text.clone(),
            None => plain(Slot::Param(p)),
        };
        let named = |slot: Slot| match slot {
            Slot::Param(p) => value(p),
            slot => plain(slot),
        };
        let mut raised = self.raised(&known.claims, &map, &named);
        let notes = self.flow.blocks[to].notes.iter();
        for (i, (_, claim, fact)) in notes.filter(|n| n.0 == k).enumerate() {
            let i = if i == 0 { String::new() } else { i.to_string() };
            let text = self.flow.announce(claim, &plain);
            let (goal, note) = (
                self.flow.state(claim.goal, &plain),
                self.flow.state(*fact, &plain),
            );
            let guards = " { assumption | arith | simp }".repeat(claim.guards.len());
            writeln!(raised, "  have given{i} \"{text}\" {{ assumption }}\n  have part{i} \"{goal}\" {{ assumption | {{ apply given{i}{guards} }} }}\n  have note{i} \"{note}\" {{ assumption | arith | simp }}").unwrap();
        }
        self.out.push_str(&raised);
        if self.manner.lift().is_some() {
            self.line("apply leave");
        }
        let flow = &*self.flow;
        let value = |p: usize| match map.get(&p) {
            Some(&x) => flow.show(x, &plain),
            None => plain(Slot::Param(p)),
        };
        let own = self.flow.blocks[to].cases.len();
        let entry = self.flow.blocks[to].entries.iter().position(|&b| b == k);
        let mut text = String::new();
        let mut premises = String::new();
        if looping {
            let given = flow.blocks[to]
                .owned()
                .map(|p| format!("\"{}\" ", value(p)))
                .collect::<String>();
            writeln!(
                text,
                "  have next \"{}\" {{ assumption }}\n  apply next {given}",
                self.again(to, 'y', "q", None)
            )
            .unwrap();
            premises.push_str(match flow.blocks[to].endless {
                true => " { assumption | arith }",
                false => " { apply gap_less >> { assumption | arith | { simp >> arith } | { diffs; arith } } }",
            });
        } else {
            let given = scope
                .iter()
                .map(|&p| format!("\"{}\" ", value(p)))
                .collect::<String>();
            writeln!(
                text,
                "  apply go{to} \"f\" \"R\" \"W\"{} \"r\" \"h\" \"p\" {given}",
                self.given()
            )
            .unwrap();
            premises.push_str(&self.basics());
        }
        premises.push_str(&format!(" {TRY}").repeat(known.claims.len()));
        let cases = known.cases.len();
        for at in 0..cases {
            match entry.filter(|_| own > 0 && at + 1 == cases) {
                None => premises.push_str(" { assumption }"),
                Some(i) if self.merged(to) => {
                    let close = nested(&self.flow.blocks[to].cases[i].inner);
                    write!(premises, " {{ apply join{to}_{i}; conjs >> {close} }}").unwrap();
                }
                Some(i) => {
                    let turn = if i + 1 == own { "" } else { "left; " };
                    let skip = "right; ".repeat(i);
                    let close = nested(&self.flow.blocks[to].cases[i].inner);
                    write!(premises, " {{ {skip}{turn}conjs >> {close} }}").unwrap();
                }
            }
        }
        premises.push_str(&" { assumption | apply live_entry }".repeat(known.live.len()));
        let rules = m.rules();
        let g = m.names();
        let count = self.entries(to).len();
        let count = count + self.kept().len() + usize::from(self.link_address(to).is_some());
        let flags = match self.code.segments[&to].comparison {
            None => String::new(),
            Some(prior) => {
                let [a, b] =
                    [prior.a, prior.b].map(|x| self.small(prior.wide, &flow.show(x, &named)));
                format!(" {{ simp | assumption }} {{ simp | assumption }} {{ assumption | {{ apply compare_order {a} {b} }} }}")
            }
        };
        let fuel = if self.manner.fueled() {
            m.fueled(&[])
        } else {
            String::new()
        };
        let soft = if self.manner.fueled() {
            m.soft()
        } else {
            String::new()
        };
        let lits = match self.gliding(to) {
            true => self.lits("u"),
            false => Vec::new(),
        };
        let lits = lits.iter().map(|l| format!(" {}", self.lit(m, l.0)));
        let lits = lits.collect::<String>();
        let shifted = if super::adopt::batched() {
            " | { diffs; arith } | { simp [chunk_zero] >> arith }"
        } else {
            ""
        };
        let anchor = if self.behavior.anchors.contains_key(&to) {
            " { assumption }"
        } else {
            ""
        };
        let next = self
            .behavior
            .step
            .get(&(k, to))
            .map_or_else(String::new, |rule| format!(" {{ {rule} }}"));
        premises.push_str(&format!(
            " {{ apply arrive{to}{anchor}{next}{}{flags}{lits} {{ intro; {{ assumption | {{ apply saved >> assumption }} | {{ apply saved >> assumption }} | {{ ifs >> {{ arith | {{ apply saved >> assumption }} }} }} | {} | {{ simp [UPDATE_def]; ifs >> {{ arith | {{ apply saved >> assumption }} }} }}{soft} }} }}{} }}",
            format!(" {{ {g}{{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption{shifted} }} }} | assumption | arith | simp | {{ simp [UPDATE_def{rules}] >> arith }} | {{ diffs; arith }}{fuel} }}").repeat(count),
            m.still(&[], self.manner.fueled()),
            if self.tall {
                let first = format!("rewrite [select_yes, select_no, reflexive{rules}]; {{ assumption | arith | simp }}");
                format!(" {{ {{ {first} }} | assumption | arith | {{ simp [UPDATE_def{rules}] >> arith }} }} {{ assumption }}")
            } else {
                String::new()
            }
        ));
        if !looping {
            let outer = self.flow.blocks[to]
                .loops
                .iter()
                .filter(|&&h| h != to)
                .count();
            premises.push_str(&" { assumption }".repeat(outer));
        }
        self.out.push_str(&text);
        self.line(premises.replace("apply saved", &format!("apply saved{}", m.tag())));
        Ok(())
    }

    fn heaps(&self) -> BTreeSet<String> {
        let heaps = self.flow.heaps().into_iter();
        heaps.map(|p| plain(Slot::Param(p))).collect()
    }

    fn finish(&mut self, k: usize, m: &Simulation, facts: &Known) -> Result<(), String> {
        let End::Return(line, mut all) = self.flow.blocks[k].end.clone() else {
            return Err("unexpected return".into());
        };
        let own = all.len();
        all.extend(self.flow.blocks[k].state.iter().skip(1));
        let values = all
            .iter()
            .map(|&x| self.flow.show(x, &plain))
            .collect::<Vec<_>>();
        let left = self.flow.blocks[k].left;
        let memory = self.memory(left, &plain);
        let left = left.ok_or("missing final memory")?;
        let names = self.flow.replies().into_iter();
        let names = names.map(|k| plain(Slot::Answer(k))).collect::<Vec<_>>();
        let mut bindings = HashMap::from([("after", memory.clone())]);
        for (name, value) in names.iter().zip(&values) {
            bindings.insert(name, value.clone());
        }
        let clauses = match self.private {
            Some(_) => self.promised(),
            None => self.positions.clauses(self.law),
        };
        let mut proofs = String::new();
        let special = self.flow.ensures.clone();
        let mut observed = fields::ByteFacts::new(facts);
        for &x in &all {
            observed.observe(self, x);
        }
        let last = clauses.len() - 1;
        let mut posts = 0..;
        for (i, clause) in clauses[..last].iter().enumerate() {
            let post = self
                .law
                .laws
                .get(i)
                .filter(|o| self.private.is_none() && o.why == Reason::Postcondition)
                .and_then(|_| posts.next());
            let pattern = post.and_then(|n| self.flow.patterns.get(&n).cloned());
            if let Some(mut pattern) = pattern {
                for part in &mut pattern.parts {
                    *part = self.flow.finished(part, &all, left);
                }
                let goal = rename(&bindings, clause);
                if self.pattern(i, line, facts, &goal, pattern) {
                    continue;
                }
            }
            let parts = post.and_then(|n| self.flow.found.get(&n).cloned());
            if let Some(parts) = parts {
                let lhs = self.law.laws[i].goal.0;
                let reversed = matches!(self.law.value(lhs), crate::model::Value::Find(..));
                proofs.push_str(if reversed {
                    "{ apply find_exact"
                } else {
                    "{ apply find_same"
                });
                let start = all.first().is_some_and(|&x| self.flow.number(x) == Some(0));
                for part in &parts {
                    let part = self.flow.finished(part, &all, left);
                    let goal = self.flow.announce(&part, &plain);
                    let (_, mut proof) =
                        self.check(line, "Postcondition".into(), facts, &goal, Some(&part));
                    let inner = goal.trim_start_matches('(').strip_prefix('!');
                    if let Some((name, _)) = inner.and_then(|t| t.split_once('.')) {
                        proof = proof.replace(&format!(" \"{name}\""), " \"0\"");
                        if reversed {
                            proof = format!(
                                "have prefix_misses \"{goal}\" {{ {proof} }}; intro1; intro1; apply prefix_misses >> arith"
                            );
                        }
                    }
                    if start {
                        write!(
                            proofs,
                            " {{ {{ {proof} }} | {{ rewrite [add_zero]; {proof} }} }}"
                        )
                    } else {
                        write!(
                            proofs,
                            " {{ {{ {proof} }} | {{ rewrite [add_assoc]; {proof} }} }}"
                        )
                    }
                    .unwrap();
                }
                proofs.push_str(" } | ");
                continue;
            }
            let goal = rename(&bindings, clause);
            let claim = match (i + special.len()).checked_sub(last) {
                Some(j) => Some(special[j].clone()),
                None => self
                    .law
                    .laws
                    .get(i)
                    .and_then(|o| self.flow.adopt(self.law, o)),
            };
            let claim = claim.map(|mut c| {
                self.positions.postcondition(self.flow, self.law, i, &mut c);
                self.flow.finished(&c, &all, left)
            });
            let direct = match &claim {
                Some(c) => self.leftover(c),
                None if self.private.is_none() && i == self.law.laws.len() => {
                    self.derived_lane(&all[..own])
                }
                None => None,
            };
            if let Some(proof) = direct {
                write!(proofs, "{{ {proof} }} | ").unwrap();
                continue;
            }
            if let Some(c) = claim.as_ref().filter(|c| c.bound.is_none()) {
                for Fact(left, _, right) in c.parts() {
                    observed.observe(self, left);
                    observed.observe(self, right);
                }
            }
            let (_, proof) = self.check(
                line,
                "Postcondition".into(),
                &observed.facts,
                &goal,
                claim.as_ref(),
            );
            write!(proofs, "{{ {proof} }} | ").unwrap();
            let sums = settled(&goal);
            if !sums.is_empty() {
                let steps = sums.iter().enumerate().map(|(k, (part, value))| {
                    format!("have low{k} \"{part} = {value}\" {{ arith | {{ diffs; arith }} }}; unfold_at part [low{k}]; ")
                });
                let steps = steps.collect::<String>();
                write!(
                    proofs,
                    "{{ have part \"{goal}\" {{ {proof} }}; {steps}assumption }} | "
                )
                .unwrap();
            }
            let sum = goal.contains(" * 9223372036854775808)");
            if let Some(claim) = claim.as_ref().filter(|_| sum) {
                let (end, first) = match claim.is_plain() {
                    true => (goal.clone(), ""),
                    false => (last_part(&goal, claim.guards.len()).to_string(), "intro; "),
                };
                write!(
                    proofs,
                    "{{ {first}have whole \"{end}\" {{ {proof} }}; arith }} | "
                )
                .unwrap();
            }
            let wrong = claim.as_ref().filter(|c| {
                let sides = [c.goal.0, c.goal.2].map(|x| self.flow.number(x));
                let closed = c.bound.is_none() && sides.iter().all(Option::is_some);
                closed && !self.flow.entails(&[], c.goal)
            });
            if let Some(claim) = wrong {
                let own = match claim.is_plain() {
                    true => "arith".to_string(),
                    false => {
                        let end = self.flow.state(claim.goal, &plain);
                        format!(
                            "intro; have never \"{end}\" {{ apply wrong >> assumption }}; arith"
                        )
                    }
                };
                write!(
                    proofs,
                    "{{ have wrong \"{goal}\" {{ {proof} }}; {own} }} | "
                )
                .unwrap();
            }
            let fixed = all[..own].iter().any(|&x| self.flow.number(x).is_some());
            if let Some(claim) = claim.filter(|c| fixed && !c.guards.is_empty()) {
                let loose = proof.replace(">> assumption", ">> { assumption | arith }");
                let guards = claim.guards.len();
                let denied = last_part(&goal, guards).starts_with('~');
                let open = match denied {
                    true => "intro1; ".repeat(binders(&goal) + guards),
                    false => "intro; ".into(),
                };
                write!(proofs, "{{ {open}{loose} }} | ").unwrap();
            }
        }
        if all[..own]
            .iter()
            .any(|&x| matches!(self.flow.node(x), Node::Sub(..)))
        {
            proofs.push_str("{ diffs; arith } | ");
        }
        let frame = match (self.law.signature.has_writes(), memory.as_str()) {
            (false, _) => "",
            (true, "h") => "{ apply frame_empty } | { apply live_entry } | ",
            _ => "{ apply live_frame; assumption } | ",
        };
        let rules = m.rules();
        let calm = match self.code.linked {
            true => "{ intro; cases \"j = 30\" { have same \"j = 30\" { assumption }; rewrite [same]; simp } { have away \"~(j = 30)\" { assumption }; have old \"u j = r j\" { apply saved >> assumption }; { { ifs >> { arith | assumption } } | { rewrite [away, select_no]; assumption } | arith | assumptionSOFT } } }",
            false => "{ intro; { ifs >> { arith | { apply saved >> assumption } } | { apply saved >> assumption }SOFT } }",
        };
        let soft = match (self.manner.fueled(), self.code.linked) {
            (false, _) => String::new(),
            (true, true) => m
                .soft()
                .replace("{ have soft", "{ rewrite [away, select_no]; have soft"),
            (true, false) => m.soft(),
        };
        let calm = calm.replace("SOFT", &soft);
        if let Some(proof) = self.behavior.step.get(&(k, self.flow.blocks.len())) {
            let result = rename(&bindings, &self.behavior.finish);
            self.line(format!("have walked \"{result}\" {{ {proof} }}"));
        }
        let value = values.join("\"; exists \"");
        if super::adopt::window().is_some() {
            if !(1..=2).contains(&all.len()) || memory != "h" {
                return Err(
                    "expected one or two words and unchanged memory at the end of the window"
                        .into(),
                );
            }
            self.line(format!("unfold [window_end_def]; exists \"{value}\"; split\n  {{ simp [window_at_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {calm} }} }} }}\n  {{ unfold [agreed_def]; conjs >> {{ {proofs}assumption | {{ intro; arith }} | simp }} }}"));
            return Ok(());
        }
        if let (Some(tag), true) = (self.private, self.tall) {
            self.leave(tag, m, &value, &memory, &proofs, frame);
            return Ok(());
        }
        if let Some(tag) = self.private {
            self.line(format!("unfold [done{tag}_def]; exists \"{value}\"; exists \"{memory}\"; split\n  {{ simp [settles_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {{ rewrite [UPDATE_def{rules}] }} | {calm} }} }} }}\n  {{ unfold [give{tag}_def]; conjs >> {{ {proofs}assumption | {frame}{{ intro; arith }} | simp }} }}"));
            return Ok(());
        }
        let calm = calm
            .replace("j = 30", "i = 30")
            .replace("u j = r j", "u i = r i")
            .replace("~scratch  j", "~scratch  i");
        if all.len() > 1 {
            self.line(format!("unfold [expected_def]; exists \"{value}\"; exists \"{memory}\"; split\n  {{ simp [observed_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {calm} }} }} }}\n  {{ split\n  {{ simp [second_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp }} }} }}\n  {{ unfold [agreed_def]; conjs >> {{ {proofs}assumption | {frame}{{ intro; arith }} | simp }} }} }}"));
            return Ok(());
        }
        let stem = if self.positions.byte.is_some() {
            "search_"
        } else {
            ""
        };
        self.line(format!("unfold [{stem}expected_def, promises_def]; exists \"{value}\"; exists \"{memory}\"; split\n  {{ simp [observed_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {calm} }} }} }}\n  {{ unfold [{stem}agreed_def]; conjs >> {{ {proofs}assumption | {frame}{{ intro; arith }} | simp }} }}"));
        Ok(())
    }

    fn promised(&self) -> Vec<String> {
        if self.top && !self.arrays {
            return self.law.clauses();
        }
        if self.top {
            let mut out = self.law.clauses();
            out.pop();
            out.extend(
                self.law
                    .signature
                    .write_set()
                    .map(|mask| format!("live {mask} h after")),
            );
            return out;
        }
        let mut out = self
            .flow
            .ensures
            .iter()
            .map(|c| self.flow.announce(c, &plain))
            .collect::<Vec<_>>();
        out.push(match self.law.signature.write_set() {
            Some(mask) => format!("live {mask} h after"),
            None => "(after = h)".into(),
        });
        out
    }

    fn ends(&self) -> Vec<String> {
        self.ended("u", "r")
    }

    fn ended(&self, now: &str, then: &str) -> Vec<String> {
        let replies = self.flow.replies().into_iter();
        let mut ends = replies
            .map(|k| format!("{now} {} = {}", state_index(k), answer(k)))
            .collect::<Vec<_>>();
        ends.extend(self.kept().iter().map(|&r| same(now, then, r)));
        let left = self.code.left.iter();
        ends.extend(left.map(|(&j, &r)| format!("{} = {}", cell(now, r), cell(then, input(j)))));
        if self.manner.fueled() {
            let less = if self.spent { "<" } else { "<=" };
            ends.push(format!("{now} 1000 {less} {then} 1000"));
        }
        ends.push(format!(
            "(!j. 16 <= j ==> ~scratch j ==> {now} j = {then} j)"
        ));
        ends
    }

    fn contract(&mut self, tag: usize, source: usize) {
        let replies = self.flow.replies();
        let ends = self.ends();
        let names = replies.iter().map(|&k| answer(k));
        let names = names.collect::<Vec<_>>().join(" ");
        let formals = replies
            .into_iter()
            .map(|k| format!("({}:num) ", plain(Slot::Answer(k))))
            .collect::<String>();
        if self.behavior.events {
            self.event_contract(tag, source, &formals, &names, &ends);
            return;
        }
        if self.tall {
            self.agreement(tag, &ends.join(" /\\ "), &names, &formals);
            return;
        }
        writeln!(
            self.out,
            r#"
define need{tag}{} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {} /\ r 30 < WORD;
define give{tag} (r:num -> num) (h:num -> num) {formals}(after:num -> num) = {};
define done{tag} (r:num -> num) (h:num -> num) s = ?{names} m. settles s (\u. {}) m (r 30) /\ give{tag} r h {names} m;"#,
            self.spots(),
            self.law.entry(),
            self.offered().join(" /\\ "),
            ends.join(" /\\ "),
        )
        .unwrap();
    }

    fn picked(&self, k: usize) -> String {
        let (trap, given) = (self.trap(), self.code.segments[&k].given());
        match given.is_empty() {
            true => format!("have mine \"part{k} f p{}\" {{ apply pick{k}{trap}; assumption }}", self.positions.parameter()),
            false => format!("note linked pick{k}{trap} \"f\" \"p\"\n  cases linked\n  have mine \"part{k} f p{given}\" {{ assumption }}"),
        }
    }

    fn tabled(&self) -> bool {
        self.top && !self.data.blocks.is_empty()
    }

    fn close_window(&mut self) {
        let first = self.flow.order[0];
        let n = super::adopt::window_bound(self.code.own);
        let at = place(0);
        let known = self.known(first).texts(self.flow, &plain).len();
        let whole = self.whole();
        let open = match self.flow.blocks[first].stated.is_empty() {
            true => String::new(),
            false => "\n  have allowed \"admitted R W r h\" { assumption }\n  unfold_at allowed [admitted_def]".into(),
        };
        writeln!(
            self.out,
            r#"
theorem run_window: !f R W (r:num -> num) (u:num -> num) z c p (h:num -> num) nf vf.
  {whole} ==> p + {n} < WORD ==> admitted R W r h ==> at{first} p r h (Mach u z c {at} h nf vf) ==>
  returns f R W (Mach u z c {at} h nf vf) (window_end p r h)
proof
  intro{open}
  apply go{first} "f" "R" "W" "r" "h" "p"{}{} {{ assumption }}
qed"#,
            self.basics(),
            format!(" {TRY}").repeat(known)
        )
        .unwrap();
    }

    fn close(&mut self) {
        let initial = &self.behavior.entry;
        let start = self.opening_run();
        let prior = self.prior();
        let prior_type = self.prior_type();
        let (spots, tables) = (self.spots(), self.addresses());
        let given = self.given();
        if let Some(tag) = self.private {
            let first = self.flow.order[0];
            let known = self.known(first).texts(self.flow, &plain).len();
            let count = self.code.segments[&first].entry.len() + self.kept().len();
            let open = match self.flow.blocks[first].stated.is_empty() {
                true => String::new(),
                false => format!("\n  have allowed \"need{tag}{tables} R W r h\" {{ assumption }}\n  unfold_at allowed [need{tag}_def]"),
            };
            writeln!(
                self.out,
                r#"
theorem run{tag}: !f R W{spots} (r:num -> num) z c p (h:num -> num) nf vf{prior_type}.
  {} ==> p + {} < WORD ==> need{tag}{tables} R W r h ==>
  {start} (Mach r z c p h nf vf) (done{tag}{prior} r h)
proof
  intro{open}
  apply go{first} "f" "R" "W"{given} "r" "h" "p"{}{} {{ apply arrive{first}{initial}{} {{ intro; simp }} }}
qed"#,
                self.whole(),
                self.code.own,
                self.basics(),
                format!(" {TRY}").repeat(known),
                " { simp }".repeat(count)
            )
            .unwrap();
            return;
        }
        let first = self.flow.order[0];
        let n = self.code.own;
        let known = self.known(first).texts(self.flow, &plain).len();
        let count = self.code.segments[&first].entry.len();
        let (whole, admitted) = (self.whole(), self.admitted());
        let opened = self.opened();
        let open = match self.flow.blocks[first].stated.is_empty() {
            true => String::new(),
            false => format!("\n  have allowed \"{admitted} R W r h\" {{ assumption }}\n  unfold_at allowed [{opened}]"),
        };
        if !self.code.raw.is_empty() {
            let raw = &self.code.raw;
            let seats = raw.iter().map(|x| format!(" \"(s {})\"", x.1));
            let seats = seats.collect::<String>();
            let most = raw.iter().map(|x| format!("\n  have most{0} \"s {0} <= {1}\" {{ have low \"s {0} < WORD\" {{ assumption }}; unfold_at low [WORD_def]; arith }}", x.1, u64::MAX));
            let most = most.collect::<String>();
            writeln!(
                self.out,
                r#"
theorem run0: !f R W (r:num -> num) (s:num -> num) z c p (h:num -> num) nf vf.
  {whole} ==> p + {n} < WORD ==> {admitted} R W r h ==> seated s r ==>
  returns f R W (Mach s z c p h nf vf) (expected r h)
proof
  intro{open}
  have seated "seated s r" {{ assumption }}
  unfold_at seated [seated_def]{most}
  apply go{first} "f" "R" "W" "r" "h" "p"{seats} {{ assumption }} {{ assumption }} {{ assumption }}{} {{ apply arrive{first}{} {{ intro; {EVEN} }} }}
qed"#,
                format!(" {TRY}").repeat(known),
                format!(" {{ {EVEN} }}").repeat(count)
            )
            .unwrap();
            return;
        }
        let space = self.positions.space();
        let goal = self.goal();
        let bound = self
            .positions
            .bound()
            .map_or(String::new(), |b| format!("{b} ==> "));
        let basics = " { assumption }".repeat(3 + usize::from(self.positions.byte.is_some()));
        writeln!(
            self.out,
            r#"
theorem run0: !f R W{spots} (r:num -> num) z c p (h:num -> num) nf vf.
  {bound}{whole} ==> p + {n} < WORD ==> {admitted} R W r h ==>
  returns f R W (Mach r z c p h nf vf) {goal}
proof
  intro{open}{space}
  apply go{first} "f" "R" "W"{given} "r" "h" "p"{basics}{} {{ apply arrive{first}{initial}{} {{ intro; simp }} }}
qed"#,
            format!(" {TRY}").repeat(known),
            " { simp }".repeat(count)
        )
        .unwrap();
    }

    fn implement(&mut self) {
        let installation = self.data.installation();
        let claim = self.data.image_claim(self.code.size);
        let n = self.code.size;
        if !self.data.blocks.is_empty() {
            let text = self.data.entry(n);
            self.out.push_str(&text);
            return;
        }
        if !self.code.raw.is_empty() {
            writeln!(
                self.out,
                r#"
theorem implements: !f R W (r:num -> num) (s:num -> num) z c p (h:num -> num) nf vf.
  {installation} f p ==> p + {n} < WORD ==> admitted R W r h ==> seated s r ==>
  returns f R W (Mach s z c p h nf vf) (expected r h)
proof
  intro
  have all "meets0 f p" {{ apply placed0 >> assumption }}
  unfold_last [meets0_def]; apply all >> assumption
qed"#
            )
            .unwrap();
            return;
        }
        writeln!(
            self.out,
            r#"
theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  {installation} f p ==> p + {n} < WORD ==> admitted R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  have all "meets0 f p" {{ apply placed0 >> assumption }}
  unfold_last [meets0_def]; apply all >> assumption
qed

{claim}
  unfold [request_def, conforms_def]; rewrite [len]; intro
  apply from_returns
  {{ assumption }}
  {{ apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed"#
        )
        .unwrap();
    }
}

#[derive(Clone)]
struct Simulation {
    regs: Vec<String>,
    order: Vec<Reg>,
    entry: Vec<bool>,
    held: Vec<bool>,
    turn: usize,
    state: String,
    memory: String,
    flags: Option<(String, String)>,
    low: bool,
    summed: Option<(Reg, Reg)>,
    joined: Option<String>,
    wraps: BTreeSet<usize>,
    spared: BTreeMap<usize, Term>,
    twins: BTreeMap<usize, (Term, Term)>,
    turns: BTreeMap<usize, super::merge::Turned>,
    made: BTreeMap<usize, Term>,
    wide: BTreeSet<Reg>,
    spots: BTreeMap<Reg, Region>,
    rooms: Vec<String>,
    deep: String,
    cells: BTreeMap<Reg, String>,
}

impl Simulation {
    fn new(flow: &Flow, segment: &Segment, memory: String) -> Self {
        let mut regs = (0..=TOP)
            .map(|r| format!("({})", cell("u", r)))
            .collect::<Vec<_>>();
        let (mut entry, mut wide) = (vec![false; regs.len()], BTreeSet::new());
        let seats = segment.seats.iter().map(|(&r, &x)| (x, r));
        let own = segment.entry.iter().map(|(&x, &r)| (x, r));
        for (x, r) in seats.chain(own) {
            regs[r as usize] = flow.show(x, &plain);
            if flow.wide.contains(&x) {
                regs[r as usize] = format!("(vall {})", regs[r as usize]);
                wide.insert(r);
            }
            entry[r as usize] = !(FRAME..FUEL).contains(&r);
        }
        Self {
            regs,
            order: Vec::new(),
            held: entry.clone(),
            turn: 0,
            state: "u".into(),
            entry,
            memory,
            flags: segment
                .comparison
                .map(|p| (flow.show(p.a, &plain), flow.show(p.b, &plain))),
            low: segment.comparison.is_some_and(|p| !p.wide),
            summed: None,
            joined: None,
            wraps: segment.wraps.clone(),
            spared: segment.spared.clone(),
            twins: segment.twins.clone(),
            turns: segment.turns.clone(),
            made: segment.made.clone(),
            wide,
            spots: BTreeMap::new(),
            rooms: Vec::new(),
            deep: String::new(),
            cells: BTreeMap::new(),
        }
    }

    fn read(&self, r: Reg) -> String {
        self.regs[r as usize].clone()
    }

    fn write(&mut self, r: Reg, value: String) {
        self.regs[r as usize] = value;
        self.order.push(r);
        self.held[r as usize] = r < FRAME;
    }

    fn still(&self, more: &[Reg], acting: bool) -> String {
        let mut out = "{ ".to_string();
        let writes = self.order.iter().chain(more).filter(|&&r| r < FRAME);
        let writes = writes.collect::<Vec<_>>();
        for &&r in writes.iter().rev() {
            out.push_str(match r {
                HIGH.. if r - HIGH < 8 => "apply still_hput { left; arith } CALM { ",
                HIGH.. => "apply still_hput { right; split >> arith } CALM { ",
                SLOT.. if r - SLOT < 8 => "apply still_low { arith } CALM { ",
                SLOT.. => "apply still_high { arith } { arith } CALM { ",
                _ => "apply still_update { arith } { ",
            });
        }
        out.push_str("apply saved >> assumption");
        out.push_str(&" }".repeat(writes.len() + 1));
        let calm = match acting {
            true => "{ assumption | { apply not_passing; assumption } | { simp [scratch_def] } }",
            false => "{ assumption }",
        };
        out.replace("CALM", calm)
    }

    fn soft(&self) -> String {
        match self.order.iter().any(|&r| (SLOT..FRAME).contains(&r)) {
            true => format!(" | {{ have soft \"~scratch  j\" {{ apply not_passing; assumption }}; simp [UPDATE_def{}] >> {{ {{ apply saved >> assumption }} | {{ ifs >> {{ arith | {{ apply saved >> assumption }} }} }} }} }}", self.rules()),
            false => String::new(),
        }
    }

    fn fueled(&self, more: &[Reg]) -> String {
        let last = "apply saved >> assumption";
        match self.order.iter().any(|&r| (SLOT..FRAME).contains(&r)) {
            true => format!(" | {}", self.still(more, true).replace(last, "assumption")),
            false => String::new(),
        }
    }

    fn rules(&self) -> String {
        self.entry
            .iter()
            .enumerate()
            .filter(|(_, &live)| live)
            .map(|(r, _)| match self.turn {
                0 => format!(", g{r}"),
                n => format!(", g{r}x{n}"),
            })
            .chain(self.rooms.iter().map(|name| format!(", {name}")))
            .collect()
    }

    fn tag(&self) -> String {
        match self.turn {
            0 => String::new(),
            n => format!("x{n}"),
        }
    }

    fn names(&self) -> String {
        String::new()
    }
}

fn binders(goal: &str) -> usize {
    let goal = goal.trim_start_matches('(').strip_prefix('!');
    let names = goal.and_then(|g| g.split_once('.'));
    names.map_or(0, |(names, _)| names.split_whitespace().count())
}

fn enclosed(text: &str) -> &str {
    let inner = text.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
    let mut depth = 0;
    let whole = |c: char| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth >= 0
    };
    inner.filter(|t| t.chars().all(whole)).unwrap_or(text)
}

fn settled(text: &str) -> Vec<(String, u64)> {
    let found = |text: &str| {
        text.split('(').skip(1).find_map(|part| {
            let inner = part.split_once(')')?.0;
            let words = inner.split(' ').collect::<Vec<_>>();
            let number = |k: usize| words[k].parse::<u64>().ok();
            let [first, second, _] = words[..] else {
                return None;
            };
            let value = match (first, second) {
                ("DIFF", _) => number(1)?.saturating_sub(number(2)?),
                (_, "+") => number(0)?.checked_add(number(2)?)?,
                (_, "*") => number(0)?.checked_mul(number(2)?)?,
                _ => return None,
            };
            Some((inner.to_string(), value))
        })
    };
    let mut text = text.to_string();
    let mut out = Vec::new();
    while let Some((part, value)) = found(&text) {
        text = text.replace(&format!("({part})"), &value.to_string());
        out.push((part, value));
    }
    out
}

fn last_part(goal: &str, guards: usize) -> &str {
    (0..guards).fold(enclosed(goal), |text, _| {
        let next = text.split_once(" ==> ");
        next.map_or(text, |t| enclosed(t.1))
    })
}

#[cfg(test)]
mod tests {
    use super::{binders, last_part, owners};

    #[test]
    fn the_last_part_of_a_claim_keeps_its_brackets() {
        let goal = "(!j. ((0 + 1) <= j) ==> (j < (r 2)) ==> ((h j) < 9) ==> ~((h j) = 3))";
        assert_eq!(binders(goal), 1);
        assert_eq!(last_part(goal, 3), "~((h j) = 3)");
        assert_eq!(last_part("((a) = (b))", 0), "(a) = (b)");
        assert_eq!(last_part("(a) = (b)", 0), "(a) = (b)");
    }

    #[test]
    fn every_search_knows_its_theorem() {
        let jobs = "theorem first: a\nproof\n\u{0}0\nqed\ntheorem second_1: b\nproof\n\u{0}1\n  {\n\u{0}2\n}\nqed";
        assert_eq!(owners(jobs), ["first", "second_1", "second_1"]);
        assert_eq!(
            owners(&format!("\n{jobs}")),
            ["first", "second_1", "second_1"]
        );
        assert_eq!(owners("theorem alone: a proof simp qed"), [""; 0]);
    }
}
