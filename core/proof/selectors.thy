theorem selector_shift: !x d k.
  DIV (DIV x (pow2 (4 * d))) (pow2 (4 * k)) = DIV x (pow2 (4 * (d + k)))
proof
  intro
  have both "DIV (DIV x (pow2 (4 * d))) (pow2 (4 * k)) = DIV x (pow2 (4 * d) * pow2 (4 * k))"
  { apply table_divide >> { apply pow2_pos } }
  rewrite [both, arith_mult_add, table_power]
qed

theorem selector_low: !lo hi i. i < 4 ==>
  MOD (DIV (lo + 65536 * hi) (pow2 (4 * i))) 16 = MOD (DIV lo (pow2 (4 * i))) 16
proof
  intro
  have at "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
  cases at >> { simp [pow2_num] >> arith }
qed

theorem selector_high: !lo hi i. lo < 65536 ==>
  MOD (DIV (lo + 65536 * hi) (pow2 (4 * (4 + i)))) 16 = MOD (DIV hi (pow2 (4 * i))) 16
proof
  intro
  note both selector_shift "lo + 65536 * hi" "4" "i"
  have upper "DIV (lo + 65536 * hi) (pow2 16) = hi" { simp [pow2_num]; arith }
  unfold_at both [upper]; rewrite [h2]
qed

theorem selector_join: !f keep d lo hi.
  pack_rank f keep 8 ==> f 4 + d = 4 ==> lo < 65536 ==> hi < 65536 ==>
  (!j. j < 4 ==> keep j ==> MOD (DIV lo (pow2 (4 * (d + f j)))) 16 = j) ==>
  (!j. 4 <= j ==> j < 8 ==> keep j ==> MOD (DIV hi (pow2 (4 * DIFF (f j) (f 4)))) 16 = j) ==>
  !j. j < 8 ==> keep j ==>
    MOD (DIV (DIV (lo + 65536 * hi) (pow2 (4 * d))) (pow2 (4 * f j))) 16 = j
proof
  intro; rewrite [selector_shift]
  cases "j < 4"
  { have prior "f j < f 4" { apply pack_strict "f" "keep" "8" { assumption } { assumption } { arith } { assumption } }
    have at "MOD (DIV (lo + 65536 * hi) (pow2 (4 * (d + f j)))) 16 = MOD (DIV lo (pow2 (4 * (d + f j)))) 16"
    { apply selector_low; arith }
    rewrite [at]; apply h5 >> assumption }
  { have past "f 4 <= f j /\ f j + 4 <= f 4 + j" { apply pack_bounds "j" "f" "keep" "8" { assumption } { arith } { arith } }
    have offset "d + f j = 4 + DIFF (f j) (f 4)" { cases past; diffs; arith }
    have at "MOD (DIV (lo + 65536 * hi) (pow2 (4 * (4 + DIFF (f j) (f 4))))) 16 = MOD (DIV hi (pow2 (4 * DIFF (f j) (f 4)))) 16"
    { apply selector_high; assumption }
    rewrite [offset, at]; apply h6 >> { assumption | arith } }
qed

define selector_keep m i = MOD (DIV m (pow2 i)) 2 = 0;

define selector_part b d m w =
  m < 16 /\ w < 65536 /\
  (?g. pack_rank g (selector_keep m) 4 /\ g 4 + wbits m = 4 /\
    (!i. i < 4 ==> selector_keep m i ==> MOD (DIV w (pow2 (4 * (d + g i)))) 16 = b + i));

theorem selector_prefix: !i f keep b g m.
  pack_rank f keep 8 ==> b + 4 <= 8 ==> pack_rank g (selector_keep m) 4 ==>
  (!r. r < 4 ==> keep (b + r) = selector_keep m r) ==>
  i <= 4 ==> f (b + i) = f b + g i
proof
  apply num_induct
  { intro; unfold_at h3 [pack_rank_def]; rewrite [add_zero]; arith }
  { intro
    have prefix "f (b + n) = f b + g n" { apply h1 "f" "keep" "b" "g" "m" >> { assumption | arith } }
    have total "f (b + n + 1) = f (b + n) + (if keep (b + n) then 1 else 0)"
    { apply pack_next "f" "keep" "8" { assumption } { arith } }
    have local "g (n + 1) = g n + (if selector_keep m n then 1 else 0)"
    { apply pack_next "g" "selector_keep m" "4" { assumption } { arith } }
    have test "keep (b + n) = selector_keep m n" { apply h5; arith }
    have inc "SUC n = n + 1" { arith }
    have at "b + SUC n = b + n + 1" { arith }
    rewrite [at]; rewrite [inc, total, local, test, prefix]; arith }
qed

theorem selector_tables: !f keep a b lo hi.
  pack_rank f keep 8 ==>
  (!i. i < 4 ==> keep i = selector_keep a i) ==>
  (!i. i < 4 ==> keep (4 + i) = selector_keep b i) ==>
  selector_part 0 (wbits a) a lo ==> selector_part 4 0 b hi ==>
  f 4 + wbits a = 4 /\ f 8 + (wbits a + wbits b) = 8 /\
  (!j. j < 8 ==> keep j ==>
    MOD (DIV (DIV (lo + 65536 * hi) (pow2 (4 * wbits a))) (pow2 (4 * f j))) 16 = j)
proof
  intro; unfold_at h4 [selector_part_def]; unfold_at h5 [selector_part_def]
  have zero "f 0 = 0" { unfold_at h1 [pack_rank_def]; assumption }
  have lower "!i. i <= 4 ==> f i = g i"
  { intro
    have same "f (0 + i) = f 0 + g i"
    { apply selector_prefix "i" "f" "keep" "0" "g" "a"
      { assumption } { arith } { assumption } { intro; rewrite [arith_add_0l]; apply h2; assumption } { assumption } }
    unfold_at same [zero, arith_add_0l]; assumption }
  have upper "!i. i <= 4 ==> f (4 + i) = f 4 + g' i"
  { intro; apply selector_prefix "i" "f" "keep" "4" "g'" "b" >> { assumption | arith } }
  have low "f 4 = g 4" { apply lower; arith }
  have high "f (4 + 4) = f 4 + g' 4" { apply upper; arith }
  have edge "4 + 4 = 8" { arith }; unfold_at high [edge]
  conjs { arith } { arith }
  apply selector_join "f" "keep" "wbits a" "lo" "hi"
  { assumption } { arith } { assumption } { assumption }
  { intro
    have rank "f j = g j" { apply lower; arith }
    have test "keep j = selector_keep a j" { apply h2; assumption }
    have digit "MOD (DIV lo (pow2 (4 * (wbits a + g j)))) 16 = 0 + j"
    { apply h9 { assumption } { unfold_at h16 [test]; assumption } }
    rewrite [rank, digit]; arith }
  { intro
    have index "4 + DIFF j 4 = j" { diffs; arith }
    have rank "f (4 + DIFF j 4) = f 4 + g' (DIFF j 4)" { apply upper; diffs; arith }
    have off "DIFF (f j) (f 4) = g' (DIFF j 4)" { unfold_at rank [index]; apply arith_diff; arith }
    have test "keep (4 + DIFF j 4) = selector_keep b (DIFF j 4)" { apply h3; diffs; arith }
    have digit "MOD (DIV hi (pow2 (4 * (0 + g' (DIFF j 4))))) 16 = 4 + DIFF j 4"
    { apply h13 { diffs; arith } { have ok "keep (4 + DIFF j 4)" { rewrite [index]; assumption }; unfold_at ok [test]; assumption } }
    unfold_at digit [arith_add_0l, index]; rewrite [off]; assumption }
qed

theorem selector_cases: !m. m < 16 ==>
  (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7) \/
  m = 8 \/ m = 9 \/ m = 10 \/ m = 11 \/ m = 12 \/ m = 13 \/ m = 14 \/ m = 15
proof intro; cases "m < 8" { left; arith } { right; arith } qed

define selector_rank m i = DIFF i (wbits (MOD m (pow2 i)));

theorem selector_mask: !m. m < 16 ==>
  pack_rank (selector_rank m) (selector_keep m) 4 /\ selector_rank m 4 + wbits m = 4
proof
  intro
  note masks selector_cases "m"
  unfold [pack_rank_def]; conjs
  { cases masks >> { simp [selector_rank_def, wbits_def, pow2_num] } }
  { intro; have at "j = 0 \/ j = 1 \/ j = 2 \/ j = 3" { arith }
    cases masks >> { cases at >> { simp [selector_rank_def, selector_keep_def, wbits_def, pow2_num] } } }
  { cases masks >> { simp [selector_rank_def, wbits_def, pow2_num] } }
qed

theorem selector_word: !lo hi m. vbyte lo m + 256 * vbyte hi m < 65536
proof intro; note l vbyte_small "lo" "m"; note h vbyte_small "hi" "m"; arith qed

theorem selector_rows: !m. m < 16 ==>
  selector_part 0 (wbits m) m (vbyte 4112 m + 256 * vbyte 325796146621045775713516282589746 m) /\
  selector_part 4 0 m (vbyte 158782817667724909582135624279842383188 m + 256 * vbyte 158798437896437949597794739394448947062 m)
proof
  intro
  note masks selector_cases "m"
  use selector_mask "m"
  split >> {
    unfold [selector_part_def]; conjs { assumption }
    { apply selector_word }
    exists "selector_rank m"; conjs { assumption } { assumption }
    intro; have at "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
    cases masks >> { cases at >> {
      simp_at h5 [selector_keep_def, pow2_num] >> { simp [selector_rank_def, wbits_def, vbyte_def, octet_pow, pow2_num] }
    } }
  }
qed

theorem selector_compiled: !f keep a b.
  pack_rank f keep 8 ==> a < 16 ==> b < 16 ==>
  (!i. i < 4 ==> keep i = selector_keep a i) ==>
  (!i. i < 4 ==> keep (4 + i) = selector_keep b i) ==>
  f 4 + wbits a = 4 /\ f 8 = DIFF 8 (wbits a + wbits b) /\
  (!j. j < 8 ==> keep j ==>
    MOD (DIV (DIV (vbyte 4112 a + 256 * vbyte 325796146621045775713516282589746 a +
      65536 * (vbyte 158782817667724909582135624279842383188 b + 256 * vbyte 158798437896437949597794739394448947062 b))
      (pow2 (4 * wbits a))) (pow2 (4 * f j))) 16 = j)
proof
  intro; use selector_rows "a"; use selector_rows "b"
  use selector_tables "f" "keep" "a" "b" "vbyte 4112 a + 256 * vbyte 325796146621045775713516282589746 a" "vbyte 158782817667724909582135624279842383188 b + 256 * vbyte 158798437896437949597794739394448947062 b"
  conjs { assumption } { diffs; arith } { assumption }
qed

theorem selector_nibble: !m. m < 16 ==>
  wbits m = MOD m 2 + MOD (DIV m 2) 2 + MOD (DIV m 4) 2 + MOD (DIV m 8) 2
proof intro; note masks selector_cases "m"; cases masks >> { simp [wbits_def] } qed

theorem selector_count: !m. m < 256 ==> wbits m = wbits (MOD m 16) + wbits (DIV m 16)
proof
  intro
  have lo "MOD m 16 < 16" { arith }
  have hi "DIV m 16 < 16" { arith }
  note a selector_nibble "MOD m 16"
  note b selector_nibble "DIV m 16"
  have low "MOD (MOD m 16) 2 = MOD m 2" { arith }
  have l1 "MOD (DIV (MOD m 16) 2) 2 = MOD (DIV m 2) 2" { arith }
  have l2 "MOD (DIV (MOD m 16) 4) 2 = MOD (DIV m 4) 2" { arith }
  have l3 "MOD (DIV (MOD m 16) 8) 2 = MOD (DIV m 8) 2" { arith }
  have h1a "DIV (DIV m 16) 2 = DIV m 32" { arith }
  have h2a "DIV (DIV m 16) 4 = DIV m 64" { arith }
  have h3a "DIV (DIV m 16) 8 = DIV m 128" { arith }
  rewrite [a, b, low, l1, l2, l3, h1a, h2a, h3a]; unfold [wbits_def]; arith
qed

theorem selector_byte: !f m. m < 256 ==> pack_rank f (selector_keep m) 8 ==>
  f 4 + wbits (MOD m 16) = 4 /\ f 8 = DIFF 8 (wbits m) /\
  (!j. j < 8 ==> selector_keep m j ==>
    MOD (DIV (DIV (vbyte 4112 (MOD m 16) + 256 * vbyte 325796146621045775713516282589746 (MOD m 16) +
      65536 * (vbyte 158782817667724909582135624279842383188 (DIV m 16) + 256 * vbyte 158798437896437949597794739394448947062 (DIV m 16)))
      (pow2 (4 * wbits (MOD m 16)))) (pow2 (4 * f j))) 16 = j)
proof
  intro; note count selector_count "m"; rewrite [count]
  apply selector_compiled "f" "selector_keep m" "MOD m 16" "DIV m 16"
  { assumption } { arith } { arith }
  { intro; have at "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
    cases at >> { simp [selector_keep_def, pow2_num] >> { split >> { intro; arith } } } }
  { intro; have at "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
    cases at >> { simp [selector_keep_def, pow2_num] >> { split >> { intro; arith } } } }
qed
