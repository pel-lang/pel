theorem narrow_div_one: !x. DIV x 1 = x
proof intro; apply arith_div "x" "1" "x" "0" >> arith qed

theorem narrow_result_8: !x.
  MOD (MOD (MOD x 4294967296) 256 * 1 + (if MOD (DIV (MOD x 4294967296) 128) 2 = 1 then 4294967040 else 0)) 4294967296 =
  MOD (MOD (MOD x 256 + 128) 256 + 4294967168) 4294967296
proof
  intro
  have reduced "MOD (MOD x 4294967296) 256 = MOD x 256" { arith }
  have relation "MOD x 4294967296 = 256 * (DIV (MOD x 4294967296) 256) + MOD x 256 /\ MOD x 256 < 256" {
    have d "MOD x 4294967296 = 256 * (DIV (MOD x 4294967296) 256) + MOD (MOD x 4294967296) 256 /\ MOD (MOD x 4294967296) 256 < 256" { apply div_mod; arith }
    cases d; arith }
  cases relation
  cases "MOD x 256 < 128"
  { have div "DIV (MOD x 4294967296) 128 = 2 * (DIV (MOD x 4294967296) 256)" {
      apply arith_div "MOD x 4294967296" "128" "2 * (DIV (MOD x 4294967296) 256)" "MOD x 256" >> arith }
    have bit "MOD (DIV (MOD x 4294967296) 128) 2 = 0" {
      rewrite [div]; apply arith_mod "2 * (DIV (MOD x 4294967296) 256)" "2" "DIV (MOD x 4294967296) 256" "0" >> arith }
    have lo "MOD (MOD x 256 + 128) 256 = MOD x 256 + 128" {
      apply arith_mod "MOD x 256 + 128" "256" "0" "MOD x 256 + 128" >> arith }
    have r "MOD (MOD x 256 + 128 + 4294967168) 4294967296 = MOD x 256" {
      apply arith_mod "MOD x 256 + 128 + 4294967168" "4294967296" "1" "MOD x 256" >> arith }
    have l "MOD (MOD x 256 * 1) 4294967296 = MOD x 256" {
      apply arith_mod "MOD x 256 * 1" "4294967296" "0" "MOD x 256" >> arith }
    rewrite [bit, reduced, lo]; simp [l, r] }
  { have diff "MOD x 256 = 128 + DIFF (MOD x 256) 128" { apply diff_spec; arith }
    have div "DIV (MOD x 4294967296) 128 = 2 * (DIV (MOD x 4294967296) 256) + 1" {
      apply arith_div "MOD x 4294967296" "128" "2 * (DIV (MOD x 4294967296) 256) + 1" "DIFF (MOD x 256) 128" >> arith }
    have bit "MOD (DIV (MOD x 4294967296) 128) 2 = 1" {
      rewrite [div]; apply arith_mod "2 * (DIV (MOD x 4294967296) 256) + 1" "2" "DIV (MOD x 4294967296) 256" "1" >> arith }
    have lo "MOD (MOD x 256 + 128) 256 = DIFF (MOD x 256) 128" {
      apply arith_mod "MOD x 256 + 128" "256" "1" "DIFF (MOD x 256) 128" >> arith }
    have r "DIFF (MOD x 256) 128 + 4294967168 = MOD x 256 * 1 + 4294967040" { arith }
    rewrite [bit, reduced, lo]; simp [r] }
qed

theorem narrow_word_8: !r d n. d < 31 ==> n < 31 ==>
  aput 0 r d (abfm 0 0 0 7 (aget 0 r d) (aget 0 r n)) = UPDATE r d (MOD (MOD (MOD (r n) 256 + 128) 256 + 4294967168) 4294967296)
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have width "DIFF 8 0 = 8" { diffs; arith }
  have hi "DIFF 4294967296 256 = 4294967040" { diffs; arith }
  simp [aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, alim_def, dn, nn, width, pow2_num, hi, narrow_div_one, narrow_result_8]
qed

theorem narrow_result_16: !x.
  MOD (MOD (MOD x 4294967296) 65536 * 1 + (if MOD (DIV (MOD x 4294967296) 32768) 2 = 1 then 4294901760 else 0)) 4294967296 =
  MOD (MOD (MOD x 65536 + 32768) 65536 + 4294934528) 4294967296
proof
  intro
  have reduced "MOD (MOD x 4294967296) 65536 = MOD x 65536" { arith }
  have relation "MOD x 4294967296 = 65536 * (DIV (MOD x 4294967296) 65536) + MOD x 65536 /\ MOD x 65536 < 65536" {
    have d "MOD x 4294967296 = 65536 * (DIV (MOD x 4294967296) 65536) + MOD (MOD x 4294967296) 65536 /\ MOD (MOD x 4294967296) 65536 < 65536" { apply div_mod; arith }
    cases d; arith }
  cases relation
  cases "MOD x 65536 < 32768"
  { have div "DIV (MOD x 4294967296) 32768 = 2 * (DIV (MOD x 4294967296) 65536)" {
      apply arith_div "MOD x 4294967296" "32768" "2 * (DIV (MOD x 4294967296) 65536)" "MOD x 65536" >> arith }
    have bit "MOD (DIV (MOD x 4294967296) 32768) 2 = 0" {
      rewrite [div]; apply arith_mod "2 * (DIV (MOD x 4294967296) 65536)" "2" "DIV (MOD x 4294967296) 65536" "0" >> arith }
    have lo "MOD (MOD x 65536 + 32768) 65536 = MOD x 65536 + 32768" {
      apply arith_mod "MOD x 65536 + 32768" "65536" "0" "MOD x 65536 + 32768" >> arith }
    have r "MOD (MOD x 65536 + 32768 + 4294934528) 4294967296 = MOD x 65536" {
      apply arith_mod "MOD x 65536 + 32768 + 4294934528" "4294967296" "1" "MOD x 65536" >> arith }
    have l "MOD (MOD x 65536 * 1) 4294967296 = MOD x 65536" {
      apply arith_mod "MOD x 65536 * 1" "4294967296" "0" "MOD x 65536" >> arith }
    rewrite [bit, reduced, lo]; simp [l, r] }
  { have diff "MOD x 65536 = 32768 + DIFF (MOD x 65536) 32768" { apply diff_spec; arith }
    have div "DIV (MOD x 4294967296) 32768 = 2 * (DIV (MOD x 4294967296) 65536) + 1" {
      apply arith_div "MOD x 4294967296" "32768" "2 * (DIV (MOD x 4294967296) 65536) + 1" "DIFF (MOD x 65536) 32768" >> arith }
    have bit "MOD (DIV (MOD x 4294967296) 32768) 2 = 1" {
      rewrite [div]; apply arith_mod "2 * (DIV (MOD x 4294967296) 65536) + 1" "2" "DIV (MOD x 4294967296) 65536" "1" >> arith }
    have lo "MOD (MOD x 65536 + 32768) 65536 = DIFF (MOD x 65536) 32768" {
      apply arith_mod "MOD x 65536 + 32768" "65536" "1" "DIFF (MOD x 65536) 32768" >> arith }
    have r "DIFF (MOD x 65536) 32768 + 4294934528 = MOD x 65536 * 1 + 4294901760" { arith }
    rewrite [bit, reduced, lo]; simp [r] }
qed

theorem narrow_word_16: !r d n. d < 31 ==> n < 31 ==>
  aput 0 r d (abfm 0 0 0 15 (aget 0 r d) (aget 0 r n)) = UPDATE r d (MOD (MOD (MOD (r n) 65536 + 32768) 65536 + 4294934528) 4294967296)
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have width "DIFF 16 0 = 16" { diffs; arith }
  have hi "DIFF 4294967296 65536 = 4294901760" { diffs; arith }
  simp [aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, alim_def, dn, nn, width, pow2_num, hi, narrow_div_one, narrow_result_16]
qed

theorem narrow_add_word: !x k.
  MOD (MOD x 4294967296 + k) 4294967296 = MOD (x + k) 4294967296
proof intro; arith qed

theorem narrow_sub_word: !x k. k < 4096 ==>
  MOD (MOD x 4294967296 + DIFF 4294967295 (MOD k 4294967296) + 1) 4294967296 =
  MOD (x + DIFF 4294967296 k) 4294967296
proof
  intro
  have small "MOD k 4294967296 = k" { apply arith_mod "k" "4294967296" "0" "k" >> arith }
  have offset "DIFF 4294967295 k + 1 = DIFF 4294967296 k" { diffs; arith }
  have step "MOD x 4294967296 + DIFF 4294967295 k + 1 = MOD x 4294967296 + DIFF 4294967296 k" { arith }
  rewrite [small, step, narrow_add_word]
qed
