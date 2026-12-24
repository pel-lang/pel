define arg (r:num -> num) j = if j < 12 then r j else dget r (DIFF j 12);

theorem arg_low: !(r:num -> num) j. j < 12 ==> arg r j = r j
proof intro; simp [arg_def, h1] qed

theorem arg_high: !(r:num -> num) j. 12 <= j ==> arg r j = dget r (DIFF j 12)
proof intro; have no "~(j < 12)" { arith }; simp [arg_def, no] qed

theorem lane_word: !(r:num -> num) t. wlane 8 (lanes r t) 0 = dget r t
proof intro; unfold [wlane_def, dget_def]; rewrite [spread8]; simp qed

theorem small_rest: !a n. a < n ==> MOD a n = a
proof intro; apply arith_mod "a" "n" "0" "a" >> arith qed

theorem lanes_loaded: !(r:num -> num) t (h:num -> num) a. (!i. i < 8 ==> h (a + i) < 256) ==> dget (setv r t (\i. if i < 8 then h (a + i) else 0)) t = load 8 h a
proof
  intro; have b "!i. i < 8 ==> h (a + i) < 256" { assumption }
  have s0 "h a < 256" { have y "h (a + 0) < 256" { apply b; arith }; have e "a + 0 = a" { arith }; unfold_at y [e]; assumption }
  have s1 "h (a + 1) < 256" { apply b; arith }; have s2 "h (a + 2) < 256" { apply b; arith }; have s3 "h (a + 3) < 256" { apply b; arith }; have s4 "h (a + 4) < 256" { apply b; arith }
  have s5 "h (a + 5) < 256" { apply b; arith }; have s6 "h (a + 6) < 256" { apply b; arith }; have s7 "h (a + 7) < 256" { apply b; arith }
  unfold [dget_def]; rewrite [spread8]
  have n0 "0 < 16" { arith }; have n1 "1 < 16" { arith }; have n2 "2 < 16" { arith }; have n3 "3 < 16" { arith }; have n4 "4 < 16" { arith }; have n5 "5 < 16" { arith }; have n6 "6 < 16" { arith }; have n7 "7 < 16" { arith }
  have m0 "MOD (h a) 256 = h a" { apply small_rest; assumption }; have m1 "MOD (h (a + 1)) 256 = h (a + 1)" { apply small_rest; assumption }; have m2 "MOD (h (a + 2)) 256 = h (a + 2)" { apply small_rest; assumption }; have m3 "MOD (h (a + 3)) 256 = h (a + 3)" { apply small_rest; assumption }
  have m4 "MOD (h (a + 4)) 256 = h (a + 4)" { apply small_rest; assumption }; have m5 "MOD (h (a + 5)) 256 = h (a + 5)" { apply small_rest; assumption }; have m6 "MOD (h (a + 6)) 256 = h (a + 6)" { apply small_rest; assumption }; have m7 "MOD (h (a + 7)) 256 = h (a + 7)" { apply small_rest; assumption }
  simp [setv_lane, n0, n1, n2, n3, n4, n5, n6, n7, m0, m1, m2, m3, m4, m5, m6, m7]
qed

theorem do_push: !t i a v q f R W r z c p h nf vf P. f p = Wide (Ws 3 0 t 31 i) ==> WADD p 4 = q ==> MOD (r 31) 16 = 0 ==> r 31 + 8 * i = a ==> a + 8 <= WORD ==>
  (!j. j < 8 ==> W (a + j)) ==> dget r t = v ==> returns f R W (Mach r z c q (store 8 h a v) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have k "pow2 3 = 8" { simp [pow2_num] }; have wa "WADD (r 31) (8 * i) = a" { have y "WADD (r 31) (8 * i) = r 31 + 8 * i" { apply wadd_small >> arith }; rewrite [y]; assumption }
  have ok "aok W r 31 a 8 = T" { rewrite [aok_def]; simp [h3, h5]; assumption }
  apply enter "Wide (Ws 3 0 t 31 i)" { assumption }
  { rewrite [go_def, wgo_def, wmem_def, wstore_def, k, wa, lane_word]; simp [ok, h2, h7]; assumption }
qed

theorem do_pull: !t n i a q f R W r z c p h nf vf P. f p = Wide (Ws 3 1 t n i) ==> ~(n = 31) ==> WADD p 4 = q ==> r n + 8 * i = a ==> a + 8 <= WORD ==>
  (!j. j < 8 ==> R (a + j)) ==> returns f R W (Mach (setv r t (\i. if i < 8 then h (a + i) else 0)) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have k "pow2 3 = 8" { simp [pow2_num] }; have wa "WADD (r n) (8 * i) = a" { have y "WADD (r n) (8 * i) = r n + 8 * i" { apply wadd_small >> arith }; rewrite [y]; assumption }
  have ok "aok R r n a 8 = T" { rewrite [aok_def]; simp [h2, h5]; assumption }
  apply enter "Wide (Ws 3 1 t n i)" { assumption }
  { rewrite [go_def, wgo_def, wmem_def, wload_def, k, wa]; simp [ok, h3]; assumption }
qed

theorem arg_small: !(r:num -> num) j. (!j. j < 12 ==> r j < WORD) ==> arg r j < WORD
proof
  intro; by_cases "j < 12" { have e "arg r j = r j" { apply arg_low; assumption }; rewrite [e]; apply h1; assumption }
  { have e "arg r j = dget r (DIFF j 12)" { apply arg_high; arith }; rewrite [e]; apply dget_small }
qed

theorem arg_same: !(r:num -> num) s j. (!j. j < 12 ==> r j = s j) ==> (!d. d < 8 ==> dget r d = dget s d) ==> j < 20 ==> arg r j = arg s j
proof
  intro; by_cases "j < 12" { have e "arg r j = r j" { apply arg_low; assumption }; have e2 "arg s j = s j" { apply arg_low; assumption }; rewrite [e, e2]; apply h1; assumption }
  { have e "arg r j = dget r (DIFF j 12)" { apply arg_high; arith }; have e2 "arg s j = dget s (DIFF j 12)" { apply arg_high; arith }; rewrite [e, e2]; apply h2; have d "j = 12 + DIFF j 12" { apply arith_diff_ge; arith }; arith }
qed

theorem arg_next: !(r:num -> num) j. 11 <= j ==> arg r (j + 1) = dget r (DIFF j 11)
proof
  intro; have a "arg r (j + 1) = dget r (DIFF (j + 1) 12)" { apply arg_high; arith }
  have d "DIFF (j + 1) 12 = DIFF j 11" { have y "j = 11 + DIFF j 11" { apply arith_diff_ge; arith }; apply arith_diff; arith }; rewrite [a, d]
qed

theorem dget_put: !(r:num -> num) j v t. j < 64 ==> dget (UPDATE r j v) t = dget r t
proof
  intro; have l "!i. lanes (UPDATE r j v) t i = lanes r t i" { intro; unfold [lanes_def, slice_def]; apply update_off; arith }
  unfold [dget_def]; rewrite [l]
qed

theorem arg_kept: !(v:num -> num) i l j. j < 20 ==> arg (UPDATE (UPDATE v 0 i) 30 l) (j + 1) = arg v (j + 1)
proof
  intro; by_cases "j < 11"
  { have a "arg (UPDATE (UPDATE v 0 i) 30 l) (j + 1) = UPDATE (UPDATE v 0 i) 30 l (j + 1)" { apply arg_low; arith }; have b "arg v (j + 1) = v (j + 1)" { apply arg_low; arith }; rewrite [a, b]
    have n0 "~(j + 1 = 0)" { arith }; have n1 "~(j + 1 = 30)" { arith }; simp [put_apply, n0, n1] }
  { have a "arg (UPDATE (UPDATE v 0 i) 30 l) (j + 1) = dget (UPDATE (UPDATE v 0 i) 30 l) (DIFF j 11)" { apply arg_next; arith }; have b "arg v (j + 1) = dget v (DIFF j 11)" { apply arg_next; arith }; rewrite [a, b]
    have c "dget (UPDATE (UPDATE v 0 i) 30 l) (DIFF j 11) = dget (UPDATE v 0 i) (DIFF j 11)" { apply dget_put; arith }; rewrite [c]; apply dget_put; arith }
qed

theorem arg_put: !(r:num -> num) v j. j < 20 ==> arg (UPDATE r 31 v) j = arg r j
proof
  intro; by_cases "j < 12"
  { have a "arg (UPDATE r 31 v) j = UPDATE r 31 v j" { apply arg_low; assumption }; have b "arg r j = r j" { apply arg_low; assumption }; rewrite [a, b]; apply update_off; arith }
  { have a "arg (UPDATE r 31 v) j = dget (UPDATE r 31 v) (DIFF j 12)" { apply arg_high; arith }; have b "arg r j = dget r (DIFF j 12)" { apply arg_high; arith }; rewrite [a, b]; apply dget_put; arith }
qed

theorem arg_at: !(r:num -> num) j d. j = 12 + d ==> arg r j = dget r d
proof intro; have e "DIFF j 12 = d" { apply arith_diff; arith }; have a "arg r j = dget r (DIFF j 12)" { apply arg_high; arith }; rewrite [a, e] qed

theorem arg_words: !(r:num -> num) k. (!j. j < k ==> j < 12 ==> r j < WORD) ==> !j. j < k ==> arg r j < WORD
proof
  intro; by_cases "j < 12" { have a "arg r j = r j" { apply arg_low; assumption }; rewrite [a]; apply h1 >> assumption }
  { have a "arg r j = dget r (DIFF j 12)" { apply arg_high; arith }; rewrite [a]; apply dget_small }
qed

theorem args_low: !(s:num -> num) (r:num -> num) a b. arg s a = arg r b ==> a < 12 ==> b < 12 ==> s a = r b
proof intro; have x "arg s a = s a" { apply arg_low; assumption }; have y "arg r b = r b" { apply arg_low; assumption }; unfold_at h1 [x, y]; assumption qed

theorem args_mid: !(s:num -> num) (r:num -> num) a b c. arg s a = arg r b ==> a < 12 ==> b = 12 + c ==> s a = dget r c
proof intro; have x "arg s a = s a" { apply arg_low; assumption }; have y "arg r b = dget r c" { apply arg_at; assumption }; unfold_at h1 [x, y]; assumption qed

theorem args_high: !(s:num -> num) (r:num -> num) a b c d. arg s a = arg r b ==> a = 12 + d ==> b = 12 + c ==> dget s d = dget r c
proof intro; have x "arg s a = dget s d" { apply arg_at; assumption }; have y "arg r b = dget r c" { apply arg_at; assumption }; unfold_at h1 [x, y]; assumption qed
