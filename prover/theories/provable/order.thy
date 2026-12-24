theorem spec_goes_before_holds: spec_goes_before_fit (@g. spec_goes_before_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num -> num -> num) (a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). (if (a4 <= a7) then (if (a7 < a6) then 1 else 0) else (if (a6 <= a7) then 0 else (if ((a3 + a7) < a2) then (if ((a5 + a7) < a2) then (if ((load 4 a0 (a1 + ((a3 + a7) * 4))) < (load 4 a0 (a1 + ((a5 + a7) * 4)))) then 1 else (if ((load 4 a0 (a1 + ((a5 + a7) * 4))) < (load 4 a0 (a1 + ((a3 + a7) * 4)))) then 0 else (g a0 a1 a2 a3 a4 a5 a6 (a7 + 1)))) else 0) else 0)))"
  have some "spec_goes_before_fit g"
  { unfold [spec_goes_before_fit_def]; split
    { intro; simp }
    { intro; have next "a8 + 1 = SUC a8" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_goes_before_fit g" "g"
  assumption
qed

theorem spec_goes_before_open: !g. spec_goes_before_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). g 0 a0 a1 a2 a3 a4 a5 a6 a7 = 0) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). g (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if (a4 <= a7) then (if (a7 < a6) then 1 else 0) else (if (a6 <= a7) then 0 else (if ((a3 + a7) < a2) then (if ((a5 + a7) < a2) then (if ((load 4 a0 (a1 + ((a3 + a7) * 4))) < (load 4 a0 (a1 + ((a5 + a7) * 4)))) then 1 else (if ((load 4 a0 (a1 + ((a5 + a7) * 4))) < (load 4 a0 (a1 + ((a3 + a7) * 4)))) then 0 else (g a8 a0 a1 a2 a3 a4 a5 a6 (a7 + 1)))) else 0) else 0))))
proof intro; unfold_at h1 [spec_goes_before_fit_def]; conjs >> assumption qed

theorem spec_goes_before_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_goes_before 0 a0 a1 a2 a3 a4 a5 a6 a7 = 0) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_goes_before (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if (a4 <= a7) then (if (a7 < a6) then 1 else 0) else (if (a6 <= a7) then 0 else (if ((a3 + a7) < a2) then (if ((a5 + a7) < a2) then (if ((load 4 a0 (a1 + ((a3 + a7) * 4))) < (load 4 a0 (a1 + ((a5 + a7) * 4)))) then 1 else (if ((load 4 a0 (a1 + ((a5 + a7) * 4))) < (load 4 a0 (a1 + ((a3 + a7) * 4)))) then 0 else (spec_goes_before a8 a0 a1 a2 a3 a4 a5 a6 (a7 + 1)))) else 0) else 0))))
proof unfold [spec_goes_before_def]; apply spec_goes_before_open "@g. spec_goes_before_fit g"; apply spec_goes_before_holds qed

theorem spec_goes_before_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_goes_before 0 a0 a1 a2 a3 a4 a5 a6 a7 = 0
proof note u spec_goes_before_unfold; cases u; assumption qed

theorem spec_goes_before_next: !(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_goes_before (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if (a4 <= a7) then (if (a7 < a6) then 1 else 0) else (if (a6 <= a7) then 0 else (if ((a3 + a7) < a2) then (if ((a5 + a7) < a2) then (if ((load 4 a0 (a1 + ((a3 + a7) * 4))) < (load 4 a0 (a1 + ((a5 + a7) * 4)))) then 1 else (if ((load 4 a0 (a1 + ((a5 + a7) * 4))) < (load 4 a0 (a1 + ((a3 + a7) * 4)))) then 0 else (spec_goes_before a8 a0 a1 a2 a3 a4 a5 a6 (a7 + 1)))) else 0) else 0)))
proof note u spec_goes_before_unfold; cases u; assumption qed

theorem before_earlier: !k (w:num -> num) v g cx nx cy ny i s p q.
  (!j. j < nx ==> cx + j < g ==> load 4 w (v + (cx + j) * 4) = s (p + j)) ==> (!j. j < ny ==> cy + j < g ==> load 4 w (v + (cy + j) * 4) = s (q + j)) ==>
  wide s p nx ==> wide s q ny ==> (!j. j < i ==> s (p + j) = s (q + j)) ==> i <= nx ==> i <= ny ==>
  spec_goes_before k w v g cx nx cy ny i = 1 ==> earlier s p q
proof
  apply num_induct { intro; simp_at h8 [spec_goes_before_0]; absurd }
  intro; have z "SUC n = n + 1" { arith }; simp_at h9 [z, spec_goes_before_next]; unfold_at h4 [wide_def]; unfold_at h5 [wide_def]
  by_cases "nx <= i"
  { simp_at h9 [h12]; by_cases "i < ny"
    { unfold [earlier_def]; exists "nx"; conjs { intro; conjs { apply h4; assumption } { apply h6; arith } } { left; conjs { assumption } { apply h5; arith } } }
    simp_at h9 [h13]; absurd }
  simp_at h9 [h12]; by_cases "ny <= i" { simp_at h9 [h13]; absurd }
  simp_at h9 [h13]
  by_cases "cx + i < g" { by_cases "cy + i < g" {
    simp_at h9 [h14, h15]
    have a "load 4 w (v + (cx + i) * 4) = s (p + i)" { apply h2 >> { assumption | arith } }
    have b "load 4 w (v + (cy + i) * 4) = s (q + i)" { apply h3 >> { assumption | arith } }
    by_cases "s (p + i) < s (q + i)"
    { unfold [earlier_def]; exists "i"; conjs { intro; conjs { apply h4; arith } { apply h6; assumption } } { right; conjs { apply h4; arith } { assumption } } }
    simp_at h9 [a, b, h16]; by_cases "s (q + i) < s (p + i)" { simp_at h9 [h17]; absurd }
    simp_at h9 [h17]
    apply h1 "w" "v" "g" "cx" "nx" "cy" "ny" "i + 1" >> { assumption | arith | { unfold [wide_def]; conjs >> assumption } | { intro; by_cases "j = i" { rewrite [h19]; arith } apply h6; arith } | { probe; fail } } }
    simp_at h9 [h14, h15]; absurd }
  simp_at h9 [h14]; absurd
qed

theorem prior_load: !w v g x j. x + j < g ==> spec_prior w v g (x + (j + 1)) = load 4 w (v + (x + j) * 4)
proof intro; unfold [spec_prior_def]; have m "1 <= x + (j + 1) /\ x + (j + 1) <= g" { conjs >> arith }; cases m; have d "DIFF (x + (j + 1)) 1 = x + j" { diffs; arith }; simp [h2, h3, d] qed

theorem in_table: !h a u w v g x p. spec_named h a u p w v g x = 1 ==> 1 <= spec_word h a u p ==> x * 2 + 1048593 < g ==>
  load 4 w (v + (x * 2 + 1048593) * 4) = spec_word h a u p /\ !j. j < spec_word h a u p ==> load 4 w (v + (x * 2 + 1048592) * 4) + j < g ==> load 4 w (v + (load 4 w (v + (x * 2 + 1048592) * 4) + j) * 4) = (text h a u) (p + j)
proof
  intro; simp_at h1 [spec_named_def, spec_written_def, yes]
  have a "spec_long_as w v g x = load 4 w (v + (x * 2 + 1048593) * 4)" { unfold [spec_long_as_def, spec_prior_def]; have m "1 <= x * 2 + 1048594 /\ x * 2 + 1048594 <= g" { conjs >> arith }; cases m; have d "DIFF (x * 2 + 1048594) 1 = x * 2 + 1048593" { diffs; arith }; simp [h6, h7, d] }
  have b "spec_begins_at w v g x = load 4 w (v + (x * 2 + 1048592) * 4)" { unfold [spec_begins_at_def, spec_prior_def]; have m "1 <= x * 2 + 1048593 /\ x * 2 + 1048593 <= g" { conjs >> arith }; cases m; have d "DIFF (x * 2 + 1048593) 1 = x * 2 + 1048592" { diffs; arith }; simp [h6, h7, d] }
  conjs { arith }
  intro; have sp "spec_prior w v g (spec_begins_at w v g x + (j + 1)) = (text h a u) (p + j)" { apply spells_all "spec_long_as w v g x" >> { assumption | arith } }
  have pl "spec_prior w v g (spec_begins_at w v g x + (j + 1)) = load 4 w (v + (load 4 w (v + (x * 2 + 1048592) * 4) + j) * 4)" { rewrite [b]; apply prior_load; assumption }
  arith
qed

theorem cell_load: !w v g x. x < g ==> spec_at_cell w v g x = load 4 w (v + x * 4)
proof intro; have z "x + 1 = 0 + x + 1" { arith }; unfold [spec_at_cell_def, spec_prior_def]; have m "1 <= x + 1 /\ x + 1 <= g" { conjs >> arith }; cases m; have d "DIFF (x + 1) 1 = x" { diffs; arith }; simp [h2, h3, d] qed

theorem precedes_earlier: !h a u w v g x r p q. spec_precedes w v g x r = 1 ==> spec_named h a u p w v g x = 1 ==> spec_named h a u q w v g r = 1 ==> 1 <= spec_word h a u p ==> 1 <= spec_word h a u q ==> earlier (text h a u) p q
proof
  intro; simp_at h1 [spec_precedes_def, yes]
  have a "load 4 w (v + (x * 2 + 1048593) * 4) = spec_word h a u p /\ !j. j < spec_word h a u p ==> load 4 w (v + (x * 2 + 1048592) * 4) + j < g ==> load 4 w (v + (load 4 w (v + (x * 2 + 1048592) * 4) + j) * 4) = (text h a u) (p + j)" { apply in_table >> assumption }
  have b "load 4 w (v + (r * 2 + 1048593) * 4) = spec_word h a u q /\ !j. j < spec_word h a u q ==> load 4 w (v + (r * 2 + 1048592) * 4) + j < g ==> load 4 w (v + (load 4 w (v + (r * 2 + 1048592) * 4) + j) * 4) = (text h a u) (q + j)" { apply in_table >> assumption }
  cases a; cases b
  have gb "spec_goes_before (spec_word h a u q + 1) w v g (load 4 w (v + (x * 2 + 1048592) * 4)) (spec_word h a u p) (load 4 w (v + (r * 2 + 1048592) * 4)) (spec_word h a u q) 0 = 1" { have l1 "spec_at_cell w v g (x * 2 + 1048592) = load 4 w (v + (x * 2 + 1048592) * 4)" { apply cell_load; arith }
    have l2 "spec_at_cell w v g (x * 2 + 1048593) = load 4 w (v + (x * 2 + 1048593) * 4)" { apply cell_load; arith }
    have l3 "spec_at_cell w v g (r * 2 + 1048592) = load 4 w (v + (r * 2 + 1048592) * 4)" { apply cell_load; arith }
    have l4 "spec_at_cell w v g (r * 2 + 1048593) = load 4 w (v + (r * 2 + 1048593) * 4)" { apply cell_load; arith }
    simp_at h9 [l1, l2, l3, l4, h10, h12]; assumption }
  apply before_earlier "spec_word h a u q + 1" "w" "v" "g" "load 4 w (v + (x * 2 + 1048592) * 4)" "spec_word h a u p" "load 4 w (v + (r * 2 + 1048592) * 4)" "spec_word h a u q" "0" >> { assumption | arith | { apply word_wide } | { intro; have no "F" { arith }; absurd } }
qed
