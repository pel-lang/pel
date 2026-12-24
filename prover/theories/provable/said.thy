theorem spec_all_grounded_holds: spec_all_grounded_fit (@g. spec_all_grounded_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 1" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((g a0 a1 a2) = 1) then (if ((spec_grounded a0 a1 a2 a3) = 1) then 1 else 0) else 0)"
  have some "spec_all_grounded_fit g"
  { unfold [spec_all_grounded_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_all_grounded_fit g" "g"
  assumption
qed

theorem spec_all_grounded_open: !g. spec_all_grounded_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((g a3 a0 a1 a2) = 1) then (if ((spec_grounded a0 a1 a2 a3) = 1) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_all_grounded_fit_def]; conjs >> assumption qed

theorem spec_all_grounded_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_all_grounded 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_all_grounded (a3 + 1) a0 a1 a2 = (if ((spec_all_grounded a3 a0 a1 a2) = 1) then (if ((spec_grounded a0 a1 a2 a3) = 1) then 1 else 0) else 0))
proof unfold [spec_all_grounded_def]; apply spec_all_grounded_open "@g. spec_all_grounded_fit g"; apply spec_all_grounded_holds qed

theorem spec_all_grounded_0: !(a0:num -> num) (a1:num) (a2:num). spec_all_grounded 0 a0 a1 a2 = 1
proof note u spec_all_grounded_unfold; cases u; assumption qed

theorem spec_all_grounded_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_all_grounded (a3 + 1) a0 a1 a2 = (if ((spec_all_grounded a3 a0 a1 a2) = 1) then (if ((spec_grounded a0 a1 a2 a3) = 1) then 1 else 0) else 0)
proof note u spec_all_grounded_unfold; cases u; assumption qed


theorem grounded_at: !n i m b z. spec_all_grounded n m b z = 1 ==> i < n ==> spec_grounded m b z i = 1
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have zz "SUC n = n + 1" { arith }; simp_at h2 [zz, spec_all_grounded_next, yes]
  by_cases "i = n" { rewrite [h5]; assumption }
  apply h1 { assumption } { arith }
qed

theorem topped_opens: !h a u x. clean h a u ==> x <= u ==> spec_topped h a u x = 1 ==> opens (text h a u) x
proof
  intro; simp_at h3 [spec_topped_def, yes]; have fr "spec_fresh_line h a u x = 1" { assumption }
  have st "starts (text h a u) x" { by_cases "starts (text h a u) x" { assumption } simp_at fr [starts_fresh, h7]; absurd }
  unfold [opens_def]; conjs { assumption } { right; apply head_says; assumption }
qed

theorem cell_zero: !m b z i. i * 8 < z ==> spec_at_cell m b z (i * 8) = nodes m b z i 0
proof intro; have e "spec_at_cell m b z (i * 8) = load 4 m (b + (i * 8) * 4)" { apply cell_load; assumption }; have k "i * 8 + 0 = i * 8" { arith }; rewrite [e]; unfold [nodes_def, spec_field_def]; rewrite [k] qed

theorem line_shown: !m b z d e y n h a u w v g t c x e2. world m b z d e y n h a u w v g t c ==> x < t ==> 17008 <= x ==> theorem_line (text h a u) x ==> spec_all_grounded n m b z = 1 ==>
  spec_shows m b z d e y n h a u w v g x e2 = 1 ==> line_holds (text h a u) 17008 x
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have we "1 < n /\ nodes m b z 1 0 = 8" { apply w_empty "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases we
  have sx "starts (text h a u) x" { simp_at h4 [theorem_line_def, line_of_kind_def]; cases h4 >> assumption }
  have kx "line_kind h a u x = 12 \/ line_kind h a u x = 13"
  { have xu "x <= u" { arith }; note s1 says_theorem "h" "a" "u" "x"; note s2 says_lemma "h" "a" "u" "x"; unfold_at h4 [theorem_line_def, line_of_kind_def]; cases h4 { left; apply iff_to "says (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x" { apply s1; conjs >> assumption } { assumption } } { right; apply iff_to "says (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x" { apply s2; conjs >> assumption } { assumption } } }
  have ends "closes_at (text h a u) x 3 /\ number_at (text h a u) x 3 (spec_ref_in h a u x 3)"
  { cases kx { have q "line_of_kind (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ closes_at (text h a u) x 3 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2) /\ number_at (text h a u) x 3 (spec_ref_in h a u x 3)" { apply line_theorem "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases q; conjs >> assumption }
    { have q "line_of_kind (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ closes_at (text h a u) x 3 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2) /\ number_at (text h a u) x 3 (spec_ref_in h a u x 3)" { apply line_lemma "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases q; conjs >> assumption } }
  cases ends; have k8 "~(line_kind h a u x = 8)" { cases kx >> arith }
  have po "points (line_kind h a u x) 3 1" { unfold [points_def]; cases kx { simp [h14] } { simp [h14] } }
  have rl "refers is_term (text h a u) x 3 (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) /\ spec_line_in x h a u 1 (spec_ref_in h a u x 3) < x /\ starts (text h a u) (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) /\ is_term (text h a u) (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) /\ spec_mode_at (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) = spec_mode_at x" { apply term_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases rl
  have mx "spec_mode_at x = 0" { have no "~(x < 17008)" { arith }; simp [spec_mode_at_def, no] }
  simp_at h6 [spec_shows_def, yes]; have pv "spec_proved m b z n e2 = 1" { assumption }
  have mt "spec_means_text 4294967295 m b z d e y 0 n h a u w v g (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) 0 (spec_at_cell m b z (DIFF e2 1 * 8 + 2)) = 1" { assumption }
  simp_at pv [spec_proved_def, yes]
  have zy "spec_mode_at (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) = 0" { arith }
  have wn "!i. i < n ==> i * 8 < z" { have nz "n * 8 <= z" { have wo "world m b z d e y n h a u w v g t c" { assumption }; unfold_at wo [world_def]; assumption }; intro; arith }
  have iz "DIFF e2 1 * 8 < z" { apply wn; assumption }
  have ce "spec_at_cell m b z (DIFF e2 1 * 8) = nodes m b z (DIFF e2 1) 0" { apply cell_zero; assumption }
  have ca "spec_at_cell m b z (DIFF e2 1 * 8 + 1) = nodes m b z (DIFF e2 1) 1 /\ spec_at_cell m b z (DIFF e2 1 * 8 + 2) = nodes m b z (DIFF e2 1) 2 /\ spec_at_cell m b z (DIFF e2 1 * 8 + 3) = nodes m b z (DIFF e2 1) 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have i0 "nodes m b z (DIFF e2 1) 0 = 10" { arith }; have i1 "nodes m b z (DIFF e2 1) 1 = 1" { arith }
  have yt "(spec_line_in x h a u 1 (spec_ref_in h a u x 3)) < t" { arith }
  have m2 "spec_means_text 4294967295 m b z d e y (spec_mode_at (spec_line_in x h a u 1 (spec_ref_in h a u x 3))) n h a u w v g (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) 0 (nodes m b z (DIFF e2 1) 2) = 1" { have ez "spec_at_cell m b z (DIFF e2 1 * 8 + 2) = nodes m b z (DIFF e2 1) 2" { assumption }; have ey "nodes m b z (DIFF e2 1) 2 = spec_at_cell m b z (DIFF e2 1 * 8 + 2)" { arith }; rewrite [zy, ey]; assumption }
  have gr "spec_grounded m b z (DIFF e2 1) = 1" { apply grounded_at "n" >> assumption }
  have f0 "spec_field m b z (DIFF e2 1) 0 = 10" { unfold_at i0 [nodes_def]; assumption }
  simp_at gr [spec_grounded_def, f0, yes]; have de "spec_derived m b z (DIFF e2 1) = 1" { assumption }
  have pr "provable (\h. F) (tree (nodes m b z) (nodes m b z (DIFF e2 1) 2))" { apply derived_is_provable >> { assumption | { rewrite [i1]; assumption } } }
  have wr "writes (text h a u) (number_of h a u w v g) 17008 (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) 0 (tree (nodes m b z) (nodes m b z (DIFF e2 1) 2))"
  { have al "told m b z d e y n h a u w v g t (nodes m b z (DIFF e2 1) 2)" { apply all_told "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; unfold_at al [told_def]; apply h28 "4294967295" >> { assumption | { left; assumption } } }
  unfold [line_holds_def]; exists "number_of h a u w v g"; exists "(spec_line_in x h a u 1 (spec_ref_in h a u x 3))"; conjs
  { apply numbers_name; assumption }
  { assumption }
  { assumption }
  { exists "tree (nodes m b z) (nodes m b z (DIFF e2 1) 2)"; assumption }
  intro; have ot "meets (text h a u) (number_of h a u w v g) 17008 (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) 0 t'" { apply only_tree; assumption }
  have ba "back m b z d e y n h a u w v g t (spec_line_in x h a u 1 (spec_ref_in h a u x 3)) 0 t'" { apply meets_at "(text h a u)" "number_of h a u w v g" "17008" "(spec_line_in x h a u 1 (spec_ref_in h a u x 3))" "0" "t'" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | simp } }
  have tt "t' = tree (nodes m b z) (nodes m b z (DIFF e2 1) 2)" { apply back_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "(spec_line_in x h a u 1 (spec_ref_in h a u x 3))" "t'" "4294967295" >> { assumption | { left; assumption } } }
  rewrite [tt]; assumption
qed

define lines_hold (h:num -> num) a u t = (opens (text h a u) 0 /\ 17008 <= t /\ (17008 < t ==> opens (text h a u) 17008) /\ !x. x < t ==> 17008 <= x ==> theorem_line (text h a u) x ==> line_holds (text h a u) 17008 x);

define reached = (\(h:num -> num) (a:num) (u:num) (k:num) (t:num). if (clean h a u ==> lines_hold h a u t) then 1 else 0);

theorem reached_is: !h a u k t. reached h a u k t = 1 <=> (clean h a u ==> lines_hold h a u t)
proof intro; by_cases "clean h a u ==> lines_hold h a u t" { simp [reached_def, h1] } simp [reached_def, h1] qed

theorem same_text: !(h:num -> num) (b:num -> num) a c u. (!j. j < u ==> h (a + j) = b (c + j)) ==> text h a u = text b c u
proof intro; ext; unfold [text_def]; by_cases "x < u" { simp [h2]; apply h1; assumption } simp [h2] qed

theorem answered_open: !m b z d e y n h a u w v g v2 b2 g2 x k. spec_answered m b z d e y n h a u w v g v2 b2 g2 x k = 1 ==> spec_sworn m b z d e y n h a u w v g x = 1 /\ (k <= x ==> spec_thm_line h a u x = 1 ==> ?e2. spec_shows m b z d e y n h a u w v g x e2 = 1)
proof
  intro; simp_at h1 [spec_answered_def, yes]; conjs { assumption }
  intro; have lt "~(x < k)" { arith }; have ts "spec_thm_sworn m b z d e y n h a u w v g v2 b2 g2 x k = 1" { assumption }
  simp_at ts [spec_thm_sworn_def, lt, h4, yes]; have vo "spec_vouched m b z d e y n h a u w v g v2 b2 g2 x = 1" { assumption }
  simp_at vo [spec_vouched_def, yes]; exists "spec_at_cell v2 b2 g2 (spec_arg_in h a u w v g x 1)"; assumption
qed

theorem thm_seen: !h a u x. clean h a u ==> x <= u ==> ~(x = 0) ==> theorem_line (text h a u) x ==> spec_thm_line h a u x = 1
proof
  intro; have sx "starts (text h a u) x" { simp_at h4 [theorem_line_def, line_of_kind_def]; cases h4 >> assumption }
  have lb "spec_last_byte h a u x = 10" { unfold_at sx [starts_def]; cases h5 { absurd }; rewrite [h5, byte_after]; assumption }
  have kx "line_kind h a u x = 12 \/ line_kind h a u x = 13"
  { note s1 says_theorem "h" "a" "u" "x"; note s2 says_lemma "h" "a" "u" "x"; unfold_at h4 [theorem_line_def, line_of_kind_def]; cases h4 { left; apply iff_to "says (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x" { apply s1; conjs >> assumption } { assumption } } { right; apply iff_to "says (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x" { apply s2; conjs >> assumption } { assumption } } }
  cases kx { simp [spec_thm_line_def, lb, kind_in_is, h5, spec_reports_def] } { simp [spec_thm_line_def, lb, kind_in_is, h5, spec_reports_def] }
qed

theorem reached_rules: rules_shown_files reached
proof
  unfold [rules_shown_files_def]; conjs
  { unfold [rule_shown_logic_def]; intro; rewrite [reached_is]; intro; unfold [lines_hold_def]; conjs { apply topped_opens >> { assumption | arith } } { arith } { intro; absurd } { intro; have no "F" { arith }; absurd } }
  { unfold [rule_next_shown_def]; intro; rewrite [reached_is]; intro
    have old "clean (a0:num -> num) a1 a2 ==> lines_hold a0 a1 a2 a4" { note rr reached_is "a0" "a1" "a2" "a3" "a4"; apply iff_to "reached a0 a1 a2 a3 a4 = 1" >> assumption }
    have lh "lines_hold a0 a1 a2 a4" { apply old; assumption }; unfold_at lh [lines_hold_def]
    have ge "17008 <= a4" { assumption }
    have o8 "opens (text a0 a1 a2) 17008" { by_cases "17008 < a4" { have oo "17008 < a4 ==> opens (text a0 a1 a2) 17008" { assumption }; apply oo; assumption }; have e "a4 = 17008" { arith }; have tt "opens (text a0 a1 a2) a4" { apply topped_opens >> { assumption | arith } }; simp_at tt [e]; assumption }
    have an "!x. x < a5 ==> spec_sworn a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x = 1 /\ (a4 <= x ==> spec_thm_line a0 a1 a2 x = 1 ==> ?e2. spec_shows a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x e2 = 1)"
    { intro; apply answered_open "a6" "a7" "a8" "a9" "a10" "a11" "a12" "a0" "a1" "a2" "a13" "a14" "a15" "a16" "a17" "a18"; apply h17 >> { assumption | arith } }
    have wo "world a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 a5 a12"
    { apply world_given >> { assumption | { intro; have ax "spec_sworn a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x = 1 /\ (a4 <= x ==> spec_thm_line a0 a1 a2 x = 1 ==> ?e2. spec_shows a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x e2 = 1)" { apply an; assumption }; cases ax; assumption } | { intro; apply h10 >> { assumption | arith } } | { intro; apply h11 >> { assumption | arith } } | { intro; apply h16 >> { assumption | arith } } } }
    unfold [lines_hold_def]; conjs { assumption } { arith } { intro; assumption }
    intro; by_cases "x < a4" { apply h22 >> assumption }
    have ax "spec_sworn a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x = 1 /\ (a4 <= x ==> spec_thm_line a0 a1 a2 x = 1 ==> ?e2. spec_shows a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x e2 = 1)" { apply an; assumption }; cases ax
    have se "?e2. spec_shows a6 a7 a8 a9 a10 a11 a12 a0 a1 a2 a13 a14 a15 x e2 = 1" { apply h28 { arith } { apply thm_seen >> { assumption | arith } } }; cases se
    apply line_shown "a6" "a7" "a8" "a9" "a10" "a11" "a12" "a0" "a1" "a2" "a13" "a14" "a15" "a5" "a12" "x" "e2" >> assumption }
  unfold [contents_shown_files_def]; intro
  have st "text a0 a1 a2 = text b0 b1 a2" { apply same_text; assumption }
  have on "clean (a0:num -> num) a1 a2 ==> lines_hold a0 a1 a2 a4" { note rr reached_is "a0" "a1" "a2" "a3" "a4"; apply iff_to "reached a0 a1 a2 a3 a4 = 1" >> assumption }
  rewrite [reached_is]; intro; unfold_at h3 [clean_def]; have cl "clean a0 a1 a2" { unfold [clean_def]; rewrite [st]; assumption }
  have lh "lines_hold a0 a1 a2 a4" { apply on; assumption }; unfold [lines_hold_def]; have bk "text b0 b1 a2 = text a0 a1 a2" { rewrite [st] }; rewrite [bk]; unfold_at lh [lines_hold_def]; conjs >> assumption
qed

theorem every_line_holds: !h a u k t. spec_shown_files h a u k t = 1 ==> clean h a u ==> !x. x < t ==> 17008 <= x ==> theorem_line (text h a u) x ==> line_holds (text h a u) 17008 x
proof
  intro; simp_at h1 [spec_shown_files_def, yes]
  have rr "reached h a u k t = 1" { apply h1; apply reached_rules }
  have on "clean h a u ==> lines_hold h a u t" { note ri reached_is "h" "a" "u" "k" "t"; apply iff_to "reached h a u k t = 1" >> assumption }
  have lh "lines_hold h a u t" { apply on; assumption }; unfold_at lh [lines_hold_def]; apply h9 >> assumption
qed
