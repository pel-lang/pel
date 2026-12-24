theorem below_more: !t d e. below t d /\ d <= e ==> below t e
proof
  apply hol_induct >> { unfold [below_def]; intro; { arith | simp | { split >> { { apply h1 "d" { assumption } { assumption } } | { apply h2 "d" { assumption } { assumption } } } } | { apply h1 "d + 1" >> { assumption | arith } } | { apply h2 "d + 1" >> { assumption | arith } } | fail } }
qed

theorem sort_sorted: !m b n c. sane m b n c ==> !i. i < c ==> (nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0) /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8 ==> sorted (tree (nodes m b n) (i)) 1)
proof
  intro
  have all "!w i. i < w ==> i < c ==> (nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0) /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8 ==> sorted (tree (nodes m b n) (i)) 1)"
    { apply num_induct { intro; arith }
      { intro
        have ih "!i. i < n' ==> i < c ==> (nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0) /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8 ==> sorted (tree (nodes m b n) (i)) 1)" { assumption }
        have fi "spec_fine m b n i' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n i' 0 = 0" { have ot "tree (nodes m b n) (i') = Tyvar (nodes m b n i' 1)" { apply open_tyvar "m" "b" "n" "c" >> assumption }; have k "nodes m b n i' 0 = 0" { assumption }; rewrite [ot, k]; unfold [sorted_def]; simp } {
        cases "nodes m b n i' 0 = 8" { have ot "tree (nodes m b n) (i') = Tnil" { apply open_nil "m" "b" "n" "c" >> assumption }; have k "nodes m b n i' 0 = 8" { assumption }; rewrite [ot, k]; unfold [sorted_def]; simp } {
        cases "nodes m b n i' 0 = 2"
        { have k "nodes m b n i' 0 = 2" { assumption }; note q parts_arrow "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Arrow (tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have l1 "nodes m b n i' 1 < c" { arith }; have w1 "nodes m b n i' 1 < n'" { arith }; note z1 ih "nodes m b n i' 1"; have l2 "nodes m b n i' 2 < c" { arith }; have w2 "nodes m b n i' 2 < n'" { arith }; note z2 ih "nodes m b n i' 2"
          rewrite [ot, k]; unfold [sorted_def]; simp; conjs >> meson } {
        cases "nodes m b n i' 0 = 17"
        { have k "nodes m b n i' 0 = 17" { assumption }; note q parts_tcons "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Tcons (tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 2))" { apply open_tcons "m" "b" "n" "c" >> assumption }
          have l1 "nodes m b n i' 1 < c" { arith }; have w1 "nodes m b n i' 1 < n'" { arith }; note z1 ih "nodes m b n i' 1"; have l2 "nodes m b n i' 2 < c" { arith }; have w2 "nodes m b n i' 2 < n'" { arith }; note z2 ih "nodes m b n i' 2"
          rewrite [ot, k]; unfold [sorted_def]; simp; conjs >> meson } {
        cases "nodes m b n i' 0 = 1"
        { have k "nodes m b n i' 0 = 1" { assumption }; note q parts_tyapp "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Tyapp (if nodes m b n i' 3 = 0 then Prim (nodes m b n i' 1) else tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
          have l2 "nodes m b n i' 2 < c" { arith }; have w2 "nodes m b n i' 2 < n'" { arith }; note z2 ih "nodes m b n i' 2"
          rewrite [ot, k]; unfold [sorted_def]; simp; conjs >> meson } {
        split { intro; arith } { intro; cases h11 >> absurd } } } } } } } }
  apply all "i + 1" >> { arith | assumption }
qed

theorem is_sort: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0
proof
  intro; have both "(nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0) /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8 ==> sorted (tree (nodes m b n) (i)) 1)" { apply sort_sorted "m" "b" "n" "c" >> assumption }; cases both; apply h4; assumption
qed

theorem is_list: !m b n c i. sane m b n c /\ i < c /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8) ==> sorted (tree (nodes m b n) (i)) 1
proof
  intro; have both "(nodes m b n i 0 <= 2 ==> sorted (tree (nodes m b n) (i)) 0) /\ (nodes m b n i 0 = 17 \/ nodes m b n i 0 = 8 ==> sorted (tree (nodes m b n) (i)) 1)" { apply sort_sorted "m" "b" "n" "c" >> assumption }; cases both; apply h5; assumption
qed

theorem done_built: !m b n md p t d r. spec_done m b n md p t d r = 1 ==> spec_built (t + 1) m b n md p t d r = 1
proof
  intro; unfold_at h1 [spec_done_def, yes]; cases h1 >> { assumption | cases h1; assumption | absurd | simp_at h1; assumption }
qed

theorem term_type: !m b n c i. sane m b n c /\ i < c /\ 3 <= nodes m b n i 0 /\ nodes m b n i 0 <= 7 ==> nodes m b n i 3 < i /\ nodes m b n (nodes m b n i 3) 0 <= 2
proof
  intro; have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  cases "nodes m b n i 0 = 3" { note q parts_free "m" "b" "n" "i"; cases q; split >> assumption } {
  cases "nodes m b n i 0 = 4" { note q parts_con "m" "b" "n" "i"; cases q; split >> assumption } {
  cases "nodes m b n i 0 = 5" { note q parts_bound "m" "b" "n" "i"; cases q; split >> assumption } {
  cases "nodes m b n i 0 = 6" { note q parts_comb "m" "b" "n" "i"; cases q; split >> assumption } {
  have k "nodes m b n i 0 = 7" { arith }; note q parts_lam "m" "b" "n" "i"; cases q; split >> { assumption | arith } } } } }
qed

theorem term_typed: !m b n c. sane m b n c ==> !i. i < c ==> 3 <= nodes m b n i 0 /\ nodes m b n i 0 <= 7 ==> sorted (tree (nodes m b n) (i)) 2 /\ typeof (tree (nodes m b n) (i)) = tree (nodes m b n) (nodes m b n i 3) /\ below (tree (nodes m b n) (i)) (nodes m b n i 5)
proof
  intro
  have all "!w i. i < w ==> i < c ==> 3 <= nodes m b n i 0 /\ nodes m b n i 0 <= 7 ==> sorted (tree (nodes m b n) (i)) 2 /\ typeof (tree (nodes m b n) (i)) = tree (nodes m b n) (nodes m b n i 3) /\ below (tree (nodes m b n) (i)) (nodes m b n i 5)"
    { apply num_induct { intro; arith }
      { intro
        have ih "!i. i < n' ==> i < c ==> 3 <= nodes m b n i 0 /\ nodes m b n i 0 <= 7 ==> sorted (tree (nodes m b n) (i)) 2 /\ typeof (tree (nodes m b n) (i)) = tree (nodes m b n) (nodes m b n i 3) /\ below (tree (nodes m b n) (i)) (nodes m b n i 5)" { assumption }
        have fi "spec_fine m b n i' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n i' 0 = 3"
        { note q parts_free "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Free (nodes m b n i' 1) (tree (nodes m b n) (nodes m b n i' 3))" { apply open_free "m" "b" "n" "c" >> assumption }; have l3 "nodes m b n i' 3 < c" { arith }; have s3 "sorted (tree (nodes m b n) (nodes m b n i' 3)) 0" { apply is_sort "m" "b" "n" "c" >> { assumption | arith } }
          rewrite [ot]; unfold [sorted_def, typeof_def, below_def]; simp; { assumption | { split >> { assumption | arith } } | arith } } {
        cases "nodes m b n i' 0 = 5"
        { note q parts_bound "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Bound (nodes m b n i' 1) (tree (nodes m b n) (nodes m b n i' 3))" { apply open_bound "m" "b" "n" "c" >> assumption }; have l3 "nodes m b n i' 3 < c" { arith }; have s3 "sorted (tree (nodes m b n) (nodes m b n i' 3)) 0" { apply is_sort "m" "b" "n" "c" >> { assumption | arith } }
          rewrite [ot]; unfold [sorted_def, typeof_def, below_def]; simp; { assumption | { split >> { assumption | arith } } | arith } } {
        cases "nodes m b n i' 0 = 4"
        { note q parts_con "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Con (nodes m b n i' 2) (if nodes m b n i' 2 = 0 then Prim (nodes m b n i' 1) else tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 3))" { apply open_con "m" "b" "n" "c" >> assumption }; have l3 "nodes m b n i' 3 < c" { arith }; have s3 "sorted (tree (nodes m b n) (nodes m b n i' 3)) 0" { apply is_sort "m" "b" "n" "c" >> { assumption | arith } }
          rewrite [ot]; unfold [sorted_def, typeof_def, below_def]; simp; { assumption | { split >> { assumption | arith } } | arith } } {
        cases "nodes m b n i' 0 = 6"
        { note q parts_comb "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Comb (tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
          have l1 "nodes m b n i' 1 < c" { arith }; have l2 "nodes m b n i' 2 < c" { arith }; have l3 "nodes m b n i' 3 < c" { arith }
          have t1 "sorted (tree (nodes m b n) (nodes m b n i' 1)) 2 /\ typeof (tree (nodes m b n) (nodes m b n i' 1)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 1) 3) /\ below (tree (nodes m b n) (nodes m b n i' 1)) (nodes m b n (nodes m b n i' 1) 5)" { apply ih >> { assumption | arith } }
          have t2 "sorted (tree (nodes m b n) (nodes m b n i' 2)) 2 /\ typeof (tree (nodes m b n) (nodes m b n i' 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3) /\ below (tree (nodes m b n) (nodes m b n i' 2)) (nodes m b n (nodes m b n i' 2) 5)" { apply ih >> { assumption | arith } }
          cases t1; cases t2
          have t3 "nodes m b n (nodes m b n i' 1) 3 < nodes m b n i' 1 /\ nodes m b n (nodes m b n (nodes m b n i' 1) 3) 0 <= 2" { apply term_type "m" "b" "n" "c" >> assumption }; cases t3
          have l4 "nodes m b n (nodes m b n i' 1) 3 < c" { arith }; have k4 "nodes m b n (nodes m b n (nodes m b n i' 1) 3) 0 = 2" { assumption }
          have a "tree (nodes m b n) (nodes m b n (nodes m b n i' 1) 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i' 1) 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i' 1) 3) 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n (nodes m b n (nodes m b n i' 1) 3) 1 = nodes m b n (nodes m b n i' 2) 3" { assumption }; have e2 "nodes m b n (nodes m b n (nodes m b n i' 1) 3) 2 = nodes m b n i' 3" { assumption }
          unfold_at a [e1, e2]
          have f1 "typeof (tree (nodes m b n) (nodes m b n i' 1)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 1) 3)" { assumption }; have f2 "typeof (tree (nodes m b n) (nodes m b n i' 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3)" { assumption }
          have g1 "typeof (tree (nodes m b n) (nodes m b n i' 1)) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3)) (tree (nodes m b n) (nodes m b n i' 3))" { rewrite [f1]; assumption }
          have u "nodes m b n i' 5 = spec_top (nodes m b n (nodes m b n i' 1) 5) (nodes m b n (nodes m b n i' 2) 5)" { assumption }
          have d1 "nodes m b n (nodes m b n i' 1) 5 <= nodes m b n i' 5" { rewrite [u]; unfold [spec_top_def]; cases "nodes m b n (nodes m b n i' 1) 5 < nodes m b n (nodes m b n i' 2) 5" { simp; arith } { simp; arith } }
          have d2 "nodes m b n (nodes m b n i' 2) 5 <= nodes m b n i' 5" { rewrite [u]; unfold [spec_top_def]; cases "nodes m b n (nodes m b n i' 1) 5 < nodes m b n (nodes m b n i' 2) 5" { simp; arith } { simp; arith } }
          have b1 "below (tree (nodes m b n) (nodes m b n i' 1)) (nodes m b n i' 5)" { apply below_more "tree (nodes m b n) (nodes m b n i' 1)" "nodes m b n (nodes m b n i' 1) 5" >> assumption }
          have b2 "below (tree (nodes m b n) (nodes m b n i' 2)) (nodes m b n i' 5)" { apply below_more "tree (nodes m b n) (nodes m b n i' 2)" "nodes m b n (nodes m b n i' 2) 5" >> assumption }
          rewrite [ot]; unfold [sorted_def, typeof_def, below_def]; rewrite [g1, f2]; unfold [range_def]; conjs >> { assumption | simp } } {
        cases "nodes m b n i' 0 = 7"
        { note q parts_lam "m" "b" "n" "i'"; cases q
          have ot "tree (nodes m b n) (i') = Lam (tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n i' 2))" { apply open_lam "m" "b" "n" "c" >> assumption }
          have l1 "nodes m b n i' 1 < c" { arith }; have l2 "nodes m b n i' 2 < c" { arith }; have l3 "nodes m b n i' 3 < c" { arith }
          have t2 "sorted (tree (nodes m b n) (nodes m b n i' 2)) 2 /\ typeof (tree (nodes m b n) (nodes m b n i' 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3) /\ below (tree (nodes m b n) (nodes m b n i' 2)) (nodes m b n (nodes m b n i' 2) 5)" { apply ih >> { assumption | arith } }
          cases t2
          have fz "spec_fine m b n (nodes m b n i' 3) = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
          have a "tree (nodes m b n) (nodes m b n i' 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n i' 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i' 3) 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n (nodes m b n i' 3) 1 = nodes m b n i' 1" { assumption }; have e2 "nodes m b n (nodes m b n i' 3) 2 = nodes m b n (nodes m b n i' 2) 3" { assumption }
          have k1 "nodes m b n (nodes m b n (nodes m b n i' 3) 1) 0 <= 2" { note w parts_arrow "m" "b" "n" "nodes m b n i' 3"; cases w; assumption }
          unfold_at k1 [e1]; unfold_at a [e1, e2]
          have s1 "sorted (tree (nodes m b n) (nodes m b n i' 1)) 0" { apply is_sort "m" "b" "n" "c" >> { assumption | arith } }
          have d "spec_built (nodes m b n i' 2 + 1) m b n 2 (nodes m b n i' 1) (nodes m b n i' 2) 0 (nodes m b n i' 2) = 1" { apply done_built; assumption }
          have bo "bounds (tree (nodes m b n) (nodes m b n i' 2)) 0 (tree (nodes m b n) (nodes m b n i' 1))" { apply built_bounds "m" "b" "n" "c" "nodes m b n i' 1" "nodes m b n i' 2 + 1" "nodes m b n i' 2" "0" "nodes m b n i' 2" >> assumption }
          have u "nodes m b n i' 5 = spec_less (nodes m b n (nodes m b n i' 2) 5)" { assumption }
          have d2 "nodes m b n (nodes m b n i' 2) 5 <= nodes m b n i' 5 + 1" { rewrite [u]; unfold [spec_less_def]; cases "nodes m b n (nodes m b n i' 2) 5 = 0" { simp } { simp; diffs; arith } }
          have b2 "below (tree (nodes m b n) (nodes m b n i' 2)) (nodes m b n i' 5 + 1)" { apply below_more "tree (nodes m b n) (nodes m b n i' 2)" "nodes m b n (nodes m b n i' 2) 5" >> assumption }
          have f2 "typeof (tree (nodes m b n) (nodes m b n i' 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3)" { assumption }
          rewrite [ot]; unfold [sorted_def, typeof_def, below_def]; have a2 "tree (nodes m b n) (nodes m b n i' 3) = Arrow (tree (nodes m b n) (nodes m b n i' 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i' 2) 3))" { assumption }; rewrite [f2, a2]; conjs >> { assumption | simp } } {
        intro; arith } } } } } } }
  apply all "i + 1" >> { arith | assumption }
qed
