
theorem poised_facts: !m b n i. typing ==> poised m b n i ==> i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))
proof
  intro; unfold_at h2 [poised_def]; cases h2
  have t "(nodes m b n i 2) < i /\ 3 <= (nodes m b n (nodes m b n i 2) 0) /\ (nodes m b n (nodes m b n i 2) 0) <= 7 /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply thm_prop "m" "b" "n" "i + 1" >> { assumption | arith } }
  have f "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n i 1) < i /\ (nodes m b n i 2) < i" { apply kids_thm >> assumption }
  cases t; cases k; conjs >> assumption
qed

theorem thm_cells: !m b n i v. spec_thm m b n i v = 1 ==> v < i /\ (nodes m b n v 0) = 10
proof intro; unfold_at h1 [spec_thm_def]; simp_at h1 [yes]; unfold [nodes_def]; conjs >> assumption qed

theorem weaken: !(G:hol -> bool) (H:hol -> bool) p. provable G p ==> (!h. G h ==> H h) ==> provable H p
proof intro; apply provable_rule2 "G" >> assumption qed

theorem premise: !m b n i v. poised m b n i ==> (nodes m b n i 1) < i ==> spec_thm m b n i v = 1 ==> spec_within m b n (nodes m b n v 1) 4294967295 (nodes m b n i 1) = 1 ==> provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n v 2))
proof
  intro
  have t "v < i /\ (nodes m b n v 0) = 10" { apply thm_cells; assumption }
  cases t
  unfold_at h1 [poised_def]; cases h1
  have s "stated (nodes m b n) v" { apply h9 >> assumption }
  unfold_at s [stated_def]
  have f "spec_fine m b n v = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n v 1) < v /\ (nodes m b n v 2) < v" { apply kids_thm >> assumption }
  cases k
  apply weaken "hyps (nodes m b n) (nodes m b n v 1)" { assumption }
  { intro; apply within_all "m" "b" "n" "i + 1" "(nodes m b n v 1)" >> { assumption | { conjs >> { assumption | arith } } } }
qed

theorem both_cells: !m b n i h v w x y. spec_both m b n i h v w x y = 1 ==> spec_thm m b n i v = 1 /\ spec_thm m b n i w = 1 /\
  spec_within m b n (nodes m b n v 1) x h = 1 /\ spec_within m b n (nodes m b n w 1) y h = 1
proof intro; unfold_at h1 [spec_both_def]; simp_at h1 [yes]; unfold [nodes_def]; conjs >> assumption qed

theorem case_assume: typing ==> claim_case 1
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_has m b n (nodes m b n i 2) (nodes m b n i 1) = 1" { simp_at h4 [spec_rule_def, yes]; assumption }
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  unfold [stated_def]; apply provable_rule1 { apply has_hyps; assumption } { assumption }
qed

theorem case_refl: typing ==> claim_case 0
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_eq m b n (nodes m b n i 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = (nodes m b n (nodes m b n i 2) 2)" { simp_at h4 [spec_rule_def, yes, spec_by_refl_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have e "(nodes m b n (nodes m b n i 2) 1) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2) /\ 3 <= (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0) <= 7 /\ 3 <= (nodes m b n (nodes m b n (nodes m b n i 2) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 0) <= 7 /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply tree_eq "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases e
  have same "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = (nodes m b n (nodes m b n i 2) 2)" { assumption }
  have ok "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }
  have whole "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have w "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { rewrite [whole, same] }
  unfold_at ok [w]
  unfold [stated_def]; rewrite [w]; apply provable_rule3; assumption
qed

theorem equation: !m b n c x. typing ==> sane m b n c /\ x < c /\ spec_eq m b n x = 1 ==> (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n x 2) < x /\ tree (nodes m b n) x = eq (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) (tree (nodes m b n) (nodes m b n x 2))
proof
  intro
  have e "(nodes m b n x 1) < x /\ (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n x 2) < x /\ 3 <= (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) <= 7 /\ 3 <= (nodes m b n (nodes m b n x 2) 0) /\ (nodes m b n (nodes m b n x 2) 0) <= 7 /\ tree (nodes m b n) x = eq (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) (tree (nodes m b n) (nodes m b n x 2))" { apply tree_eq "m" "b" "n" "c" >> assumption }
  cases e; conjs >> assumption
qed

theorem case_eqmp: typing ==> claim_case 6
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_both m b n i (nodes m b n i 1) (nodes m b n i 6) (nodes m b n i 7) 4294967295 4294967295 = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 6) 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = (nodes m b n (nodes m b n i 7) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = (nodes m b n i 2)"
    { simp_at h4 [spec_rule_def, yes, spec_by_eqmp_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have b "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_thm m b n i (nodes m b n i 7) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 7) 1) 4294967295 (nodes m b n i 1) = 1" { apply both_cells; assumption }
  cases b
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have t "(nodes m b n i 6) < i /\ (nodes m b n (nodes m b n i 6) 0) = 10" { apply thm_cells; assumption }
  cases t
  have f "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n i 6) 1) < (nodes m b n i 6) /\ (nodes m b n (nodes m b n i 6) 2) < (nodes m b n i 6)" { apply kids_thm >> assumption }
  cases k
  have one "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply premise >> assumption }
  have two "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2))" { apply premise >> assumption }
  have e "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) < (nodes m b n (nodes m b n i 6) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) < (nodes m b n (nodes m b n i 6) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases e
  have left "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = (nodes m b n (nodes m b n i 7) 2)" { assumption }
  have right "(nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = (nodes m b n i 2)" { assumption }
  have whole "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { assumption }
  have w "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2)) (tree (nodes m b n) (nodes m b n i 2))" { rewrite [whole, left, right] }
  unfold_at one [w]
  unfold [stated_def]; apply provable_rule8 "hyps (nodes m b n) (nodes m b n i 1)" "tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2)" >> assumption
qed

theorem case_trans: typing ==> claim_case 2
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_both m b n i (nodes m b n i 1) (nodes m b n i 6) (nodes m b n i 7) 4294967295 4294967295 = 1 /\ spec_eq m b n (nodes m b n i 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 6) 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 7) 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) /\ (nodes m b n (nodes m b n i 2) 2) = (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)"
    { simp_at h4 [spec_rule_def, yes, spec_by_trans_def, spec_trans_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have b "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_thm m b n i (nodes m b n i 7) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 7) 1) 4294967295 (nodes m b n i 1) = 1" { apply both_cells; assumption }
  cases b
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have t "(nodes m b n i 6) < i /\ (nodes m b n (nodes m b n i 6) 0) = 10" { apply thm_cells; assumption }
  cases t
  have u "(nodes m b n i 7) < i /\ (nodes m b n (nodes m b n i 7) 0) = 10" { apply thm_cells; assumption }
  cases u
  have f "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have g "spec_fine m b n (nodes m b n i 7) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n i 6) 1) < (nodes m b n i 6) /\ (nodes m b n (nodes m b n i 6) 2) < (nodes m b n i 6)" { apply kids_thm >> assumption }
  cases k
  have l "(nodes m b n (nodes m b n i 7) 1) < (nodes m b n i 7) /\ (nodes m b n (nodes m b n i 7) 2) < (nodes m b n i 7)" { apply kids_thm >> assumption }
  cases l
  have one "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply premise >> assumption }
  have two "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2))" { apply premise >> assumption }
  have e "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) < (nodes m b n (nodes m b n i 6) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) < (nodes m b n (nodes m b n i 6) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  have d "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) < (nodes m b n (nodes m b n i 7) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) < (nodes m b n (nodes m b n i 7) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  have c "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2) /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases e; cases d; cases c
  have q1 "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)" { assumption }
  have q2 "(nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)" { assumption }
  have q3 "(nodes m b n (nodes m b n i 2) 2) = (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)" { assumption }
  have w6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { assumption }
  have w7 "tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { assumption }
  have w2 "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have x6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2))" { rewrite [w6, q2] }
  have x2 "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { rewrite [w2, q1, q3] }
  unfold_at one [x6]; unfold_at two [w7]
  unfold [stated_def]; rewrite [x2]; apply provable_rule4 "hyps (nodes m b n) (nodes m b n i 1)" "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)" "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)" >> assumption
qed

theorem case_comb: typing ==> claim_case 3
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_both m b n i (nodes m b n i 1) (nodes m b n i 6) (nodes m b n i 7) 4294967295 4294967295 = 1 /\ spec_eq m b n (nodes m b n i 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 6) 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 7) 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) = (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)"
    { simp_at h4 [spec_rule_def, yes, spec_by_comb_def, spec_comb_def, spec_pairs_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have b "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_thm m b n i (nodes m b n i 7) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 7) 1) 4294967295 (nodes m b n i 1) = 1" { apply both_cells; assumption }
  cases b
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have t "(nodes m b n i 6) < i /\ (nodes m b n (nodes m b n i 6) 0) = 10" { apply thm_cells; assumption }
  cases t
  have u "(nodes m b n i 7) < i /\ (nodes m b n (nodes m b n i 7) 0) = 10" { apply thm_cells; assumption }
  cases u
  have f "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have g "spec_fine m b n (nodes m b n i 7) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n i 6) 1) < (nodes m b n i 6) /\ (nodes m b n (nodes m b n i 6) 2) < (nodes m b n i 6)" { apply kids_thm >> assumption }
  cases k
  have l "(nodes m b n (nodes m b n i 7) 1) < (nodes m b n i 7) /\ (nodes m b n (nodes m b n i 7) 2) < (nodes m b n i 7)" { apply kids_thm >> assumption }
  cases l
  have one "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply premise >> assumption }
  have two "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2))" { apply premise >> assumption }
  have e "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) < (nodes m b n (nodes m b n i 6) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) < (nodes m b n (nodes m b n i 6) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  have d "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) < (nodes m b n (nodes m b n i 7) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) < (nodes m b n (nodes m b n i 7) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  have c "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2) /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases e; cases d; cases c
  have l0 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have r0 "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have q1 "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)" { assumption }
  have q2 "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)" { assumption }
  have q3 "(nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) = (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2)" { assumption }
  have q4 "(nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)" { assumption }
  have w6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { assumption }
  have w7 "tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { assumption }
  have w2 "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have x2 "tree (nodes m b n) (nodes m b n i 2) = eq (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2))) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)))" { rewrite [w2, l0, r0, q1, q2, q3, q4] }
  have ok "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }
  unfold_at ok [x2]; unfold_at one [w6]; unfold_at two [w7]
  unfold [stated_def]; rewrite [x2]; apply provable_rule5 >> assumption
qed
