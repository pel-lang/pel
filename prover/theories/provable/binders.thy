theorem case_beta: claim_case 5
proof
  unfold [claim_case_def]; intro
  have r "spec_eq m b n (nodes m b n i 2) = 1 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0 = 6 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 0 = 7 /\ spec_done m b n 1 (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2) 0 (nodes m b n (nodes m b n i 2) 2) = 1"
    { simp_at h3 [spec_rule_def, yes, spec_beta_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> { apply typing_holds | assumption } }
  cases p
  have ce "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2 < nodes m b n i 2 /\ nodes m b n (nodes m b n i 2) 2 < nodes m b n i 2 /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases ce
  have fl "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note q parts_comb "m" "b" "n" "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2"; cases q
  have fa "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note q parts_lam "m" "b" "n" "nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1"; cases q
  have ol "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have oa "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) = Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2))" { apply open_lam "m" "b" "n" "i + 1" >> { assumption | arith } }
  have bu "spec_built (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2 + 1) m b n 1 (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2) 0 (nodes m b n (nodes m b n i 2) 2) = 1" { apply done_built; assumption }
  have fi "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2) = fill (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2)) 0" { apply built_fill "m" "b" "n" "i + 1" "nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2" "nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2 + 1" >> { assumption | arith } }
  have w "tree (nodes m b n) (nodes m b n i 2) = eq (Comb (Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2))) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2))) (fill (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2)) 0)"
    { have z "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }; rewrite [z, fi, ol, oa] }
  have pr "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }; unfold_at pr [w]
  unfold [stated_def]; rewrite [w]; apply provable_rule7; assumption
qed

theorem given: !m b n i v d h. poised m b n i /\ spec_thm m b n i v = 1 /\ spec_within m b n (nodes m b n v 1) d h = 1 ==>
  provable (\p. hyps (nodes m b n) h p \/ p = tree (nodes m b n) (d)) (tree (nodes m b n) (nodes m b n v 2))
proof
  intro
  have t "v < i /\ nodes m b n v 0 = 10" { apply thm_cells; assumption }
  cases t
  unfold_at h1 [poised_def]; cases h1
  have s "stated (nodes m b n) v" { meson }
  unfold_at s [stated_def]
  have f "spec_fine m b n (v) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "nodes m b n v 1 < v /\ nodes m b n v 2 < v" { apply kids_thm >> assumption }
  cases k
  apply weaken "hyps (nodes m b n) (nodes m b n v 1)" { assumption }
  { intro; have z "hyps (nodes m b n) h h' \/ d < i + 1 /\ h' = tree (nodes m b n) (d)" { apply within_hyps "m" "b" "n" "i + 1" "nodes m b n v 1" >> { assumption | arith } }
    cases z { left; assumption } { right; assumption } }
qed

theorem case_deduct: claim_case 7
proof
  unfold [claim_case_def]; intro
  have r "spec_both m b n i (nodes m b n i 1) (nodes m b n i 6) (nodes m b n i 7) (nodes m b n (nodes m b n i 7) 2) (nodes m b n (nodes m b n i 6) 2) = 1 /\ spec_eq m b n (nodes m b n i 2) = 1 /\ nodes m b n (nodes m b n (nodes m b n i 2) 1) 2 = nodes m b n (nodes m b n i 6) 2 /\ nodes m b n (nodes m b n i 2) 2 = nodes m b n (nodes m b n i 7) 2"
    { simp_at h3 [spec_rule_def, yes, spec_by_deduct_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have b "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_thm m b n i (nodes m b n i 7) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) (nodes m b n (nodes m b n i 7) 2) (nodes m b n i 1) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 7) 1) (nodes m b n (nodes m b n i 6) 2) (nodes m b n i 1) = 1" { apply both_cells; assumption }
  cases b
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> { apply typing_holds | assumption } }
  cases p
  have ce "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2 < nodes m b n i 2 /\ nodes m b n (nodes m b n i 2) 2 < nodes m b n i 2 /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases ce
  have one "provable (\p. hyps (nodes m b n) (nodes m b n i 1) p \/ p = tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply given "m" "b" "n" "i" >> assumption }
  have two "provable (\p. hyps (nodes m b n) (nodes m b n i 1) p \/ p = tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2))" { apply given "m" "b" "n" "i" >> assumption }
  have left "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2 = nodes m b n (nodes m b n i 6) 2" { assumption }; have right "nodes m b n (nodes m b n i 2) 2 = nodes m b n (nodes m b n i 7) 2" { assumption }
  have w "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2))" { have z "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }; rewrite [z, left, right] }
  unfold [stated_def]; rewrite [w]; apply provable_rule9 >> assumption
qed

theorem bind_fresh: !t n a d. bind t (Free n a) d = t ==> ~free t (Free n a)
proof
  apply hol_induct >> { unfold [bind_def, free_def]; intro; { simp | { simp_at h2 [h3] }
    | { simp_at h3; cases h4 { have no "~free x0 (Free n a)" { apply h1 "n" "a" "d"; assumption }; absurd } { have no "~free x1 (Free n a)" { apply h2 "n" "a" "d"; assumption }; absurd } }
    | { simp_at h3; have no "~free x1 (Free n a)" { apply h2 "n" "a" "d + 1"; assumption }; absurd } | fail } }
qed

theorem avoid_member: !k j m b n c x l p. sane m b n c /\ l < c /\ x < c /\ nodes m b n x 0 = 3 /\ spec_avoid k m b n x l = 1 /\ member j (nodes m b n) l p ==> ~free p (tree (nodes m b n) (x))
proof
  apply num_induct
  { intro; note u spec_avoid_unfold; cases u; unfold_at h5 [h8]; arith }
  { intro; have next "SUC n = n + 1" { arith }; note u spec_avoid_unfold; cases u; unfold_at h6 [next, h10]
    have mo "?i. j = SUC i /\ nodes m b n' l 0 = 9 /\ (tree (nodes m b n') (nodes m b n' l 1) = p \/ member i (nodes m b n') (nodes m b n' l 2) p)" { apply member_open; assumption }
    cases mo
    have ni "spec_field m b n' l 0 = 9" { have z "nodes m b n' l 0 = 9" { assumption }; unfold_at z [nodes_def]; assumption }
    simp_at h6 [ni, yes]
    have f "spec_fine m b n' l = 1" { apply sane_at "m" "b" "n'" "c" >> assumption }
    note q parts_list "m" "b" "n'" "l"; cases q
    cases h13
    { have d "spec_done m b n' 0 x (nodes m b n' l 1) 0 (nodes m b n' l 1) = 1" { unfold [nodes_def]; assumption }
      have bu "spec_built (nodes m b n' l 1 + 1) m b n' 0 x (nodes m b n' l 1) 0 (nodes m b n' l 1) = 1" { apply done_built; assumption }
      have e "tree (nodes m b n') (nodes m b n' l 1) = bind (tree (nodes m b n') (nodes m b n' l 1)) (tree (nodes m b n') (x)) 0" { apply built_bind "m" "b" "n'" "c" "x" "nodes m b n' l 1 + 1" "nodes m b n' l 1" "0" "nodes m b n' l 1" >> { assumption | arith } }
      have o "tree (nodes m b n') (x) = Free (nodes m b n' x 1) (tree (nodes m b n') (nodes m b n' x 3))" { apply open_free "m" "b" "n'" "c" >> assumption }
      unfold_at e [o]
      have no "~free (tree (nodes m b n') (nodes m b n' l 1)) (Free (nodes m b n' x 1) (tree (nodes m b n') (nodes m b n' x 3)))" { apply bind_fresh "tree (nodes m b n') (nodes m b n' l 1)" "nodes m b n' x 1" "tree (nodes m b n') (nodes m b n' x 3)" "0"; meson }
      have g "tree (nodes m b n') (nodes m b n' l 1) = p" { assumption }
      unfold_at no [g]; unfold_at h8 [o]; absurd }
    { have r "spec_avoid n m b n' x (nodes m b n' l 2) = 1" { unfold [nodes_def]; assumption }
      have no "~free p (tree (nodes m b n') (x))" { apply h1 "i" "m" "b" "n'" "c" "x" "nodes m b n' l 2" >> { assumption | arith } }
      absurd } }
qed

theorem case_abs: claim_case 4
proof
  unfold [claim_case_def]; intro
  have r "nodes m b n i 6 < i /\ spec_thm m b n i (nodes m b n i 7) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 7) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_avoid (nodes m b n (nodes m b n i 7) 1 + 1) m b n (nodes m b n i 6) (nodes m b n (nodes m b n i 7) 1) = 1 /\ nodes m b n (nodes m b n i 6) 0 = 3 /\ spec_eq m b n (nodes m b n i 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 7) 2) = 1"
    { simp_at h3 [spec_rule_def, yes, spec_by_abs_def, spec_abs_def, spec_closes_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have s "nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0 = 7 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1 = nodes m b n (nodes m b n i 6) 3 /\ spec_done m b n 0 (nodes m b n i 6) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) 0 (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = 1 /\ nodes m b n (nodes m b n (nodes m b n i 2) 2) 0 = 7 /\ nodes m b n (nodes m b n (nodes m b n i 2) 2) 1 = nodes m b n (nodes m b n i 6) 3 /\ spec_done m b n 0 (nodes m b n i 6) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) 0 (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = 1"
    { simp_at h3 [spec_rule_def, yes, spec_by_abs_def, spec_abs_def, spec_closes_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases s
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> { apply typing_holds | assumption } }
  cases p
  have ce "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2 < nodes m b n i 2 /\ nodes m b n (nodes m b n i 2) 2 < nodes m b n i 2 /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases ce
  have wt "nodes m b n i 7 < i /\ nodes m b n (nodes m b n i 7) 0 = 10" { apply thm_cells; assumption }
  cases wt
  have wf "spec_fine m b n (nodes m b n i 7) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have wk "nodes m b n (nodes m b n i 7) 1 < nodes m b n i 7 /\ nodes m b n (nodes m b n i 7) 2 < nodes m b n i 7" { apply kids_thm >> assumption }
  cases wk
  have y "nodes m b n (nodes m b n (nodes m b n i 7) 2) 1 < nodes m b n (nodes m b n i 7) 2 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2 < nodes m b n (nodes m b n i 7) 2 /\ nodes m b n (nodes m b n (nodes m b n i 7) 2) 2 < nodes m b n (nodes m b n i 7) 2 /\ 3 <= nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) 0 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) 0 <= 7 /\ 3 <= nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) 0 /\ nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) 0 <= 7 /\ tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { apply tree_eq "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases y
  have fv "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note q parts_free "m" "b" "n" "nodes m b n i 6"; cases q
  have fl "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note q parts_lam "m" "b" "n" "nodes m b n (nodes m b n (nodes m b n i 2) 1) 2"; cases q
  have fr "spec_fine m b n (nodes m b n (nodes m b n i 2) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note q parts_lam "m" "b" "n" "nodes m b n (nodes m b n i 2) 2"; cases q
  have ov "tree (nodes m b n) (nodes m b n i 6) = Free (nodes m b n (nodes m b n i 6) 1) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3))" { apply open_free "m" "b" "n" "i + 1" >> { assumption | arith } }
  have ol "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2))" { apply open_lam "m" "b" "n" "i + 1" >> { assumption | arith } }
  have or "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2) = Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2))" { apply open_lam "m" "b" "n" "i + 1" >> { assumption | arith } }
  have b1 "spec_built (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2 + 1) m b n 0 (nodes m b n i 6) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2) 0 (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = 1" { apply done_built; assumption }
  have b2 "spec_built (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2 + 1) m b n 0 (nodes m b n i 6) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2) 0 (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = 1" { apply done_built; assumption }
  have e1 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = bind (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n i 6)) 0" { apply built_bind "m" "b" "n" "i + 1" "nodes m b n i 6" "nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2 + 1" >> { assumption | arith } }
  have e2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = bind (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)) (tree (nodes m b n) (nodes m b n i 6)) 0" { apply built_bind "m" "b" "n" "i + 1" "nodes m b n i 6" "nodes m b n (nodes m b n (nodes m b n i 7) 2) 2 + 1" >> { assumption | arith } }
  have t1 "nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1 = nodes m b n (nodes m b n i 6) 3" { assumption }; have t2 "nodes m b n (nodes m b n (nodes m b n i 2) 2) 1 = nodes m b n (nodes m b n i 6) 3" { assumption }
  have w "tree (nodes m b n) (nodes m b n i 2) = eq (Lam (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3)) (bind (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (Free (nodes m b n (nodes m b n i 6) 1) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3))) 0)) (Lam (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3)) (bind (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2)) (Free (nodes m b n (nodes m b n i 6) 1) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3))) 0))"
    { have z "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }; rewrite [z, ol, or, t1, t2, e1, e2, ov] }
  have so "sorted (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3)) 0" { apply is_sort "m" "b" "n" "i + 1" >> { assumption | arith } }
  have st "stated (nodes m b n) (nodes m b n i 7)" { unfold_at h1 [poised_def]; meson }
  have ey "tree (nodes m b n) (nodes m b n (nodes m b n i 7) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 7) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 7) 2) 2))" { assumption }
  unfold_at st [stated_def, ey]
  have fresh "!h. hyps (nodes m b n) (nodes m b n (nodes m b n i 7) 1) h ==> ~free h (Free (nodes m b n (nodes m b n i 6) 1) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 3)))"
    { intro; have z "hyps (nodes m b n) (nodes m b n (nodes m b n i 7) 1) h" { assumption }; unfold_at z [hyps_def]
      have no "~free h (tree (nodes m b n) (nodes m b n i 6))" { apply avoid_member "nodes m b n (nodes m b n i 7) 1 + 1" "SUC (nodes m b n (nodes m b n i 7) 1)" "m" "b" "n" "i + 1" "nodes m b n i 6" "nodes m b n (nodes m b n i 7) 1" >> { assumption | arith } }; unfold_at no [ov]; absurd }
  unfold [stated_def]; rewrite [w]
  apply weaken "hyps (nodes m b n) (nodes m b n (nodes m b n i 7) 1)" { apply provable_rule6 >> assumption }
  { intro; apply within_all "m" "b" "n" "i + 1" "nodes m b n (nodes m b n i 7) 1" >> { assumption | { conjs >> { assumption | arith } } } }
qed
