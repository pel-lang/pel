
theorem chosen_cells: !m b n x p. spec_chosen m b n x p = 1 ==> (nodes m b n x 0) = 6 /\ (nodes m b n (nodes m b n x 1) 0) = 4 /\ (nodes m b n (nodes m b n x 1) 1) = 1 /\ (nodes m b n (nodes m b n x 1) 2) = 0 /\ (nodes m b n x 2) = p
proof intro; simp_at h1 [spec_chosen_def, spec_constant_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption qed

theorem next_cells: !m b n x y. spec_next m b n x y = 1 ==> (nodes m b n x 0) = 6 /\ (nodes m b n (nodes m b n x 1) 0) = 4 /\ (nodes m b n (nodes m b n x 1) 1) = 2 /\ (nodes m b n (nodes m b n x 1) 2) = 0 /\ (nodes m b n x 2) = y /\
  (nodes m b n (nodes m b n (nodes m b n x 1) 3) 0) = 2 /\ spec_basic m b n (nodes m b n (nodes m b n (nodes m b n x 1) 3) 1) 1 = 1 /\ spec_basic m b n (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2) 1 = 1
proof intro; simp_at h1 [spec_next_def, spec_constant_def, spec_endless_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption qed

theorem tree_ind: !m b n c i. sane m b n c /\ i < c /\ spec_basic m b n i 1 = 1 ==> tree (nodes m b n) i = Ind
proof
  intro
  have f "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have r "(nodes m b n i 0) = 1 /\ (nodes m b n i 1) = 1 /\ (nodes m b n i 3) = 0 /\ (nodes m b n (nodes m b n i 2) 0) = 8" { simp_at h3 [spec_basic_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have kk "(nodes m b n i 2) < i /\ (~((nodes m b n i 3) = 0) ==> (nodes m b n i 1) < i)" { apply kids_tyapp >> assumption }
  cases kk
  have t "tree (nodes m b n) (nodes m b n i 2) = Tnil" { apply open_nil "m" "b" "n" "c" >> { assumption | arith } }
  have w "tree (nodes m b n) i = Tyapp (if (nodes m b n i 3) = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
  have a "(nodes m b n i 1) = 1" { assumption }
  have z "(nodes m b n i 3) = 0" { assumption }
  rewrite [w, t]; simp [Ind_def, a, z]
qed

theorem next_tree: !m b n c x y. sane m b n c /\ x < c /\ spec_next m b n x y = 1 ==> (nodes m b n x 2) = y /\ tree (nodes m b n) x = Comb Suc (tree (nodes m b n) y)
proof
  intro
  have r "(nodes m b n x 0) = 6 /\ (nodes m b n (nodes m b n x 1) 0) = 4 /\ (nodes m b n (nodes m b n x 1) 1) = 2 /\ (nodes m b n (nodes m b n x 1) 2) = 0 /\ (nodes m b n x 2) = y /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 0) = 2 /\ spec_basic m b n (nodes m b n (nodes m b n (nodes m b n x 1) 3) 1) 1 = 1 /\ spec_basic m b n (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2) 1 = 1" { apply next_cells; assumption }
  cases r
  have f "spec_fine m b n x = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have k "(nodes m b n x 1) < x /\ (nodes m b n x 2) < x" { apply kids_comb >> assumption }
  cases k
  have g "spec_fine m b n (nodes m b n x 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have l "(nodes m b n (nodes m b n x 1) 3) < (nodes m b n x 1) /\ (~((nodes m b n (nodes m b n x 1) 2) = 0) ==> (nodes m b n (nodes m b n x 1) 1) < (nodes m b n x 1))" { apply kids_con >> assumption }
  cases l
  have h "spec_fine m b n (nodes m b n (nodes m b n x 1) 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have j "(nodes m b n (nodes m b n (nodes m b n x 1) 3) 1) < (nodes m b n (nodes m b n x 1) 3) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2) < (nodes m b n (nodes m b n x 1) 3)" { apply kids_arrow >> assumption }
  cases j
  have i1 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 3) 1) = Ind" { apply tree_ind "m" "b" "n" "c" >> { assumption | arith } }
  have i2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2) = Ind" { apply tree_ind "m" "b" "n" "c" >> { assumption | arith } }
  have t3 "tree (nodes m b n) (nodes m b n (nodes m b n x 1) 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2))" { apply open_arrow "m" "b" "n" "c" >> { assumption | arith } }
  have t1 "tree (nodes m b n) (nodes m b n x 1) = Con (nodes m b n (nodes m b n x 1) 2) (if (nodes m b n (nodes m b n x 1) 2) = 0 then Prim (nodes m b n (nodes m b n x 1) 1) else tree (nodes m b n) (nodes m b n (nodes m b n x 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 3))" { apply open_con "m" "b" "n" "c" >> { assumption | arith } }
  have t0 "tree (nodes m b n) x = Comb (tree (nodes m b n) (nodes m b n x 1)) (tree (nodes m b n) (nodes m b n x 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
  have two "(nodes m b n (nodes m b n x 1) 1) = 2" { assumption }
  have zero "(nodes m b n (nodes m b n x 1) 2) = 0" { assumption }
  have arg "(nodes m b n x 2) = y" { assumption }
  split { assumption } { rewrite [t0, t1, t3, i1, i2, two, zero, arg, Suc_def]; simp }
qed

theorem thm_used: !m b n i v. typing ==> poised m b n i ==> (nodes m b n i 1) < i ==> spec_thm m b n i v = 1 ==> spec_within m b n (nodes m b n v 1) 4294967295 (nodes m b n i 1) = 1 ==>
  (nodes m b n v 2) < i /\ prop (tree (nodes m b n) (nodes m b n v 2)) /\ provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n v 2))
proof
  intro
  have one "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n v 2))" { apply premise >> assumption }
  have t "v < i /\ (nodes m b n v 0) = 10" { apply thm_cells; assumption }
  cases t
  unfold_at h2 [poised_def]; cases h2
  have p "(nodes m b n v 2) < v /\ 3 <= (nodes m b n (nodes m b n v 2) 0) /\ (nodes m b n (nodes m b n v 2) 0) <= 7 /\ prop (tree (nodes m b n) (nodes m b n v 2))" { apply thm_prop "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases p; conjs >> { assumption | arith }
qed

theorem case_eta: typing ==> claim_case 13
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_eq m b n (nodes m b n i 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 0) = 7 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 1) = (nodes m b n (nodes m b n i 2) 2) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 0) = 5 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 1) = 0"
    { simp_at h4 [spec_rule_def, yes, spec_by_eta_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have c "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2) /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases c
  have f "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1) < (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) < (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)" { apply kids_lam >> assumption }
  cases k
  have g "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have l "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 1) < (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) < (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2)" { apply kids_comb >> assumption }
  cases l
  have t0 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2))" { apply open_lam "m" "b" "n" "i + 1" >> { assumption | arith } }
  have t1 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have t2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) = Bound (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 1) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 3))" { apply open_bound "m" "b" "n" "i + 1" >> { assumption | arith } }
  have fn "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 1) = (nodes m b n (nodes m b n i 2) 2)" { assumption }
  have zero "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 1) = 0" { assumption }
  have w "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have x "tree (nodes m b n) (nodes m b n i 2) = eq (Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2)) (Bound 0 (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 3))))) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { rewrite [w, t0, t1, t2, fn, zero] }
  have ok "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }
  unfold_at ok [x]
  have u "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 2) 2) 3) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)" { apply eta_tree "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)" "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2)"; assumption }
  have y "tree (nodes m b n) (nodes m b n i 2) = eq (Lam (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1)) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2)) (Bound 0 (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) 1))))) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { rewrite [x, u] }
  have fit "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }
  unfold_at fit [y]
  unfold [stated_def]; rewrite [y]; apply provable_rule15; assumption
qed

theorem case_select: typing ==> claim_case 14
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ (nodes m b n (nodes m b n i 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) = (nodes m b n (nodes m b n i 2) 1) /\ spec_chosen m b n (nodes m b n (nodes m b n i 2) 2) (nodes m b n (nodes m b n i 2) 1) = 1"
    { simp_at h4 [spec_rule_def, yes, spec_by_select_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have ch "(nodes m b n (nodes m b n (nodes m b n i 2) 2) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 0) = 4 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 1) = 1 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 2) = 0 /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = (nodes m b n (nodes m b n i 2) 1)" { apply chosen_cells; assumption }
  cases ch
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have v "(nodes m b n (nodes m b n i 6) 2) < i /\ prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) /\ provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply thm_used >> assumption }
  cases v
  have f "spec_fine m b n (nodes m b n i 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n i 2) 1) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2)" { apply kids_comb >> assumption }
  cases k
  have g "spec_fine m b n (nodes m b n (nodes m b n i 2) 2) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have l "(nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) < (nodes m b n (nodes m b n i 2) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) < (nodes m b n (nodes m b n i 2) 2)" { apply kids_comb >> assumption }
  cases l
  have s0 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have t0 "tree (nodes m b n) (nodes m b n i 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have t1 "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 2))" { apply open_comb "m" "b" "n" "i + 1" >> { assumption | arith } }
  have t2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) = Con (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 2) (if (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 2) = 0 then Prim (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 1) else tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 3))" { apply open_con "m" "b" "n" "i + 1" >> { assumption | arith } }
  have same "(nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) = (nodes m b n (nodes m b n i 2) 1)" { assumption }
  have again "(nodes m b n (nodes m b n (nodes m b n i 2) 2) 2) = (nodes m b n (nodes m b n i 2) 1)" { assumption }
  have one "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 1) = 1" { assumption }
  have zero "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 2) = 0" { assumption }
  have t3 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) = Con 0 (Prim 1) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 3))" { rewrite [t2, one, zero]; simp }
  have x "tree (nodes m b n) (nodes m b n i 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)) (Comb (Con 0 (Prim 1) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 3))) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)))" { rewrite [t0, t1, t3, again] }
  have ok "prop (tree (nodes m b n) (nodes m b n i 2))" { assumption }
  unfold_at ok [x]
  have c "Comb (Con 0 (Prim 1) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 2) 2) 1) 3))) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)) = select (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1))" { apply select_tree; assumption }
  have old "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { assumption }
  have s1 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { rewrite [s0, same] }
  unfold_at old [s1]
  unfold [stated_def]; rewrite [x, c]; apply provable_rule16 "hyps (nodes m b n) (nodes m b n i 1)" "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 1)" "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2)"; assumption
qed

theorem case_inject: typing ==> claim_case 15
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_eq m b n (nodes m b n i 2) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 6) 2) = 1 /\ spec_next m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) = 1 /\ spec_next m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) (nodes m b n (nodes m b n i 2) 2) = 1"
    { simp_at h4 [spec_rule_def, yes, spec_by_inject_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have v "(nodes m b n (nodes m b n i 6) 2) < i /\ prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) /\ provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply thm_used >> assumption }
  cases v
  have c "(nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) < (nodes m b n i 2) /\ (nodes m b n (nodes m b n i 2) 2) < (nodes m b n i 2) /\ tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  have d "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) < (nodes m b n (nodes m b n i 6) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) < (nodes m b n (nodes m b n i 6) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases c; cases d
  have a "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2) = (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2))" { apply next_tree "m" "b" "n" "i + 1" >> { assumption | arith } }
  have e "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 2) = (nodes m b n (nodes m b n i 2) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { apply next_tree "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases a; cases e
  have a2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2))" { assumption }
  have e2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have w6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { assumption }
  have w2 "tree (nodes m b n) (nodes m b n i 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2))" { assumption }
  have x6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 2) 1) 2))) (Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n i 2) 2)))" { rewrite [w6, a2, e2] }
  have old "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { assumption }
  unfold_at old [x6]
  unfold [stated_def]; rewrite [w2]; apply provable_rule17; assumption
qed

theorem case_absurd: typing ==> claim_case 16
proof
  intro; unfold [claim_case_def]; intro
  have r "spec_thm m b n i (nodes m b n i 6) = 1 /\ spec_within m b n (nodes m b n (nodes m b n i 6) 1) 4294967295 (nodes m b n i 1) = 1 /\ spec_eq m b n (nodes m b n (nodes m b n i 6) 2) = 1 /\ spec_next m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2) = 1 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 0) = 4 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 1) = 3 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 2) = 0"
    { simp_at h4 [spec_rule_def, yes, spec_by_absurd_def, spec_constant_def, spec_lhs_def, spec_rhs_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ (nodes m b n i 0) = 10 /\ (nodes m b n i 1) < i /\ (nodes m b n i 2) < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> assumption }
  cases p
  have v "(nodes m b n (nodes m b n i 6) 2) < i /\ prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) /\ provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply thm_used >> assumption }
  cases v
  have d "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) < (nodes m b n (nodes m b n i 6) 2) /\ (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) < (nodes m b n (nodes m b n i 6) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { apply equation "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases d
  have a "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2) /\ tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2))" { apply next_tree "m" "b" "n" "i + 1" >> { assumption | arith } }
  cases a
  have a2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) = Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2))" { assumption }
  have t2 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = Con (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 2) (if (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 2) = 0 then Prim (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 1) else tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 3))" { apply open_con "m" "b" "n" "i + 1" >> { assumption | arith } }
  have three "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 1) = 3" { assumption }
  have zero "(nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 2) = 0" { assumption }
  have t3 "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) = Con 0 (Prim 3) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 3))" { rewrite [t2, three, zero]; simp }
  have w6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2))" { assumption }
  have x6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2))) (Con 0 (Prim 3) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 3)))" { rewrite [w6, a2, t3] }
  have ok "prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { assumption }
  unfold_at ok [x6]
  have z "Con 0 (Prim 3) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 2) 3)) = Zero" { apply zero_tree "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2)"; assumption }
  have y6 "tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2) = eq (Comb Suc (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2))) Zero" { rewrite [x6, z] }
  have old "provable (hyps (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { assumption }
  unfold_at old [y6]
  unfold [stated_def]; apply provable_rule18 "hyps (nodes m b n) (nodes m b n i 1)" "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n i 6) 2) 1) 2) 2)" >> assumption
qed
