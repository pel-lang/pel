
theorem applied: !m b n c u j. sane m b n c /\ u < c /\ (nodes m b n u 0) = 6 /\ (nodes m b n (nodes m b n u 1) 0) = 4 /\ (nodes m b n (nodes m b n u 1) 2) = j /\ ~(j = 0) ==>
  tree (nodes m b n) u = Comb (Con j (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 1)) (Arrow (tree (nodes m b n) (nodes m b n (nodes m b n u 2) 3)) (tree (nodes m b n) (nodes m b n u 3)))) (tree (nodes m b n) (nodes m b n u 2))
proof
  intro
  have f "spec_fine m b n u = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have k "(nodes m b n u 1) < u /\ (nodes m b n u 2) < u" { apply kids_comb >> assumption }
  cases k
  note pa parts_comb "m" "b" "n" "u"; cases pa
  have t "tree (nodes m b n) u = Comb (tree (nodes m b n) (nodes m b n u 1)) (tree (nodes m b n) (nodes m b n u 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
  have t1 "tree (nodes m b n) (nodes m b n u 1) = Con (nodes m b n (nodes m b n u 1) 2) (if (nodes m b n (nodes m b n u 1) 2) = 0 then Prim (nodes m b n (nodes m b n u 1) 1) else tree (nodes m b n) (nodes m b n (nodes m b n u 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 3))" { apply open_con "m" "b" "n" "c" >> { assumption | arith } }
  have eqj "(nodes m b n (nodes m b n u 1) 2) = j" { assumption }
  have t2 "tree (nodes m b n) (nodes m b n u 1) = Con j (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 3))" { rewrite [t1, eqj]; simp [h6] }
  have t3 "tree (nodes m b n) (nodes m b n (nodes m b n u 1) 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n u 1) 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n u 1) 3) 2))"
    { have g "spec_fine m b n (nodes m b n u 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
      have k "(nodes m b n (nodes m b n u 1) 3) < (nodes m b n u 1) /\ (~((nodes m b n (nodes m b n u 1) 2) = 0) ==> (nodes m b n (nodes m b n u 1) 1) < (nodes m b n u 1))" { apply kids_con >> assumption }
      cases k; apply open_arrow "m" "b" "n" "c" >> { assumption | arith } }
  have a "(nodes m b n (nodes m b n (nodes m b n u 1) 3) 1) = (nodes m b n (nodes m b n u 2) 3)" { assumption }
  have r "(nodes m b n (nodes m b n (nodes m b n u 1) 3) 2) = (nodes m b n u 3)" { assumption }
  rewrite [t, t2, t3, a, r]
qed

theorem made_tree: !m b n c x. sane m b n c /\ x < c /\ (nodes m b n x 0) = 18 ==>
  (nodes m b n x 1) < x /\ (nodes m b n (nodes m b n x 1) 0) = 10 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) = 8 /\ (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) < x /\ (nodes m b n x 2) < x /\ 3 <= (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) <= 7 /\ spec_covered ((nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) + 1) m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) (nodes m b n x 2) = 1 /\ tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) /\
  tree (nodes m b n) x = Made (nodes m b n x 3) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (tree (nodes m b n) (nodes m b n x 2))
proof
  intro
  have f "spec_fine m b n x = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pa parts_made "m" "b" "n" "x"; cases pa
  have g "spec_fine m b n (nodes m b n x 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have k "(nodes m b n (nodes m b n x 1) 1) < (nodes m b n x 1) /\ (nodes m b n (nodes m b n x 1) 2) < (nodes m b n x 1)" { apply kids_thm >> assumption }
  cases k
  have h "spec_fine m b n (nodes m b n (nodes m b n x 1) 2) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  note pb parts_comb "m" "b" "n" "(nodes m b n (nodes m b n x 1) 2)"; cases pb
  have t "tree (nodes m b n) x = Made (nodes m b n x 3) (tree (nodes m b n) (nodes m b n x 1)) (tree (nodes m b n) (nodes m b n x 2))" { apply open_made "m" "b" "n" "c" >> assumption }
  have t1 "tree (nodes m b n) (nodes m b n x 1) = tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)" { apply open_thm "m" "b" "n" "c" >> { assumption | arith } }
  have t2 "tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { rewrite [t, t1, t2] } }
qed

theorem node_type: !m b n c u. sane m b n c /\ u < c /\ 3 <= (nodes m b n u 0) /\ (nodes m b n u 0) <= 7 ==> (nodes m b n u 3) < u /\ typeof (tree (nodes m b n) u) = tree (nodes m b n) (nodes m b n u 3)
proof
  intro
  have y "(nodes m b n u 3) < u /\ (nodes m b n (nodes m b n u 3) 0) <= 2" { apply term_type "m" "b" "n" "c" >> assumption }
  have ty "sorted (tree (nodes m b n) u) 2 /\ typeof (tree (nodes m b n) u) = tree (nodes m b n) (nodes m b n u 3) /\ below (tree (nodes m b n) u) (nodes m b n u 5)" { note a term_typed "m" "b" "n" "c"; apply a >> assumption }
  cases y; cases ty; conjs >> assumption
qed

theorem new_type: !m b n c z x. sane m b n c /\ z < c /\ spec_newtype m b n z x = 1 ==> tree (nodes m b n) z = Tyapp (tree (nodes m b n) x) (tree (nodes m b n) (nodes m b n x 2))
proof
  intro
  have r "(nodes m b n z 0) = 1 /\ (nodes m b n z 1) = x /\ (nodes m b n z 2) = (nodes m b n x 2) /\ (nodes m b n z 3) = 1" { simp_at h3 [spec_newtype_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have v "tree (nodes m b n) z = Tyapp (if (nodes m b n z 3) = 0 then Prim (nodes m b n z 1) else tree (nodes m b n) (nodes m b n z 1)) (tree (nodes m b n) (nodes m b n z 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
  have a "(nodes m b n z 1) = x" { assumption }
  have b2 "(nodes m b n z 2) = (nodes m b n x 2)" { assumption }
  have one "(nodes m b n z 3) = 1" { assumption }
  rewrite [v, a, b2, one]; simp
qed

theorem con_cells: !m b n c u j. sane m b n c /\ u < c /\ (nodes m b n u 0) = 6 /\ (nodes m b n (nodes m b n u 1) 0) = 4 /\ (nodes m b n (nodes m b n u 1) 2) = j /\ 2 <= j ==>
  (nodes m b n (nodes m b n u 1) 1) < c /\ (nodes m b n (nodes m b n (nodes m b n u 1) 1) 0) = 18 /\ (nodes m b n u 2) < u /\ 3 <= (nodes m b n (nodes m b n u 2) 0) /\ (nodes m b n (nodes m b n u 2) 0) <= 7 /\ (nodes m b n u 3) < u
proof
  intro
  have f "spec_fine m b n u = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pa parts_comb "m" "b" "n" "u"; cases pa
  have g "spec_fine m b n (nodes m b n u 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  note pc parts_con "m" "b" "n" "(nodes m b n u 1)"; cases pc
  have q "(nodes m b n (nodes m b n u 1) 1) < (nodes m b n u 1) /\ (nodes m b n (nodes m b n (nodes m b n u 1) 1) 0) = 18" { cases h22 { arith } { arith } { conjs >> assumption } }
  cases q; conjs >> { assumption | arith }
qed

theorem back_tree: !m b n c u x t. sane m b n c /\ u < c /\ spec_back m b n u x t = 1 ==>
  x < c /\ (nodes m b n x 0) = 18 /\ t < u /\ 3 <= (nodes m b n t 0) /\ (nodes m b n t 0) <= 7 /\ tree (nodes m b n) u = Comb (absof (nodes m b n x 3) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) (tree (nodes m b n) (nodes m b n x 2))) (tree (nodes m b n) t)
proof
  intro
  have r "(nodes m b n u 0) = 6 /\ (nodes m b n (nodes m b n u 1) 0) = 4 /\ (nodes m b n (nodes m b n u 1) 1) = x /\ (nodes m b n (nodes m b n u 1) 2) = 2 /\ (nodes m b n u 2) = t /\ spec_newtype m b n (nodes m b n u 3) x = 1 /\ (nodes m b n t 3) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { simp_at h3 [spec_back_def, spec_constant_def, spec_basis_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have owner "(nodes m b n (nodes m b n u 1) 1) = x" { assumption }
  have arg "(nodes m b n u 2) = t" { assumption }
  have two "2 <= 2" { arith }
  have q "(nodes m b n (nodes m b n u 1) 1) < c /\ (nodes m b n (nodes m b n (nodes m b n u 1) 1) 0) = 18 /\ (nodes m b n u 2) < u /\ 3 <= (nodes m b n (nodes m b n u 2) 0) /\ (nodes m b n (nodes m b n u 2) 0) <= 7 /\ (nodes m b n u 3) < u" { apply con_cells "m" "b" "n" "c" "u" "2" >> assumption }
  unfold_at q [owner, arg]
  have q1 "x < c /\ (nodes m b n x 0) = 18 /\ t < u /\ 3 <= (nodes m b n t 0) /\ (nodes m b n t 0) <= 7 /\ (nodes m b n u 3) < u" { conjs >> assumption }
  have mk "(nodes m b n x 1) < x /\ (nodes m b n (nodes m b n x 1) 0) = 10 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) = 8 /\ (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) < x /\ (nodes m b n x 2) < x /\ 3 <= (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) <= 7 /\ spec_covered ((nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) + 1) m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) (nodes m b n x 2) = 1 /\ tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) /\ tree (nodes m b n) x = Made (nodes m b n x 3) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (tree (nodes m b n) (nodes m b n x 2))"
    { apply made_tree "m" "b" "n" "c" >> assumption }
  cases mk
  have made "tree (nodes m b n) x = Made (nodes m b n x 3) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (tree (nodes m b n) (nodes m b n x 2))" { assumption }
  have tw "(nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3) < (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) /\ typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { apply node_type "m" "b" "n" "c" >> { assumption | arith } }
  cases tw
  have wt "typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { assumption }
  have tt "(nodes m b n t 3) < t /\ typeof (tree (nodes m b n) t) = tree (nodes m b n) (nodes m b n t 3)" { apply node_type "m" "b" "n" "c" >> { assumption | arith } }
  cases tt
  have no "~(2 = 0)" { arith }
  have v "tree (nodes m b n) u = Comb (Con 2 (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 1)) (Arrow (tree (nodes m b n) (nodes m b n (nodes m b n u 2) 3)) (tree (nodes m b n) (nodes m b n u 3)))) (tree (nodes m b n) (nodes m b n u 2))" { apply applied "m" "b" "n" "c" >> assumption }
  have side "(nodes m b n t 3) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { assumption }
  have new "tree (nodes m b n) (nodes m b n u 3) = Tyapp (tree (nodes m b n) x) (tree (nodes m b n) (nodes m b n x 2))" { apply new_type "m" "b" "n" "c" >> { assumption | arith } }
  have w "tree (nodes m b n) u = Comb (Con 2 (tree (nodes m b n) x) (Arrow (typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (Tyapp (tree (nodes m b n) x) (tree (nodes m b n) (nodes m b n x 2))))) (tree (nodes m b n) t)" { rewrite [v, owner, arg, side, new, wt] }
  conjs { assumption } { assumption } { assumption } { assumption } { assumption }
  unfold [absof_def]; rewrite [w, made]
qed

theorem there_tree: !m b n c u x t. sane m b n c /\ u < c /\ spec_there m b n u x t = 1 ==>
  x < c /\ (nodes m b n x 0) = 18 /\ t < u /\ 3 <= (nodes m b n t 0) /\ (nodes m b n t 0) <= 7 /\ tree (nodes m b n) u = Comb (repof (nodes m b n x 3) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) (tree (nodes m b n) (nodes m b n x 2))) (tree (nodes m b n) t)
proof
  intro
  have r "(nodes m b n u 0) = 6 /\ (nodes m b n (nodes m b n u 1) 0) = 4 /\ (nodes m b n (nodes m b n u 1) 1) = x /\ (nodes m b n (nodes m b n u 1) 2) = 3 /\ (nodes m b n u 2) = t /\ spec_newtype m b n (nodes m b n t 3) x = 1 /\ (nodes m b n u 3) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { simp_at h3 [spec_there_def, spec_constant_def, spec_basis_def, yes, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have owner "(nodes m b n (nodes m b n u 1) 1) = x" { assumption }
  have arg "(nodes m b n u 2) = t" { assumption }
  have two "2 <= 3" { arith }
  have q "(nodes m b n (nodes m b n u 1) 1) < c /\ (nodes m b n (nodes m b n (nodes m b n u 1) 1) 0) = 18 /\ (nodes m b n u 2) < u /\ 3 <= (nodes m b n (nodes m b n u 2) 0) /\ (nodes m b n (nodes m b n u 2) 0) <= 7 /\ (nodes m b n u 3) < u" { apply con_cells "m" "b" "n" "c" "u" "3" >> assumption }
  unfold_at q [owner, arg]
  have q1 "x < c /\ (nodes m b n x 0) = 18 /\ t < u /\ 3 <= (nodes m b n t 0) /\ (nodes m b n t 0) <= 7 /\ (nodes m b n u 3) < u" { conjs >> assumption }
  have mk "(nodes m b n x 1) < x /\ (nodes m b n (nodes m b n x 1) 0) = 10 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) = 8 /\ (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) < x /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) < x /\ (nodes m b n x 2) < x /\ 3 <= (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 0) <= 7 /\ spec_covered ((nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) + 1) m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1) (nodes m b n x 2) = 1 /\ tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) /\ tree (nodes m b n) x = Made (nodes m b n x 3) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (tree (nodes m b n) (nodes m b n x 2))"
    { apply made_tree "m" "b" "n" "c" >> assumption }
  cases mk
  have made "tree (nodes m b n) x = Made (nodes m b n x 3) (Comb (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))) (tree (nodes m b n) (nodes m b n x 2))" { assumption }
  have tw "(nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3) < (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) /\ typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { apply node_type "m" "b" "n" "c" >> { assumption | arith } }
  cases tw
  have wt "typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { assumption }
  have tt "(nodes m b n t 3) < t /\ typeof (tree (nodes m b n) t) = tree (nodes m b n) (nodes m b n t 3)" { apply node_type "m" "b" "n" "c" >> { assumption | arith } }
  cases tt
  have no "~(3 = 0)" { arith }
  have v "tree (nodes m b n) u = Comb (Con 3 (tree (nodes m b n) (nodes m b n (nodes m b n u 1) 1)) (Arrow (tree (nodes m b n) (nodes m b n (nodes m b n u 2) 3)) (tree (nodes m b n) (nodes m b n u 3)))) (tree (nodes m b n) (nodes m b n u 2))" { apply applied "m" "b" "n" "c" >> assumption }
  have side "(nodes m b n u 3) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2) 3)" { assumption }
  have new "tree (nodes m b n) (nodes m b n t 3) = Tyapp (tree (nodes m b n) x) (tree (nodes m b n) (nodes m b n x 2))" { apply new_type "m" "b" "n" "c" >> { assumption | arith } }
  have w "tree (nodes m b n) u = Comb (Con 3 (tree (nodes m b n) x) (Arrow (Tyapp (tree (nodes m b n) x) (tree (nodes m b n) (nodes m b n x 2))) (typeof (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 2))))) (tree (nodes m b n) t)" { rewrite [v, owner, arg, side, new, wt] }
  conjs { assumption } { assumption } { assumption } { assumption } { assumption }
  unfold [repof_def]; rewrite [w, made]
qed
