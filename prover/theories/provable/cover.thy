
theorem typed_node: typing
proof
  unfold [typing_def]; intro
  have all "sorted (tree (nodes m b n) i) 2 /\ typeof (tree (nodes m b n) i) = tree (nodes m b n) (nodes m b n i 3) /\ below (tree (nodes m b n) i) (nodes m b n i 5)" { note a term_typed "m" "b" "n" "c"; meson }
  cases all; conjs >> assumption
qed

theorem occurs_step: !m b n t g k. spec_occurs (SUC k) m b n t g = 1 ==>
  t = g \/ nodes m b n g 0 = 1 /\ spec_occurs k m b n t (nodes m b n g 2) = 1 \/ (nodes m b n g 0 = 17 \/ nodes m b n g 0 = 2 \/ nodes m b n g 0 = 6) /\ (spec_occurs k m b n t (nodes m b n g 1) = 1 \/ spec_occurs k m b n t (nodes m b n g 2) = 1) \/ nodes m b n g 0 = 7 /\ (spec_occurs k m b n t (nodes m b n g 3) = 1 \/ spec_occurs k m b n t (nodes m b n g 2) = 1) \/ (4 <= nodes m b n g 0 /\ nodes m b n g 0 <= 5) /\ spec_occurs k m b n t (nodes m b n g 3) = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h1 [next]; simp_at h1 [spec_occurs_unfold, yes, spec_forks_def]; unfold [nodes_def]
  by_cases "t = g" { left; assumption } right; simp_at h1 [h2]
  by_cases "spec_field m b n g 0 = 1" { simp_at h1 [h3]; simp [h3]; { assumption | meson } }
  by_cases "spec_field m b n g 0 = 17" { simp_at h1 [h4]; simp [h4]; { assumption | meson } }
  by_cases "spec_field m b n g 0 = 2" { simp_at h1 [h5]; simp [h5]; { assumption | meson } }
  by_cases "spec_field m b n g 0 = 6" { simp_at h1 [h6]; simp [h6]; { assumption | meson } }
  by_cases "spec_field m b n g 0 = 7" { simp_at h1 [h7]; simp [h7]; { assumption | meson } }
  simp_at h1 [h3, h4, h5, h6, h7]; simp [h3, h4, h5, h6, h7]; { assumption | meson }
qed

theorem covered_tyvar: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 0 ==> spec_occurs (g + 1) m b n t g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; conjs >> assumption
qed

theorem covered_tyapp: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 1 ==> spec_covered k m b n (nodes m b n t 2) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_tcons: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 17 ==> spec_covered k m b n (nodes m b n t 1) g = 1 /\ spec_covered k m b n (nodes m b n t 2) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_arrow: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 2 ==> spec_covered k m b n (nodes m b n t 1) g = 1 /\ spec_covered k m b n (nodes m b n t 2) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_comb: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 6 ==> spec_covered k m b n (nodes m b n t 1) g = 1 /\ spec_covered k m b n (nodes m b n t 2) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_lam: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 7 ==> spec_covered k m b n (nodes m b n t 3) g = 1 /\ spec_covered k m b n (nodes m b n t 2) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_con: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 4 ==> spec_covered k m b n (nodes m b n t 3) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_bound: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 5 ==> spec_covered k m b n (nodes m b n t 3) g = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h2 [nodes_def]; unfold_at h1 [next]; simp_at h1 [spec_covered_unfold, spec_forks_def, yes, h2]; unfold [nodes_def]; conjs >> assumption
qed

theorem covered_kind: !m b n t g k. spec_covered (SUC k) m b n t g = 1 ==> (nodes m b n t 0) = 0 \/ (nodes m b n t 0) = 1 \/ (nodes m b n t 0) = 2 \/ (nodes m b n t 0) = 4 \/ (nodes m b n t 0) = 5 \/ (nodes m b n t 0) = 6 \/ (nodes m b n t 0) = 7 \/ (nodes m b n t 0) = 8 \/ (nodes m b n t 0) = 17
proof
  intro; have next "SUC k = k + 1" { arith }
  unfold_at h1 [next]; unfold [nodes_def]
  by_cases "spec_field m b n t 0 = 8" { arith } { have n8 "~(spec_field m b n t 0 = 8)" { assumption }
  by_cases "spec_field m b n t 0 = 0" { arith } { have n0 "~(spec_field m b n t 0 = 0)" { assumption }
  by_cases "spec_field m b n t 0 = 1" { arith } { have n1 "~(spec_field m b n t 0 = 1)" { assumption }
  by_cases "spec_field m b n t 0 = 17" { arith } { have n17 "~(spec_field m b n t 0 = 17)" { assumption }
  by_cases "spec_field m b n t 0 = 2" { arith } { have n2 "~(spec_field m b n t 0 = 2)" { assumption }
  by_cases "spec_field m b n t 0 = 6" { arith } { have n6 "~(spec_field m b n t 0 = 6)" { assumption }
  by_cases "spec_field m b n t 0 = 7" { arith } { have n7 "~(spec_field m b n t 0 = 7)" { assumption }
  simp_at h1 [spec_covered_unfold, spec_forks_def, yes, n8, n0, n1, n17, n2, n6, n7]; cases h1; arith }}}}}}}
qed

theorem covered_none: !m b n t g. ~(spec_covered 0 m b n t g = 1)
proof intro; simp_at h1 [spec_covered_unfold] qed

theorem occurs_none: !m b n t g. ~(spec_occurs 0 m b n t g = 1)
proof intro; simp_at h1 [spec_occurs_unfold] qed

theorem range_tyfree: !t x. tyfree (range t) x ==> tyfree t x
proof
  apply hol_induct
  { intro; simp_at h1 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
  { intro; simp_at h1 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
  { intro; simp_at h1 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def]; unfold [tyfree_def]; right; assumption }
  { intro; simp_at h2 [range_def, tyfree_def] }
  { intro; simp_at h2 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
  { intro; simp_at h3 [range_def, tyfree_def] }
qed

theorem typeof_tyfree: !t x. tyfree (typeof t) x ==> tyfree t x
proof
  apply hol_induct
  { intro; simp_at h1 [typeof_def, tyfree_def] }
  { intro; simp_at h3 [typeof_def, tyfree_def] }
  { intro; simp_at h1 [typeof_def, tyfree_def] }
  { intro; simp_at h3 [typeof_def, tyfree_def] }
  { intro; simp_at h1 [typeof_def, tyfree_def] }
  { intro; simp_at h3 [typeof_def, tyfree_def] }
  { intro; simp_at h3 [typeof_def, tyfree_def] }
  { intro; simp_at h2 [typeof_def]; unfold [tyfree_def]; assumption }
  { intro; simp_at h2 [typeof_def]; unfold [tyfree_def]; assumption }
  { intro; simp_at h3 [typeof_def]; unfold [tyfree_def]; assumption }
  { intro; simp_at h3 [typeof_def]; unfold [tyfree_def]; left; apply h1; apply range_tyfree; assumption }
  { intro; simp_at h3 [typeof_def, tyfree_def]; unfold [tyfree_def]; cases h3 { left; assumption } { right; apply h2; assumption } }
qed

theorem occurs_tyfree: !k m b z c t g. typing ==> sane m b z c /\ g < c /\ nodes m b z t 0 = 0 /\ spec_occurs k m b z t g = 1 ==> tyfree (tree (nodes m b z) g) (nodes m b z t 1)
proof
  apply num_induct
  { intro; note no occurs_none "m" "b" "z" "t" "g"; absurd }
  intro
  have st "t = g \/ nodes m b z g 0 = 1 /\ spec_occurs n m b z t (nodes m b z g 2) = 1 \/ (nodes m b z g 0 = 17 \/ nodes m b z g 0 = 2 \/ nodes m b z g 0 = 6) /\ (spec_occurs n m b z t (nodes m b z g 1) = 1 \/ spec_occurs n m b z t (nodes m b z g 2) = 1) \/ nodes m b z g 0 = 7 /\ (spec_occurs n m b z t (nodes m b z g 3) = 1 \/ spec_occurs n m b z t (nodes m b z g 2) = 1) \/ (4 <= nodes m b z g 0 /\ nodes m b z g 0 <= 5) /\ spec_occurs n m b z t (nodes m b z g 3) = 1" { apply occurs_step; assumption }
  have f "spec_fine m b z g = 1" { apply sane_at "m" "b" "z" "c" >> assumption }
  have ty "3 <= nodes m b z g 0 /\ nodes m b z g 0 <= 7 ==> spec_occurs n m b z t (nodes m b z g 3) = 1 ==> tyfree (tree (nodes m b z) g) (nodes m b z t 1)"
  { intro; have lt "nodes m b z g 3 < g /\ nodes m b z (nodes m b z g 3) 0 <= 2" { apply term_type "m" "b" "z" "c"; conjs >> assumption }; cases lt
    apply typeof_tyfree; have e "typeof (tree (nodes m b z) g) = tree (nodes m b z) (nodes m b z g 3)" { unfold_at h2 [typing_def]; have a "sorted (tree (nodes m b z) g) 2 /\ below (tree (nodes m b z) g) (nodes m b z g 5) /\ typeof (tree (nodes m b z) g) = tree (nodes m b z) (nodes m b z g 3)" { apply h2 "m" "b" "z" "c"; conjs >> assumption }; cases a; assumption }
    rewrite [e]; apply h1 "m" "b" "z" "c" >> { assumption | arith } }
  cases st
  { have e "t = g" { assumption }
    have v "tree (nodes m b z) g = Tyvar (nodes m b z g 1)" { have k "nodes m b z t 0 = 0" { assumption }; unfold_at k [e]; apply open_tyvar "m" "b" "z" "c" >> assumption }
    rewrite [v, e, tyfree_def] }
  { have v "tree (nodes m b z) g = Tyapp (if nodes m b z g 3 = 0 then Prim (nodes m b z g 1) else tree (nodes m b z) (nodes m b z g 1)) (tree (nodes m b z) (nodes m b z g 2))" { apply open_tyapp "m" "b" "z" "c" >> assumption }
    have k "nodes m b z g 2 < g /\ (~(nodes m b z g 3 = 0) ==> nodes m b z g 1 < g)" { apply kids_tyapp >> assumption }
    cases k; rewrite [v]; unfold [tyfree_def]; apply h1 "m" "b" "z" "c" >> { assumption | arith } }
  { cases h7
    { have k "nodes m b z g 1 < g /\ nodes m b z g 2 < g" { apply kids_tcons >> assumption }; cases k
      have v "tree (nodes m b z) g = Tcons (tree (nodes m b z) (nodes m b z g 1)) (tree (nodes m b z) (nodes m b z g 2))" { apply open_tcons "m" "b" "z" "c" >> assumption }
      rewrite [v]; unfold [tyfree_def]; cases h8 { left; apply h1 "m" "b" "z" "c" >> { assumption | arith } } { right; apply h1 "m" "b" "z" "c" >> { assumption | arith } } }
    { have k "nodes m b z g 1 < g /\ nodes m b z g 2 < g" { apply kids_arrow >> assumption }; cases k
      have v "tree (nodes m b z) g = Arrow (tree (nodes m b z) (nodes m b z g 1)) (tree (nodes m b z) (nodes m b z g 2))" { apply open_arrow "m" "b" "z" "c" >> assumption }
      rewrite [v]; unfold [tyfree_def]; cases h8 { left; apply h1 "m" "b" "z" "c" >> { assumption | arith } } { right; apply h1 "m" "b" "z" "c" >> { assumption | arith } } }
    { have k "nodes m b z g 1 < g /\ nodes m b z g 2 < g" { apply kids_comb >> assumption }; cases k
      have v "tree (nodes m b z) g = Comb (tree (nodes m b z) (nodes m b z g 1)) (tree (nodes m b z) (nodes m b z g 2))" { apply open_comb "m" "b" "z" "c" >> assumption }
      rewrite [v]; unfold [tyfree_def]; cases h8 { left; apply h1 "m" "b" "z" "c" >> { assumption | arith } } { right; apply h1 "m" "b" "z" "c" >> { assumption | arith } } } }
  { have k "nodes m b z g 1 < g /\ nodes m b z g 2 < g" { apply kids_lam >> assumption }; cases k
    cases h8 { apply ty >> { assumption | arith } }
    have v "tree (nodes m b z) g = Lam (tree (nodes m b z) (nodes m b z g 1)) (tree (nodes m b z) (nodes m b z g 2))" { apply open_lam "m" "b" "z" "c" >> assumption }
    rewrite [v]; unfold [tyfree_def]; right; apply h1 "m" "b" "z" "c" >> { assumption | arith } }
  cases h7; apply ty >> { assumption | arith }
qed

theorem covered_tyfree: !k m b z c t g x. sane m b z c /\ g < c /\ t < c /\ spec_covered k m b z t g = 1 ==> tyfree (tree (nodes m b z) t) x ==> tyfree (tree (nodes m b z) g) x
proof
  apply num_induct
  { intro; note no covered_none "m" "b" "z" "t" "g"; absurd }
  { intro
    have f "spec_fine m b z t = 1" { apply sane_at "m" "b" "z" "c" >> assumption }
    have kd "(nodes m b z t 0) = 0 \/ (nodes m b z t 0) = 1 \/ (nodes m b z t 0) = 2 \/ (nodes m b z t 0) = 4 \/ (nodes m b z t 0) = 5 \/ (nodes m b z t 0) = 6 \/ (nodes m b z t 0) = 7 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { apply covered_kind "m" "b" "z" "t" "g" "n"; assumption }
    cases kd
    { have v "tree (nodes m b z) t = Tyvar (nodes m b z t 1)" { apply open_tyvar "m" "b" "z" "c" >> assumption }
      have o "spec_occurs (g + 1) m b z t g = 1" { apply covered_tyvar "m" "b" "z" "t" "g" "n" >> assumption }
      unfold_at h6 [v, tyfree_def]
      have w "tyfree (tree (nodes m b z) g) (nodes m b z t 1)" { apply occurs_tyfree "g + 1" "m" "b" "z" "c" "t" "g" >> { apply typed_node | { conjs >> assumption } } }
      have e "(nodes m b z t 1) = x" { assumption }
      unfold_at w [e]; assumption }
    { have k "(nodes m b z t 2) < t /\ (~((nodes m b z t 3) = 0) ==> (nodes m b z t 1) < t)" { apply kids_tyapp >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_tyapp "m" "b" "z" "t" "g" "n" >> assumption }
      have v "tree (nodes m b z) t = Tyapp (if (nodes m b z t 3) = 0 then Prim (nodes m b z t 1) else tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_tyapp "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" >> { assumption | arith } }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_arrow >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 1) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_arrow "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Arrow (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_arrow "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      cases h6 { apply h1 "m" "b" "z" "c" "(nodes m b z t 1)" >> { assumption | arith } } { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" >> { assumption | arith } } }
    { have k "(nodes m b z t 3) < t /\ (~((nodes m b z t 2) = 0) ==> (nodes m b z t 1) < t)" { apply kids_con >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 3) g = 1" { apply covered_con "m" "b" "z" "t" "g" "n" >> assumption }
      have v "tree (nodes m b z) t = Con (nodes m b z t 2) (if (nodes m b z t 2) = 0 then Prim (nodes m b z t 1) else tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 3))" { apply open_con "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      apply h1 "m" "b" "z" "c" "(nodes m b z t 3)" >> { assumption | arith } }
    { have k "(nodes m b z t 3) < t" { apply kids_bound >> assumption }
      have c "spec_covered n m b z (nodes m b z t 3) g = 1" { apply covered_bound "m" "b" "z" "t" "g" "n" >> assumption }
      have v "tree (nodes m b z) t = Bound (nodes m b z t 1) (tree (nodes m b z) (nodes m b z t 3))" { apply open_bound "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      apply h1 "m" "b" "z" "c" "(nodes m b z t 3)" >> { assumption | arith } }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_comb >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 1) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_comb "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Comb (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_comb "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      cases h6 { apply h1 "m" "b" "z" "c" "(nodes m b z t 1)" >> { assumption | arith } } { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" >> { assumption | arith } } }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_lam >> assumption }
      cases k
      have y "(nodes m b z t 3) < t /\ (nodes m b z (nodes m b z t 3) 0) <= 2" { apply term_type "m" "b" "z" "c" >> { assumption | arith } }
      cases y
      have c "spec_covered n m b z (nodes m b z t 3) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_lam "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Lam (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_lam "m" "b" "z" "c" >> assumption }
      have ty "sorted (tree (nodes m b z) t) 2 /\ typeof (tree (nodes m b z) t) = tree (nodes m b z) (nodes m b z t 3) /\ below (tree (nodes m b z) t) (nodes m b z t 5)" { note a term_typed "m" "b" "z" "c"; apply a >> { assumption | arith } }
      cases ty
      have q "typeof (tree (nodes m b z) t) = tree (nodes m b z) (nodes m b z t 3)" { assumption }
      unfold_at q [v, typeof_def]
      have p "tyfree (tree (nodes m b z) t) x" { assumption }
      unfold_at p [v, tyfree_def]
      cases h18
      { have r "tyfree (tree (nodes m b z) (nodes m b z t 3)) x" { have s "tyfree (Arrow (tree (nodes m b z) (nodes m b z t 1)) (typeof (tree (nodes m b z) (nodes m b z t 2)))) x" { unfold [tyfree_def]; left; assumption }; unfold_at s [h17]; assumption }
        apply h1 "m" "b" "z" "c" "(nodes m b z t 3)" >> { assumption | arith } }
      { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" >> { assumption | arith } } }
    { have v "tree (nodes m b z) t = Tnil" { apply open_nil "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]; absurd }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_tcons >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 1) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_tcons "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Tcons (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_tcons "m" "b" "z" "c" >> assumption }
      unfold_at h6 [v, tyfree_def]
      cases h6 { apply h1 "m" "b" "z" "c" "(nodes m b z t 1)" >> { assumption | arith } } { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" >> { assumption | arith } } }
  }
qed

theorem to_two: !k. k <= 2 ==> k = 0 \/ k = 1 \/ k = 2
proof intro; by_cases "k = 0" { left; assumption } { right; by_cases "k = 1" { left; assumption } { right; arith } } qed

theorem sort_closed: !m b z c t x. sane m b z c /\ t < c /\ ((nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17) ==> ~free (tree (nodes m b z) t) x
proof
  intro; have kd "((nodes m b z t 0) = 0 \/ (nodes m b z t 0) = 1 \/ (nodes m b z t 0) = 2) \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { cases h3 { left; apply to_two; assumption } { right; left; assumption } { right; right; assumption } }
  cases kd
  { have v "tree (nodes m b z) t = Tyvar (nodes m b z t 1)" { apply open_tyvar "m" "b" "z" "c" >> assumption }; unfold_at h4 [v, free_def]; absurd }
  { have v "tree (nodes m b z) t = Tyapp (if (nodes m b z t 3) = 0 then Prim (nodes m b z t 1) else tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_tyapp "m" "b" "z" "c" >> assumption }; unfold_at h4 [v, free_def]; absurd }
  { have v "tree (nodes m b z) t = Arrow (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_arrow "m" "b" "z" "c" >> assumption }; unfold_at h4 [v, free_def]; absurd }
  { have v "tree (nodes m b z) t = Tnil" { apply open_nil "m" "b" "z" "c" >> assumption }; unfold_at h4 [v, free_def]; absurd }
  { have v "tree (nodes m b z) t = Tcons (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_tcons "m" "b" "z" "c" >> assumption }; unfold_at h4 [v, free_def]; absurd }
qed

theorem covered_closed: !k m b z c t g x. sane m b z c /\ t < c /\ spec_covered k m b z t g = 1 ==> ~free (tree (nodes m b z) t) x
proof
  apply num_induct
  { intro; note no covered_none "m" "b" "z" "t" "g"; absurd }
  { intro
    have f "spec_fine m b z t = 1" { apply sane_at "m" "b" "z" "c" >> assumption }
    have kd "(nodes m b z t 0) = 0 \/ (nodes m b z t 0) = 1 \/ (nodes m b z t 0) = 2 \/ (nodes m b z t 0) = 4 \/ (nodes m b z t 0) = 5 \/ (nodes m b z t 0) = 6 \/ (nodes m b z t 0) = 7 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { apply covered_kind "m" "b" "z" "t" "g" "n"; assumption }
    by_cases "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17"
    { note q sort_closed "m" "b" "z" "c" "t" "x"; have r "~free (tree (nodes m b z) t) x" { apply q >> assumption }; absurd }
    cases kd
    { have y "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { left; arith }; absurd } { have y "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { left; arith }; absurd } { have y "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { left; arith }; absurd }
    { have v "tree (nodes m b z) t = Con (nodes m b z t 2) (if (nodes m b z t 2) = 0 then Prim (nodes m b z t 1) else tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 3))" { apply open_con "m" "b" "z" "c" >> assumption }; unfold_at h5 [v, free_def]; absurd }
    { have v "tree (nodes m b z) t = Bound (nodes m b z t 1) (tree (nodes m b z) (nodes m b z t 3))" { apply open_bound "m" "b" "z" "c" >> assumption }; unfold_at h5 [v, free_def]; absurd }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_comb >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 1) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_comb "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Comb (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_comb "m" "b" "z" "c" >> assumption }
      unfold_at h5 [v, free_def]
      cases h5
      { have r "~free (tree (nodes m b z) (nodes m b z t 1)) x" { apply h1 "m" "b" "z" "c" "(nodes m b z t 1)" "g" >> { assumption | arith } }; absurd }
      { have r "~free (tree (nodes m b z) (nodes m b z t 2)) x" { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" "g" >> { assumption | arith } }; absurd } }
    { have k "(nodes m b z t 1) < t /\ (nodes m b z t 2) < t" { apply kids_lam >> assumption }
      cases k
      have c "spec_covered n m b z (nodes m b z t 3) g = 1 /\ spec_covered n m b z (nodes m b z t 2) g = 1" { apply covered_lam "m" "b" "z" "t" "g" "n" >> assumption }
      cases c
      have v "tree (nodes m b z) t = Lam (tree (nodes m b z) (nodes m b z t 1)) (tree (nodes m b z) (nodes m b z t 2))" { apply open_lam "m" "b" "z" "c" >> assumption }
      unfold_at h5 [v, free_def]
      have r "~free (tree (nodes m b z) (nodes m b z t 2)) x" { apply h1 "m" "b" "z" "c" "(nodes m b z t 2)" "g" >> { assumption | arith } }; absurd }
    { have y "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { right; left; arith }; absurd } { have y "(nodes m b z t 0) <= 2 \/ (nodes m b z t 0) = 8 \/ (nodes m b z t 0) = 17" { right; right; arith }; absurd } }
qed
