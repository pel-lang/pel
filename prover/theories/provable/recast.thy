theorem recast_0: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 0 ==> r = spec_image (e + 1) m b n e t
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; conjs >> assumption
qed

theorem recast_1: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 1 ==> nodes m b n r 0 = 1 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 3 = nodes m b n t 3 /\ spec_recast k m b n e (nodes m b n t 2) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_2: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 2 ==> nodes m b n r 0 = 2 /\ spec_recast k m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast k m b n e (nodes m b n t 2) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_3: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 3 ==> nodes m b n r 0 = 3 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast k m b n e (nodes m b n t 3) (nodes m b n r 3) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_4: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 4 ==> nodes m b n r 0 = 4 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast k m b n e (nodes m b n t 3) (nodes m b n r 3) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_5: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 5 ==> nodes m b n r 0 = 5 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast k m b n e (nodes m b n t 3) (nodes m b n r 3) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_6: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 6 ==> nodes m b n r 0 = 6 /\ spec_recast k m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast k m b n e (nodes m b n t 2) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_7: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 7 ==> nodes m b n r 0 = 7 /\ spec_recast k m b n e (nodes m b n t 3) (nodes m b n r 3) = 1 /\ spec_recast k m b n e (nodes m b n t 2) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_8: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 8 ==> r = t
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; conjs >> assumption
qed

theorem recast_17: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 /\ nodes m b n t 0 = 17 ==> nodes m b n r 0 = 17 /\ spec_recast k m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast k m b n e (nodes m b n t 2) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h4]
  simp_at h1 [h2, yes, spec_forks_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem recast_other: !k m b n e t r. spec_recast (SUC k) m b n e t r = 1 ==> nodes m b n t 0 <= 8 \/ nodes m b n t 0 = 17
proof
  intro; have next "SUC k = k + 1" { arith }; note both spec_recast_unfold; cases both; unfold_at h1 [next, h3]
  cases "nodes m b n t 0 <= 8" { left; assumption } { cases "nodes m b n t 0 = 17" { right; assumption }
    { have far "~(nodes m b n t 0 <= 8)" { assumption }; have seven "~(nodes m b n t 0 = 17)" { assumption }; unfold_at far [nodes_def]; unfold_at seven [nodes_def]
      have a0 "~(spec_field m b n t 0 = 0)" { arith }; have a1 "~(spec_field m b n t 0 = 1)" { arith }; have a2 "~(spec_field m b n t 0 = 2)" { arith }
      have a6 "~(spec_field m b n t 0 = 6)" { arith }; have a7 "~(spec_field m b n t 0 = 7)" { arith }; have a8 "~(spec_field m b n t 0 = 8)" { arith }; have a5 "~(spec_field m b n t 0 <= 5)" { arith }; have a17 "~(spec_field m b n t 0 = 17)" { assumption }
      simp_at h1 [a0, a1, a2, a5, a6, a7, a8, a17, yes, spec_forks_def] } }
qed

theorem recast_tree: !m b n c e k t r. sane m b n c /\ t < c /\ r < c /\ spec_recast k m b n e (t) (r) = 1 ==> tree (nodes m b n) (r) = retype (tree (nodes m b n) (t)) (shift m b n c e)
proof
  intro
  have all "!k t r. t < c /\ r < c /\ spec_recast k m b n e (t) (r) = 1 ==> tree (nodes m b n) (r) = retype (tree (nodes m b n) (t)) (shift m b n c e)"
    { clear h2; clear h3; clear h4; apply num_induct
      { intro; note u spec_recast_unfold; cases u; unfold_at h4 [h5]; arith }
      { intro
        have ft "spec_fine m b n (t) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }; have fr "spec_fine m b n (r) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
        have some "nodes m b n t 0 <= 8 \/ nodes m b n t 0 = 17" { apply recast_other "n'" "m" "b" "n" "e" "t" "r"; assumption }
        cases "nodes m b n t 0 = 0"
        { have kt "nodes m b n t 0 = 0" { assumption }
          have w "r = spec_image (e + 1) m b n e t" { apply recast_0 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          have a "(shift m b n c e) (tree (nodes m b n) (t)) = tree (nodes m b n) (spec_image (e + 1) m b n e t)" { apply shift_at >> { assumption | { left; assumption } } }
          have ot "tree (nodes m b n) (t) = Tyvar (nodes m b n t 1)" { apply open_tyvar "m" "b" "n" "c" >> assumption }
          unfold_at a [ot]; rewrite [w, ot]; unfold [retype_def]; rewrite [h7] } {
        cases "nodes m b n t 0 = 8"
        { have kt "nodes m b n t 0 = 8" { assumption }
          have w "r = t" { apply recast_8 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          have ot "tree (nodes m b n) (t) = Tnil" { apply open_nil "m" "b" "n" "c" >> assumption }
          rewrite [w, ot]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 1"
        { have kt "nodes m b n t 0 = 1" { assumption }
          have w "nodes m b n r 0 = 1 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 3 = nodes m b n t 3 /\ spec_recast n' m b n e (nodes m b n t 2) (nodes m b n r 2) = 1" { apply recast_1 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_tyapp "m" "b" "n" "t"; cases q; note q parts_tyapp "m" "b" "n" "r"; cases q
          have l2 "nodes m b n t 2 < c" { arith }; have m2 "nodes m b n r 2 < c" { arith }; have i2 "tree (nodes m b n) (nodes m b n r 2) = retype (tree (nodes m b n) (nodes m b n t 2)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Tyapp (if nodes m b n t 3 = 0 then Prim (nodes m b n t 1) else tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Tyapp (if nodes m b n r 3 = 0 then Prim (nodes m b n r 1) else tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n r 1 = nodes m b n t 1" { assumption }; have e3 "nodes m b n r 3 = nodes m b n t 3" { assumption }; 
          rewrite [or, ot, e1, e3, i2]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 2"
        { have kt "nodes m b n t 0 = 2" { assumption }
          have w "nodes m b n r 0 = 2 /\ spec_recast n' m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast n' m b n e (nodes m b n t 2) (nodes m b n r 2) = 1" { apply recast_2 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_arrow "m" "b" "n" "t"; cases q; note q parts_arrow "m" "b" "n" "r"; cases q
          have l1 "nodes m b n t 1 < c" { arith }; have m1 "nodes m b n r 1 < c" { arith }; have i1 "tree (nodes m b n) (nodes m b n r 1) = retype (tree (nodes m b n) (nodes m b n t 1)) (shift m b n c e)" { apply h2 >> assumption }; have l2 "nodes m b n t 2 < c" { arith }; have m2 "nodes m b n r 2 < c" { arith }; have i2 "tree (nodes m b n) (nodes m b n r 2) = retype (tree (nodes m b n) (nodes m b n t 2)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Arrow (tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Arrow (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          
          rewrite [or, ot, i1, i2]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 6"
        { have kt "nodes m b n t 0 = 6" { assumption }
          have w "nodes m b n r 0 = 6 /\ spec_recast n' m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast n' m b n e (nodes m b n t 2) (nodes m b n r 2) = 1" { apply recast_6 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_comb "m" "b" "n" "t"; cases q; note q parts_comb "m" "b" "n" "r"; cases q
          have l1 "nodes m b n t 1 < c" { arith }; have m1 "nodes m b n r 1 < c" { arith }; have i1 "tree (nodes m b n) (nodes m b n r 1) = retype (tree (nodes m b n) (nodes m b n t 1)) (shift m b n c e)" { apply h2 >> assumption }; have l2 "nodes m b n t 2 < c" { arith }; have m2 "nodes m b n r 2 < c" { arith }; have i2 "tree (nodes m b n) (nodes m b n r 2) = retype (tree (nodes m b n) (nodes m b n t 2)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Comb (tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Comb (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
          
          rewrite [or, ot, i1, i2]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 17"
        { have kt "nodes m b n t 0 = 17" { assumption }
          have w "nodes m b n r 0 = 17 /\ spec_recast n' m b n e (nodes m b n t 1) (nodes m b n r 1) = 1 /\ spec_recast n' m b n e (nodes m b n t 2) (nodes m b n r 2) = 1" { apply recast_17 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_tcons "m" "b" "n" "t"; cases q; note q parts_tcons "m" "b" "n" "r"; cases q
          have l1 "nodes m b n t 1 < c" { arith }; have m1 "nodes m b n r 1 < c" { arith }; have i1 "tree (nodes m b n) (nodes m b n r 1) = retype (tree (nodes m b n) (nodes m b n t 1)) (shift m b n c e)" { apply h2 >> assumption }; have l2 "nodes m b n t 2 < c" { arith }; have m2 "nodes m b n r 2 < c" { arith }; have i2 "tree (nodes m b n) (nodes m b n r 2) = retype (tree (nodes m b n) (nodes m b n t 2)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Tcons (tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 2))" { apply open_tcons "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Tcons (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 2))" { apply open_tcons "m" "b" "n" "c" >> assumption }
          
          rewrite [or, ot, i1, i2]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 3"
        { have kt "nodes m b n t 0 = 3" { assumption }
          have w "nodes m b n r 0 = 3 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast n' m b n e (nodes m b n t 3) (nodes m b n r 3) = 1" { apply recast_3 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_free "m" "b" "n" "t"; cases q; note q parts_free "m" "b" "n" "r"; cases q
          have l3 "nodes m b n t 3 < c" { arith }; have m3 "nodes m b n r 3 < c" { arith }; have i3 "tree (nodes m b n) (nodes m b n r 3) = retype (tree (nodes m b n) (nodes m b n t 3)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Free (nodes m b n t 1) (tree (nodes m b n) (nodes m b n t 3))" { apply open_free "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Free (nodes m b n r 1) (tree (nodes m b n) (nodes m b n r 3))" { apply open_free "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n r 1 = nodes m b n t 1" { assumption }; 
          rewrite [or, ot, e1, i3]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 4"
        { have kt "nodes m b n t 0 = 4" { assumption }
          have w "nodes m b n r 0 = 4 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast n' m b n e (nodes m b n t 3) (nodes m b n r 3) = 1" { apply recast_4 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_con "m" "b" "n" "t"; cases q; note q parts_con "m" "b" "n" "r"; cases q
          have l3 "nodes m b n t 3 < c" { arith }; have m3 "nodes m b n r 3 < c" { arith }; have i3 "tree (nodes m b n) (nodes m b n r 3) = retype (tree (nodes m b n) (nodes m b n t 3)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Con (nodes m b n t 2) (if nodes m b n t 2 = 0 then Prim (nodes m b n t 1) else tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 3))" { apply open_con "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Con (nodes m b n r 2) (if nodes m b n r 2 = 0 then Prim (nodes m b n r 1) else tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 3))" { apply open_con "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n r 1 = nodes m b n t 1" { assumption }; have e2 "nodes m b n r 2 = nodes m b n t 2" { assumption }; 
          rewrite [or, ot, e1, e2, i3]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 5"
        { have kt "nodes m b n t 0 = 5" { assumption }
          have w "nodes m b n r 0 = 5 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 2 = nodes m b n t 2 /\ spec_recast n' m b n e (nodes m b n t 3) (nodes m b n r 3) = 1" { apply recast_5 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_bound "m" "b" "n" "t"; cases q; note q parts_bound "m" "b" "n" "r"; cases q
          have l3 "nodes m b n t 3 < c" { arith }; have m3 "nodes m b n r 3 < c" { arith }; have i3 "tree (nodes m b n) (nodes m b n r 3) = retype (tree (nodes m b n) (nodes m b n t 3)) (shift m b n c e)" { apply h2 >> assumption }
          have ot "tree (nodes m b n) (t) = Bound (nodes m b n t 1) (tree (nodes m b n) (nodes m b n t 3))" { apply open_bound "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Bound (nodes m b n r 1) (tree (nodes m b n) (nodes m b n r 3))" { apply open_bound "m" "b" "n" "c" >> assumption }
          have e1 "nodes m b n r 1 = nodes m b n t 1" { assumption }; 
          rewrite [or, ot, e1, i3]; unfold [retype_def]; simp } {
        cases "nodes m b n t 0 = 7"
        { have kt "nodes m b n t 0 = 7" { assumption }
          have w "nodes m b n r 0 = 7 /\ spec_recast n' m b n e (nodes m b n t 3) (nodes m b n r 3) = 1 /\ spec_recast n' m b n e (nodes m b n t 2) (nodes m b n r 2) = 1" { apply recast_7 "n'" "m" "b" "n" "e" "t" "r" >> { assumption | split >> assumption } }
          cases w; note q parts_lam "m" "b" "n" "t"; cases q; note q parts_lam "m" "b" "n" "r"; cases q
          have l3 "nodes m b n t 3 < c" { arith }; have m3 "nodes m b n r 3 < c" { arith }; have i3 "tree (nodes m b n) (nodes m b n r 3) = retype (tree (nodes m b n) (nodes m b n t 3)) (shift m b n c e)" { apply h2 >> assumption }
          have l2 "nodes m b n t 2 < c" { arith }; have m2 "nodes m b n r 2 < c" { arith }; have i2 "tree (nodes m b n) (nodes m b n r 2) = retype (tree (nodes m b n) (nodes m b n t 2)) (shift m b n c e)" { apply h2 >> assumption }
          have f3 "spec_fine m b n (nodes m b n t 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }; have g3 "spec_fine m b n (nodes m b n r 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
          have a3 "tree (nodes m b n) (nodes m b n t 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n t 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n t 3) 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have b3 "tree (nodes m b n) (nodes m b n r 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n r 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n r 3) 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
          have s1 "nodes m b n (nodes m b n t 3) 1 = nodes m b n t 1" { assumption }; have s2 "nodes m b n (nodes m b n r 3) 1 = nodes m b n r 1" { assumption }
          have j3 "Arrow (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n (nodes m b n r 3) 2)) = Arrow (retype (tree (nodes m b n) (nodes m b n t 1)) (shift m b n c e)) (retype (tree (nodes m b n) (nodes m b n (nodes m b n t 3) 2)) (shift m b n c e))"
            { have x1 "tree (nodes m b n) (nodes m b n r 3) = Arrow (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n (nodes m b n r 3) 2))" { rewrite [b3, s2] }
              have x2 "tree (nodes m b n) (nodes m b n t 3) = Arrow (tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n (nodes m b n t 3) 2))" { rewrite [a3, s1] }
              unfold_at i3 [x1, x2, retype_def]; assumption }
          have i1 "tree (nodes m b n) (nodes m b n r 1) = retype (tree (nodes m b n) (nodes m b n t 1)) (shift m b n c e)" { simp_at j3; assumption }
          have ot "tree (nodes m b n) (t) = Lam (tree (nodes m b n) (nodes m b n t 1)) (tree (nodes m b n) (nodes m b n t 2))" { apply open_lam "m" "b" "n" "c" >> assumption }
          have or "tree (nodes m b n) (r) = Lam (tree (nodes m b n) (nodes m b n r 1)) (tree (nodes m b n) (nodes m b n r 2))" { apply open_lam "m" "b" "n" "c" >> assumption }
          rewrite [or, ot, i1, i2]; unfold [retype_def]; simp } {
        cases some >> arith } } } } } } } } } } } }
  apply all "k" >> assumption
qed
