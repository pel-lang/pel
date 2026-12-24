theorem built_comb: !k m b n md p t d r. spec_built (SUC k) m b n md p t d r = 1 /\ nodes m b n t 0 = 6 ==>
  nodes m b n r 0 = 6 /\ nodes m b n r 3 = nodes m b n t 3 /\
  spec_built k m b n md p (nodes m b n t 1) d (nodes m b n r 1) = 1 /\ spec_built k m b n md p (nodes m b n t 2) d (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_built_unfold; cases both; unfold_at h1 [next, h4]; simp_at h1 [h2, yes]
  unfold [nodes_def]; conjs >> assumption
qed

theorem built_lam: !k m b n md p t d r. spec_built (SUC k) m b n md p t d r = 1 /\ nodes m b n t 0 = 7 ==>
  nodes m b n r 0 = 7 /\ nodes m b n r 1 = nodes m b n t 1 /\ nodes m b n r 3 = nodes m b n t 3 /\
  spec_built k m b n md p (nodes m b n t 2) (d + 1) (nodes m b n r 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_built_unfold; cases both; unfold_at h1 [next, h4]; simp_at h1 [h2, yes]
  unfold [nodes_def]; conjs >> assumption
qed

theorem built_leaf: !k m b n md p t d r. spec_built (SUC k) m b n md p t d r = 1 /\ ~(nodes m b n t 0 = 6) /\ ~(nodes m b n t 0 = 7) ==>
  spec_leaf m b n md p t d r = 1
proof
  intro; unfold_at h2 [nodes_def]; unfold_at h3 [nodes_def]; have next "SUC k = k + 1" { arith }; note both spec_built_unfold; cases both; unfold_at h1 [next, h5]; simp_at h1 [h2, h3, yes]
  assumption
qed

theorem built_none: !m b n md p t d r. ~(spec_built 0 m b n md p t d r = 1)
proof intro; note both spec_built_unfold; cases both; unfold_at h1 [h2]; arith qed

theorem leaf_bind: !m b n p t d r. spec_leaf m b n 0 p t d r = 1 ==>
  t = p /\ nodes m b n r 0 = 5 /\ nodes m b n r 1 = d /\ nodes m b n r 3 = nodes m b n t 3 \/ ~(t = p) /\ r = t
proof
  intro; simp_at h1 [spec_leaf_def, yes, spec_node_def]; unfold [nodes_def]
  cases h1 { left; { conjs >> assumption } } { right; { conjs >> assumption } }
qed

theorem leaf_fill: !m b n p t d r. spec_leaf m b n 1 p t d r = 1 ==>
  nodes m b n t 0 = 5 /\ nodes m b n t 1 = d /\ r = p /\ nodes m b n t 3 = nodes m b n p 3 \/ ~(nodes m b n t 0 = 5 /\ nodes m b n t 1 = d) /\ r = t
proof
  intro; simp_at h1 [spec_leaf_def, yes]; unfold [nodes_def]
  cases "spec_field m b n t 0 = 5"
  { have a "spec_field m b n t 0 = 5" { assumption }; simp_at h1 [a]; cases h1
    { left; { conjs >> assumption } } { right; split { intro; absurd } { assumption } } }
  { have a "~(spec_field m b n t 0 = 5)" { assumption }; simp_at h1 [a]; right; split { intro; absurd } { assumption } }
qed

theorem leaf_bounds: !m b n p t d r. spec_leaf m b n 2 p t d r = 1 ==>
  nodes m b n t 0 = 5 /\ nodes m b n t 1 = d ==> nodes m b n t 3 = p
proof
  intro; simp_at h1 [spec_leaf_def, yes]; unfold [nodes_def]; unfold_at h2 [nodes_def]; unfold_at h3 [nodes_def]; simp_at h1 [h2, h3]; assumption
qed

theorem leaf_inst: !m b n p t d r. spec_leaf m b n 3 p t d r = 1 ==>
  nodes m b n t 0 = 3 /\ r = spec_image (p + 1) m b n p t \/ ~(nodes m b n t 0 = 3) /\ r = t
proof
  intro; simp_at h1 [spec_leaf_def, yes]; unfold [nodes_def]; assumption
qed

theorem built_bounds: !m b n c p k t d r. sane m b n c /\ t < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 2 p t d r = 1 ==> bounds (tree (nodes m b n) (t)) d (tree (nodes m b n) (p))
proof
  intro
  have all "!k t d r. t < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 2 p t d r = 1 ==> bounds (tree (nodes m b n) (t)) d (tree (nodes m b n) (p))"
    { apply num_induct
      { intro; have no "~(spec_built 0 m b n 2 p t' d' r' = 1)" { apply built_none }; absurd }
      { intro
        have go "spec_built (SUC n') m b n 2 p t' d' r' = 1" { assumption }
        have ft "spec_fine m b n t' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n t' 0 = 6"
        { note q parts_comb "m" "b" "n" "t'"
          have s "nodes m b n r' 0 = 6 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 2 p (nodes m b n t' 1) d' (nodes m b n r' 1) = 1 /\ spec_built n' m b n 2 p (nodes m b n t' 2) d' (nodes m b n r' 2) = 1" { apply built_comb >> assumption }
          have t1 "nodes m b n t' 1 < c" { cases q; arith }
          have t2 "nodes m b n t' 2 < c" { cases q; arith }
          cases q; cases s
          have ot "tree (nodes m b n) (t') = Comb (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }; rewrite [ot]; unfold [bounds_def]; split
          { apply h6 "nodes m b n t' 1" "d'" "nodes m b n r' 1" >> assumption } { apply h6 "nodes m b n t' 2" "d'" "nodes m b n r' 2" >> assumption } }
        { cases "nodes m b n t' 0 = 7"
          { note q parts_lam "m" "b" "n" "t'"
            have s "nodes m b n r' 0 = 7 /\ nodes m b n r' 1 = nodes m b n t' 1 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 2 p (nodes m b n t' 2) (d' + 1) (nodes m b n r' 2) = 1" { apply built_lam >> assumption }
            have t2 "nodes m b n t' 2 < c" { cases q; arith }
            cases q; cases s
            have ot "tree (nodes m b n) (t') = Lam (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }; rewrite [ot]; unfold [bounds_def]; apply h6 "nodes m b n t' 2" "d' + 1" "nodes m b n r' 2" >> assumption }
          { have l "spec_leaf m b n 2 p t' d' r' = 1" { apply built_leaf "n'" >> { assumption | { split >> assumption } | { conjs >> assumption } } }
            cases "nodes m b n t' 0 = 3"
            { have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              rewrite [ot]; unfold [bounds_def]; simp }
            { cases "nodes m b n t' 0 = 5"
              { have ot "tree (nodes m b n) (t') = Bound (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [bounds_def]; intro
                have e "nodes m b n t' 3 = p" { apply leaf_bounds "m" "b" "n" "p" "t'" "d'" "r'" >> assumption }; rewrite [e] }
              { have k4 "nodes m b n t' 0 = 4" { arith }; have ot "tree (nodes m b n) (t') = Con (nodes m b n t' 2) (if nodes m b n t' 2 = 0 then Prim (nodes m b n t' 1) else tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_con "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [bounds_def]; simp } } } } } }
  apply all "k" "t" "d" "r" >> assumption
qed

theorem built_bind: !m b n c p k t d r. sane m b n c /\ p < c /\ nodes m b n p 0 = 3 /\ t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 0 p t d r = 1 ==> tree (nodes m b n) (r) = bind (tree (nodes m b n) (t)) (tree (nodes m b n) (p)) (d)
proof
  intro
  have all "!k t d r. t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 0 p t d r = 1 ==> tree (nodes m b n) (r) = bind (tree (nodes m b n) (t)) (tree (nodes m b n) (p)) (d)"
    { apply num_induct
      { intro; have no "~(spec_built 0 m b n 0 p t' d' r' = 1)" { apply built_none }; absurd }
      { intro
        have go "spec_built (SUC n') m b n 0 p t' d' r' = 1" { assumption }
        have ft "spec_fine m b n t' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        have fr "spec_fine m b n r' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n t' 0 = 6"
        { note q parts_comb "m" "b" "n" "t'"
          have s "nodes m b n r' 0 = 6 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 0 p (nodes m b n t' 1) d' (nodes m b n r' 1) = 1 /\ spec_built n' m b n 0 p (nodes m b n t' 2) d' (nodes m b n r' 2) = 1" { apply built_comb >> assumption }
          have t1 "nodes m b n t' 1 < c" { cases q; arith }
          have t2 "nodes m b n t' 2 < c" { cases q; arith }
          cases q; cases s
          have ot "tree (nodes m b n) (t') = Comb (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have or "tree (nodes m b n) (r') = Comb (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have r1 "nodes m b n r' 1 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have r2 "nodes m b n r' 2 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have e1 "tree (nodes m b n) (nodes m b n r' 1) = bind (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (p)) (d')" { apply h9 "nodes m b n t' 1" "d'" "nodes m b n r' 1" >> assumption }
          have e2 "tree (nodes m b n) (nodes m b n r' 2) = bind (tree (nodes m b n) (nodes m b n t' 2)) (tree (nodes m b n) (p)) (d')" { apply h9 "nodes m b n t' 2" "d'" "nodes m b n r' 2" >> assumption }
          rewrite [ot, or, e1, e2]; unfold [bind_def]; simp }
        { cases "nodes m b n t' 0 = 7"
          { note q parts_lam "m" "b" "n" "t'"
            have s "nodes m b n r' 0 = 7 /\ nodes m b n r' 1 = nodes m b n t' 1 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 0 p (nodes m b n t' 2) (d' + 1) (nodes m b n r' 2) = 1" { apply built_lam >> assumption }
            have t2 "nodes m b n t' 2 < c" { cases q; arith }
            cases q; cases s
            have ot "tree (nodes m b n) (t') = Lam (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have or "tree (nodes m b n) (r') = Lam (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have r2 "nodes m b n r' 2 < c" { note w parts_lam "m" "b" "n" "r'"; cases w; arith }
            have e1 "nodes m b n r' 1 = nodes m b n t' 1" { assumption }
            have e2 "tree (nodes m b n) (nodes m b n r' 2) = bind (tree (nodes m b n) (nodes m b n t' 2)) (tree (nodes m b n) (p)) (d' + 1)" { apply h9 "nodes m b n t' 2" "d' + 1" "nodes m b n r' 2" >> assumption }
            rewrite [ot, or, e1, e2]; unfold [bind_def]; simp }
          { have l "spec_leaf m b n 0 p t' d' r' = 1" { apply built_leaf "n'" >> { assumption | { split >> assumption } | { conjs >> assumption } } }
            have b "t' = p /\ nodes m b n r' 0 = 5 /\ nodes m b n r' 1 = d' /\ nodes m b n r' 3 = nodes m b n t' 3 \/ ~(t' = p) /\ r' = t'" { apply leaf_bind "m" "b" "n" >> assumption }
            cases b
            { have e "t' = p" { assumption }; have k "nodes m b n t' 0 = 3" { rewrite [e]; assumption }
              have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              have or "tree (nodes m b n) (r') = Bound (nodes m b n r' 1) (tree (nodes m b n) (nodes m b n r' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
              have e1 "nodes m b n r' 1 = d'" { assumption }; have e3 "nodes m b n r' 3 = nodes m b n t' 3" { assumption }
              have back "tree (nodes m b n) (p) = tree (nodes m b n) (t')" { rewrite [e] }
              rewrite [back, or, e1, e3, ot]; unfold [bind_def]; simp }
            { have e "r' = t'" { assumption }; rewrite [e]
            cases "nodes m b n t' 0 = 3"
            { have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              have ne "~(tree (nodes m b n) (t') = tree (nodes m b n) (p))"
                { intro; have z "t' = p" { apply inject "m" "b" "n" "c" >> { assumption | { unfold [real_def]; left; arith } } }; absurd }
              unfold_at ne [ot]; rewrite [ot]; unfold [bind_def]; simp [h20] }
            { cases "nodes m b n t' 0 = 5"
              { have ot "tree (nodes m b n) (t') = Bound (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [bind_def]; simp }
              { have k4 "nodes m b n t' 0 = 4" { arith }; have ot "tree (nodes m b n) (t') = Con (nodes m b n t' 2) (if nodes m b n t' 2 = 0 then Prim (nodes m b n t' 1) else tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_con "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [bind_def]; simp } } } } } } }
  apply all "k" "t" "d" "r" >> assumption
qed

theorem built_fill: !m b n c p k t d r. sane m b n c /\ t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 1 p t d r = 1 ==> tree (nodes m b n) (r) = fill (tree (nodes m b n) (t)) (tree (nodes m b n) (p)) (d)
proof
  intro
  have all "!k t d r. t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 1 p t d r = 1 ==> tree (nodes m b n) (r) = fill (tree (nodes m b n) (t)) (tree (nodes m b n) (p)) (d)"
    { apply num_induct
      { intro; have no "~(spec_built 0 m b n 1 p t' d' r' = 1)" { apply built_none }; absurd }
      { intro
        have go "spec_built (SUC n') m b n 1 p t' d' r' = 1" { assumption }
        have ft "spec_fine m b n t' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        have fr "spec_fine m b n r' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n t' 0 = 6"
        { note q parts_comb "m" "b" "n" "t'"
          have s "nodes m b n r' 0 = 6 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 1 p (nodes m b n t' 1) d' (nodes m b n r' 1) = 1 /\ spec_built n' m b n 1 p (nodes m b n t' 2) d' (nodes m b n r' 2) = 1" { apply built_comb >> assumption }
          have t1 "nodes m b n t' 1 < c" { cases q; arith }
          have t2 "nodes m b n t' 2 < c" { cases q; arith }
          cases q; cases s
          have ot "tree (nodes m b n) (t') = Comb (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have or "tree (nodes m b n) (r') = Comb (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have r1 "nodes m b n r' 1 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have r2 "nodes m b n r' 2 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have e1 "tree (nodes m b n) (nodes m b n r' 1) = fill (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (p)) (d')" { apply h7 "nodes m b n t' 1" "d'" "nodes m b n r' 1" >> assumption }
          have e2 "tree (nodes m b n) (nodes m b n r' 2) = fill (tree (nodes m b n) (nodes m b n t' 2)) (tree (nodes m b n) (p)) (d')" { apply h7 "nodes m b n t' 2" "d'" "nodes m b n r' 2" >> assumption }
          rewrite [ot, or, e1, e2]; unfold [fill_def]; simp }
        { cases "nodes m b n t' 0 = 7"
          { note q parts_lam "m" "b" "n" "t'"
            have s "nodes m b n r' 0 = 7 /\ nodes m b n r' 1 = nodes m b n t' 1 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 1 p (nodes m b n t' 2) (d' + 1) (nodes m b n r' 2) = 1" { apply built_lam >> assumption }
            have t2 "nodes m b n t' 2 < c" { cases q; arith }
            cases q; cases s
            have ot "tree (nodes m b n) (t') = Lam (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have or "tree (nodes m b n) (r') = Lam (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have r2 "nodes m b n r' 2 < c" { note w parts_lam "m" "b" "n" "r'"; cases w; arith }
            have e1 "nodes m b n r' 1 = nodes m b n t' 1" { assumption }
            have e2 "tree (nodes m b n) (nodes m b n r' 2) = fill (tree (nodes m b n) (nodes m b n t' 2)) (tree (nodes m b n) (p)) (d' + 1)" { apply h7 "nodes m b n t' 2" "d' + 1" "nodes m b n r' 2" >> assumption }
            rewrite [ot, or, e1, e2]; unfold [fill_def]; simp }
          { have l "spec_leaf m b n 1 p t' d' r' = 1" { apply built_leaf "n'" >> { assumption | { split >> assumption } | { conjs >> assumption } } }
            have b "nodes m b n t' 0 = 5 /\ nodes m b n t' 1 = d' /\ r' = p /\ nodes m b n t' 3 = nodes m b n p 3 \/ ~(nodes m b n t' 0 = 5 /\ nodes m b n t' 1 = d') /\ r' = t'" { apply leaf_fill "m" "b" "n" >> assumption }
            cases b
            { have k "nodes m b n t' 0 = 5" { assumption }
              have ot "tree (nodes m b n) (t') = Bound (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
              have e1 "nodes m b n t' 1 = d'" { assumption }; have e "r' = p" { assumption }
              rewrite [e, ot, e1]; unfold [fill_def]; simp }
            { have e "r' = t'" { assumption }; rewrite [e]
            cases "nodes m b n t' 0 = 3"
            { have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              rewrite [ot]; unfold [fill_def]; simp }
            { cases "nodes m b n t' 0 = 5"
              { have ot "tree (nodes m b n) (t') = Bound (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
                have ne "~(nodes m b n t' 1 = d')" { intro; have z "nodes m b n t' 0 = 5 /\ nodes m b n t' 1 = d'" { split >> assumption }; absurd }
                rewrite [ot]; unfold [fill_def]; simp [ne] }
              { have k4 "nodes m b n t' 0 = 4" { arith }; have ot "tree (nodes m b n) (t') = Con (nodes m b n t' 2) (if nodes m b n t' 2 = 0 then Prim (nodes m b n t' 1) else tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_con "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [fill_def]; simp } } } } } } }
  apply all "k" "t" "d" "r" >> assumption
qed

theorem built_inst: !m b n c p k t d r (s:hol -> hol). sane m b n c /\ (!x. x < c /\ nodes m b n x 0 = 3 ==> tree (nodes m b n) (spec_image (p + 1) m b n p x) = s (tree (nodes m b n) (x))) /\ t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 3 p t d r = 1 ==> tree (nodes m b n) (r) = inst (tree (nodes m b n) (t)) s
proof
  intro
  have all "!k t d r. t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_built k m b n 3 p t d r = 1 ==> tree (nodes m b n) (r) = inst (tree (nodes m b n) (t)) s"
    { apply num_induct
      { intro; have no "~(spec_built 0 m b n 3 p t' d' r' = 1)" { apply built_none }; absurd }
      { intro
        have go "spec_built (SUC n') m b n 3 p t' d' r' = 1" { assumption }
        have ft "spec_fine m b n t' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        have fr "spec_fine m b n r' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        cases "nodes m b n t' 0 = 6"
        { note q parts_comb "m" "b" "n" "t'"
          have s "nodes m b n r' 0 = 6 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 3 p (nodes m b n t' 1) d' (nodes m b n r' 1) = 1 /\ spec_built n' m b n 3 p (nodes m b n t' 2) d' (nodes m b n r' 2) = 1" { apply built_comb >> assumption }
          have t1 "nodes m b n t' 1 < c" { cases q; arith }
          have t2 "nodes m b n t' 2 < c" { cases q; arith }
          cases q; cases s
          have ot "tree (nodes m b n) (t') = Comb (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have or "tree (nodes m b n) (r') = Comb (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | meson } }
          have r1 "nodes m b n r' 1 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have r2 "nodes m b n r' 2 < c" { note w parts_comb "m" "b" "n" "r'"; cases w; arith }
          have e1 "tree (nodes m b n) (nodes m b n r' 1) = inst (tree (nodes m b n) (nodes m b n t' 1)) s" { apply h8 "nodes m b n t' 1" "d'" "nodes m b n r' 1" >> assumption }
          have e2 "tree (nodes m b n) (nodes m b n r' 2) = inst (tree (nodes m b n) (nodes m b n t' 2)) s" { apply h8 "nodes m b n t' 2" "d'" "nodes m b n r' 2" >> assumption }
          rewrite [ot, or, e1, e2]; unfold [inst_def]; simp }
        { cases "nodes m b n t' 0 = 7"
          { note q parts_lam "m" "b" "n" "t'"
            have s "nodes m b n r' 0 = 7 /\ nodes m b n r' 1 = nodes m b n t' 1 /\ nodes m b n r' 3 = nodes m b n t' 3 /\ spec_built n' m b n 3 p (nodes m b n t' 2) (d' + 1) (nodes m b n r' 2) = 1" { apply built_lam >> assumption }
            have t2 "nodes m b n t' 2 < c" { cases q; arith }
            cases q; cases s
            have ot "tree (nodes m b n) (t') = Lam (tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have or "tree (nodes m b n) (r') = Lam (tree (nodes m b n) (nodes m b n r' 1)) (tree (nodes m b n) (nodes m b n r' 2))" { apply open_lam "m" "b" "n" "c" >> { assumption | meson } }
            have r2 "nodes m b n r' 2 < c" { note w parts_lam "m" "b" "n" "r'"; cases w; arith }
            have e1 "nodes m b n r' 1 = nodes m b n t' 1" { assumption }
            have e2 "tree (nodes m b n) (nodes m b n r' 2) = inst (tree (nodes m b n) (nodes m b n t' 2)) s" { apply h8 "nodes m b n t' 2" "d' + 1" "nodes m b n r' 2" >> assumption }
            rewrite [ot, or, e1, e2]; unfold [inst_def]; simp }
          { have l "spec_leaf m b n 3 p t' d' r' = 1" { apply built_leaf "n'" >> { assumption | { split >> assumption } | { conjs >> assumption } } }
            have b "nodes m b n t' 0 = 3 /\ r' = spec_image (p + 1) m b n p t' \/ ~(nodes m b n t' 0 = 3) /\ r' = t'" { apply leaf_inst "m" "b" "n" "p" "t'" "d'" "r'"; assumption }
            cases b
            { have e "r' = spec_image (p + 1) m b n p t'" { assumption }; have k "nodes m b n t' 0 = 3" { assumption }
              have g "tree (nodes m b n) (spec_image (p + 1) m b n p t') = s (tree (nodes m b n) (t'))" { apply h2 >> assumption }
              have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              rewrite [e, g, ot]; unfold [inst_def]; simp }
            { have e "r' = t'" { assumption }; rewrite [e]
            cases "nodes m b n t' 0 = 3"
            { have ot "tree (nodes m b n) (t') = Free (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_free "m" "b" "n" "c" >> { assumption | meson } }
              absurd }
            { cases "nodes m b n t' 0 = 5"
              { have ot "tree (nodes m b n) (t') = Bound (nodes m b n t' 1) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_bound "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [inst_def]; simp }
              { have k4 "nodes m b n t' 0 = 4" { arith }; have ot "tree (nodes m b n) (t') = Con (nodes m b n t' 2) (if nodes m b n t' 2 = 0 then Prim (nodes m b n t' 1) else tree (nodes m b n) (nodes m b n t' 1)) (tree (nodes m b n) (nodes m b n t' 3))" { apply open_con "m" "b" "n" "c" >> { assumption | meson } }
                rewrite [ot]; unfold [inst_def]; simp } } } } } } }
  apply all "k" "t" "d" "r" >> assumption
qed

