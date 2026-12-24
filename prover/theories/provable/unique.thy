define same_cells (s:num -> num -> num) i j = (s i 0 = s j 0 /\ s i 1 = s j 1 /\ s i 2 = s j 2 /\ s i 3 = s j 3);

theorem twin_cells: !m b n i j. same_cells (nodes m b n) j i ==> spec_twin m b n j i = 1
proof intro; unfold_at h1 [same_cells_def, nodes_def]; simp [spec_twin_def, spec_node_def, h1, h2, h3, h4] qed

theorem new_apart: !k m b n i j. spec_new k m b n i = 1 /\ j < k ==> ~same_cells (nodes m b n) j i
proof
  apply num_induct { intro; arith }
  { intro; have next "SUC n = n + 1" { arith }
    note both spec_new_unfold; cases both
    have open "spec_new (n + 1) m b n' i = (if spec_new n m b n' i = 1 then (if spec_twin m b n' n i = 0 then 1 else 0) else 0)" { apply h6 }
    unfold_at h2 [next, open]; simp_at h2 [yes]
    cases "j = n"
    { have t "spec_twin m b n' n i = 1" { apply twin_cells; have e "j = n" { assumption }; unfold_at h4 [e]; assumption }
      unfold_at t [h7]; arith }
    { note z h1 "m" "b" "n'" "i" "j"; have lt "j < n" { arith }
      have no "~same_cells (nodes m b n') j i" { apply h1 >> assumption }; absurd } }
qed

theorem cells_same: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ same_cells (nodes m b n) i j ==> i = j
proof
  intro
  have ni "spec_new i m b n i = 1" { unfold_at h1 [sane_def]; note a h1 "i"; meson }
  have nj "spec_new j m b n j = 1" { unfold_at h1 [sane_def]; note a h1 "j"; meson }
  have back "same_cells (nodes m b n) j i" { unfold_at h4 [same_cells_def]; unfold [same_cells_def]; conjs >> by [h4, h5, h6, h7] }
  cases "i = j" { assumption }
  { cases "i < j"
    { have no "~same_cells (nodes m b n) i j" { apply new_apart "j" >> assumption }; absurd }
    { have lt "j < i" { arith }; have no "~same_cells (nodes m b n) j i" { apply new_apart "i" >> assumption }; absurd } }
qed
