theorem parts_tyvar: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 0 ==>
  nodes m b n i 2 = 0 /\
  nodes m b n i 3 = 0
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_tyapp: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 1 ==>
  nodes m b n i 2 < i /\
  (nodes m b n (nodes m b n i 2) 0 = 17 \/ nodes m b n (nodes m b n i 2) 0 = 8 /\ nodes m b n (nodes m b n i 2) 1 = 0) /\
  (nodes m b n i 3 = 0 \/ nodes m b n i 3 = 1 /\ nodes m b n i 1 < i /\ nodes m b n (nodes m b n i 1) 0 = 18)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_arrow: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 2 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n i 3 = 0 /\
  nodes m b n (nodes m b n i 1) 0 <= 2 /\
  nodes m b n (nodes m b n i 2) 0 <= 2
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_free: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 3 ==>
  nodes m b n i 2 = 0 /\
  nodes m b n i 3 < i /\
  nodes m b n (nodes m b n i 3) 0 <= 2 /\
  nodes m b n i 5 = 0
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_con: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 4 ==>
  nodes m b n i 3 < i /\
  nodes m b n (nodes m b n i 3) 0 <= 2 /\
  nodes m b n i 5 = 0 /\
  (nodes m b n i 2 = 0 \/ nodes m b n i 2 = 1 /\ nodes m b n i 1 < i /\ 3 <= nodes m b n (nodes m b n i 1) 0 /\ nodes m b n (nodes m b n i 1) 0 <= 7 \/ 2 <= nodes m b n i 2 /\ nodes m b n i 2 <= 3 /\ nodes m b n i 1 < i /\ nodes m b n (nodes m b n i 1) 0 = 18)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs { assumption } { assumption } { assumption }
  { cases "spec_field m b n i 2 = 0" { left; assumption }
    { right; cases "spec_field m b n i 2 = 1"
      { left; have a "spec_field m b n i 2 = 1" { assumption }; simp_at h5 [a]; { conjs >> { assumption | arith } } }
      { right; have a "~(spec_field m b n i 2 = 0)" { assumption }; have c "~(spec_field m b n i 2 = 1)" { assumption }; simp_at h5 [a, c]; { conjs >> { assumption | arith } } } } }
qed

theorem equality_con: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 4 ==> nodes m b n i 2 = 0 ==> nodes m b n i 1 = 0 ==>
  spec_equality m b n (nodes m b n i 3) = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]; unfold_at h3 [nodes_def]; unfold_at h4 [nodes_def]
  simp_at h1 [h2, h3, h4, yes, spec_fixed_def]; unfold [nodes_def]; assumption
qed

theorem parts_bound: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 5 ==>
  nodes m b n i 2 = 0 /\
  nodes m b n i 3 < i /\
  nodes m b n (nodes m b n i 3) 0 <= 2 /\
  nodes m b n i 5 = nodes m b n i 1 + 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_comb: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 6 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n i 3 < i /\
  3 <= nodes m b n (nodes m b n i 1) 0 /\ nodes m b n (nodes m b n i 1) 0 <= 7 /\
  3 <= nodes m b n (nodes m b n i 2) 0 /\ nodes m b n (nodes m b n i 2) 0 <= 7 /\
  nodes m b n (nodes m b n i 3) 0 <= 2 /\
  nodes m b n (nodes m b n (nodes m b n i 1) 3) 0 = 2 /\
  nodes m b n (nodes m b n (nodes m b n i 1) 3) 1 = nodes m b n (nodes m b n i 2) 3 /\
  nodes m b n (nodes m b n (nodes m b n i 1) 3) 2 = nodes m b n i 3 /\
  nodes m b n i 5 = spec_top (nodes m b n (nodes m b n i 1) 5) (nodes m b n (nodes m b n i 2) 5)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_lam: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 7 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n i 3 < i /\
  3 <= nodes m b n (nodes m b n i 2) 0 /\ nodes m b n (nodes m b n i 2) 0 <= 7 /\
  nodes m b n (nodes m b n i 3) 0 = 2 /\
  nodes m b n (nodes m b n i 3) 1 = nodes m b n i 1 /\
  nodes m b n (nodes m b n i 3) 2 = nodes m b n (nodes m b n i 2) 3 /\
  nodes m b n i 5 = spec_less (nodes m b n (nodes m b n i 2) 5) /\
  spec_done m b n 2 (nodes m b n i 1) (nodes m b n i 2) 0 (nodes m b n i 2) = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_list: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 9 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n i 3 = 0 /\
  3 <= nodes m b n (nodes m b n i 1) 0 /\ nodes m b n (nodes m b n i 1) 0 <= 7 /\
  (nodes m b n (nodes m b n i 2) 0 = 9 \/ nodes m b n (nodes m b n i 2) 0 = 8 /\ nodes m b n (nodes m b n i 2) 1 = 0)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_tcons: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 17 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n i 3 = 0 /\
  nodes m b n (nodes m b n i 1) 0 <= 2 /\
  (nodes m b n (nodes m b n i 2) 0 = 17 \/ nodes m b n (nodes m b n i 2) 0 = 8 /\ nodes m b n (nodes m b n i 2) 1 = 0)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_made: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 18 ==>
  nodes m b n i 1 < i /\
  nodes m b n i 2 < i /\
  nodes m b n (nodes m b n i 1) 0 = 10 /\
  nodes m b n (nodes m b n (nodes m b n i 1) 1) 0 = 8 /\
  nodes m b n (nodes m b n (nodes m b n i 1) 2) 0 = 6 /\
  (nodes m b n (nodes m b n i 2) 0 = 17 \/ nodes m b n (nodes m b n i 2) 0 = 8 /\ nodes m b n (nodes m b n i 2) 1 = 0) /\
  spec_params (nodes m b n i 2 + 1) m b n (nodes m b n i 2) = 1 /\
  spec_covered (nodes m b n (nodes m b n (nodes m b n i 1) 2) 1 + 1) m b n (nodes m b n (nodes m b n (nodes m b n i 1) 2) 1) (nodes m b n i 2) = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_founds_def, spec_thm_def, spec_link_def, spec_sort_def, spec_term_def, spec_arrow_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h3 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h4 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h5 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h6 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h7 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h8 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | { cases h9 >> { { left; assumption } | { right; { conjs >> assumption } } | meson } } | arith | meson | { probe; fail } }
qed

theorem parts_nil: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 8 ==>
  nodes m b n i 2 = 0 /\ nodes m b n i 3 = 0
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_proves_def, spec_link_def, spec_term_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h4 >> meson } | arith | meson }
qed

theorem parts_thm: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 10 ==>
  nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ nodes m b n i 3 = 0 /\ (nodes m b n (nodes m b n i 1) 0 = 9 \/ nodes m b n (nodes m b n i 1) 0 = 8 /\ nodes m b n (nodes m b n i 1) 1 = 0) /\ 3 <= nodes m b n (nodes m b n i 2) 0 /\ nodes m b n (nodes m b n i 2) 0 <= 7
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_proves_def, spec_link_def, spec_term_def]; unfold [nodes_def]
  conjs >> { assumption | { cases h4 >> meson } | arith | meson }
qed

