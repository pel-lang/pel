theorem yes: !p (x:num) y. (if p then x else y) = 1 <=> p /\ x = 1 \/ ~p /\ y = 1
proof intro; cases "p:bool" >> simp qed

theorem kids_tyapp: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 1 ==> nodes m b n i 2 < i /\ (~(nodes m b n i 3 = 0) ==> nodes m b n i 1 < i)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_arrow: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 2 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_free: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 3 ==> nodes m b n i 3 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_con: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 4 ==> nodes m b n i 3 < i /\ (~(nodes m b n i 2 = 0) ==> nodes m b n i 1 < i)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_bound: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 5 ==> nodes m b n i 3 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_comb: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 6 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_lam: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 7 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_list: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 9 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_thm: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 10 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_tcons: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 17 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed

theorem kids_made: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 18 ==> nodes m b n i 1 < i /\ nodes m b n i 2 < i
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_applies_def, spec_binds_def, spec_family_def, spec_chained_def, spec_fixed_def, spec_proves_def, spec_link_def, spec_founds_def, spec_thm_def]; unfold [nodes_def]
  conjs >> { assumption | { intro; assumption } | { intro; meson } | { probe; fail } }
qed
