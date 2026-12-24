define word_at h a u w v g q j = entry h a u w v g (spec_start_of j h a u q);

theorem count_free: spec_loaded 2 1 = 2
proof simp [spec_loaded_def] qed

theorem kind_form_tv_0: !h a u q. line_kind h a u q = 6 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 29814" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_tv]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_29814]; note f form_tv; assumption
qed

theorem word_tv_0: !h a u w v g q. line_kind h a u q = 6 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_tv_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_ta_0: !h a u q. line_kind h a u q = 7 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 29793" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_ta]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_29793]; have s0 "spec_shape_at 0 2 1 = 2" { rewrite [spec_shape_at_0] }; have a "MOD (DIV 65671 64) 1024 = 2" { simp }; have b "DIV 65671 65536 = 1" { simp }; unfold [spec_form_def, spec_first_shape_def]; simp [a, b, s0, spec_loaded_def]
qed

theorem word_ta_0: !h a u w v g q. line_kind h a u q = 7 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_ta_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_v_0: !h a u q. line_kind h a u q = 3 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 118" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_v]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_118]; note f form_v; cases f; assumption
qed

theorem word_v_0: !h a u w v g q. line_kind h a u q = 3 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_v_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_c_0: !h a u q. line_kind h a u q = 4 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 99" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_c]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_99]; note f form_c; cases f; assumption
qed

theorem word_c_0: !h a u w v g q. line_kind h a u q = 4 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_c_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_b_0: !h a u q. line_kind h a u q = 5 ==> spec_form_in h a u q 0 = 1
proof
  intro; have k "spec_key h a u q = 98" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_b]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_98]; note f form_b; cases f; assumption
qed

theorem word_b_0: !h a u w v g q. line_kind h a u q = 5 ==> spec_arg_in h a u w v g q 1 = spec_ref_in h a u q 1
proof
  intro; have f "spec_form_in h a u q 0 = 1" { apply kind_form_b_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_define_0: !h a u q. line_kind h a u q = 10 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 110386672660069" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_define]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_110386672660069]; note f form_define; cases f; assumption
qed

theorem word_define_0: !h a u w v g q. line_kind h a u q = 10 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_define_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_deftype_0: !h a u q. line_kind h a u q = 11 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 28258988386250853" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_deftype]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_28258988386250853]; note f form_deftype; cases f; assumption
qed

theorem word_deftype_0: !h a u w v g q. line_kind h a u q = 11 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_deftype_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_deftype_1: !h a u q. line_kind h a u q = 11 ==> spec_form_in h a u q 1 = 2
proof
  intro; have k "spec_key h a u q = 28258988386250853" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_deftype]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_28258988386250853]; note f form_deftype; cases f; assumption
qed

theorem word_deftype_1: !h a u w v g q. line_kind h a u q = 11 ==> spec_arg_in h a u w v g q 2 = word_at h a u w v g q 2
proof
  intro; have f "spec_form_in h a u q 1 = 2" { apply kind_form_deftype_1; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 2 1 = 1" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_deftype_2: !h a u q. line_kind h a u q = 11 ==> spec_form_in h a u q 2 = 2
proof
  intro; have k "spec_key h a u q = 28258988386250853" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_deftype]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_28258988386250853]; note f form_deftype; cases f; assumption
qed

theorem word_deftype_2: !h a u w v g q. line_kind h a u q = 11 ==> spec_arg_in h a u w v g q 3 = word_at h a u w v g q 3
proof
  intro; have f "spec_form_in h a u q 2 = 2" { apply kind_form_deftype_2; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 3 1 = 2" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_theorem_0: !h a u q. line_kind h a u q = 12 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 32765882169189741" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_theorem]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_32765882169189741]; note f form_theorem; cases f; assumption
qed

theorem word_theorem_0: !h a u w v g q. line_kind h a u q = 12 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_theorem_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem kind_form_lemma_0: !h a u q. line_kind h a u q = 13 ==> spec_form_in h a u q 0 = 2
proof
  intro; have k "spec_key h a u q = 465558138209" { unfold_at h1 [line_kind_def]; simp_at h1 [kind_lemma]; assumption }
  unfold [spec_form_in_def]; rewrite [k, code_465558138209]; note f form_lemma; cases f; assumption
qed

theorem word_lemma_0: !h a u w v g q. line_kind h a u q = 13 ==> spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have f "spec_form_in h a u q 0 = 2" { apply kind_form_lemma_0; assumption }
  unfold [spec_arg_in_def]; have d "DIFF 1 1 = 0" { simp }; simp [d, f, word_at_def, entry_def, spec_ref_in_def]
qed

theorem crown_a: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 1 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 6 /\ i < n /\ nodes m b z i 0 = 6
proof
  intro; have wh "spec_what_in h a u w v g q = 6" { simp [spec_what_in_def, kind_in_is, h2] }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, yes]
  have no "i < n /\ nodes m b z i 0 = 6" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

theorem crown_l: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 2 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 7 /\ i < n /\ nodes m b z i 0 = 7
proof
  intro; have wh "spec_what_in h a u w v g q = 7" { simp [spec_what_in_def, kind_in_is, h2] }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, yes]
  have no "i < n /\ nodes m b z i 0 = 7" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

theorem crown_v: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 3 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 3 /\ i < n /\ nodes m b z i 0 = 3 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)
proof
  intro; have wh "spec_what_in h a u w v g q = 3" { simp [spec_what_in_def, kind_in_is, h2] }
  have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply word_v_0; assumption }
  have fo "spec_form_in h a u q 0 = 2" { apply kind_form_v_0; assumption }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, ar, fo, spec_spelt_def, yes]
  have no "i < n /\ nodes m b z i 0 = 3" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

theorem crown_c: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 4 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 4 /\ i < n /\ nodes m b z i 0 = 4 /\ spec_suits_const m b z d e y l i (word_at h a u w v g q 1) = 1 /\ ~(word_at h a u w v g q 1 = 4294967295)
proof
  intro; have wh "spec_what_in h a u w v g q = 4" { simp [spec_what_in_def, kind_in_is, h2] }
  have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply word_c_0; assumption }
  have fo "spec_form_in h a u q 0 = 2" { apply kind_form_c_0; assumption }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, ar, fo, spec_spelt_def, yes]
  have no "i < n /\ nodes m b z i 0 = 4" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

theorem crown_b: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 5 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 5 /\ i < n /\ nodes m b z i 0 = 5 /\ nodes m b z i 1 = spec_ref_in h a u q 1
proof
  intro; have wh "spec_what_in h a u w v g q = 5" { simp [spec_what_in_def, kind_in_is, h2] }
  have ar "spec_arg_in h a u w v g q 1 = spec_ref_in h a u q 1" { apply word_b_0; assumption }
  have fo "spec_form_in h a u q 0 = 1" { apply kind_form_b_0; assumption }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, ar, fo, spec_spelt_def, yes]
  have no "i < n /\ nodes m b z i 0 = 5" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

theorem crown_tv: !m b z d e y n h a u w v g t c l q i. world m b z d e y n h a u w v g t c ==> line_kind h a u q = 6 ==> spec_crown_text m b z d e y l n h a u w v g q i = 1 ==> spec_what_in h a u w v g q = 0 /\ i < n /\ nodes m b z i 0 = 0 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)
proof
  intro; have wh "spec_what_in h a u w v g q = 0" { simp [spec_what_in_def, kind_in_is, h2] }
  have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply word_tv_0; assumption }
  have fo "spec_form_in h a u q 0 = 2" { apply kind_form_tv_0; assumption }
  simp_at h3 [spec_crown_text_def, spec_crowned_def, wh, ar, fo, spec_spelt_def, yes]
  have no "i < n /\ nodes m b z i 0 = 0" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases no
  have c1 "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  conjs >> { assumption | arith | { probe; fail } }
qed

