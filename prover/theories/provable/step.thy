theorem cell_node: !m b z d e y n h a u w v g t c i f. world m b z d e y n h a u w v g t c ==> i < n ==> f < 8 ==> spec_at_cell m b z (i * 8 + f) = nodes m b z i f
proof
  intro; unfold_at h1 [world_def]; unfold [spec_at_cell_def, spec_prior_def, nodes_def, spec_field_def]
  have a "1 <= i * 8 + f + 1" { arith }; have b "i * 8 + f + 1 <= z" { arith }; have g "DIFF (i * 8 + f + 1) 1 = i * 8 + f" { diffs; arith }
  simp [a, b, g]
qed

theorem cell_kind: !m b z d e y n h a u w v g t c i. world m b z d e y n h a u w v g t c ==> i < n ==> spec_at_cell m b z (i * 8) = nodes m b z i 0
proof intro; have z0 "i * 8 + 0 = i * 8" { arith }; note g cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i" "0"; simp_at g [z0]; { assumption | { apply g >> { assumption | arith } } } qed

theorem node_is: !m b z d e y n h a u w v g t c i k. world m b z d e y n h a u w v g t c ==> spec_is m b z n i k = 1 ==> i < n /\ nodes m b z i 0 = k
proof
  intro; simp_at h2 [spec_is_def, yes]; have g "spec_at_cell m b z (i * 8) = nodes m b z i 0" { apply cell_kind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  conjs { assumption } { arith }
qed

theorem read_6: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 6 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q 1)) 0 (spec_at_cell m b z (i * 8 + 1)) = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 2)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_7: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 7 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 1)) 0 (spec_at_cell m b z (i * 8 + 3)) = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 2)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_3: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 3 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 3)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_4: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 4 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 3)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_5: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 5 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 3)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_2: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 2 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 2)) 0 (spec_at_cell m b z (i * 8 + 1)) = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q 3)) 0 (spec_at_cell m b z (i * 8 + 2)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_1: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 1 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1 /\ spec_means_text f m b z d e y l n h a u w v g q 1 (spec_at_cell m b z (i * 8 + 2)) = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_0: !m b z d e y n h a u w v g l f q i. spec_what_in h a u w v g q = 0 ==> spec_means_text (f + 1) m b z d e y l n h a u w v g q 0 i = 1 ==>
  spec_crown_text m b z d e y l n h a u w v g q i = 1
proof
  intro; simp_at h2 [spec_means_text_next, h1, spec_leads_def, spec_doubles_def, spec_lead_class_def, spec_lead_word_def, spec_lead_cell_def, spec_pair_class_def, spec_pair_word_def, yes]; conjs >> assumption
qed

theorem read_list: !m b z d e y n h a u w v g l f q p i. spec_means_text (f + 1) m b z d e y l n h a u w v g q (p + 1) i = 1 ==>
  spec_ended h a u q (p + 1) = 1 /\ i = 1 \/ ~(spec_ended h a u q (p + 1) = 1) /\ spec_is m b z n i 17 = 1 /\ spec_means_text f m b z d e y l n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q (p + 1 + 1))) 0 (spec_at_cell m b z (i * 8 + 1)) = 1 /\ spec_means_text f m b z d e y l n h a u w v g q (p + 1 + 1) (spec_at_cell m b z (i * 8 + 2)) = 1
proof
  intro; have z "~(p + 1 = 0)" { arith }; simp_at h1 [spec_means_text_next, z, yes]
  by_cases "spec_ended h a u q (p + 1) = 1" { left; simp_at h1 [h2]; conjs >> assumption }
  right; simp_at h1 [h2]; conjs >> assumption
qed

theorem read_zero: !m b z d e y n h a u w v g l q p i. ~(spec_means_text 0 m b z d e y l n h a u w v g q p i = 1)
proof intro; simp_at h1 [spec_means_text_0] qed
