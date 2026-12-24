theorem needed_none: !m b z l s. spec_needed 0 m b z l s = 0
proof intro; apply spec_needed_0 qed

theorem needed_kids: !k j m b z c l s x. sane m b z c ==> l < c ==> s < c ==> spec_needed k m b z l s = 1 ==> spec_params j m b z l = 1 ==> tyfree (tree (nodes m b z) l) x ==> tyfree (tree (nodes m b z) s) x
proof
  apply num_induct { intro; simp_at h4 [spec_needed_0]; absurd }
  intro; have zz "SUC n = n + 1" { arith }
  have fi "spec_fine m b z l = 1" { apply sane_at "m" "b" "z" "c"; conjs >> assumption }
  simp_at h5 [zz, spec_needed_next, yes]; have u0 "spec_field m b z l 0 = nodes m b z l 0" { unfold [nodes_def] }
  have u1 "spec_field m b z l 1 = nodes m b z l 1" { unfold [nodes_def] }
  have u2 "spec_field m b z l 2 = nodes m b z l 2" { unfold [nodes_def] }; simp_at h5 [u0, u1, u2]
  cases h5 { have op "tree (nodes m b z) l = Tnil" { apply open_nil "m" "b" "z" "c"; conjs >> assumption }; simp_at h7 [op, tyfree_def]; absurd }
  have i0 "?i. j = i + 1" { note iz num_cases "j"; cases iz { simp_at h6 [h11, params_none]; absurd } exists "m'"; arith }; cases i0
  have ps "nodes m b z (nodes m b z l 1) 0 = 0 /\ spec_params i m b z (nodes m b z l 2) = 1" { apply params_step { simp_at h6 [h11]; assumption } { assumption } }; cases ps
  have ki "nodes m b z l 1 < l /\ nodes m b z l 2 < l" { apply kids_tcons >> assumption }; cases ki
  have op "tree (nodes m b z) l = Tcons (tree (nodes m b z) (nodes m b z l 1)) (tree (nodes m b z) (nodes m b z l 2))" { apply open_tcons "m" "b" "z" "c"; conjs >> assumption }
  have ov "tree (nodes m b z) (nodes m b z l 1) = Tyvar (nodes m b z (nodes m b z l 1) 1)" { apply open_tyvar "m" "b" "z" "c"; conjs >> { assumption | arith } }
  simp_at h7 [op, ov, tyfree_def]; cases h7
  { have oc "tyfree (tree (nodes m b z) s) (nodes m b z (nodes m b z l 1) 1)" { apply occurs_tyfree "s + 1" "m" "b" "z" "c" >> { assumption | { apply typed_node } | { conjs >> assumption } } }; have xx "x = nodes m b z (nodes m b z l 1) 1" { arith }; rewrite [xx]; assumption }
  apply h1 "i" "m" "b" "z" "c" "nodes m b z l 2" >> { assumption | arith }
qed

theorem line_byte: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> spec_last_byte h a u q = 10
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h2 [starts_def]; cases h2
  { have o "opens (text h a u) 0" { apply w_zero "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; have k "line_kind h a u 0 = 8" { apply opens_kind >> { assumption | arith } }; simp_at h3 [h2, k]; absurd }
  rewrite [h2, byte_after]; assumption
qed

theorem sort_sworn_at: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 11 ==>
  spec_roots m b z d e y n h a u w v g q (word_at h a u w v g q 1) (word_at h a u w v g q 2) (word_at h a u w v g q 3) = 1
proof
  intro; have sw "spec_sworn m b z d e y n h a u w v g q = 1" { apply w_sworn "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  note sc sworn_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "q"; simp_at sc [sw]
  have lb "spec_last_byte h a u q = 10" { apply line_byte "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  have sl "spec_sort_line h a u q = 1" { simp [spec_sort_line_def, lb, kind_in_is, h4] }
  have de "spec_declared m b z d e y n h a u w v g q = 1" { apply h7; assumption }
  have a1 "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply word_deftype_0; assumption }
  have a2 "spec_arg_in h a u w v g q 2 = word_at h a u w v g q 2" { apply word_deftype_1; assumption }
  have a3 "spec_arg_in h a u w v g q 3 = word_at h a u w v g q 3" { apply word_deftype_2; assumption }
  simp_at de [spec_declared_def, a1, a2, a3, yes]; assumption
qed

theorem roots_open: !m b z d e y n h a u w v g q r1 r2 r3. spec_roots m b z d e y n h a u w v g q r1 r2 r3 = 1 ==>
  r1 < 524288 /\ ~(r1 = 0) /\ ~(r1 = 12) /\ ~(r1 = 30) /\ spec_made_sort m b z n w v g (spec_kind_node d e y r1) r1 = 1 /\ spec_free_name r2 (spec_mode_at q) = 1 /\ spec_free_name r3 (spec_mode_at q) = 1 /\
  spec_entered d e y r2 (spec_kind_node d e y r1) 2 = 1 /\ spec_entered d e y r3 (spec_kind_node d e y r1) 3 = 1 /\
  spec_means_text 4294967295 m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q 5)) 0 (spec_stated_by m b z (spec_kind_node d e y r1)) = 1
proof intro; simp_at h1 [spec_roots_def, yes]; conjs >> assumption qed

theorem made_open: !m b z d e y n h a u w v g t c x r. world m b z d e y n h a u w v g t c ==> spec_made_sort m b z n w v g x r = 1 ==>
  x < n /\ nodes m b z x 0 = 18 /\ nodes m b z x 3 = r /\ spec_in_order 1001 m b z w v g (nodes m b z x 2) = 1 /\ spec_stated_by m b z x = nodes m b z (nodes m b z x 1) 2
proof
  intro; simp_at h2 [spec_made_sort_def, yes]; have ni "x < n /\ nodes m b z x 0 = 18" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
  have ca "spec_at_cell m b z (x * 8 + 1) = nodes m b z x 1 /\ spec_at_cell m b z (x * 8 + 2) = nodes m b z x 2 /\ spec_at_cell m b z (x * 8 + 3) = nodes m b z x 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have wn "spec_fine m b z x = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ki "nodes m b z x 1 < x /\ nodes m b z x 2 < x" { apply kids_made >> assumption }; cases ki
  have cb "spec_at_cell m b z (nodes m b z x 1 * 8 + 2) = nodes m b z (nodes m b z x 1) 2" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  simp_at h3 [h11]; simp_at h6 [h10]
  conjs >> { assumption | { unfold [spec_stated_by_def]; rewrite [h9, cb] } | { probe; fail } }
qed

theorem parts_needed: !m b z i. spec_fine m b z i = 1 ==> nodes m b z i 0 = 18 ==>
  spec_needed (nodes m b z i 2 + 1) m b z (nodes m b z i 2) (nodes m b z (nodes m b z (nodes m b z i 1) 2) 1) = 1 /\ spec_params (nodes m b z i 2 + 1) m b z (nodes m b z i 2) = 1 /\ (nodes m b z (nodes m b z i 2) 0 = 17 \/ nodes m b z (nodes m b z i 2) 0 = 8)
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_founds_def, spec_chained_def]; unfold [nodes_def]
  conjs >> { assumption | meson | { probe; fail } }
qed

theorem told_deftype: !m b z d e y n h a u w v g t c q X. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 11 ==> spec_kind_node d e y (word_at h a u w v g q 1) = X ==> (!j. j < X ==> told m b z d e y n h a u w v g t j) ==>
  writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) X) /\ X < n /\ nodes m b z X 0 = 18 /\ nodes m b z X 3 = word_at h a u w v g q 1
proof
  intro; have ro "spec_roots m b z d e y n h a u w v g q (word_at h a u w v g q 1) (word_at h a u w v g q 2) (word_at h a u w v g q 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "q" "word_at h a u w v g q 1" "word_at h a u w v g q 2" "word_at h a u w v g q 3"; simp_at rp [ro, h5]
  have mo "X < n /\ nodes m b z X 0 = 18 /\ nodes m b z X 3 = word_at h a u w v g q 1 /\ spec_in_order 1001 m b z w v g (nodes m b z X 2) = 1 /\ spec_stated_by m b z X = nodes m b z (nodes m b z X 1) 2" { apply made_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases mo
  have wn "spec_fine m b z X = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have mt "nodes m b z X 1 < X /\ nodes m b z (nodes m b z X 1) 0 = 10 /\ nodes m b z (nodes m b z (nodes m b z X 1) 1) 0 = 8 /\ nodes m b z (nodes m b z X 1) 2 < X /\ nodes m b z (nodes m b z (nodes m b z X 1) 2) 1 < X /\ nodes m b z (nodes m b z (nodes m b z X 1) 2) 2 < X /\ nodes m b z X 2 < X /\ 3 <= nodes m b z (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2) 0 /\ nodes m b z (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2) 0 <= 7 /\ spec_covered (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1 + 1) m b z (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1) (nodes m b z X 2) = 1 /\ tree (nodes m b z) (nodes m b z (nodes m b z X 1) 2) = Comb (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2)) /\ tree (nodes m b z) X = Made (nodes m b z X 3) (Comb (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2))) (tree (nodes m b z) (nodes m b z X 2))" { apply made_tree "m" "b" "z" "n" "X"; conjs >> assumption }; cases mt
  have pn "spec_needed (nodes m b z X 2 + 1) m b z (nodes m b z X 2) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1) = 1 /\ spec_params (nodes m b z X 2 + 1) m b z (nodes m b z X 2) = 1 /\ (nodes m b z (nodes m b z X 2) 0 = 17 \/ nodes m b z (nodes m b z X 2) 0 = 8)" { apply parts_needed >> assumption }; cases pn
  have sb "spec_stated_by m b z X = nodes m b z (nodes m b z X 1) 2" { assumption }
  have st "tree (nodes m b z) (nodes m b z (nodes m b z X 1) 2) = Comb (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2))" { assumption }
  have tX "tree (nodes m b z) X = Made (nodes m b z X 3) (Comb (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 2))) (tree (nodes m b z) (nodes m b z X 2))" { assumption }
  have x3 "nodes m b z X 3 = word_at h a u w v g q 1" { assumption }
  have rs "word_at h a u w v g q 1 < 524288" { assumption }
  have cv "spec_covered (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1 + 1) m b z (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1) (nodes m b z X 2) = 1" { assumption }
  have nd "spec_needed (nodes m b z X 2 + 1) m b z (nodes m b z X 2) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1) = 1" { assumption }
  have pm "spec_params (nodes m b z X 2 + 1) m b z (nodes m b z X 2) = 1" { assumption }
  have kd "nodes m b z (nodes m b z X 2) 0 = 17 \/ nodes m b z (nodes m b z X 2) 0 = 8" { assumption }
  have inn "spec_in_order 1001 m b z w v g (nodes m b z X 2) = 1" { assumption }
  have bn "nodes m b z X 2 < n /\ nodes m b z (nodes m b z (nodes m b z X 1) 2) 1 < n /\ nodes m b z (nodes m b z X 1) 2 < X" { conjs >> { assumption | arith } }; cases bn
  have li "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ place 3 (text h a u) q (spec_start_of 3 h a u q) /\ place 4 (text h a u) q (spec_start_of 4 h a u q) /\ place 5 (text h a u) q (spec_start_of 5 h a u q) /\ closes_at (text h a u) q 5 /\ number_at (text h a u) q 4 (spec_ref_in h a u q 4) /\ number_at (text h a u) q 5 (spec_ref_in h a u q 5)" { apply line_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have tp "?r. refers is_term (text h a u) q 5 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z (nodes m b z X 1) 2))"
  { apply term_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "4294967295" >> { assumption | { apply h6; assumption } | { simp [h4] } | { simp [h4, points_def] } | { have bs "nodes m b z (nodes m b z X 1) 2 = spec_stated_by m b z X" { arith }; rewrite [bs]; assumption } | { probe; fail } } }
  cases tp
  have se "seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) (nodes m b z (nodes m b z X 1) 2))" { apply written_seen "(text h a u)" "number_of h a u w v g" "17008" "r" "0"; assumption }
  simp_at se [st, seen_def, tyfree_def]
  have nk "!v'. tyfree (tree (nodes m b z) (nodes m b z X 2)) v' ==> tyfree (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) v'" { intro; apply needed_kids "nodes m b z X 2 + 1" "nodes m b z X 2 + 1" "m" "b" "z" "n" "nodes m b z X 2" >> assumption }
  have ck "!v'. tyfree (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) v' ==> tyfree (tree (nodes m b z) (nodes m b z X 2)) v'" { intro; apply covered_tyfree "nodes m b z (nodes m b z (nodes m b z X 1) 2) 1 + 1" "m" "b" "z" "n" "nodes m b z (nodes m b z (nodes m b z X 1) 2) 1" >> { assumption | { conjs >> assumption } } }
  have sv "seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) (nodes m b z X 2))" { unfold [seen_def]; intro; apply h53; left; apply nk; assumption }
  note oo ordered_tree "1001" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"
  have od "ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) (nodes m b z X 2))" { apply oo "nodes m b z X 2 + 1" >> assumption }
  have pr "parameters (text h a u) (number_of h a u w v g) (tree (nodes m b z) (nodes m b z (nodes m b z (nodes m b z X 1) 2) 1)) (tree (nodes m b z) (nodes m b z X 2))" { unfold [parameters_def]; conjs { assumption } { intro; split { intro; apply ck; assumption } { intro; apply nk; assumption } } }
  have mk "number_of h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { unfold [word_at_def]; apply number_known; have ww "~(word_at h a u w v g q 1 = 4294967295)" { arith }; unfold_at ww [word_at_def]; assumption }
  have mr "word_at h a u w v g q 1 = number_of h a u w v g (spec_start_of 1 h a u q)" { arith }
  conjs { rewrite [tX, x3, mr]; apply writes_rule8 "(text h a u)" "number_of h a u w v g" "17008" "q" "r"; conjs >> { assumption | { simp_at h52 [st]; assumption } | { probe; fail } } } { assumption } { assumption } { assumption }
qed
