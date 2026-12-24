theorem kd_a: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 97 End) (text h a u) q ==> line_kind h a u q = 1
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 97 End) (text h a u) q" { apply says_a >> { assumption | arith } } { assumption }
qed

theorem kd_l: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 108 End) (text h a u) q ==> line_kind h a u q = 2
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 108 End) (text h a u) q" { apply says_l >> { assumption | arith } } { assumption }
qed

theorem kd_v: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 118 End) (text h a u) q ==> line_kind h a u q = 3
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 118 End) (text h a u) q" { apply says_v >> { assumption | arith } } { assumption }
qed

theorem kd_c: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 99 End) (text h a u) q ==> line_kind h a u q = 4
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 99 End) (text h a u) q" { apply says_c >> { assumption | arith } } { assumption }
qed

theorem kd_b: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 98 End) (text h a u) q ==> line_kind h a u q = 5
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 98 End) (text h a u) q" { apply says_b >> { assumption | arith } } { assumption }
qed

theorem kd_tv: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 116 (Byte 118 End)) (text h a u) q ==> line_kind h a u q = 6
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 116 (Byte 118 End)) (text h a u) q" { apply says_tv >> { assumption | arith } } { assumption }
qed

theorem kd_ta: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q ==> line_kind h a u q = 7
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 116 (Byte 97 End)) (text h a u) q" { apply says_ta >> { assumption | arith } } { assumption }
qed

theorem kd_define: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) q ==> line_kind h a u q = 10
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) q" { apply says_define >> { assumption | arith } } { assumption }
qed

theorem kd_deftype: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) q ==> line_kind h a u q = 11
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold_at h3 [line_of_kind_def]; cases h3
  apply iff_to "says (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) q" { apply says_deftype >> { assumption | arith } } { assumption }
qed

theorem back_v: !m b z d e y n h a u w v g t c q p r o. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 118 End) (text h a u) q ==> place 1 (text h a u) q p ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Free (number_of h a u w v g p) o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 3" { apply kd_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Free (number_of h a u w v g p) o = tree (nodes m b z) i"
  { intro
  have kd "line_kind h a u q = 3" { apply kd_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have wh "spec_what_in h a u w v g q = 3" { simp [spec_what_in_def, kind_in_is, kd] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_3 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 3 /\ i < n /\ nodes m b z i 0 = 3 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 118 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have op "tree (nodes m b z) i = Free (nodes m b z i 1) (tree (nodes m b z) (nodes m b z i 3))" { apply open_free "m" "b" "z" "n"; conjs >> assumption }
  have p2 "o = tree (nodes m b z) (nodes m b z i 3)"
  { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  have ps "p = spec_start_of 1 h a u q" { apply place_is; assumption }
  have mk "number_of h a u w v g (spec_start_of 1 h a u q) = entry h a u w v g (spec_start_of 1 h a u q)" { apply number_known; have wb "~(word_at h a u w v g q 1 = 4294967295)" { assumption }; unfold_at wb [word_at_def]; assumption }
  have wc "nodes m b z i 1 = word_at h a u w v g q 1" { assumption }
  rewrite [op, ps, mk, wc, word_at_def, p2]
  }
  apply back_zero >> assumption
qed

theorem back_b: !m b z d e y n h a u w v g t c q r o v2. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 98 End) (text h a u) q ==> number_at (text h a u) q 1 v2 ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Bound v2 o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 5" { apply kd_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Bound v2 o = tree (nodes m b z) i"
  { intro
  have kd "line_kind h a u q = 5" { apply kd_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have wh "spec_what_in h a u w v g q = 5" { simp [spec_what_in_def, kind_in_is, kd] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_5 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 5 /\ i < n /\ nodes m b z i 0 = 5 /\ nodes m b z i 1 = spec_ref_in h a u q 1" { apply crown_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 98 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 1 (spec_ref_in h a u q 1) /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have op "tree (nodes m b z) i = Bound (nodes m b z i 1) (tree (nodes m b z) (nodes m b z i 3))" { apply open_bound "m" "b" "z" "n"; conjs >> assumption }
  have p2 "o = tree (nodes m b z) (nodes m b z i 3)"
  { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  have vv "v2 = spec_ref_in h a u q 1" { unfold [spec_ref_in_def]; apply number_read; conjs >> { assumption | arith } }
  have wc "nodes m b z i 1 = spec_ref_in h a u q 1" { assumption }; rewrite [op, vv, wc, p2]
  }
  apply back_zero >> assumption
qed

theorem arrow_left: !a b c d. Arrow a b = Arrow c d ==> a = c
proof intro; simp_at h1 []; assumption qed

theorem back_a: !m b z d e y n h a u w v g t c q r o r2 k. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 97 End) (text h a u) q ==> refers is_term (text h a u) q 1 r ==> back m b z d e y n h a u w v g t r 0 o ==> refers is_term (text h a u) q 2 r2 ==> back m b z d e y n h a u w v g t r2 0 k ==> back m b z d e y n h a u w v g t q 0 (Comb o k)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 1" { apply kd_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Comb o k = tree (nodes m b z) i"
  { intro
  have kd "line_kind h a u q = 1" { apply kd_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have wh "spec_what_in h a u w v g q = 6" { simp [spec_what_in_def, kind_in_is, kd] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_6 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 6 /\ i < n /\ nodes m b z i 0 = 6" { apply crown_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 97 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 1 (spec_ref_in h a u q 1) /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have op "tree (nodes m b z) i = Comb (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_comb "m" "b" "z" "n"; conjs >> assumption }
  have p1 "o = tree (nodes m b z) (nodes m b z i 1)"
  { apply use_term "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "1" "r" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  have p2 "k = tree (nodes m b z) (nodes m b z i 2)"
  { apply use_term "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r2" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  rewrite [op, p1, p2]
  }
  apply back_zero >> assumption
qed

theorem back_l: !m b z d e y n h a u w v g t c q r o1 o2 r2 k. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 108 End) (text h a u) q ==> refers is_type (text h a u) q 1 r ==> back m b z d e y n h a u w v g t r 0 (Arrow o1 o2) ==> refers is_term (text h a u) q 2 r2 ==> back m b z d e y n h a u w v g t r2 0 k ==> back m b z d e y n h a u w v g t q 0 (Lam o1 k)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 2" { apply kd_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Lam o1 k = tree (nodes m b z) i"
  { intro
  have kd "line_kind h a u q = 2" { apply kd_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have wh "spec_what_in h a u w v g q = 7" { simp [spec_what_in_def, kind_in_is, kd] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_7 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 7 /\ i < n /\ nodes m b z i 0 = 7" { apply crown_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 108 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 1 (spec_ref_in h a u q 1) /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  note pl parts_lam "m" "b" "z" "i"
  have k1 "nodes m b z i 1 < i" { cases pl; assumption }
  have k2 "nodes m b z i 2 < i" { cases pl; assumption }
  have k3 "nodes m b z i 3 < i" { cases pl; assumption }
  have k4 "3 <= nodes m b z (nodes m b z i 2) 0" { cases pl; assumption }
  have k5 "nodes m b z (nodes m b z i 2) 0 <= 7" { cases pl; assumption }
  have k6 "nodes m b z (nodes m b z i 3) 0 = 2" { cases pl; assumption }
  have k7 "nodes m b z (nodes m b z i 3) 1 = nodes m b z i 1" { cases pl; assumption }
  have k8 "nodes m b z (nodes m b z i 3) 2 = nodes m b z (nodes m b z i 2) 3" { cases pl; assumption }
  have op "tree (nodes m b z) i = Lam (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_lam "m" "b" "z" "n"; conjs >> assumption }
  have p1 "(Arrow o1 o2) = tree (nodes m b z) (nodes m b z i 3)"
  { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "1" "r" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  have p2 "k = tree (nodes m b z) (nodes m b z i 2)"
  { apply use_term "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r2" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  have ar "tree (nodes m b z) (nodes m b z i 3) = Arrow (tree (nodes m b z) (nodes m b z (nodes m b z i 3) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z i 3) 2))" { apply open_arrow "m" "b" "z" "n"; conjs >> { assumption | arith } }
  have ae "Arrow o1 o2 = Arrow (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z (nodes m b z i 3) 2))" { rewrite [p1, ar, k7] }
  have a1 "o1 = tree (nodes m b z) (nodes m b z i 1)" { apply arrow_left "o1" "o2" "tree (nodes m b z) (nodes m b z i 1)" "tree (nodes m b z) (nodes m b z (nodes m b z i 3) 2)"; assumption }
  rewrite [op, a1, p2]
  }
  apply back_zero >> assumption
qed

theorem back_tv: !m b z d e y n h a u w v g t c q p. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 116 (Byte 118 End)) (text h a u) q ==> place 1 (text h a u) q p ==> back m b z d e y n h a u w v g t q 0 (Tyvar (number_of h a u w v g p))
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 6" { apply kd_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Tyvar (number_of h a u w v g p) = tree (nodes m b z) i"
  { intro
  have kd "line_kind h a u q = 6" { apply kd_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have wh "spec_what_in h a u w v g q = 0" { simp [spec_what_in_def, kind_in_is, kd] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_0 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 0 /\ i < n /\ nodes m b z i 0 = 0 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 116 (Byte 118 End)) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ closes_at (text h a u) q 1" { apply line_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have op "tree (nodes m b z) i = Tyvar (nodes m b z i 1)" { apply open_tyvar "m" "b" "z" "n"; conjs >> assumption }
  have ps "p = spec_start_of 1 h a u q" { apply place_is; assumption }
  have mk "number_of h a u w v g (spec_start_of 1 h a u q) = entry h a u w v g (spec_start_of 1 h a u q)" { apply number_known; have wb "~(word_at h a u w v g q 1 = 4294967295)" { assumption }; unfold_at wb [word_at_def]; assumption }
  have wc "nodes m b z i 1 = word_at h a u w v g q 1" { assumption }
  rewrite [op, ps, mk, wc, word_at_def]
  }
  apply back_zero >> assumption
qed

