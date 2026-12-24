theorem told_v: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 3 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have wh "spec_what_in h a u w v g q = 3" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_3 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  note nn world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i"
  have cr "spec_what_in h a u w v g q = 3 /\ i < n /\ nodes m b z i 0 = 3 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply nn; assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 118 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have ki "nodes m b z i 3 < i" { apply kids_free >> assumption }
  have op "tree (nodes m b z) i = Free (nodes m b z i 1) (tree (nodes m b z) (nodes m b z i 3))" { apply open_free "m" "b" "z" "n"; conjs >> assumption }
  have p2 "?r. refers is_type (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 3))"
  { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p2
  have mp "nodes m b z i 1 = number_of h a u w v g (spec_start_of 1 h a u q)" { have mk "number_of h a u w v g (spec_start_of 1 h a u q) = entry h a u w v g (spec_start_of 1 h a u q)" { apply number_known; have wb "~(word_at h a u w v g q 1 = 4294967295)" { assumption }; unfold_at wb [word_at_def]; assumption }; have wc "nodes m b z i 1 = word_at h a u w v g q 1" { assumption }; rewrite [mk, wc, word_at_def] }
  rewrite [op, mp]; apply writes_rule9 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "(spec_start_of 1 h a u q)" "tree (nodes m b z) (nodes m b z i 3)"; conjs >> { assumption | { rewrite [h11]; assumption } | { probe; fail } }
qed

theorem told_b: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 5 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have wh "spec_what_in h a u w v g q = 5" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_5 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  note nn world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i"
  have cr "spec_what_in h a u w v g q = 5 /\ i < n /\ nodes m b z i 0 = 5 /\ nodes m b z i 1 = spec_ref_in h a u q 1" { apply crown_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply nn; assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 98 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 1 (spec_ref_in h a u q 1) /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have ki "nodes m b z i 3 < i" { apply kids_bound >> assumption }
  have op "tree (nodes m b z) i = Bound (nodes m b z i 1) (tree (nodes m b z) (nodes m b z i 3))" { apply open_bound "m" "b" "z" "n"; conjs >> assumption }
  have p2 "?r. refers is_type (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 3))"
  { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p2
  rewrite [op]; apply writes_rule10 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "nodes m b z i 1" "tree (nodes m b z) (nodes m b z i 3)"; conjs >> { assumption | { rewrite [h11]; assumption } | { probe; fail } }
qed

theorem told_a: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 1 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have wh "spec_what_in h a u w v g q = 6" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_6 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  note nn world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i"
  have cr "spec_what_in h a u w v g q = 6 /\ i < n /\ nodes m b z i 0 = 6" { apply crown_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply nn; assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 97 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 1 (spec_ref_in h a u q 1) /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have ki "nodes m b z i 1 < i /\ nodes m b z i 2 < i" { apply kids_comb >> assumption }; cases ki
  have op "tree (nodes m b z) i = Comb (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_comb "m" "b" "z" "n"; conjs >> assumption }
  have p1 "?r. refers is_term (text h a u) q 1 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 1))"
  { apply term_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p1
  have p2 "?r. refers is_term (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 2))"
  { apply term_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p2
  rewrite [op]; apply writes_rule11 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "r'" "tree (nodes m b z) (nodes m b z i 2)" "tree (nodes m b z) (nodes m b z i 1)"; conjs >> { assumption | { rewrite [h11]; assumption } | { probe; fail } }
qed

theorem told_l: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 2 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have wh "spec_what_in h a u w v g q = 7" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_7 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  note nn world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i"
  have cr "spec_what_in h a u w v g q = 7 /\ i < n /\ nodes m b z i 0 = 7" { apply crown_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply nn; assumption }; cases fi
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
  have p1 "?r. refers is_type (text h a u) q 1 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 3))"
  { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p1
  have p2 "?r. refers is_term (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 2))"
  { apply term_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p2
  have tt "typeof (tree (nodes m b z) (nodes m b z i 2)) = tree (nodes m b z) (nodes m b z (nodes m b z i 2) 3)" { have nt "nodes m b z (nodes m b z i 2) 3 < nodes m b z i 2 /\ typeof (tree (nodes m b z) (nodes m b z i 2)) = tree (nodes m b z) (nodes m b z (nodes m b z i 2) 3)" { apply node_type "m" "b" "z" "n"; conjs >> { assumption | arith } }; cases nt; assumption }
  have ar "tree (nodes m b z) (nodes m b z i 3) = Arrow (tree (nodes m b z) (nodes m b z (nodes m b z i 3) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z i 3) 2))" { apply open_arrow "m" "b" "z" "n"; conjs >> { assumption | arith } }
  have sa "tree (nodes m b z) (nodes m b z i 3) = Arrow (tree (nodes m b z) (nodes m b z i 1)) (typeof (tree (nodes m b z) (nodes m b z i 2)))" { rewrite [ar, tt, k7, k8] }
  have w1 "writes (text h a u) (number_of h a u w v g) 17008 r 0 (Arrow (tree (nodes m b z) (nodes m b z i 1)) (typeof (tree (nodes m b z) (nodes m b z i 2))))" { have sb "Arrow (tree (nodes m b z) (nodes m b z i 1)) (typeof (tree (nodes m b z) (nodes m b z i 2))) = tree (nodes m b z) (nodes m b z i 3)" { rewrite [sa] }; rewrite [sb]; assumption }
  rewrite [op]; apply writes_rule12 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "r'" "tree (nodes m b z) (nodes m b z i 1)" "typeof (tree (nodes m b z) (nodes m b z i 2))" "tree (nodes m b z) (nodes m b z i 2)"; conjs >> { assumption | { rewrite [h11]; assumption } | { probe; fail } }
qed

theorem told_tv: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 6 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have wh "spec_what_in h a u w v g q = 0" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_0 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  note nn world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "i"
  have cr "spec_what_in h a u w v g q = 0 /\ i < n /\ nodes m b z i 0 = 0 /\ nodes m b z i 1 = word_at h a u w v g q 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }
  cases cr; have fi "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply nn; assumption }; cases fi
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have li "line_of_kind (Byte 116 (Byte 118 End)) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ closes_at (text h a u) q 1" { apply line_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have op "tree (nodes m b z) i = Tyvar (nodes m b z i 1)" { apply open_tyvar "m" "b" "z" "n"; conjs >> assumption }
  have mp "nodes m b z i 1 = number_of h a u w v g (spec_start_of 1 h a u q)" { have mk "number_of h a u w v g (spec_start_of 1 h a u q) = entry h a u w v g (spec_start_of 1 h a u q)" { apply number_known; have wb "~(word_at h a u w v g q 1 = 4294967295)" { assumption }; unfold_at wb [word_at_def]; assumption }; have wc "nodes m b z i 1 = word_at h a u w v g q 1" { assumption }; rewrite [mk, wc, word_at_def] }
  rewrite [op, mp]; apply writes_rule3 "(text h a u)" "number_of h a u w v g" "17008" "q" "(spec_start_of 1 h a u q)"; conjs >> { assumption | { rewrite [h11]; assumption } | { probe; fail } }
qed

