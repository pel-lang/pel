theorem suits_const_open: !m b z d e y l i r. spec_suits_const m b z d e y l i r = 1 ==>
  r = 28 /\ spec_at_cell m b z (i * 8 + 1) = 0 /\ spec_at_cell m b z (i * 8 + 2) = 0 \/ r = 31 /\ spec_at_cell m b z (i * 8 + 1) = 1 /\ spec_at_cell m b z (i * 8 + 2) = 0 \/
  ~(l = 0) /\ r = 32 /\ spec_at_cell m b z (i * 8 + 1) = 2 /\ spec_at_cell m b z (i * 8 + 2) = 0 \/ ~(l = 0) /\ r = 33 /\ spec_at_cell m b z (i * 8 + 1) = 3 /\ spec_at_cell m b z (i * 8 + 2) = 0 \/
  ~(spec_free_name r l = 0) /\ ~(spec_at_cell d e y (r * 4 + 2) = 0) /\ spec_at_cell m b z (i * 8 + 1) = spec_at_cell d e y (r * 4 + 1) /\ spec_at_cell m b z (i * 8 + 2) = spec_at_cell d e y (r * 4 + 2)
proof
  intro
  by_cases "r = 28" { left; simp_at h1 [spec_suits_const_def, h2, yes]; conjs >> assumption } right
  by_cases "r = 31" { left; simp_at h1 [spec_suits_const_def, h2, h3, yes]; conjs >> assumption } right
  by_cases "l = 0" { right; right; simp_at h1 [spec_suits_const_def, h2, h3, h4, yes]; simp [spec_free_name_def, h2, h3, h4]; conjs >> { assumption | { probe; fail } } }
  by_cases "r = 32" { left; simp_at h1 [spec_suits_const_def, h2, h3, h4, h5, yes]; conjs >> assumption } right
  by_cases "r = 33" { left; simp_at h1 [spec_suits_const_def, h2, h3, h4, h5, h6, yes]; conjs >> assumption } right
  simp_at h1 [spec_suits_const_def, h2, h3, h4, h5, h6, yes]; simp [spec_free_name_def, h2, h3, h4, h5, h6]; conjs >> { assumption | { probe; fail } }
qed

theorem told_c: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 4 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have li "line_of_kind (Byte 99 End) (text h a u) q /\ place 1 (text h a u) q (spec_start_of 1 h a u q) /\ place 2 (text h a u) q (spec_start_of 2 h a u q) /\ closes_at (text h a u) q 2 /\ number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { apply line_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have wh "spec_what_in h a u w v g q = 4" { simp [spec_what_in_def, kind_in_is, h5] }
  note rd read_4 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  have cr "spec_what_in h a u w v g q = 4 /\ i < n /\ nodes m b z i 0 = 4 /\ spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }; cases cr
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have ki "nodes m b z i 3 < i /\ (~(nodes m b z i 2 = 0) ==> nodes m b z i 1 < i)" { apply kids_con >> assumption }; cases ki
  have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 3))" { apply open_con "m" "b" "z" "n"; conjs >> assumption }
  have p2 "?r. refers is_type (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 3))"
  { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h5] } | { simp [h5, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } } }
  cases p2
  note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "word_at h a u w v g q 1"
  cases so
  { have n1 "nodes m b z i 1 = 0" { arith }; have n2 "nodes m b z i 2 = 0" { arith }
    have sa "says (Byte 61 End) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 28" { apply is_eq "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    have oo "tree (nodes m b z) i = Con 0 (Prim 0) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n1, n2] }
    
    rewrite [oo]; apply writes_rule13 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "spec_start_of 1 h a u q"; conjs >> { assumption | { probe; fail } } }
  { have n1 "nodes m b z i 1 = 1" { arith }; have n2 "nodes m b z i 2 = 0" { arith }
    have sa "says (Byte 64 End) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 31" { apply is_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    have oo "tree (nodes m b z) i = Con 0 (Prim 1) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n1, n2] }
    
    rewrite [oo]; apply writes_rule14 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "spec_start_of 1 h a u q"; conjs >> { assumption | { probe; fail } } }
  { have n1 "nodes m b z i 1 = 2" { arith }; have n2 "nodes m b z i 2 = 0" { arith }
    have sa "says (Byte 37 (Byte 83 End)) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 32" { apply is_pair "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    have oo "tree (nodes m b z) i = Con 0 (Prim 2) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n1, n2] }
    have lt "q < 17008" { by_cases "q < 17008" { assumption } have m0 "spec_mode_at q = 0" { have nl "~(q < 17008)" { assumption }; simp [spec_mode_at_def, nl] }; absurd }
    rewrite [oo]; apply writes_rule15 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "spec_start_of 1 h a u q"; conjs >> { assumption | { probe; fail } } }
  { have n1 "nodes m b z i 1 = 3" { arith }; have n2 "nodes m b z i 2 = 0" { arith }
    have sa "says (Byte 37 (Byte 90 End)) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 33" { apply is_none "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    have oo "tree (nodes m b z) i = Con 0 (Prim 3) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n1, n2] }
    have lt "q < 17008" { by_cases "q < 17008" { assumption } have m0 "spec_mode_at q = 0" { have nl "~(q < 17008)" { assumption }; simp [spec_mode_at_def, nl] }; absurd }
    rewrite [oo]; apply writes_rule16 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "spec_start_of 1 h a u q"; conjs >> { assumption | { probe; fail } } }
  have ks "?x. x < q /\ starts (text h a u) x /\ (line_kind h a u x = 10 /\ word_at h a u w v g x 1 = word_at h a u w v g q 1 \/ line_kind h a u x = 11 /\ word_at h a u w v g x 2 = word_at h a u w v g q 1 \/ line_kind h a u x = 11 /\ word_at h a u w v g x 3 = word_at h a u w v g q 1)" { apply known_const "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }; cases ks
  cases h34
  { have ld "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { apply line_define "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    have pd "place 1 (text h a u) x (spec_start_of 1 h a u x)" { cases ld; assumption }; have kl "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x" { cases ld; assumption }; have cl "closes_at (text h a u) x 2" { cases ld; assumption }; have nx "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { cases ld; assumption }
    have lb "spec_last_byte h a u x = 10" { apply line_byte "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h34] } } }
    have dl "spec_def_line h a u x = 1" { simp [spec_def_line_def, lb, kind_in_is, h34] }
    have wx "word_at h a u w v g x 1 = word_at h a u w v g q 1" { assumption }
    have st "spec_stands m b z d e y n h a u w v g x (word_at h a u w v g x 1) = 1" { apply def_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }; simp_at st [wx]
    note so stands_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g q 1"; cases so
    have c2 "spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 2) = 1" { assumption }
    have n2 "nodes m b z i 2 = 1" { arith }; have nz "~(nodes m b z i 2 = 0)" { rewrite [n2]; simp }
    have l1 "nodes m b z i 1 < i" { apply h25; assumption }
    have kn "nodes m b z i 1 = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 1)" { arith }
    have p3 "?r. refers is_term (text h a u) x 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 1))"
    { apply term_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "4294967295" >> { assumption | arith | { apply h2; assumption } | { simp [h34] } | { simp [h34, points_def] } | { rewrite [kn]; assumption } | { probe; fail } } }
    cases p3
    have nb "named_by (text h a u) q 1 x 1" { apply named_same_by "h" "a" "u" "w" "v" "g" >> { assumption | arith } }
    have oo "tree (nodes m b z) i = Con 1 (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n2] }
    rewrite [oo]; apply writes_rule17 "(text h a u)" "number_of h a u w v g" "17008" "q" "x" "r'" "r"; conjs >> { assumption | { probe; fail } } }
  { have ld "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ place 4 (text h a u) x (spec_start_of 4 h a u x) /\ place 5 (text h a u) x (spec_start_of 5 h a u x) /\ closes_at (text h a u) x 5 /\ number_at (text h a u) x 4 (spec_ref_in h a u x 4) /\ number_at (text h a u) x 5 (spec_ref_in h a u x 5)" { apply line_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    have pd "place 2 (text h a u) x (spec_start_of 2 h a u x)" { cases ld; assumption }; have kl "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { cases ld; assumption }
    have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; simp_at rp [ro]
    have wx "word_at h a u w v g x 2 = word_at h a u w v g q 1" { assumption }; have e2 "spec_entered d e y (word_at h a u w v g q 1) (spec_kind_node d e y (word_at h a u w v g x 1)) 2 = 1" { assumption }; simp_at e2 [spec_entered_def, yes]
    have n2 "nodes m b z i 2 = 2" { arith }; have nz "~(nodes m b z i 2 = 0)" { rewrite [n2]; simp }
    have l1 "nodes m b z i 1 < i" { apply h25; assumption }
    have kn "spec_kind_node d e y (word_at h a u w v g x 1) = nodes m b z i 1" { arith }
    have td "writes (text h a u) (number_of h a u w v g) 17008 x 0 (tree (nodes m b z) (nodes m b z i 1)) /\ nodes m b z i 1 < n /\ nodes m b z (nodes m b z i 1) 0 = 18 /\ nodes m b z (nodes m b z i 1) 3 = word_at h a u w v g x 1"
    { apply told_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith | { intro; apply h2; arith } } }; cases td
    have nb "named_by (text h a u) q 1 x 2" { apply named_same_by "h" "a" "u" "w" "v" "g" >> { assumption | arith } }
    have oo "tree (nodes m b z) i = Con 2 (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n2] }
    rewrite [oo]; apply writes_rule18 "(text h a u)" "number_of h a u w v g" "17008" "q" "x" "r"; conjs >> { assumption | { probe; fail } } }
  { have ld "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ place 4 (text h a u) x (spec_start_of 4 h a u x) /\ place 5 (text h a u) x (spec_start_of 5 h a u x) /\ closes_at (text h a u) x 5 /\ number_at (text h a u) x 4 (spec_ref_in h a u x 4) /\ number_at (text h a u) x 5 (spec_ref_in h a u x 5)" { apply line_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    have pd "place 3 (text h a u) x (spec_start_of 3 h a u x)" { cases ld; assumption }; have kl "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { cases ld; assumption }
    have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; simp_at rp [ro]
    have wx "word_at h a u w v g x 3 = word_at h a u w v g q 1" { assumption }; have e2 "spec_entered d e y (word_at h a u w v g q 1) (spec_kind_node d e y (word_at h a u w v g x 1)) 3 = 1" { assumption }; simp_at e2 [spec_entered_def, yes]
    have n2 "nodes m b z i 2 = 3" { arith }; have nz "~(nodes m b z i 2 = 0)" { rewrite [n2]; simp }
    have l1 "nodes m b z i 1 < i" { apply h25; assumption }
    have kn "spec_kind_node d e y (word_at h a u w v g x 1) = nodes m b z i 1" { arith }
    have td "writes (text h a u) (number_of h a u w v g) 17008 x 0 (tree (nodes m b z) (nodes m b z i 1)) /\ nodes m b z i 1 < n /\ nodes m b z (nodes m b z i 1) 0 = 18 /\ nodes m b z (nodes m b z i 1) 3 = word_at h a u w v g x 1"
    { apply told_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith | { intro; apply h2; arith } } }; cases td
    have nb "named_by (text h a u) q 1 x 3" { apply named_same_by "h" "a" "u" "w" "v" "g" >> { assumption | arith } }
    have oo "tree (nodes m b z) i = Con 3 (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 3))" { rewrite [op]; simp [n2] }
    rewrite [oo]; apply writes_rule19 "(text h a u)" "number_of h a u w v g" "17008" "q" "x" "r"; conjs >> { assumption | { probe; fail } } }
qed
