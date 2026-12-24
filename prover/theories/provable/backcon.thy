theorem suits_free: !m b z d e y q x i r. spec_suits_const m b z d e y (spec_mode_at q) i r = 1 ==> spec_free_name r (spec_mode_at x) = 1 ==> x < q ==>
  spec_at_cell m b z (i * 8 + 1) = spec_at_cell d e y (r * 4 + 1) /\ spec_at_cell m b z (i * 8 + 2) = spec_at_cell d e y (r * 4 + 2)
proof
  intro; note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "r"
  have mq "~(spec_mode_at q = 0) ==> spec_mode_at x = 1" { intro; by_cases "q < 17008" { have xs "x < 17008" { arith }; simp [spec_mode_at_def, xs] } simp_at h4 [spec_mode_at_def, h5]; absurd }
  cases so
  { have w "r = 28" { assumption }; simp_at h2 [w, spec_free_name_def]; absurd }
  { have w "r = 31" { assumption }; simp_at h2 [w, spec_free_name_def]; absurd }
  { have w "r = 32" { assumption }; have o1 "spec_mode_at x = 1" { apply mq; assumption }; simp_at h2 [w, o1, spec_free_name_def]; absurd }
  { have w "r = 33" { assumption }; have o1 "spec_mode_at x = 1" { apply mq; assumption }; simp_at h2 [w, o1, spec_free_name_def]; absurd }
  conjs >> assumption
qed

theorem c_facts: !m b z d e y n h a u w v g t c f q i r o. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 4 ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==>
  spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o
proof
  intro; have wh "spec_what_in h a u w v g q = 4" { simp [spec_what_in_def, kind_in_is, h4] }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
  note rd read_4 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
  have cr "spec_what_in h a u w v g q = 4 /\ i < n /\ nodes m b z i 0 = 4 /\ spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ ~(word_at h a u w v g q 1 = 4294967295)" { apply crown_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "spec_mode_at q" >> assumption }; cases cr
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 3))" { apply open_con "m" "b" "z" "n"; conjs >> assumption }
  have p2 "o = tree (nodes m b z) (nodes m b z i 3)" { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r" >> { assumption | arith | { simp [h4] } | { simp [h4, points_def] } | { have ce "nodes m b z i 3 = spec_at_cell m b z (i * 8 + 3)" { arith }; rewrite [ce]; assumption } } }
  conjs >> { assumption | { rewrite [op, p2] } }
qed

theorem back_c_eq: !m b z d e y n h a u w v g t c q p r o. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 99 End) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 61 End) (text h a u) p ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 0 (Prim 0) o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 0 (Prim 0) o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have w0 "word_at h a u w v g q 1 = 28" { have en "entry h a u w v g p = 28" { apply iff_from "entry h a u w v g p = 28" "says (Byte 61 End) (text h a u) p" { apply is_eq "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    
    note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "word_at h a u w v g q 1"
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at q) = 0" { rewrite [w0]; simp [spec_free_name_def] }
    have nn "nodes m b z i 1 = 0 /\ nodes m b z i 2 = 0" { cases so >> { { conjs >> arith } | { have no "F" { arith }; absurd } | absurd } }; cases nn
    rewrite [op]; have n1 "nodes m b z i 1 = 0" { assumption }; have n2 "nodes m b z i 2 = 0" { assumption }; simp [n1, n2] }
  apply back_zero >> assumption
qed

theorem back_c_at: !m b z d e y n h a u w v g t c q p r o. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 99 End) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 64 End) (text h a u) p ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 0 (Prim 1) o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 0 (Prim 1) o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have w0 "word_at h a u w v g q 1 = 31" { have en "entry h a u w v g p = 31" { apply iff_from "entry h a u w v g p = 31" "says (Byte 64 End) (text h a u) p" { apply is_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    
    note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "word_at h a u w v g q 1"
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at q) = 0" { rewrite [w0]; simp [spec_free_name_def] }
    have nn "nodes m b z i 1 = 1 /\ nodes m b z i 2 = 0" { cases so >> { { conjs >> arith } | { have no "F" { arith }; absurd } | absurd } }; cases nn
    rewrite [op]; have n1 "nodes m b z i 1 = 1" { assumption }; have n2 "nodes m b z i 2 = 0" { assumption }; simp [n1, n2] }
  apply back_zero >> assumption
qed

theorem back_c_pair: !m b z d e y n h a u w v g t c q p r o. world m b z d e y n h a u w v g t c ==> q < 17008 ==> line_of_kind (Byte 99 End) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 37 (Byte 83 End)) (text h a u) p ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 0 (Prim 2) o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 0 (Prim 2) o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have w0 "word_at h a u w v g q 1 = 32" { have en "entry h a u w v g p = 32" { apply iff_from "entry h a u w v g p = 32" "says (Byte 37 (Byte 83 End)) (text h a u) p" { apply is_pair "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    have m1 "spec_mode_at q = 1" { have lq "q < 17008" { assumption }; simp [spec_mode_at_def, lq] }
    note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "word_at h a u w v g q 1"
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at q) = 0" { rewrite [w0]; simp [spec_free_name_def, m1] }
    have nn "nodes m b z i 1 = 2 /\ nodes m b z i 2 = 0" { cases so >> { { conjs >> arith } | { have no "F" { arith }; absurd } | absurd } }; cases nn
    rewrite [op]; have n1 "nodes m b z i 1 = 2" { assumption }; have n2 "nodes m b z i 2 = 0" { assumption }; simp [n1, n2] }
  apply back_zero >> assumption
qed

theorem back_c_none: !m b z d e y n h a u w v g t c q p r o. world m b z d e y n h a u w v g t c ==> q < 17008 ==> line_of_kind (Byte 99 End) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 37 (Byte 90 End)) (text h a u) p ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 0 (Prim 3) o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 0 (Prim 3) o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have w0 "word_at h a u w v g q 1 = 33" { have en "entry h a u w v g p = 33" { apply iff_from "entry h a u w v g p = 33" "says (Byte 37 (Byte 90 End)) (text h a u) p" { apply is_none "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    have m1 "spec_mode_at q = 1" { have lq "q < 17008" { assumption }; simp [spec_mode_at_def, lq] }
    note so suits_const_open "m" "b" "z" "d" "e" "y" "spec_mode_at q" "i" "word_at h a u w v g q 1"
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at q) = 0" { rewrite [w0]; simp [spec_free_name_def, m1] }
    have nn "nodes m b z i 1 = 3 /\ nodes m b z i 2 = 0" { cases so >> { { conjs >> arith } | { have no "F" { arith }; absurd } | absurd } }; cases nn
    rewrite [op]; have n1 "nodes m b z i 1 = 3" { assumption }; have n2 "nodes m b z i 2 = 0" { assumption }; simp [n1, n2] }
  apply back_zero >> assumption
qed

theorem back_c_def: !m b z d e y n h a u w v g t c q x x2 r o k. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 99 End) (text h a u) q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x ==> x < q ==> named_by (text h a u) q 1 x 1 ==> refers is_term (text h a u) x 2 x2 ==> back m b z d e y n h a u w v g t x2 0 k ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 1 k o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 1 k o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have xt "x < t" { arith }; have xq "x < q" { assumption }; have we "word_at h a u w v g q 1 = word_at h a u w v g x 1" { apply same_entry; assumption }
    have kx "line_kind h a u x = 10" { apply kd_define "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have sx "starts (text h a u) x" { have lk "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x" { assumption }; unfold_at lk [line_of_kind_def]; assumption }
    have lb "spec_last_byte h a u x = 10" { apply line_byte "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [kx] } } }
    have dl "spec_def_line h a u x = 1" { simp [spec_def_line_def, lb, kind_in_is, kx] }
    have st "spec_stands m b z d e y n h a u w v g x (word_at h a u w v g q 1) = 1" { rewrite [we]; apply def_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    note so stands_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g q 1"; cases so
    have sf "spec_at_cell m b z (i * 8 + 1) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 1) /\ spec_at_cell m b z (i * 8 + 2) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 2)" { apply suits_free "m" "b" "z" "d" "e" "y" "q" "x" >> assumption }; cases sf
    have n2 "nodes m b z i 2 = 1" { arith }
    have kt "k = tree (nodes m b z) (nodes m b z i 1)" { have n1 "nodes m b z i 1 = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 1)" { arith }
      apply use_term "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "4294967295" "x" "2" "x2" >> { assumption | arith | { simp [kx] } | { simp [kx, points_def] } | { rewrite [n1]; assumption } } }
    rewrite [op, kt]; simp [n2] }
  apply back_zero >> assumption
qed

theorem back_c_def2: !m b z d e y n h a u w v g t c q x r o k. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 99 End) (text h a u) q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x ==> x < q ==> named_by (text h a u) q 1 x 2 ==> back m b z d e y n h a u w v g t x 0 k ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 2 k o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 2 k o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have xt "x < t" { arith }; have xq "x < q" { assumption }; have we "word_at h a u w v g q 1 = word_at h a u w v g x 2" { apply same_entry; assumption }
    have kx "line_kind h a u x = 11" { apply kd_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have sx "starts (text h a u) x" { have lk "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { assumption }; unfold_at lk [line_of_kind_def]; assumption }
    have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; cases rp
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at x) = 1" { rewrite [we]; assumption }
    have en "spec_entered d e y (word_at h a u w v g q 1) (spec_kind_node d e y (word_at h a u w v g x 1)) 2 = 1" { rewrite [we]; assumption }; simp_at en [spec_entered_def, yes]
    have sf "spec_at_cell m b z (i * 8 + 1) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 1) /\ spec_at_cell m b z (i * 8 + 2) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 2)" { apply suits_free "m" "b" "z" "d" "e" "y" "q" "x" >> assumption }; simp_at sf [we]
    have n2 "nodes m b z i 2 = 2" { arith }
    have kt "k = tree (nodes m b z) (nodes m b z i 1)" { have bm "k = tree (nodes m b z) (spec_kind_node d e y (word_at h a u w v g x 1))" { apply back_made "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "x" "k" >> assumption }
      have n1 "nodes m b z i 1 = spec_kind_node d e y (word_at h a u w v g x 1)" { arith }; rewrite [bm, n1] }
    rewrite [op, kt]; simp [n2] }
  apply back_zero >> assumption
qed

theorem back_c_def3: !m b z d e y n h a u w v g t c q x r o k. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 99 End) (text h a u) q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x ==> x < q ==> named_by (text h a u) q 1 x 3 ==> back m b z d e y n h a u w v g t x 0 k ==> refers is_type (text h a u) q 2 r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q 0 (Con 3 k o)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Con 3 k o = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 4" { apply kd_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have cf "spec_suits_const m b z d e y (spec_mode_at q) i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { apply c_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "i" "r" "o" >> assumption }; cases cf
    have op "tree (nodes m b z) i = Con (nodes m b z i 2) (if nodes m b z i 2 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) o" { assumption }
    have xt "x < t" { arith }; have xq "x < q" { assumption }; have we "word_at h a u w v g q 1 = word_at h a u w v g x 3" { apply same_entry; assumption }
    have kx "line_kind h a u x = 11" { apply kd_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have sx "starts (text h a u) x" { have lk "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { assumption }; unfold_at lk [line_of_kind_def]; assumption }
    have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; cases rp
    have fr "spec_free_name (word_at h a u w v g q 1) (spec_mode_at x) = 1" { rewrite [we]; assumption }
    have en "spec_entered d e y (word_at h a u w v g q 1) (spec_kind_node d e y (word_at h a u w v g x 1)) 3 = 1" { rewrite [we]; assumption }; simp_at en [spec_entered_def, yes]
    have sf "spec_at_cell m b z (i * 8 + 1) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 1) /\ spec_at_cell m b z (i * 8 + 2) = spec_at_cell d e y (word_at h a u w v g q 1 * 4 + 2)" { apply suits_free "m" "b" "z" "d" "e" "y" "q" "x" >> assumption }; simp_at sf [we]
    have n2 "nodes m b z i 2 = 3" { arith }
    have kt "k = tree (nodes m b z) (nodes m b z i 1)" { have bm "k = tree (nodes m b z) (spec_kind_node d e y (word_at h a u w v g x 1))" { apply back_made "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "x" "k" >> assumption }
      have n1 "nodes m b z i 1 = spec_kind_node d e y (word_at h a u w v g x 1)" { arith }; rewrite [bm, n1] }
    rewrite [op, kt]; simp [n2] }
  apply back_zero >> assumption
qed

