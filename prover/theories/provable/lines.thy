define begins_line (h:num -> num) a u t x = (x < t /\ starts (text h a u) x);

theorem line_a: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 1 ==>
  line_of_kind (Byte 97 End) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 1 (spec_ref_in h a u x 1) /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 97" { have q "kind_of (spec_key h a u x) = 1" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_a]; assumption }
  have co "spec_code (spec_key h a u x) = 321" { rewrite [k, code_97] }
  have f0 "spec_form_in h a u x 0 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_a; cases ff; assumption }
  have n0 "number_at (text h a u) x 1 (spec_ref_in h a u x 1)" { note g h11 "0"; simp_at g [f0]; { assumption | { apply g; arith } } }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_a; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 97 End) (text h a u) x <=> line_kind h a u x = 1" { apply says_a >> { assumption | arith } }
  have sz "says (Byte 97 End) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_l: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 2 ==>
  line_of_kind (Byte 108 End) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 1 (spec_ref_in h a u x 1) /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 108" { have q "kind_of (spec_key h a u x) = 2" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_l]; assumption }
  have co "spec_code (spec_key h a u x) = 322" { rewrite [k, code_108] }
  have f0 "spec_form_in h a u x 0 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_l; cases ff; assumption }
  have n0 "number_at (text h a u) x 1 (spec_ref_in h a u x 1)" { note g h11 "0"; simp_at g [f0]; { assumption | { apply g; arith } } }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_l; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 108 End) (text h a u) x <=> line_kind h a u x = 2" { apply says_l >> { assumption | arith } }
  have sz "says (Byte 108 End) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_v: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 3 ==>
  line_of_kind (Byte 118 End) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 118" { have q "kind_of (spec_key h a u x) = 3" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_v]; assumption }
  have co "spec_code (spec_key h a u x) = 387" { rewrite [k, code_118] }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_v; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 118 End) (text h a u) x <=> line_kind h a u x = 3" { apply says_v >> { assumption | arith } }
  have sz "says (Byte 118 End) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_c: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 4 ==>
  line_of_kind (Byte 99 End) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 99" { have q "kind_of (spec_key h a u x) = 4" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_c]; assumption }
  have co "spec_code (spec_key h a u x) = 388" { rewrite [k, code_99] }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_c; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 99 End) (text h a u) x <=> line_kind h a u x = 4" { apply says_c >> { assumption | arith } }
  have sz "says (Byte 99 End) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_b: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 5 ==>
  line_of_kind (Byte 98 End) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 1 (spec_ref_in h a u x 1) /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 98" { have q "kind_of (spec_key h a u x) = 5" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_b]; assumption }
  have co "spec_code (spec_key h a u x) = 325" { rewrite [k, code_98] }
  have f0 "spec_form_in h a u x 0 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_b; cases ff; assumption }
  have n0 "number_at (text h a u) x 1 (spec_ref_in h a u x 1)" { note g h11 "0"; simp_at g [f0]; { assumption | { apply g; arith } } }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_b; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 98 End) (text h a u) x <=> line_kind h a u x = 5" { apply says_b >> { assumption | arith } }
  have sz "says (Byte 98 End) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_tv: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 6 ==>
  line_of_kind (Byte 116 (Byte 118 End)) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ closes_at (text h a u) x 1
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 1" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 29814" { have q "kind_of (spec_key h a u x) = 6" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_tv]; assumption }
  have co "spec_code (spec_key h a u x) = 134" { rewrite [k, code_29814] }
  have sy "says (Byte 116 (Byte 118 End)) (text h a u) x <=> line_kind h a u x = 6" { apply says_tv >> { assumption | arith } }
  have sz "says (Byte 116 (Byte 118 End)) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_define: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 10 ==>
  line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ closes_at (text h a u) x 2 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 2" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 110386672660069" { have q "kind_of (spec_key h a u x) = 10" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_define]; assumption }
  have co "spec_code (spec_key h a u x) = 394" { rewrite [k, code_110386672660069] }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_define; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have sy "says (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x <=> line_kind h a u x = 10" { apply says_define >> { assumption | arith } }
  have sz "says (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_deftype: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 11 ==>
  line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ place 4 (text h a u) x (spec_start_of 4 h a u x) /\ place 5 (text h a u) x (spec_start_of 5 h a u x) /\ closes_at (text h a u) x 5 /\ number_at (text h a u) x 4 (spec_ref_in h a u x 4) /\ number_at (text h a u) x 5 (spec_ref_in h a u x 5)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 5" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 28258988386250853" { have q "kind_of (spec_key h a u x) = 11" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_deftype]; assumption }
  have co "spec_code (spec_key h a u x) = 23179" { rewrite [k, code_28258988386250853] }
  have f3 "spec_form_in h a u x 3 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_deftype; cases ff; assumption }
  have n3 "number_at (text h a u) x 4 (spec_ref_in h a u x 4)" { note g h11 "3"; simp_at g [f3]; { assumption | { apply g; arith } } }
  have f4 "spec_form_in h a u x 4 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_deftype; cases ff; assumption }
  have n4 "number_at (text h a u) x 5 (spec_ref_in h a u x 5)" { note g h11 "4"; simp_at g [f4]; { assumption | { apply g; arith } } }
  have sy "says (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x <=> line_kind h a u x = 11" { apply says_deftype >> { assumption | arith } }
  have sz "says (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_theorem: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 12 ==>
  line_of_kind (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ closes_at (text h a u) x 3 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2) /\ number_at (text h a u) x 3 (spec_ref_in h a u x 3)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 3" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 32765882169189741" { have q "kind_of (spec_key h a u x) = 12" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_theorem]; assumption }
  have co "spec_code (spec_key h a u x) = 1420" { rewrite [k, code_32765882169189741] }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_theorem; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have f2 "spec_form_in h a u x 2 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_theorem; cases ff; assumption }
  have n2 "number_at (text h a u) x 3 (spec_ref_in h a u x 3)" { note g h11 "2"; simp_at g [f2]; { assumption | { apply g; arith } } }
  have sy "says (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x <=> line_kind h a u x = 12" { apply says_theorem >> { assumption | arith } }
  have sz "says (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_lemma: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 13 ==>
  line_of_kind (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ closes_at (text h a u) x 3 /\ number_at (text h a u) x 2 (spec_ref_in h a u x 2) /\ number_at (text h a u) x 3 (spec_ref_in h a u x 3)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "spec_count u h a u x 0 = 3" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  simp_at h8 [m]; unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 465558138209" { have q "kind_of (spec_key h a u x) = 13" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_lemma]; assumption }
  have co "spec_code (spec_key h a u x) = 1421" { rewrite [k, code_465558138209] }
  have f1 "spec_form_in h a u x 1 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_lemma; cases ff; assumption }
  have n1 "number_at (text h a u) x 2 (spec_ref_in h a u x 2)" { note g h11 "1"; simp_at g [f1]; { assumption | { apply g; arith } } }
  have f2 "spec_form_in h a u x 2 = 1" { unfold [spec_form_in_def]; rewrite [co]; note ff form_lemma; cases ff; assumption }
  have n2 "number_at (text h a u) x 3 (spec_ref_in h a u x 3)" { note g h11 "2"; simp_at g [f2]; { assumption | { apply g; arith } } }
  have sy "says (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x <=> line_kind h a u x = 13" { apply says_lemma >> { assumption | arith } }
  have sz "says (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs >> { assumption | { apply h8; arith } | fail | { probe; fail } }
qed

theorem line_ta: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==>
  line_of_kind (Byte 116 (Byte 97 End)) (text h a u) x /\ (?m. 1 <= m /\ closes_at (text h a u) x m /\ (!j. j <= m ==> place j (text h a u) x (spec_start_of j h a u x)) /\ !j. j < m ==> 0 < j ==> number_at (text h a u) x (j + 1) (spec_ref_in h a u x (j + 1)))
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have r "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1" { apply line_spelled "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { simp [h4] } } }
  cases r; have m "1 <= spec_count u h a u x 0" { simp_at h9 [h4, spec_arity_ok_def, yes]; assumption | arith }
  unfold_at h8 [rightly_def]
  have k "spec_key h a u x = 29793" { have q "kind_of (spec_key h a u x) = 7" { unfold_at h4 [line_kind_def]; assumption }; simp_at q [kind_ta]; assumption }
  have co "spec_code (spec_key h a u x) = 65671" { rewrite [k, code_29793] }
  have sy "says (Byte 116 (Byte 97 End)) (text h a u) x <=> line_kind h a u x = 7" { apply says_ta >> { assumption | arith } }
  have sz "says (Byte 116 (Byte 97 End)) (text h a u) x" { rewrite [sy]; assumption }
  unfold [line_of_kind_def]; conjs { assumption } { assumption }
  exists "spec_count u h a u x 0"; conjs { assumption } { assumption } { assumption }
  intro; have f "spec_form_in h a u x j = 1" { unfold [spec_form_in_def]; rewrite [co]; have e "DIFF j 1 + 1 = j" { diffs; arith }; note g form_ta "DIFF j 1"; simp_at g [e]; assumption }
  apply h11 >> assumption
qed
