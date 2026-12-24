theorem gives_from: !h a u w v g x r. spec_gives h a u w v g x r = 1 ==>
  spec_def_line h a u x = 1 /\ spec_arg_in h a u w v g x 1 = r \/ spec_sort_line h a u x = 1 /\ (spec_arg_in h a u w v g x 1 + 524288 = r \/ spec_arg_in h a u w v g x 2 = r \/ spec_arg_in h a u w v g x 3 = r)
proof
  intro
  by_cases "spec_sort_line h a u x = 1"
  { by_cases "spec_arg_in h a u w v g x 1 + 524288 = r" { right; conjs { assumption } { left; assumption } }
    by_cases "spec_arg_in h a u w v g x 2 = r" { right; conjs { assumption } { right; left; assumption } }
    by_cases "spec_arg_in h a u w v g x 3 = r" { right; conjs { assumption } { right; right; assumption } }
    by_cases "spec_def_line h a u x = 1"
    { by_cases "spec_arg_in h a u w v g x 1 = r" { left; conjs >> assumption } simp_at h1 [spec_gives_def, h2, h3, h4, h5, h6, h7]; absurd }
    simp_at h1 [spec_gives_def, h2, h3, h4, h5, h6]; absurd }
  by_cases "spec_def_line h a u x = 1"
  { by_cases "spec_arg_in h a u w v g x 1 = r" { left; conjs >> assumption } simp_at h1 [spec_gives_def, h2, h3, h4]; absurd }
  simp_at h1 [spec_gives_def, h2, h3]; absurd
qed

theorem given_from: !k h a u w v g r. spec_given k h a u w v g r = 1 ==> ?x. x < k /\ spec_gives h a u w v g x r = 1
proof
  apply num_induct { intro; simp_at h1 [spec_given_0]; absurd }
  intro; have zz "SUC n = n + 1" { arith }; simp_at h2 [zz, spec_given_next]
  by_cases "spec_given n h a u w v g r = 1"
  { have i "?x. x < n /\ spec_gives h a u w v g x r = 1" { apply h1; assumption }; cases i; exists "x"; conjs { arith } { assumption } }
  simp_at h2 [h3, yes]; exists "n"; conjs { arith } { assumption }
qed

theorem line_starts: !h a u x. spec_def_line h a u x = 1 \/ spec_sort_line h a u x = 1 ==> starts (text h a u) x
proof
  intro; have b "spec_last_byte h a u x = 10" { cases h1 { simp_at h1 [spec_def_line_def, yes]; assumption } { simp_at h1 [spec_sort_line_def, yes]; assumption } }
  unfold [starts_def]; right; by_cases "x = 0" { simp_at b [h2, spec_last_byte_def]; absurd }
  exists "DIFF x 1"; have e "x = DIFF x 1 + 1" { diffs; arith }; conjs { assumption } { have f "spec_last_byte h a u (DIFF x 1 + 1) = 10" { have g "DIFF x 1 + 1 = x" { arith }; rewrite [g]; assumption }; have q "spec_last_byte h a u (DIFF x 1 + 1) = (text h a u) (DIFF x 1)" { rewrite [byte_after] }; arith }
qed

theorem def_kind: !h a u x. spec_def_line h a u x = 1 ==> line_kind h a u x = 10
proof intro; simp_at h1 [spec_def_line_def, kind_in_is, yes]; assumption qed

theorem sort_kind: !h a u x. spec_sort_line h a u x = 1 ==> line_kind h a u x = 11
proof intro; simp_at h1 [spec_sort_line_def, kind_in_is, yes]; assumption qed

theorem def_sworn_at: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> spec_def_line h a u q = 1 ==>
  spec_stands m b z d e y n h a u w v g q (word_at h a u w v g q 1) = 1
proof
  intro; have sw "spec_sworn m b z d e y n h a u w v g q = 1" { apply w_sworn "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  note sc sworn_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "q"; simp_at sc [sw, h3]
  have kd "line_kind h a u q = 10" { apply def_kind; assumption }
  have a1 "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply word_define_0; assumption }
  have de "spec_defined m b z d e y n h a u w v g q = 1" { assumption }
  simp_at de [spec_defined_def, a1, yes]; assumption
qed

theorem stands_open: !m b z d e y n h a u w v g q r. spec_stands m b z d e y n h a u w v g q r = 1 ==>
  r < 524288 /\ spec_free_name r (spec_mode_at q) = 1 /\ ~(spec_at_cell d e y (r * 4) = 0) /\ spec_at_cell d e y (r * 4 + 2) = 1 /\ spec_at_cell d e y (r * 4 + 1) < n /\
  spec_means_text 4294967295 m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q 2)) 0 (spec_at_cell d e y (r * 4 + 1)) = 1
proof intro; simp_at h1 [spec_stands_def, yes]; conjs >> assumption qed

theorem declared_by: !m b z d e y n h a u w v g t c q r. world m b z d e y n h a u w v g t c ==> q < t ==> spec_given q h a u w v g r = 1 ==>
  ?x. x < q /\ starts (text h a u) x /\ (line_kind h a u x = 10 /\ word_at h a u w v g x 1 = r /\ r < 524288 \/ line_kind h a u x = 11 /\ word_at h a u w v g x 1 < 524288 /\ word_at h a u w v g x 2 < 524288 /\ word_at h a u w v g x 3 < 524288 /\ (word_at h a u w v g x 1 + 524288 = r \/ word_at h a u w v g x 2 = r \/ word_at h a u w v g x 3 = r))
proof
  intro; have ex "?x. x < q /\ spec_gives h a u w v g x r = 1" { apply given_from; assumption }; cases ex
  have gf "spec_def_line h a u x = 1 /\ spec_arg_in h a u w v g x 1 = r \/ spec_sort_line h a u x = 1 /\ (spec_arg_in h a u w v g x 1 + 524288 = r \/ spec_arg_in h a u w v g x 2 = r \/ spec_arg_in h a u w v g x 3 = r)" { apply gives_from; assumption }
  exists "x"; conjs { assumption } { apply line_starts; cases gf { left; assumption } { right; assumption } }
  cases gf
  { left; have kd "line_kind h a u x = 10" { apply def_kind; assumption }
    have st "spec_stands m b z d e y n h a u w v g x (word_at h a u w v g x 1) = 1" { apply def_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    note so stands_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1"; simp_at so [st]
    have a1 "spec_arg_in h a u w v g x 1 = word_at h a u w v g x 1" { apply word_define_0; assumption }
    have wr "word_at h a u w v g x 1 = r" { arith }; have lt "word_at h a u w v g x 1 < 524288" { assumption }; conjs >> { assumption | arith } }
  right; have kd "line_kind h a u x = 11" { apply sort_kind; assumption }
  have st "starts (text h a u) x" { apply line_starts; right; assumption }
  have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; simp_at rp [ro]
  have e2 "spec_entered d e y (word_at h a u w v g x 2) (spec_kind_node d e y (word_at h a u w v g x 1)) 2 = 1" { assumption }; simp_at e2 [spec_entered_def, yes]
  have e3 "spec_entered d e y (word_at h a u w v g x 3) (spec_kind_node d e y (word_at h a u w v g x 1)) 3 = 1" { assumption }; simp_at e3 [spec_entered_def, yes]
  have a1 "spec_arg_in h a u w v g x 1 = word_at h a u w v g x 1" { apply word_deftype_0; assumption }
  have a2 "spec_arg_in h a u w v g x 2 = word_at h a u w v g x 2" { apply word_deftype_1; assumption }
  have a3 "spec_arg_in h a u w v g x 3 = word_at h a u w v g x 3" { apply word_deftype_2; assumption }
  have gg "spec_arg_in h a u w v g x 1 + 524288 = r \/ spec_arg_in h a u w v g x 2 = r \/ spec_arg_in h a u w v g x 3 = r" { assumption }; simp_at gg [a1, a2, a3]; conjs >> { assumption | { probe; fail } }
qed

theorem known_at: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 4 \/ line_kind h a u q = 7 ==> spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1
proof
  intro; have cl "spec_clean h a u w v g q = 1" { apply line_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; simp_at cl [spec_clean_def, yes]
  have lb "spec_last_byte h a u q = 10" { apply line_byte "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { intro; cases h4 { simp_at h7 [h4]; have no "F" { arith }; absurd } { simp_at h7 [h4]; have no "F" { arith }; absurd } } } }
  have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { cases h4 { apply word_c_0; assumption } { apply word_ta_0; assumption } }
  have sy "spec_says h a u w v g q 1 = 1"
  { by_cases "spec_says h a u w v g q 1 = 1" { assumption }
    cases h4 { simp_at h6 [spec_known_name_def, lb, kind_in_is, h4, h7]; absurd } { simp_at h6 [spec_known_name_def, lb, kind_in_is, h4, h7]; absurd } }
  simp_at sy [spec_says_def, ar, yes]; conjs >> { assumption | { probe; fail } }
qed

theorem known_sort: !m b z d e y n h a u w v g t c q r. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> word_at h a u w v g q 1 = r ==> ~(r = 0) ==> ~(r = 12) ==> ~(r = 30) ==>
  ?x. x < q /\ starts (text h a u) x /\ line_kind h a u x = 11 /\ word_at h a u w v g x 1 = r
proof
  intro; have ka "spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply known_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { right; assumption } } }; cases ka
  have ow "spec_own_sort h a u w v g q r = 1" { by_cases "spec_own_sort h a u w v g q r = 1" { assumption } simp_at h9 [spec_known_name_def, h10, kind_in_is, h4, h12, h5, h13]; absurd }
  simp_at ow [spec_own_sort_def, h6, h7, h8, yes]
  have db "?x. x < q /\ starts (text h a u) x /\ (line_kind h a u x = 10 /\ word_at h a u w v g x 1 = r + 524288 /\ r + 524288 < 524288 \/ line_kind h a u x = 11 /\ word_at h a u w v g x 1 < 524288 /\ word_at h a u w v g x 2 < 524288 /\ word_at h a u w v g x 3 < 524288 /\ (word_at h a u w v g x 1 + 524288 = r + 524288 \/ word_at h a u w v g x 2 = r + 524288 \/ word_at h a u w v g x 3 = r + 524288))" { apply declared_by "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  cases db; have or "line_kind h a u x = 11 /\ word_at h a u w v g x 1 = r"
  { cases h17 { have no "F" { arith }; absurd }
    conjs { assumption } { cases h21 { arith } { have no "F" { arith }; absurd } { have no "F" { arith }; absurd } } }
  cases or; exists "x"; conjs >> assumption
qed

theorem known_const: !m b z d e y n h a u w v g t c q r. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 4 ==> word_at h a u w v g q 1 = r ==> ~(spec_free_name r (spec_mode_at q) = 0) ==>
  ?x. x < q /\ starts (text h a u) x /\ (line_kind h a u x = 10 /\ word_at h a u w v g x 1 = r \/ line_kind h a u x = 11 /\ word_at h a u w v g x 2 = r \/ line_kind h a u x = 11 /\ word_at h a u w v g x 3 = r)
proof
  intro; have ka "spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply known_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { left; assumption } } }; cases ka
  have ow "spec_own_term h a u w v g q r = 1" { by_cases "spec_own_term h a u w v g q r = 1" { assumption } simp_at h7 [spec_known_name_def, h8, kind_in_is, h4, h10, h5, h11]; absurd }
  simp_at ow [spec_own_term_def, h6, yes]
  have db "?x. x < q /\ starts (text h a u) x /\ (line_kind h a u x = 10 /\ word_at h a u w v g x 1 = r /\ r < 524288 \/ line_kind h a u x = 11 /\ word_at h a u w v g x 1 < 524288 /\ word_at h a u w v g x 2 < 524288 /\ word_at h a u w v g x 3 < 524288 /\ (word_at h a u w v g x 1 + 524288 = r \/ word_at h a u w v g x 2 = r \/ word_at h a u w v g x 3 = r))" { apply declared_by "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  cases db; have rl "r < 524288" { assumption }; exists "x"; conjs { assumption } { assumption }
  cases h15 { left; conjs >> assumption }
  right; cases h19 { have no "F" { arith }; absurd } { left; conjs >> assumption } { right; conjs >> assumption }
qed

theorem named_same_by: !h a u w v g q k x j. word_at h a u w v g q k = word_at h a u w v g x j ==> ~(word_at h a u w v g q k = 4294967295) ==> place k (text h a u) q (spec_start_of k h a u q) ==> place j (text h a u) x (spec_start_of j h a u x) ==> named_by (text h a u) q k x j
proof
  intro; unfold [named_by_def]; exists "spec_start_of k h a u q" "spec_start_of j h a u x"; conjs { assumption } { assumption }
  have ne "~(word_at h a u w v g x j = 4294967295)" { arith }
  have a "spec_named h a u (spec_start_of k h a u q) w v g (word_at h a u w v g q k) = 1" { unfold [word_at_def]; apply entry_word; unfold_at h2 [word_at_def]; assumption }
  have b "spec_named h a u (spec_start_of j h a u x) w v g (word_at h a u w v g x j) = 1" { unfold [word_at_def]; apply entry_word; unfold_at ne [word_at_def]; assumption }
  simp_at a [h1]
  apply named_words "h" "a" "u" "spec_start_of k h a u q" "spec_start_of j h a u x" "w" "v" "g" "word_at h a u w v g x j" >> assumption
qed

theorem suits_other: !m b z d e y i r. spec_suits m b z d e y i r = 1 ==> ~(r = 0) ==> ~(r = 12) ==> spec_at_cell m b z (i * 8 + 1) = spec_kind_node d e y r /\ spec_at_cell m b z (i * 8 + 3) = 1
proof
  intro; simp_at h1 [spec_suits_def, h2, h3, yes]; have ad "(r + 524288) * 4 + 1 = r * 4 + 2097153" { arith }
  unfold [spec_kind_node_def]; rewrite [ad]; conjs >> assumption
qed

theorem suits_zero: !m b z d e y i. spec_suits m b z d e y i 0 = 1 ==> spec_at_cell m b z (i * 8 + 1) = 0 /\ spec_at_cell m b z (i * 8 + 3) = 0
proof intro; simp_at h1 [spec_suits_def, yes]; conjs >> assumption qed

theorem suits_ind: !m b z d e y i. spec_suits m b z d e y i 12 = 1 ==> spec_at_cell m b z (i * 8 + 1) = 1 /\ spec_at_cell m b z (i * 8 + 3) = 0
proof intro; simp_at h1 [spec_suits_def, yes]; conjs >> assumption qed

theorem iff_to: !p q. (p <=> q) ==> p ==> q
proof intro; simp_at h1 [h2]; assumption qed

theorem iff_from: !p q. (p <=> q) ==> q ==> p
proof intro; rewrite [h1]; assumption qed

theorem three_words: !h a u q k. 1 <= k ==> closes_at (text h a u) q k ==> (!j. j <= k ==> place j (text h a u) q (spec_start_of j h a u q)) ==> ~(spec_ended h a u q 1 = 1) ==> ~(spec_ended h a u q 2 = 1) ==> spec_ended h a u q 3 = 1 ==> k = 3 /\ closes_at (text h a u) q 3
proof
  intro; have en "spec_ended h a u q k = 1 <=> closes_at (text h a u) q k" { apply ended_closes; apply h3; arith }
  have n1 "~(k = 1)" { intro; simp_at en [h7, h4]; simp_at h2 [h7]; absurd }
  have n2 "~(k = 2)" { intro; simp_at en [h7, h5]; simp_at h2 [h7]; absurd }
  have p3 "place 3 (text h a u) q (spec_start_of 3 h a u q)" { apply h3; arith }
  have e3 "spec_ended h a u q 3 = 1 <=> closes_at (text h a u) q 3" { apply ended_closes; assumption }
  have c3 "closes_at (text h a u) q 3" { simp_at e3 [h6]; assumption }
  have pk "place k (text h a u) q (spec_start_of k h a u q)" { apply h3; arith }
  have le "k <= 3" { apply closes_once "3" "k" "(text h a u)" "q" "spec_start_of k h a u q" >> assumption }
  conjs { arith } { assumption }
qed

theorem plain_list: !m b z d e y n h a u w v g t c f q l. world m b z d e y n h a u w v g t c ==> q < t ==> line_kind h a u q = 7 ==> place 1 (text h a u) q (spec_start_of 1 h a u q) ==> spec_ended h a u q 1 = 1 ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) l = 1 ==> closes_at (text h a u) q 1 /\ tree (nodes m b z) l = Tnil
proof
  intro; have en "spec_ended h a u q 1 = 1 <=> closes_at (text h a u) q 1" { apply ended_closes; assumption }
  have cl "closes_at (text h a u) q 1" { apply iff_to "spec_ended h a u q 1 = 1" >> assumption }
  have em "1 < n /\ nodes m b z 1 0 = 8" { apply w_empty "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases em
  have wn "spec_fine m b z 1 = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have op "tree (nodes m b z) 1 = Tnil" { apply open_nil "m" "b" "z" "n"; conjs >> assumption }
  conjs { assumption }
  note iz num_cases "f"; cases iz { simp_at h6 [h12, spec_means_text_0]; absurd }
  have m1 "spec_means_text (m' + 1) m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) l = 1" { have fe "f = m' + 1" { arith }; simp_at h6 [fe]; have zz "0 + 1 = 1" { arith }; rewrite [zz]; assumption }
  note rd read_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "m'" "q" "0" "l"
  have z "0 + 1 = 1" { arith }
  have l1 "l = 1" { have r2 "spec_ended h a u q (0 + 1) = 1" { rewrite [z]; assumption }; simp_at rd [m1, r2]; assumption }
  rewrite [l1]; assumption
qed

theorem told_ta: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> (!j. j < i ==> listed m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i)
proof
  intro; have li "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q /\ (?m. 1 <= m /\ closes_at (text h a u) q m /\ (!j. j <= m ==> place j (text h a u) q (spec_start_of j h a u q)) /\ !j. j < m ==> 0 < j ==> number_at (text h a u) q (j + 1) (spec_ref_in h a u q (j + 1)))" { apply line_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have ka "spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply known_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { right; assumption } } }
  have wb "~(word_at h a u w v g q 1 = 4294967295)" { cases ka; assumption }; have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { cases ka; assumption }
  have p1 "place 1 (text h a u) q (spec_start_of 1 h a u q)" { apply h11; assumption }
  by_cases "word_at h a u w v g q 1 = 30"
  { have wh "spec_what_in h a u w v g q = 2" { simp [spec_what_in_def, kind_in_is, h6, ar, h13] }
    note rd read_2 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h7]
    have cr "spec_is m b z n i 2 = 1 /\ spec_triple h a u q = 1" { have cx "spec_crown_text m b z d e y (spec_mode_at q) n h a u w v g q i = 1" { assumption }; simp_at cx [spec_crown_text_def, spec_crowned_def, wh, yes]; conjs >> assumption }; cases cr
    have tr "spec_ended h a u q 3 = 1 /\ ~(spec_ended h a u q 2 = 1)" { have ty "spec_triple h a u q = 1" { assumption }; by_cases "spec_ended h a u q 3 = 1" { by_cases "spec_ended h a u q 2 = 1" { simp_at ty [spec_triple_def, h18, h19]; absurd } conjs >> assumption } simp_at ty [spec_triple_def, h18]; absurd }; cases tr
    have e1 "~(spec_ended h a u q 1 = 1)" { apply w_three "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
    have tw "m' = 3 /\ closes_at (text h a u) q 3" { apply three_words >> assumption }; cases tw
    have r2 "number_at (text h a u) q 2 (spec_ref_in h a u q 2)" { have z "1 + 1 = 2" { arith }; note gg h12 "1"; simp_at gg [z, h21]; assumption }
    have r3 "number_at (text h a u) q 3 (spec_ref_in h a u q 3)" { have z "2 + 1 = 3" { arith }; note gg h12 "2"; simp_at gg [z, h21]; assumption }
    have ni "i < n /\ nodes m b z i 0 = 2" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
    have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
    have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
    have ki "nodes m b z i 1 < i /\ nodes m b z i 2 < i" { apply kids_arrow >> assumption }; cases ki
    have op "tree (nodes m b z) i = Arrow (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_arrow "m" "b" "z" "n"; conjs >> assumption }
    have p2 "?r. refers is_type (text h a u) q 2 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 1))"
    { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h6] } | { simp [h6, points_def] } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } } }
    have p3 "?r. refers is_type (text h a u) q 3 r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 2))"
    { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { simp [h6] } | { simp [h6, points_def]; arith } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } } }
    cases p2; cases p3
    have fu "says (Byte 102 (Byte 117 (Byte 110 End))) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 30" { apply is_fun "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    rewrite [op]; apply writes_rule6 "(text h a u)" "number_of h a u w v g" "17008" "q" "r" "r'" "spec_start_of 1 h a u q"; conjs >> { assumption | { probe; fail } } }
  have wh "spec_what_in h a u w v g q = 1" { simp [spec_what_in_def, kind_in_is, h6, ar, h13] }
  note rd read_1 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h7]
  have cr "spec_is m b z n i 1 = 1 /\ spec_suits m b z d e y i (word_at h a u w v g q 1) = 1" { have cx "spec_crown_text m b z d e y (spec_mode_at q) n h a u w v g q i = 1" { assumption }; simp_at cx [spec_crown_text_def, spec_crowned_def, wh, ar, yes]; conjs >> assumption }; cases cr
  have ni "i < n /\ nodes m b z i 0 = 1" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have ki "nodes m b z i 2 < i /\ (~(nodes m b z i 3 = 0) ==> nodes m b z i 1 < i)" { apply kids_tyapp >> assumption }; cases ki
  have op "tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_tyapp "m" "b" "z" "n"; conjs >> assumption }
  have ml "spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) (nodes m b z i 2) = 1" { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; have z "0 + 1 = 1" { arith }; rewrite [z, ce]; assumption }
  have ls "writes (text h a u) (number_of h a u w v g) 17008 q (0 + 1 + 1) (tree (nodes m b z) (nodes m b z i 2))" { apply listed_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "nodes m b z i 2" "f" "q" "0" >> { assumption | { apply h3; assumption } | { intro; apply closes_once "m''" "0 + 1" "(text h a u)" "q" "spec_start_of 1 h a u q" >> { assumption | { have z "0 + 1 = 1" { arith }; rewrite [z]; assumption } } } | { probe; fail } } }
  have ts "0 + 1 + 1 = 2" { arith }; simp_at ls [ts]
  have pl "spec_ended h a u q 1 = 1 ==> closes_at (text h a u) q 1 /\ tree (nodes m b z) (nodes m b z i 2) = Tnil" { intro; apply plain_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> assumption }
  by_cases "word_at h a u w v g q 1 = 0"
  { have e1 "spec_ended h a u q 1 = 1" { apply w_plain "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { left; arith } } }
    have p2 "closes_at (text h a u) q 1 /\ tree (nodes m b z) (nodes m b z i 2) = Tnil" { apply pl; assumption }; cases p2
    have su "spec_at_cell m b z (i * 8 + 1) = 0 /\ spec_at_cell m b z (i * 8 + 3) = 0" { apply suits_zero "m" "b" "z" "d" "e" "y"; have wz "word_at h a u w v g q 1 = 0" { assumption }; simp_at h17 [wz]; assumption }; cases su
    have n1 "nodes m b z i 1 = 0" { arith }; have n3 "nodes m b z i 3 = 0" { arith }
    have bo "tree (nodes m b z) i = Bool" { have nl "tree (nodes m b z) (nodes m b z i 2) = Tnil" { assumption }; rewrite [op]; simp [n1, n3, nl, Bool_def] }
    have fu "says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 0" { apply is_bool "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    rewrite [bo]; apply writes_rule4 "(text h a u)" "number_of h a u w v g" "17008" "q" "spec_start_of 1 h a u q"; conjs >> assumption }
  by_cases "word_at h a u w v g q 1 = 12"
  { have e1 "spec_ended h a u q 1 = 1" { apply w_plain "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { right; arith } } }
    have p2 "closes_at (text h a u) q 1 /\ tree (nodes m b z) (nodes m b z i 2) = Tnil" { apply pl; assumption }; cases p2
    have su "spec_at_cell m b z (i * 8 + 1) = 1 /\ spec_at_cell m b z (i * 8 + 3) = 0" { apply suits_ind "m" "b" "z" "d" "e" "y"; have wz "word_at h a u w v g q 1 = 12" { assumption }; simp_at h17 [wz]; assumption }; cases su
    have n1 "nodes m b z i 1 = 1" { arith }; have n3 "nodes m b z i 3 = 0" { arith }
    have bo "tree (nodes m b z) i = Ind" { have nl "tree (nodes m b z) (nodes m b z i 2) = Tnil" { assumption }; rewrite [op]; simp [n1, n3, nl, Ind_def] }
    have fu "says (Byte 105 (Byte 110 (Byte 100 End))) (text h a u) (spec_start_of 1 h a u q)" { apply iff_to "entry h a u w v g (spec_start_of 1 h a u q) = 12" { apply is_ind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { have ew "entry h a u w v g (spec_start_of 1 h a u q) = word_at h a u w v g q 1" { rewrite [word_at_def] }; arith } }
    rewrite [bo]; apply writes_rule5 "(text h a u)" "number_of h a u w v g" "17008" "q" "spec_start_of 1 h a u q"; conjs >> assumption }
  have su "spec_at_cell m b z (i * 8 + 1) = spec_kind_node d e y (word_at h a u w v g q 1) /\ spec_at_cell m b z (i * 8 + 3) = 1" { apply suits_other >> assumption }; cases su
  have ks "?x. x < q /\ starts (text h a u) x /\ line_kind h a u x = 11 /\ word_at h a u w v g x 1 = word_at h a u w v g q 1" { apply known_sort "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }; cases ks
  have n3 "nodes m b z i 3 = 1" { arith }; have nz "~(nodes m b z i 3 = 0)" { rewrite [n3]; simp }
  have l1 "nodes m b z i 1 < i" { apply h27; assumption }
  have td "writes (text h a u) (number_of h a u w v g) 17008 x 0 (tree (nodes m b z) (nodes m b z i 1)) /\ nodes m b z i 1 < n /\ nodes m b z (nodes m b z i 1) 0 = 18 /\ nodes m b z (nodes m b z i 1) 3 = word_at h a u w v g x 1"
  { apply told_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith | { have wx "word_at h a u w v g x 1 = word_at h a u w v g q 1" { assumption }; rewrite [wx]; arith } | { intro; apply h2; arith } | { probe; fail } } }; cases td
  have ld "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x /\ place 1 (text h a u) x (spec_start_of 1 h a u x) /\ place 2 (text h a u) x (spec_start_of 2 h a u x) /\ place 3 (text h a u) x (spec_start_of 3 h a u x) /\ place 4 (text h a u) x (spec_start_of 4 h a u x) /\ place 5 (text h a u) x (spec_start_of 5 h a u x) /\ closes_at (text h a u) x 5 /\ number_at (text h a u) x 4 (spec_ref_in h a u x 4) /\ number_at (text h a u) x 5 (spec_ref_in h a u x 5)" { apply line_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  have pd "place 1 (text h a u) x (spec_start_of 1 h a u x)" { cases ld; assumption }; have kl "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { cases ld; assumption }
  have nb "named_by (text h a u) q 1 x 1" { apply named_same_by "h" "a" "u" "w" "v" "g" >> { assumption | arith } }
  have ot "tree (nodes m b z) i = Tyapp (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { rewrite [op]; simp [nz] }
  rewrite [ot]; apply writes_rule7 "(text h a u)" "number_of h a u w v g" "17008" "q" "x"; conjs >> { assumption | { probe; fail } }
qed
