theorem listed_at: !m b z d e y n h a u w v g t i f q p. listed m b z d e y n h a u w v g t i ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> (!m'. closes_at (text h a u) q m' ==> p + 1 <= m') ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q (p + 1 + 1) (tree (nodes m b z) i)
proof intro; unfold_at h1 [listed_def]; apply h1 "f" >> assumption qed

theorem place_down: !d k s x p. place (k + d) s x p ==> ?q. place k s x q
proof
  apply num_induct { intro; have z "k + 0 = k" { arith }; simp_at h1 [z]; exists "p"; assumption }
  intro; have z "k + SUC n = SUC (k + n)" { arith }; simp_at h2 [z, place_next]; apply h1 "k" "s" "x" "q"; assumption
qed

theorem closes_once: !k j s x p. closes_at s x k ==> place j s x p ==> j <= k
proof
  intro; by_cases "j <= k" { assumption }
  have e "j = SUC k + DIFF j (SUC k)" { diffs; arith }
  have d "?q. place (SUC k) s x q" { apply place_down "DIFF j (SUC k)" "SUC k" "s" "x" "p"; have f "SUC k + DIFF j (SUC k) = j" { arith }; rewrite [f]; assumption }
  cases d; simp_at h4 [place_next]; unfold_at h1 [closes_at_def]
  have a "q' = p'" { apply place_unique "k" "s" "x" >> { conjs >> assumption | assumption } }; simp_at h5 [a]
  have b "x' = n" { apply wide_one "s" "p'" >> { conjs >> assumption | assumption } }; simp_at h6 [a, b, h10]; { absurd | { have no "F" { arith }; absurd } }
qed

theorem ended_closes: !h a u x k. place k (text h a u) x (spec_start_of k h a u x) ==> (spec_ended h a u x k = 1 <=> closes_at (text h a u) x k)
proof
  intro; split
  { intro; apply closes_start { assumption } { by_cases "spec_last_byte h a u (spec_start_of (k + 1) h a u x) = 10" { assumption } simp_at h2 [spec_ended_def, h3]; absurd } }
  intro; have c "spec_last_byte h a u (spec_start_of (k + 1) h a u x) = 10" { apply closes_is; assumption }; simp [spec_ended_def, c]
qed

theorem told_list: !m b z d e y n h a u w v g t c f q p i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> (!j. j < i ==> listed m b z d e y n h a u w v g t j) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==>
  (!mm. closes_at (text h a u) q mm ==> p + 1 <= mm) ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==>
  writes (text h a u) (number_of h a u w v g) 17008 q (p + 1 + 1) (tree (nodes m b z) i)
proof
  intro; have li "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q /\ (?m. 1 <= m /\ closes_at (text h a u) q m /\ (!j. j <= m ==> place j (text h a u) q (spec_start_of j h a u q)) /\ !j. j < m ==> 0 < j ==> number_at (text h a u) q (j + 1) (spec_ref_in h a u q (j + 1)))" { apply line_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases li
  have le "p + 1 <= m'" { apply h7; assumption }
  have pl "place (p + 1) (text h a u) q (spec_start_of (p + 1) h a u q)" { apply h12; assumption }
  have en "spec_ended h a u q (p + 1) = 1 <=> closes_at (text h a u) q (p + 1)" { apply ended_closes; assumption }
  have em "1 < n /\ nodes m b z 1 0 = 8" { apply w_empty "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases em
  note rd read_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "p" "i"; simp_at rd [h8]; cases h16
  { have wn "spec_fine m b z 1 = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
    have op "tree (nodes m b z) 1 = Tnil" { apply open_nil "m" "b" "z" "n"; conjs >> assumption }
    have s1 "p + 1 + 1 = SUC (p + 1)" { arith }; have z "i = 1" { assumption }; rewrite [z, op, s1]; apply writes_rule1; assumption }
  have ni "i < n /\ nodes m b z i 0 = 17" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have op "tree (nodes m b z) i = Tcons (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_tcons "m" "b" "z" "n"; conjs >> assumption }
  have ki "nodes m b z i 1 < i /\ nodes m b z i 2 < i" { apply kids_tcons >> assumption }; cases ki
  have ne "~(p + 1 = m')" { intro; have z "closes_at (text h a u) q (p + 1)" { have e "p + 1 = m'" { assumption }; rewrite [e]; assumption }; absurd }
  have p2 "?r. refers is_type (text h a u) q (p + 1 + 1) r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) (nodes m b z i 1))"
  { apply type_part "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { apply h2; assumption } | { apply h13; arith } | { simp [h6] } | { simp [h6, points_def]; arith } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } | { probe; fail } } }
  cases p2
  have p3 "writes (text h a u) (number_of h a u w v g) 17008 q (p + 1 + 1 + 1) (tree (nodes m b z) (nodes m b z i 2))"
  { have lm "!k. closes_at (text h a u) q k ==> p + 1 + 1 <= k" { intro; have a "p + 1 <= k" { apply h7; assumption }; by_cases "p + 1 = k" { have z "closes_at (text h a u) q (p + 1)" { have e "p + 1 = k" { assumption }; rewrite [e]; assumption }; absurd } arith }
    have ls "listed m b z d e y n h a u w v g t (nodes m b z i 2)" { apply h3; assumption }; apply listed_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "nodes m b z i 2" "f" "q" "p + 1" >> { assumption | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } |
      { intro; have a "p + 1 <= mm" { apply h7; assumption }; by_cases "p + 1 = mm" { have z "closes_at (text h a u) q (p + 1)" { have e "p + 1 = mm" { assumption }; rewrite [e]; assumption }; absurd } arith } | { probe; fail } } }
  have s1 "p + 1 + 1 = SUC (p + 1)" { arith }; have s2 "p + 1 + 1 + 1 = SUC (SUC (p + 1))" { arith }
  rewrite [op, s1]; simp_at p3 [s2]; simp_at h30 [s1]; apply writes_rule2 "(text h a u)" "number_of h a u w v g" "17008" "q" "r"; conjs >> { assumption | { probe; fail } }
qed
