theorem back_more: !m b z d e y n h a u w v g t q k o. (!p f i. k = p + 1 ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==> o = tree (nodes m b z) i) ==> back m b z d e y n h a u w v g t q (SUC k) o
proof
  intro; unfold [back_def]; conjs
  { intro; have no "F" { arith }; absurd }
  { intro; have no "F" { arith }; absurd }
  intro; have mm "spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1" { assumption }; note iz num_cases "f"; cases iz { have f0 "f = 0" { assumption }; simp_at mm [f0, spec_means_text_0]; absurd }
  have ms "spec_means_text (m' + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1" { have fe "f = m' + 1" { arith }; simp_at mm [fe]; assumption }
  have kp "k = p + 1" { arith }
  apply h1 "p" "m'" >> assumption
qed

theorem closed_ended: !h a u q k. closes_at (text h a u) q k ==> spec_ended h a u q k = 1
proof
  intro; have cl "closes_at (text h a u) q k" { assumption }; unfold_at h1 [closes_at_def]; have ps "p = spec_start_of k h a u q" { apply place_is; assumption }
  have pp "place k (text h a u) q (spec_start_of k h a u q)" { have sp "spec_start_of k h a u q = p" { arith }; rewrite [sp]; assumption }
  apply iff_from "spec_ended h a u q k = 1" "closes_at (text h a u) q k" { apply ended_closes; assumption } { assumption }
qed

theorem first_empty: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> tree (nodes m b z) 1 = Tnil
proof
  intro; have em "1 < n /\ nodes m b z 1 0 = 8" { apply w_empty "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases em
  have wn "spec_fine m b z 1 = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  apply open_nil "m" "b" "z" "n"; conjs >> assumption
qed

theorem back_nil: !m b z d e y n h a u w v g t c q k. world m b z d e y n h a u w v g t c ==> closes_at (text h a u) q k ==> back m b z d e y n h a u w v g t q (SUC k) Tnil
proof
  intro; apply back_more; intro
  have ck "closes_at (text h a u) q (p + 1)" { have e "p + 1 = k" { arith }; rewrite [e]; assumption }
  have en "spec_ended h a u q (p + 1) = 1" { apply closed_ended; assumption }
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1" { assumption }
  note rd read_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "p" "i"
  have i1 "i = 1" { simp_at rd [mm, en]; assumption }
  have fe "tree (nodes m b z) 1 = Tnil" { apply first_empty "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; rewrite [i1, fe]
qed

theorem not_ended: !h a u q k r. refers is_type (text h a u) q (k + 1) r ==> ~(spec_ended h a u q k = 1)
proof
  intro; unfold_at h1 [refers_def, number_at_def]; have pp "place (k + 1) (text h a u) q p" { assumption }
  have pk "?p. place k (text h a u) q p" { apply place_down "1" "k" "(text h a u)" "q" "p"; assumption }; cases pk
  have ps "p' = spec_start_of k h a u q" { apply place_is; assumption }
  have pl "place k (text h a u) q (spec_start_of k h a u q)" { have sp "spec_start_of k h a u q = p'" { arith }; rewrite [sp]; assumption }
  have cl "closes_at (text h a u) q k" { apply iff_to "spec_ended h a u q k = 1" "closes_at (text h a u) q k" { apply ended_closes; assumption } { assumption } }
  have le "k + 1 <= k" { apply closes_once "k" "k + 1" "(text h a u)" "q" "p" >> assumption }
  have no "F" { arith }; absurd
qed

theorem back_cons: !m b z d e y n h a u w v g t c q k r o l. world m b z d e y n h a u w v g t c ==> refers is_type (text h a u) q (SUC k) r ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t q (SUC (SUC k)) l ==> back m b z d e y n h a u w v g t q (SUC k) (Tcons o l)
proof
  intro; apply back_more; intro
  have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1" { assumption }
  have kp "k = p + 1" { assumption }; have k7 "line_kind h a u q = 7" { assumption }; have sq "starts (text h a u) q" { assumption }; have qt "q < t" { assumption }
  have sk "SUC k = p + 1 + 1" { arith }; have sk2 "SUC (SUC k) = SUC (p + 1 + 1)" { arith }
  have r2 "refers is_type (text h a u) q (p + 1 + 1) r" { have sy "p + 1 + 1 = SUC k" { arith }; rewrite [sy]; assumption }
  have l2 "back m b z d e y n h a u w v g t q (SUC (p + 1 + 1)) l" { have sy "SUC (p + 1 + 1) = SUC (SUC k)" { arith }; rewrite [sy]; assumption }
  note rd read_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "p" "i"; simp_at rd [mm]
  have ne "~(spec_ended h a u q (p + 1) = 1)" { apply not_ended "h" "a" "u" "q" "p + 1" "r"; assumption }
  cases h10 { absurd }
  have ni "i < n /\ nodes m b z i 0 = 17" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  have op "tree (nodes m b z) i = Tcons (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_tcons "m" "b" "z" "n"; conjs >> assumption }
  have p1 "o = tree (nodes m b z) (nodes m b z i 1)"
  { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "p + 1 + 1" "r" >> { assumption | arith | { simp [k7] } | { simp [k7, points_def]; arith } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } } }
  have p2 "l = tree (nodes m b z) (nodes m b z i 2)"
  { apply back_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "q" "l" "f" "nodes m b z i 2" "p + 1" >> { assumption | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } } }
  rewrite [op, p1, p2]
qed

theorem same_entry: !h a u w v g q x k j. named_by (text h a u) q k x j ==> word_at h a u w v g q k = word_at h a u w v g x j
proof
  intro; unfold_at h1 [named_by_def]; have a "p = spec_start_of k h a u q" { apply place_is; assumption }; have b "q' = spec_start_of j h a u x" { apply place_is; assumption }
  unfold [word_at_def, entry_def]; have e "spec_entry_of 1048576 h a u p w v g = spec_entry_of 1048576 h a u q' w v g" { apply entry_same; assumption }
  simp_at e [a, b]; assumption
qed

theorem word_here: !h a u w v g q k p. place k (text h a u) q p ==> word_at h a u w v g q k = entry h a u w v g p
proof
  intro; have a "p = spec_start_of k h a u q" { apply place_is; assumption }; rewrite [a, word_at_def]
qed

theorem ta_facts: !m b z d e y n h a u w v g t c f q i. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> ~(word_at h a u w v g q 1 = 30) ==>
  spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==>
  spec_suits m b z d e y i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3 /\ spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) (nodes m b z i 2) = 1 /\
  tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))
proof
  intro
  have ka "spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply known_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { right; assumption } } }
  have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { cases ka; assumption }
  have wh "spec_what_in h a u w v g q = 1" { simp [spec_what_in_def, kind_in_is, h4, ar, h5] }
  note rd read_1 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, h6]
  have cr "spec_is m b z n i 1 = 1 /\ spec_suits m b z d e y i (word_at h a u w v g q 1) = 1" { have cx "spec_crown_text m b z d e y (spec_mode_at q) n h a u w v g q i = 1" { assumption }; simp_at cx [spec_crown_text_def, spec_crowned_def, wh, ar, yes]; conjs >> assumption }; cases cr
  have ni "i < n /\ nodes m b z i 0 = 1" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
  have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
  conjs >> { assumption | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; have z "0 + 1 = 1" { arith }; rewrite [z, ce]; assumption } | { apply open_tyapp "m" "b" "z" "n"; conjs >> assumption } }
qed

theorem back_bool: !m b z d e y n h a u w v g t c q p. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) (text h a u) p ==> closes_at (text h a u) q 1 ==> back m b z d e y n h a u w v g t q 0 Bool
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Bool = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have w0 "word_at h a u w v g q 1 = 0" { have en "entry h a u w v g p = 0" { apply iff_from "entry h a u w v g p = 0" "says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) (text h a u) p" { apply is_bool "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    have nf "~(word_at h a u w v g q 1 = 30)" { arith }
    have tf "spec_suits m b z d e y i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3 /\ spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) (nodes m b z i 2) = 1 /\ tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply ta_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases tf
    have en "spec_ended h a u q 1 = 1" { apply closed_ended; assumption }
    have pn "tree (nodes m b z) (nodes m b z i 2) = Tnil" { have pq "closes_at (text h a u) q 1 /\ tree (nodes m b z) (nodes m b z i 2) = Tnil" { apply plain_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { have ps "p = spec_start_of 1 h a u q" { apply place_is; assumption }; have sp "spec_start_of 1 h a u q = p" { arith }; rewrite [sp]; assumption } } }; cases pq; assumption }
    have sz "spec_suits m b z d e y i 0 = 1" { have ss "spec_suits m b z d e y i (word_at h a u w v g q 1) = 1" { assumption }; simp_at ss [w0]; assumption }
    have su "spec_at_cell m b z (i * 8 + 1) = 0 /\ spec_at_cell m b z (i * 8 + 3) = 0" { apply suits_zero "m" "b" "z" "d" "e" "y"; assumption }; cases su
    have n1 "nodes m b z i 1 = 0" { arith }; have n3 "nodes m b z i 3 = 0" { arith }
    have op "tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { assumption }
    rewrite [op]; simp [n1, n3, pn, Bool_def] }
  apply back_zero >> assumption
qed

theorem back_ind: !m b z d e y n h a u w v g t c q p. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 105 (Byte 110 (Byte 100 End))) (text h a u) p ==> closes_at (text h a u) q 1 ==> back m b z d e y n h a u w v g t q 0 Ind
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Ind = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have w0 "word_at h a u w v g q 1 = 12" { have en "entry h a u w v g p = 12" { apply iff_from "entry h a u w v g p = 12" "says (Byte 105 (Byte 110 (Byte 100 End))) (text h a u) p" { apply is_ind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    have nf "~(word_at h a u w v g q 1 = 30)" { arith }
    have tf "spec_suits m b z d e y i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3 /\ spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) (nodes m b z i 2) = 1 /\ tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply ta_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases tf
    have en "spec_ended h a u q 1 = 1" { apply closed_ended; assumption }
    have pn "tree (nodes m b z) (nodes m b z i 2) = Tnil" { have pq "closes_at (text h a u) q 1 /\ tree (nodes m b z) (nodes m b z i 2) = Tnil" { apply plain_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" >> { assumption | { have ps "p = spec_start_of 1 h a u q" { apply place_is; assumption }; have sp "spec_start_of 1 h a u q = p" { arith }; rewrite [sp]; assumption } } }; cases pq; assumption }
    have sz "spec_suits m b z d e y i 12 = 1" { have ss "spec_suits m b z d e y i (word_at h a u w v g q 1) = 1" { assumption }; simp_at ss [w0]; assumption }
    have su "spec_at_cell m b z (i * 8 + 1) = 1 /\ spec_at_cell m b z (i * 8 + 3) = 0" { apply suits_ind "m" "b" "z" "d" "e" "y"; assumption }; cases su
    have n1 "nodes m b z i 1 = 1" { arith }; have n3 "nodes m b z i 3 = 0" { arith }
    have op "tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { assumption }
    rewrite [op]; simp [n1, n3, pn, Ind_def] }
  apply back_zero >> assumption
qed

theorem back_fun: !m b z d e y n h a u w v g t c q p r r2 o o2. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q ==> place 1 (text h a u) q p ==> says (Byte 102 (Byte 117 (Byte 110 End))) (text h a u) p ==> refers is_type (text h a u) q 2 r ==> refers is_type (text h a u) q 3 r2 ==> back m b z d e y n h a u w v g t r 0 o ==> back m b z d e y n h a u w v g t r2 0 o2 ==> back m b z d e y n h a u w v g t q 0 (Arrow o o2)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Arrow o o2 = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have w0 "word_at h a u w v g q 1 = 30" { have en "entry h a u w v g p = 30" { apply iff_from "entry h a u w v g p = 30" "says (Byte 102 (Byte 117 (Byte 110 End))) (text h a u) p" { apply is_fun "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption } { assumption } }; have wp "word_at h a u w v g q 1 = entry h a u w v g p" { apply word_here; assumption }; arith }
    have ka "spec_known_name h a u w v g q = 1 /\ spec_last_byte h a u q = 10 /\ ~(word_at h a u w v g q 1 = 4294967295) /\ spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { apply known_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { right; assumption } } }
    have ar "spec_arg_in h a u w v g q 1 = word_at h a u w v g q 1" { cases ka; assumption }
    have wh "spec_what_in h a u w v g q = 2" { simp [spec_what_in_def, kind_in_is, kd, ar, w0] }
    have mm "spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }
    note rd read_2 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "spec_mode_at q" "f" "q" "i"; simp_at rd [wh, mm]
    have cr "spec_is m b z n i 2 = 1 /\ spec_triple h a u q = 1" { have cx "spec_crown_text m b z d e y (spec_mode_at q) n h a u w v g q i = 1" { assumption }; simp_at cx [spec_crown_text_def, spec_crowned_def, wh, yes]; conjs >> assumption }; cases cr
    have ni "i < n /\ nodes m b z i 0 = 2" { apply node_is "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ni
    have wn "spec_fine m b z i = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
    have ca "spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ca
    have op "tree (nodes m b z) i = Arrow (tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply open_arrow "m" "b" "z" "n"; conjs >> assumption }
    have p1 "o = tree (nodes m b z) (nodes m b z i 1)" { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "2" "r" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def] } | { have ce "nodes m b z i 1 = spec_at_cell m b z (i * 8 + 1)" { arith }; rewrite [ce]; assumption } } }
    have p2 "o2 = tree (nodes m b z) (nodes m b z i 2)" { apply use_type "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "f" "q" "3" "r2" >> { assumption | arith | { simp [kd] } | { simp [kd, points_def]; arith } | { have ce "nodes m b z i 2 = spec_at_cell m b z (i * 8 + 2)" { arith }; rewrite [ce]; assumption } } }
    rewrite [op, p1, p2] }
  apply back_zero >> assumption
qed

theorem back_new: !m b z d e y n h a u w v g t c q x o l. world m b z d e y n h a u w v g t c ==> line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x ==> x < q ==> named_by (text h a u) q 1 x 1 ==> back m b z d e y n h a u w v g t x 0 o ==> back m b z d e y n h a u w v g t q 2 l ==> back m b z d e y n h a u w v g t q 0 (Tyapp o l)
proof
  intro; have k11 "q < t ==> ~(line_kind h a u q = 11)" { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; have no "F" { arith }; absurd }
  have bd "!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> Tyapp o l = tree (nodes m b z) i"
  { intro; have kd "line_kind h a u q = 7" { apply kd_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have xt "x < t" { arith }; have kx "line_kind h a u x = 11" { apply kd_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    have sx "starts (text h a u) x" { have lk "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) x" { assumption }; unfold_at lk [line_of_kind_def]; assumption }
    have we "word_at h a u w v g q 1 = word_at h a u w v g x 1" { apply same_entry; assumption }
    have ro "spec_roots m b z d e y n h a u w v g x (word_at h a u w v g x 1) (word_at h a u w v g x 2) (word_at h a u w v g x 3) = 1" { apply sort_sworn_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    note rp roots_open "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x" "word_at h a u w v g x 1" "word_at h a u w v g x 2" "word_at h a u w v g x 3"; simp_at rp [ro]
    have n0 "~(word_at h a u w v g q 1 = 0)" { rewrite [we]; assumption }; have n12 "~(word_at h a u w v g q 1 = 12)" { rewrite [we]; assumption }; have n30 "~(word_at h a u w v g q 1 = 30)" { rewrite [we]; assumption }
    have tf "spec_suits m b z d e y i (word_at h a u w v g q 1) = 1 /\ spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3 /\ spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (0 + 1) (nodes m b z i 2) = 1 /\ tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { apply ta_facts "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases tf
    have su "spec_at_cell m b z (i * 8 + 1) = spec_kind_node d e y (word_at h a u w v g q 1) /\ spec_at_cell m b z (i * 8 + 3) = 1" { apply suits_other >> assumption }; cases su
    have bm "o = tree (nodes m b z) (spec_kind_node d e y (word_at h a u w v g x 1))" { apply back_made "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "x" "o" >> assumption }
    have n1 "nodes m b z i 1 = spec_kind_node d e y (word_at h a u w v g x 1)" { have z1 "nodes m b z i 1 = spec_kind_node d e y (word_at h a u w v g q 1)" { arith }; rewrite [z1, we] }
    have n3 "nodes m b z i 3 = 1" { arith }
    have pl "l = tree (nodes m b z) (nodes m b z i 2)" { apply back_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "q" "l" "f" "nodes m b z i 2" "0" >> { assumption | { have z "SUC (0 + 1) = 2" { arith }; rewrite [z]; assumption } } }
    have op "tree (nodes m b z) i = Tyapp (if nodes m b z i 3 = 0 then Prim (nodes m b z i 1) else tree (nodes m b z) (nodes m b z i 1)) (tree (nodes m b z) (nodes m b z i 2))" { assumption }
    rewrite [bm, pl]; rewrite [op]; simp [n3, n1] }
  apply back_zero >> assumption
qed
