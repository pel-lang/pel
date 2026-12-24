define seen (s:num -> num) (m:num -> num) t = (!n. tyfree t n ==> ?p. n = m p /\ 32 < s p);

theorem written_seen: !s m l x k t. writes s m l x k t ==> seen s m t
proof
  apply writes_induct >> { unfold [seen_def, tyfree_def, Bool_def, Ind_def]; intro; { assumption | simp | meson | { cases h4 { apply h2; assumption } { apply h3; assumption } } | { cases h4 { apply h1; assumption } { apply h2; assumption } } | { cases h5 { apply h3; assumption } { apply h4; assumption } } | { cases h5 { apply h2; assumption } { apply h3; assumption } } | { cases h5 { apply h1; assumption } { apply h2; assumption } } | { cases h6 { apply h4; assumption } { apply h5; assumption } } | { cases h6 { apply h3; assumption } { apply h4; assumption } } | { cases h6 { apply h2; assumption } { apply h3; assumption } } | { cases h7 { apply h5; assumption } { apply h6; assumption } } | { cases h7 { apply h4; assumption } { apply h5; assumption } } | { cases h7 { apply h3; assumption } { apply h4; assumption } } | { cases h8 { apply h6; assumption } { apply h7; assumption } } | { cases h8 { apply h5; assumption } { apply h6; assumption } } | { cases h8 { apply h4; assumption } { apply h5; assumption } } | { cases h9 { apply h7; assumption } { apply h8; assumption } } | { cases h9 { apply h6; assumption } { apply h7; assumption } } | { cases h9 { apply h5; assumption } { apply h6; assumption } } | { cases h10 { apply h8; assumption } { apply h9; assumption } } | { cases h10 { apply h7; assumption } { apply h8; assumption } } | { cases h10 { apply h6; assumption } { apply h7; assumption } } | { cases h11 { apply h9; assumption } { apply h10; assumption } } | { cases h11 { apply h8; assumption } { apply h9; assumption } } | { cases h11 { apply h7; assumption } { apply h8; assumption } } | { apply h1; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h2; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h3; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h4; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h5; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h6; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h7; simp; { assumption | { left; assumption } | { right; assumption } } } | { apply h8; simp; { assumption | { left; assumption } | { right; assumption } } } | { cases h8 { apply h4; left; assumption } { apply h5; assumption } } | { exists "p"; conjs { arith } { apply place_letter "1" "s" "x" >> { arith | assumption } } } | { probe; fail } } }
qed

theorem label_word: !h a u w v g p t. number_of h a u w v g p = t ==> t < 4294967296 ==> 32 < (text h a u) p ==> spec_named h a u p w v g t = 1 /\ 1 <= spec_word h a u p
proof
  intro; by_cases "entry h a u w v g p = 4294967295" { simp_at h1 [number_of_def, h4]; have no "F" { arith }; absurd }
  have e "number_of h a u w v g p = entry h a u w v g p" { apply number_known; assumption }
  conjs { have w "spec_named h a u p w v g (entry h a u w v g p) = 1" { apply entry_word; assumption }; have r "t = entry h a u w v g p" { arith }; rewrite [r]; assumption }
  by_cases "1 <= spec_word h a u p" { assumption }
  have ww "wide (text h a u) p (spec_word h a u p)" { apply word_wide }; have z "spec_word h a u p = 0" { arith }; have pz "p + 0 = p" { arith }; simp_at ww [z, wide_def, pz]; probe; absurd
qed

theorem params_next: !m b z k l. spec_params (k + 1) m b z l = (if spec_field m b z l 0 = 8 then 1 else if spec_field m b z (spec_field m b z l 1) 0 = 0 then if spec_params k m b z (spec_field m b z l 2) = 1 then 1 else 0 else 0)
proof note u spec_params_unfold; cases u; intro; apply h2 qed

theorem params_none: !m b z l. spec_params 0 m b z l = 0
proof note u spec_params_unfold; cases u; intro; apply h1 qed

theorem params_step: !m b z k l. spec_params (k + 1) m b z l = 1 ==> nodes m b z l 0 = 17 ==> nodes m b z (nodes m b z l 1) 0 = 0 /\ spec_params k m b z (nodes m b z l 2) = 1
proof
  intro; unfold_at h2 [nodes_def]; simp_at h1 [params_next, h2, yes]; unfold [nodes_def]; conjs >> { assumption | { probe; fail } }
qed

theorem head_list: !m b z d e y n h a u w v g t c l. world m b z d e y n h a u w v g t c ==> l < n ==> nodes m b z l 0 = 17 ==> nodes m b z (nodes m b z l 1) 0 = 0 ==>
  nodes m b z l 1 < l /\ nodes m b z l 2 < l /\ (nodes m b z (nodes m b z l 2) 0 = 17 \/ nodes m b z (nodes m b z l 2) 0 = 8) /\ tree (nodes m b z) l = Tcons (Tyvar (nodes m b z (nodes m b z l 1) 1)) (tree (nodes m b z) (nodes m b z l 2)) /\ spec_label m b z l = nodes m b z (nodes m b z l 1) 1 /\ spec_rest m b z l = nodes m b z l 2
proof
  intro; have wn "spec_fine m b z l = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  note pa parts_tcons "m" "b" "z" "l"; cases pa
  have op "tree (nodes m b z) l = Tcons (tree (nodes m b z) (nodes m b z l 1)) (tree (nodes m b z) (nodes m b z l 2))" { apply open_tcons "m" "b" "z" "n"; conjs >> assumption }
  have ov "tree (nodes m b z) (nodes m b z l 1) = Tyvar (nodes m b z (nodes m b z l 1) 1)" { apply open_tyvar "m" "b" "z" "n"; conjs >> { assumption | arith } }
  have ca "spec_at_cell m b z (l * 8 + 1) = nodes m b z l 1 /\ spec_at_cell m b z (l * 8 + 2) = nodes m b z l 2 /\ spec_at_cell m b z (l * 8 + 3) = nodes m b z l 3" { apply cell_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have cb "spec_at_cell m b z (nodes m b z l 1 * 8 + 1) = nodes m b z (nodes m b z l 1) 1" { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } }
  cases ca; conjs >> { assumption | arith | { rewrite [op, ov] } | { unfold [spec_label_def]; rewrite [h13, cb] } | { unfold [spec_rest_def]; assumption } | { cases h12 { left; assumption } { cases h12; right; assumption } } | { probe; fail } }
qed

theorem ordered_step: !k m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> (!j l. l < n ==> nodes m b z l 0 = 17 \/ nodes m b z l 0 = 8 ==> spec_params j m b z l = 1 ==> spec_in_order k m b z w v g l = 1 ==> seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) l) ==> ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) l)) ==>
  !j l. l < n ==> nodes m b z l 0 = 17 \/ nodes m b z l 0 = 8 ==> spec_params j m b z l = 1 ==> spec_in_order (k + 1) m b z w v g l = 1 ==> seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) l) ==> ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) l)
proof
  intro
  have wn "spec_fine m b z l = 1 /\ sane m b z n /\ c = n" { apply world_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"  >> assumption }; cases wn
  by_cases "nodes m b z l 0 = 8"
  { have op "tree (nodes m b z) l = Tnil" { apply open_nil "m" "b" "z" "n"; conjs >> assumption }; rewrite [op]; apply ordered_rule1 }
  have k17 "nodes m b z l 0 = 17" { cases h4 { assumption } absurd }
  note jz num_cases "j"; cases jz { simp_at h5 [h12, params_none]; absurd }
  have pj "spec_params (m' + 1) m b z l = 1" { have q "j = m' + 1" { arith }; simp_at h5 [q]; assumption }
  have ps "nodes m b z (nodes m b z l 1) 0 = 0 /\ spec_params m' m b z (nodes m b z l 2) = 1" { apply params_step >> assumption }; cases ps
  have hl "nodes m b z l 1 < l /\ nodes m b z l 2 < l /\ (nodes m b z (nodes m b z l 2) 0 = 17 \/ nodes m b z (nodes m b z l 2) 0 = 8) /\ tree (nodes m b z) l = Tcons (Tyvar (nodes m b z (nodes m b z l 1) 1)) (tree (nodes m b z) (nodes m b z l 2)) /\ spec_label m b z l = nodes m b z (nodes m b z l 1) 1 /\ spec_rest m b z l = nodes m b z l 2" { apply head_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases hl
  have ta "tree (nodes m b z) l = Tcons (Tyvar (nodes m b z (nodes m b z l 1) 1)) (tree (nodes m b z) (nodes m b z l 2))" { assumption }
  have la "spec_label m b z l = nodes m b z (nodes m b z l 1) 1" { assumption }; have ra "spec_rest m b z l = nodes m b z l 2" { assumption }
  have rn "nodes m b z l 2 < n" { arith }
  simp_at h7 [ta, seen_def, tyfree_def]
  have pp "?p. nodes m b z (nodes m b z l 1) 1 = number_of h a u w v g p /\ 32 < (text h a u) p" { apply h7; left; arith }; cases pp
  by_cases "nodes m b z (nodes m b z l 2) 0 = 8"
  { have op "tree (nodes m b z) (nodes m b z l 2) = Tnil" { apply open_nil "m" "b" "z" "n"; conjs >> assumption }; rewrite [ta, op]
    have e "nodes m b z (nodes m b z l 1) 1 = number_of h a u w v g p" { assumption }; rewrite [e]; apply ordered_rule2 }
  have r17 "nodes m b z (nodes m b z l 2) 0 = 17" { cases h17 { assumption } absurd }
  have m0 "?i. m' = i + 1" { note iz num_cases "m'"; cases iz { simp_at h14 [h24, params_none]; absurd } exists "m''"; arith }; cases m0
  have ps "nodes m b z (nodes m b z (nodes m b z l 2) 1) 0 = 0 /\ spec_params i m b z (nodes m b z (nodes m b z l 2) 2) = 1" { apply params_step { simp_at h14 [h24]; assumption } { assumption } }; cases ps
  have hr "nodes m b z (nodes m b z l 2) 1 < nodes m b z l 2 /\ nodes m b z (nodes m b z l 2) 2 < nodes m b z l 2 /\ (nodes m b z (nodes m b z (nodes m b z l 2) 2) 0 = 17 \/ nodes m b z (nodes m b z (nodes m b z l 2) 2) 0 = 8) /\ tree (nodes m b z) (nodes m b z l 2) = Tcons (Tyvar (nodes m b z (nodes m b z (nodes m b z l 2) 1) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z l 2) 2)) /\ spec_label m b z (nodes m b z l 2) = nodes m b z (nodes m b z (nodes m b z l 2) 1) 1 /\ spec_rest m b z (nodes m b z l 2) = nodes m b z (nodes m b z l 2) 2" { apply head_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases hr
  have tb "tree (nodes m b z) (nodes m b z l 2) = Tcons (Tyvar (nodes m b z (nodes m b z (nodes m b z l 2) 1) 1)) (tree (nodes m b z) (nodes m b z (nodes m b z l 2) 2))" { assumption }
  have lb "spec_label m b z (nodes m b z l 2) = nodes m b z (nodes m b z (nodes m b z l 2) 1) 1" { assumption }
  have c0 "spec_at_cell m b z (l * 8) = nodes m b z l 0" { apply cell_kind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have c1 "spec_at_cell m b z (nodes m b z l 2 * 8) = nodes m b z (nodes m b z l 2) 0" { apply cell_kind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  simp_at h6 [spec_in_order_next, c0, k17, ra, c1, r17, la, lb, yes]
  have qq "?q. nodes m b z (nodes m b z (nodes m b z l 2) 1) 1 = number_of h a u w v g q /\ 32 < (text h a u) q" { apply h7; right; rewrite [tb]; simp [tyfree_def] }; cases qq
  have io "spec_in_order k m b z w v g (nodes m b z l 2) = 1" { assumption }
  have pr "spec_precedes w v g (number_of h a u w v g p) (number_of h a u w v g q) = 1" { have ee "number_of h a u w v g q = nodes m b z (nodes m b z (nodes m b z l 2) 1) 1" { arith }; rewrite [ee]; assumption }
  have gs "g < 4294967296" { apply w_small "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have bo "number_of h a u w v g p * 2 + 1048593 < g /\ number_of h a u w v g q * 2 + 1048593 < g" { note pq pr; simp_at pq [spec_precedes_def, yes]; conjs >> assumption }; cases bo
  have np "spec_named h a u p w v g (number_of h a u w v g p) = 1 /\ 1 <= spec_word h a u p" { apply label_word >> { assumption | arith | simp } }; cases np
  have nq "spec_named h a u q w v g (number_of h a u w v g q) = 1 /\ 1 <= spec_word h a u q" { apply label_word >> { assumption | arith | simp } }; cases nq
  have ea "earlier (text h a u) p q" { apply precedes_earlier "h" "a" "u" "w" "v" "g" "number_of h a u w v g p" "number_of h a u w v g q" >> assumption }
  have ih "ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) (nodes m b z l 2))" { apply h2 "m'" >> { assumption | { unfold [seen_def]; intro; apply h7; right; assumption } } }
  have ap "nodes m b z (nodes m b z l 1) 1 = number_of h a u w v g p" { assumption }; have aq "nodes m b z (nodes m b z (nodes m b z l 2) 1) 1 = number_of h a u w v g q" { assumption }
  simp_at ih [tb, aq]; rewrite [ta, tb, ap, aq]; apply ordered_rule3 "(text h a u)" "number_of h a u w v g" "p" "q"; conjs >> { assumption | { probe; fail } }
qed

theorem ordered_tree: !k m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> !j l. l < n ==> nodes m b z l 0 = 17 \/ nodes m b z l 0 = 8 ==> spec_params j m b z l = 1 ==> spec_in_order k m b z w v g l = 1 ==> seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) l) ==> ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) l)
proof
  apply num_induct { intro; simp_at h5 [spec_in_order_0]; absurd }
  intro; have zz "SUC n = n + 1" { arith }
  have ih "!j l. l < n' ==> nodes m b z l 0 = 17 \/ nodes m b z l 0 = 8 ==> spec_params j m b z l = 1 ==> spec_in_order n m b z w v g l = 1 ==> seen (text h a u) (number_of h a u w v g) (tree (nodes m b z) l) ==> ordered (text h a u) (number_of h a u w v g) (tree (nodes m b z) l)"
    { apply h1 "m" "b" "z" "d" "e" "y" "n'" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  note st ordered_step "n" "m" "b" "z" "d" "e" "y" "n'" "h" "a" "u" "w" "v" "g" "t" "c"
  simp_at h6 [zz]; apply st "j" >> assumption
qed
