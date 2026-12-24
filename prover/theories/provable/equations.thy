define typing =
  (!m b n c i. sane m b n c /\ i < c /\ 3 <= nodes m b n i 0 /\ nodes m b n i 0 <= 7 ==>
    sorted (tree (nodes m b n) i) 2 /\ below (tree (nodes m b n) i) (nodes m b n i 5) /\
    typeof (tree (nodes m b n) i) = tree (nodes m b n) (nodes m b n i 3));

theorem tree_bool: !m b n c i. sane m b n c /\ i < c /\ spec_isbool m b n i = 1 ==> tree (nodes m b n) i = Bool
proof
  intro
  have f "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have r "nodes m b n i 0 = 1 /\ nodes m b n i 1 = 0 /\ nodes m b n i 3 = 0 /\ nodes m b n (nodes m b n i 2) 0 = 8"
    { unfold_at h3 [spec_isbool_def, spec_basic_def]; simp_at h3 [yes]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have kk "nodes m b n i 2 < i /\ (~(nodes m b n i 3 = 0) ==> nodes m b n i 1 < i)" { apply kids_tyapp >> assumption }
  cases kk
  have t "tree (nodes m b n) (nodes m b n i 2) = Tnil" { apply open_nil "m" "b" "n" "c" >> { assumption | arith } }
  have w "tree (nodes m b n) i = Tyapp (if nodes m b n i 3 = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))"
    { apply open_tyapp "m" "b" "n" "c" >> assumption }
  rewrite [w, t]; simp [Bool_def, h5, h6]
qed

theorem eq_cells: !m b n x. spec_eq m b n x = 1 ==> nodes m b n x 0 = 6 /\ nodes m b n (nodes m b n x 1) 0 = 6 /\
  nodes m b n (nodes m b n (nodes m b n x 1) 1) 0 = 4 /\ nodes m b n (nodes m b n (nodes m b n x 1) 1) 1 = 0 /\
  nodes m b n (nodes m b n (nodes m b n x 1) 1) 2 = 0
proof intro; unfold_at h1 [spec_eq_def]; simp_at h1 [yes]; unfold [nodes_def]; conjs >> assumption qed

theorem equality_cells: !m b n t. spec_equality m b n t = 1 ==> nodes m b n t 0 = 2 /\ nodes m b n (nodes m b n t 2) 0 = 2 /\
  nodes m b n (nodes m b n t 2) 1 = nodes m b n t 1 /\ spec_isbool m b n (nodes m b n (nodes m b n t 2) 2) = 1
proof intro; unfold_at h1 [spec_equality_def]; simp_at h1 [yes]; unfold [nodes_def]; conjs >> assumption qed

theorem tree_eq: !m b n c x. typing ==> sane m b n c /\ x < c /\ spec_eq m b n x = 1 ==>
  (nodes m b n x 1) < x /\ (nodes m b n (nodes m b n x 1) 2) < x /\ (nodes m b n x 2) < x /\ 3 <= (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) <= 7 /\ 3 <= (nodes m b n (nodes m b n x 2) 0) /\ (nodes m b n (nodes m b n x 2) 0) <= 7 /\
  tree (nodes m b n) x = eq (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) (tree (nodes m b n) (nodes m b n x 2))
proof
  intro
  have cc "(nodes m b n x 0) = 6 /\ (nodes m b n (nodes m b n x 1) 0) = 6 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) = 4 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 1) = 0 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 2) = 0" { apply eq_cells; assumption }
  cases cc
  have fx "spec_fine m b n x = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note px parts_comb "m" "b" "n" "x"
  have qx "(nodes m b n x 1) < x /\ (nodes m b n x 2) < x /\ (nodes m b n x 3) < x /\ 3 <= (nodes m b n (nodes m b n x 1) 0) /\ (nodes m b n (nodes m b n x 1) 0) <= 7 /\ 3 <= (nodes m b n (nodes m b n x 2) 0) /\ (nodes m b n (nodes m b n x 2) 0) <= 7 /\ (nodes m b n (nodes m b n x 3) 0) <= 2 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 0) = 2 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 1) = (nodes m b n (nodes m b n x 2) 3) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 2) = (nodes m b n x 3) /\ (nodes m b n x 5) = spec_top (nodes m b n (nodes m b n x 1) 5) (nodes m b n (nodes m b n x 2) 5)" { apply px >> assumption }
  cases qx
  have fp "spec_fine m b n (nodes m b n x 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  note pp parts_comb "m" "b" "n" "(nodes m b n x 1)"
  have qp "(nodes m b n (nodes m b n x 1) 1) < (nodes m b n x 1) /\ (nodes m b n (nodes m b n x 1) 2) < (nodes m b n x 1) /\ (nodes m b n (nodes m b n x 1) 3) < (nodes m b n x 1) /\ 3 <= (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 1) 0) <= 7 /\ 3 <= (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) /\ (nodes m b n (nodes m b n (nodes m b n x 1) 2) 0) <= 7 /\ (nodes m b n (nodes m b n (nodes m b n x 1) 3) 0) <= 2 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 0) = 2 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1) = (nodes m b n (nodes m b n (nodes m b n x 1) 2) 3) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) = (nodes m b n (nodes m b n x 1) 3) /\ (nodes m b n (nodes m b n x 1) 5) = spec_top (nodes m b n (nodes m b n (nodes m b n x 1) 1) 5) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 5)" { apply pp >> assumption }
  cases qp
  have fq "spec_fine m b n (nodes m b n (nodes m b n x 1) 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have kq "(nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) < (nodes m b n (nodes m b n x 1) 1) /\ (~((nodes m b n (nodes m b n (nodes m b n x 1) 1) 2) = 0) ==> (nodes m b n (nodes m b n (nodes m b n x 1) 1) 1) < (nodes m b n (nodes m b n x 1) 1))" { apply kids_con >> assumption }
  cases kq
  have e "spec_equality m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) = 1" { apply equality_con >> assumption }
  have ee "(nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 0) = 2 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 0) = 2 /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 1) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1) /\ spec_isbool m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 2) = 1" { apply equality_cells; assumption }
  cases ee
  have ft "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have kt "(nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1) < (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) < (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3)" { apply kids_arrow >> assumption }
  cases kt
  have fu "spec_fine m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have ku "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 1) < (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) /\ (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 2) < (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2)" { apply kids_arrow >> assumption }
  cases ku
  have tv "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 2) = Bool" { apply tree_bool "m" "b" "n" "c" >> { assumption | arith } }
  have tu "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 2))" { apply open_arrow "m" "b" "n" "c" >> { assumption | arith } }
  have tt "tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) = Arrow (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2))" { apply open_arrow "m" "b" "n" "c" >> { assumption | arith } }
  have tq "tree (nodes m b n) (nodes m b n (nodes m b n x 1) 1) = Con (nodes m b n (nodes m b n (nodes m b n x 1) 1) 2) (if (nodes m b n (nodes m b n (nodes m b n x 1) 1) 2) = 0 then Prim (nodes m b n (nodes m b n (nodes m b n x 1) 1) 1) else tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3))" { apply open_con "m" "b" "n" "c" >> { assumption | arith } }
  have tp "tree (nodes m b n) (nodes m b n x 1) = Comb (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | arith } }
  have tx "tree (nodes m b n) x = Comb (tree (nodes m b n) (nodes m b n x 1)) (tree (nodes m b n) (nodes m b n x 2))" { apply open_comb "m" "b" "n" "c" >> { assumption | arith } }
  have ty "sorted (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) 2 /\ below (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 5) /\ typeof (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 3)" { unfold_at h1 [typing_def]; apply h1 "m" "b" "n" "c" >> { assumption | arith } }
  cases ty
  have last "typeof (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) = tree (nodes m b n) (nodes m b n (nodes m b n (nodes m b n x 1) 2) 3)" { assumption }
  have one "(nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1) = (nodes m b n (nodes m b n (nodes m b n x 1) 2) 3)" { assumption }
  have two "(nodes m b n (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 2) 1) = (nodes m b n (nodes m b n (nodes m b n (nodes m b n x 1) 1) 3) 1)" { assumption }
  have zero "(nodes m b n (nodes m b n (nodes m b n x 1) 1) 2) = 0" { assumption }
  have none "(nodes m b n (nodes m b n (nodes m b n x 1) 1) 1) = 0" { assumption }
  have same "tree (nodes m b n) x = eq (tree (nodes m b n) (nodes m b n (nodes m b n x 1) 2)) (tree (nodes m b n) (nodes m b n x 2))" { rewrite [tx, tp, tq, tt, tu, tv, two, one, zero, none, eq_def, last]; simp }
  conjs >> { assumption | arith }
qed

theorem kind_type: !m b n i. spec_fine m b n i = 1 ==> 3 <= (nodes m b n i 0) /\ (nodes m b n i 0) <= 7 ==> (nodes m b n i 3) < i
proof
  intro
  have k "(nodes m b n i 0) = 3 \/ (nodes m b n i 0) = 4 \/ (nodes m b n i 0) = 5 \/ (nodes m b n i 0) = 6 \/ (nodes m b n i 0) = 7" { arith }
  cases k
  { apply kids_free >> assumption }
  { note a kids_con "m" "b" "n" "i"; have c "(nodes m b n i 3) < i /\ (~((nodes m b n i 2) = 0) ==> (nodes m b n i 1) < i)" { apply a >> assumption }; cases c; assumption }
  { apply kids_bound >> assumption }
  { note a parts_comb "m" "b" "n" "i"; meson }
  { note a parts_lam "m" "b" "n" "i"; meson }
qed

theorem term_cells: !m b n i. spec_term m b n i = 1 ==> 3 <= (nodes m b n i 0) /\ (nodes m b n i 0) <= 7
proof intro; unfold_at h1 [spec_term_def]; simp_at h1 [yes]; unfold [nodes_def]; conjs >> assumption qed

theorem below_none: !t d. below t d /\ d = 0 ==> below t 0
proof intro; simp_at h1 [h2]; assumption qed

theorem thm_prop: !m b n c i. typing ==> sane m b n c /\ i < c /\ (nodes m b n i 0) = 10 ==> (nodes m b n i 2) < i /\ 3 <= (nodes m b n (nodes m b n i 2) 0) /\ (nodes m b n (nodes m b n i 2) 0) <= 7 /\ prop (tree (nodes m b n) (nodes m b n i 2))
proof
  intro
  have f "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note g fine_thm "m" "b" "n" "i"
  have h "spec_link m b n i (nodes m b n i 1) = 1 /\ (nodes m b n i 2) < i /\ spec_term m b n (nodes m b n i 2) = 1 /\ (nodes m b n (nodes m b n i 2) 5) = 0 /\ spec_isbool m b n (nodes m b n (nodes m b n i 2) 3) = 1 /\ spec_rule m b n i (nodes m b n i 1) (nodes m b n i 2) (nodes m b n i 5) (nodes m b n i 6) (nodes m b n i 7) = 1" { apply g >> assumption }
  cases h
  have k "3 <= (nodes m b n (nodes m b n i 2) 0) /\ (nodes m b n (nodes m b n i 2) 0) <= 7" { apply term_cells; assumption }
  cases k
  have ty "sorted (tree (nodes m b n) (nodes m b n i 2)) 2 /\ below (tree (nodes m b n) (nodes m b n i 2)) (nodes m b n (nodes m b n i 2) 5) /\ typeof (tree (nodes m b n) (nodes m b n i 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i 2) 3)" { unfold_at h1 [typing_def]; apply h1 "m" "b" "n" "c" >> { assumption | arith } }
  cases ty
  have fc "spec_fine m b n (nodes m b n i 2) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have lt "(nodes m b n (nodes m b n i 2) 3) < (nodes m b n i 2)" { apply kind_type >> assumption }
  have tb "tree (nodes m b n) (nodes m b n (nodes m b n i 2) 3) = Bool" { apply tree_bool "m" "b" "n" "c" >> { assumption | arith } }
  have low "below (tree (nodes m b n) (nodes m b n i 2)) 0" { apply below_none "tree (nodes m b n) (nodes m b n i 2)" "(nodes m b n (nodes m b n i 2) 5)" >> assumption }
  have bool "typeof (tree (nodes m b n) (nodes m b n i 2)) = Bool" { have last "typeof (tree (nodes m b n) (nodes m b n i 2)) = tree (nodes m b n) (nodes m b n (nodes m b n i 2) 3)" { assumption }; rewrite [last, tb] }
  conjs >> { assumption | { unfold [prop_def, term_def]; conjs >> assumption } | { probe; fail } }
qed
