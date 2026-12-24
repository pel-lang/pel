theorem open_tyvar: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 0 ==>
  tree (nodes m b n) i = Tyvar (nodes m b n i 1)
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_tyapp: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 1 ==>
  tree (nodes m b n) i = Tyapp (if nodes m b n i 3 = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_arrow: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 2 ==>
  tree (nodes m b n) i = Arrow (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_free: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 3 ==>
  tree (nodes m b n) i = Free (nodes m b n i 1) (tree (nodes m b n) (nodes m b n i 3))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_con: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 4 ==>
  tree (nodes m b n) i = Con (nodes m b n i 2) (if nodes m b n i 2 = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 3))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_bound: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 5 ==>
  tree (nodes m b n) i = Bound (nodes m b n i 1) (tree (nodes m b n) (nodes m b n i 3))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_comb: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 6 ==>
  tree (nodes m b n) i = Comb (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_lam: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 7 ==>
  tree (nodes m b n) i = Lam (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_nil: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 8 ==>
  tree (nodes m b n) i = Tnil
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_thm: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 10 ==>
  tree (nodes m b n) i = tree (nodes m b n) (nodes m b n i 2)
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_tcons: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 17 ==>
  tree (nodes m b n) i = Tcons (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

theorem open_made: !m b n c i. sane m b n c /\ i < c /\ nodes m b n i 0 = 18 ==>
  tree (nodes m b n) i = Made (nodes m b n i 3) (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))
proof intro; have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }; rewrite [one]; unfold [node_step_def]; simp [h3] qed

primrec tag:
  (!n. tag (Prim n) = 100) /\
  (!n p v. tag (Made n p v) = 18) /\
  (tag Tnil = 8) /\
  (!a l. tag (Tcons a l) = 17) /\
  (!n. tag (Tyvar n) = 0) /\
  (!c l. tag (Tyapp c l) = 1) /\
  (!a b. tag (Arrow a b) = 2) /\
  (!i a. tag (Bound i a) = 5) /\
  (!n a. tag (Free n a) = 3) /\
  (!r c a. tag (Con r c a) = 4) /\
  (!f x. tag (Comb f x) = 6) /\
  (!a b. tag (Lam a b) = 7);

define real (s:num -> num -> num) i = (s i 0 <= 7 \/ s i 0 = 17 \/ s i 0 = 18 \/ s i 0 = 8 /\ s i 1 = 0);

theorem tag_tree: !m b n c i. sane m b n c /\ i < c /\ real (nodes m b n) i ==> tag (tree (nodes m b n) i) = nodes m b n i 0
proof
  intro
  have one "tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i" { apply tree_open "m" "b" "n" "c" >> assumption }
  rewrite [one]; unfold [node_step_def]
  cases "nodes m b n i 0 = 0" { simp } { simp
  cases "nodes m b n i 0 = 1" { simp } { simp
  cases "nodes m b n i 0 = 2" { simp } { simp
  cases "nodes m b n i 0 = 3" { simp } { simp
  cases "nodes m b n i 0 = 4" { simp } { simp
  cases "nodes m b n i 0 = 5" { simp } { simp
  cases "nodes m b n i 0 = 6" { simp } { simp
  cases "nodes m b n i 0 = 7" { simp } { simp
  cases "nodes m b n i 0 = 17" { simp } { simp
  cases "nodes m b n i 0 = 18" { simp } { simp
  have e "nodes m b n i 0 = 8" { unfold_at h3 [real_def]; cases h3 >> { assumption | arith } }
  simp [e] } } } } } } } } } }
qed

theorem nil_same: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 8 /\ nodes m b n j 0 = 8 /\ nodes m b n i 1 = 0 /\ nodes m b n j 1 = 0 ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_nil "m" "b" "n" "i"; note pj parts_nil "m" "b" "n" "j"
  cases pi; cases pj
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5, h6, h7]; conjs >> meson } }
qed

theorem thm_same: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 10 /\ nodes m b n j 0 = 10 /\
  nodes m b n (nodes m b n (i) 1) 0 = 8 /\ nodes m b n (nodes m b n (j) 1) 0 = 8 /\ nodes m b n (i) 2 = nodes m b n (j) 2 ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_thm "m" "b" "n" "i"; note pj parts_thm "m" "b" "n" "j"
  have ni "nodes m b n (nodes m b n (i) 1) 1 = 0" { have t "nodes m b n (nodes m b n (i) 1) 0 = 9 \/ nodes m b n (nodes m b n (i) 1) 0 = 8 /\ nodes m b n (nodes m b n (i) 1) 1 = 0" { meson }; cases t { arith } { assumption } }
  have nj "nodes m b n (nodes m b n (j) 1) 1 = 0" { have t "nodes m b n (nodes m b n (j) 1) 0 = 9 \/ nodes m b n (nodes m b n (j) 1) 0 = 8 /\ nodes m b n (nodes m b n (j) 1) 1 = 0" { meson }; cases t { arith } { assumption } }
  have li "nodes m b n (i) 1 < c" { have t "nodes m b n (i) 1 < i" { meson }; arith }
  have lj "nodes m b n (j) 1 < c" { have t "nodes m b n (j) 1 < j" { meson }; arith }
  have c1 "nodes m b n (i) 1 = nodes m b n (j) 1" { apply nil_same "m" "b" "n" "c" >> assumption }
  apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } }
qed

theorem inject_tyvar: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 0 /\ nodes m b n j 0 = 0 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_tyvar "m" "b" "n" "i"; note pj parts_tyvar "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Tyvar (nodes m b n i 1)" { apply open_tyvar "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Tyvar (nodes m b n j 1)" { apply open_tyvar "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5]; conjs >> { assumption | meson | by [pi, pj] } } }
qed

theorem inject_arrow: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 2 /\ nodes m b n j 0 = 2 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_arrow "m" "b" "n" "i"; note pj parts_arrow "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Arrow (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Arrow (tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_arrow "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c1 "nodes m b n i 1 = nodes m b n j 1" { apply h6 { meson } { have low "nodes m b n j 1 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5]; conjs >> { assumption | meson | by [pi, pj] } } }
qed

theorem inject_free: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 3 /\ nodes m b n j 0 = 3 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_free "m" "b" "n" "i"; note pj parts_free "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Free (nodes m b n i 1) (tree (nodes m b n) (nodes m b n i 3))" { apply open_free "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Free (nodes m b n j 1) (tree (nodes m b n) (nodes m b n j 3))" { apply open_free "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c3 "nodes m b n i 3 = nodes m b n j 3" { apply h6 { meson } { have low "nodes m b n j 3 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5]; conjs >> { assumption | meson | by [pi, pj] } } }
qed

theorem inject_bound: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 5 /\ nodes m b n j 0 = 5 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_bound "m" "b" "n" "i"; note pj parts_bound "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Bound (nodes m b n i 1) (tree (nodes m b n) (nodes m b n i 3))" { apply open_bound "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Bound (nodes m b n j 1) (tree (nodes m b n) (nodes m b n j 3))" { apply open_bound "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c3 "nodes m b n i 3 = nodes m b n j 3" { apply h6 { meson } { have low "nodes m b n j 3 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5]; conjs >> { assumption | meson | by [pi, pj] } } }
qed

theorem inject_comb: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 6 /\ nodes m b n j 0 = 6 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_comb "m" "b" "n" "i"; note pj parts_comb "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Comb (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Comb (tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_comb "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c1 "nodes m b n i 1 = nodes m b n j 1" { apply h6 { meson } { have low "nodes m b n j 1 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have ai "nodes m b n (i) 3 = nodes m b n (nodes m b n (nodes m b n (i) 1) 3) 2" { meson }
  have aj "nodes m b n (j) 3 = nodes m b n (nodes m b n (nodes m b n (j) 1) 3) 2" { meson }
  have c3 "nodes m b n (i) 3 = nodes m b n (j) 3" { rewrite [ai, aj, c1] }
  apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } }
qed

theorem inject_lam: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 7 /\ nodes m b n j 0 = 7 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_lam "m" "b" "n" "i"; note pj parts_lam "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Lam (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_lam "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Lam (tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_lam "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have zi "nodes m b n (i) 3 < c" { have t "nodes m b n (i) 3 < i" { meson }; arith }
  have zj "nodes m b n (j) 3 < c" { have t "nodes m b n (j) 3 < j" { meson }; arith }
  have gi "spec_fine m b n (nodes m b n (i) 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have gj "spec_fine m b n (nodes m b n (j) 3) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have ki "nodes m b n (nodes m b n (i) 3) 0 = 2" { meson }; have kj "nodes m b n (nodes m b n (j) 3) 0 = 2" { meson }
  note qi parts_arrow "m" "b" "n" "nodes m b n (i) 3"; note qj parts_arrow "m" "b" "n" "nodes m b n (j) 3"
  have ai "nodes m b n (nodes m b n (i) 3) 1 = nodes m b n (i) 1" { meson }; have aj "nodes m b n (nodes m b n (j) 3) 1 = nodes m b n (j) 1" { meson }
  have bi "nodes m b n (nodes m b n (i) 3) 2 = nodes m b n (nodes m b n (i) 2) 3" { meson }; have bj "nodes m b n (nodes m b n (j) 3) 2 = nodes m b n (nodes m b n (j) 2) 3" { meson }
  have ei "nodes m b n (nodes m b n (i) 3) 3 = 0" { meson }; have ej "nodes m b n (nodes m b n (j) 3) 3 = 0" { meson }
  have si "nodes m b n (nodes m b n (i) 1) 0 <= 2" { have t "nodes m b n (nodes m b n (nodes m b n (i) 3) 1) 0 <= 2" { meson }; unfold_at t [ai]; assumption }
  have sj "nodes m b n (nodes m b n (j) 1) 0 <= 2" { have t "nodes m b n (nodes m b n (nodes m b n (j) 3) 1) 0 <= 2" { meson }; unfold_at t [aj]; assumption }
  have c1 "nodes m b n i 1 = nodes m b n j 1" { apply h6 { meson } { have low "nodes m b n j 1 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c3 "nodes m b n (i) 3 = nodes m b n (j) 3"
    { apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [ki, kj, ai, aj, bi, bj, ei, ej, c1, c2]; simp } } }
  apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } }
qed

theorem inject_tcons: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 17 /\ nodes m b n j 0 = 17 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_tcons "m" "b" "n" "i"; note pj parts_tcons "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Tcons (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_tcons "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Tcons (tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_tcons "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c1 "nodes m b n i 1 = nodes m b n j 1" { apply h6 { meson } { have low "nodes m b n j 1 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  apply cells_same "m" "b" "n" "c" >> { assumption | { unfold [same_cells_def]; rewrite [h4, h5]; conjs >> { assumption | meson | by [pi, pj] } } }
qed

theorem inject_tyapp: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 1 /\ nodes m b n j 0 = 1 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_tyapp "m" "b" "n" "i"; note pj parts_tyapp "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Tyapp (if nodes m b n i 3 = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Tyapp (if nodes m b n j 3 = 0 then Prim (nodes m b n j 1) else tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_tyapp "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  cases "nodes m b n (i) 3 = 0"
  { cases "nodes m b n (j) 3 = 0"
    { have p "nodes m b n (i) 3 = 0" { assumption }; have q "nodes m b n (j) 3 = 0" { assumption }; simp_at h7 [p, q]
      apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } } }
    { have p "nodes m b n (i) 3 = 0" { assumption }; have q "nodes m b n (j) 3 = 1" { meson }
      have l "nodes m b n (j) 1 < j" { meson }; have m1 "nodes m b n (j) 1 < c" { arith }; have k "nodes m b n (nodes m b n (j) 1) 0 = 18" { meson }
      have t "tree (nodes m b n) (nodes m b n (j) 1) = Made (nodes m b n (nodes m b n (j) 1) 3) (tree (nodes m b n) (nodes m b n (nodes m b n (j) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (j) 1) 2))" { apply open_made "m" "b" "n" "c" >> assumption }
      simp_at h7 [p, q, t] } }
  { cases "nodes m b n (j) 3 = 0"
    { have p "nodes m b n (j) 3 = 0" { assumption }; have q "nodes m b n (i) 3 = 1" { meson }
      have l "nodes m b n (i) 1 < i" { meson }; have m1 "nodes m b n (i) 1 < c" { arith }; have k "nodes m b n (nodes m b n (i) 1) 0 = 18" { meson }
      have t "tree (nodes m b n) (nodes m b n (i) 1) = Made (nodes m b n (nodes m b n (i) 1) 3) (tree (nodes m b n) (nodes m b n (nodes m b n (i) 1) 1)) (tree (nodes m b n) (nodes m b n (nodes m b n (i) 1) 2))" { apply open_made "m" "b" "n" "c" >> assumption }
      simp_at h7 [p, q, t] }
    { have p "nodes m b n (i) 3 = 1" { meson }; have q "nodes m b n (j) 3 = 1" { meson }; simp_at h7 [p, q]
      have ki "nodes m b n (nodes m b n (i) 1) 0 = 18" { meson }; have kj "nodes m b n (nodes m b n (j) 1) 0 = 18" { meson }
      have c1 "nodes m b n i 1 = nodes m b n j 1" { apply h6 { meson } { have low "nodes m b n j 1 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
      apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } } } }
qed

theorem inject_con: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 4 /\ nodes m b n j 0 = 4 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_con "m" "b" "n" "i"; note pj parts_con "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Con (nodes m b n i 2) (if nodes m b n i 2 = 0 then Prim (nodes m b n i 1) else tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 3))" { apply open_con "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Con (nodes m b n j 2) (if nodes m b n j 2 = 0 then Prim (nodes m b n j 1) else tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 3))" { apply open_con "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c3 "nodes m b n i 3 = nodes m b n j 3" { apply h6 { meson } { have low "nodes m b n j 3 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have c2 "nodes m b n (i) 2 = nodes m b n (j) 2" { assumption }
  cases "nodes m b n (i) 2 = 0"
  { have p "nodes m b n (i) 2 = 0" { assumption }; have q "nodes m b n (j) 2 = 0" { by [c2, p] }; simp_at h8 [p, q]
      apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } } }
  { have p "~(nodes m b n (i) 2 = 0)" { assumption }; have q "~(nodes m b n (j) 2 = 0)" { intro; have z "nodes m b n (i) 2 = 0" { rewrite [c2]; assumption }; absurd }
      clear h7; simp_at h8 [p, q]
      have ri "real (nodes m b n) (nodes m b n (i) 1)"
        { have k "3 <= nodes m b n (nodes m b n (i) 1) 0 /\ nodes m b n (nodes m b n (i) 1) 0 <= 7 \/ nodes m b n (nodes m b n (i) 1) 0 = 18" { { left; conjs >> meson } | meson }
          unfold [real_def]; cases k >> { { left; assumption } | { right; right; left; assumption } } }
      have li "nodes m b n (i) 1 < i" { meson }
      have rj "real (nodes m b n) (nodes m b n (j) 1)"
        { have k "3 <= nodes m b n (nodes m b n (j) 1) 0 /\ nodes m b n (nodes m b n (j) 1) 0 <= 7 \/ nodes m b n (nodes m b n (j) 1) 0 = 18" { { left; conjs >> meson } | meson }
          unfold [real_def]; cases k >> { { left; assumption } | { right; right; left; assumption } } }
      have lj "nodes m b n (j) 1 < j" { meson }
      have c1 "nodes m b n (i) 1 = nodes m b n (j) 1" { apply h6 >> { assumption | arith } }
      apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } } }
qed

theorem inject_made: !m b n c i j. sane m b n c /\ i < c /\ j < c /\ nodes m b n i 0 = 18 /\ nodes m b n j 0 = 18 /\
  (!x y. x < i /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y) /\
  tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have fi "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  have fj "spec_fine m b n j = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  note pi parts_made "m" "b" "n" "i"; note pj parts_made "m" "b" "n" "j"
  have oi "tree (nodes m b n) i = Made (nodes m b n i 3) (tree (nodes m b n) (nodes m b n i 1)) (tree (nodes m b n) (nodes m b n i 2))" { apply open_made "m" "b" "n" "c" >> assumption }
  have oj "tree (nodes m b n) j = Made (nodes m b n j 3) (tree (nodes m b n) (nodes m b n j 1)) (tree (nodes m b n) (nodes m b n j 2))" { apply open_made "m" "b" "n" "c" >> assumption }
  unfold_at h7 [oi, oj]; simp_at h7
  have c2 "nodes m b n i 2 = nodes m b n j 2" { apply h6 { meson } { have low "nodes m b n j 2 < j" { meson }; arith } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { unfold [real_def]; { { left; arith } | { right; left; meson } | { right; right; left; meson } | meson } } { assumption } }
  have ki "nodes m b n (nodes m b n (i) 1) 0 = 10" { meson }; have kj "nodes m b n (nodes m b n (j) 1) 0 = 10" { meson }
  have di "nodes m b n (nodes m b n (nodes m b n (i) 1) 2) 0 = 6" { meson }; have dj "nodes m b n (nodes m b n (nodes m b n (j) 1) 2) 0 = 6" { meson }
  have ei "nodes m b n (nodes m b n (nodes m b n (i) 1) 1) 0 = 8" { meson }; have ej "nodes m b n (nodes m b n (nodes m b n (j) 1) 1) 0 = 8" { meson }
  have li "nodes m b n (i) 1 < i" { meson }; have lj "nodes m b n (j) 1 < j" { meson }
  have mi "nodes m b n (i) 1 < c" { arith }; have mj "nodes m b n (j) 1 < c" { arith }
  have gi "spec_fine m b n (nodes m b n (i) 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  have gj "spec_fine m b n (nodes m b n (j) 1) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }
  clear pi; clear pj; note qi parts_thm "m" "b" "n" "nodes m b n (i) 1"; note qj parts_thm "m" "b" "n" "nodes m b n (j) 1"
  have ti "tree (nodes m b n) (nodes m b n (i) 1) = tree (nodes m b n) (nodes m b n (nodes m b n (i) 1) 2)" { apply open_thm "m" "b" "n" "c" >> assumption }
  have tj "tree (nodes m b n) (nodes m b n (j) 1) = tree (nodes m b n) (nodes m b n (nodes m b n (j) 1) 2)" { apply open_thm "m" "b" "n" "c" >> assumption }
  have ui "nodes m b n (nodes m b n (i) 1) 2 < nodes m b n (i) 1" { meson }; have uj "nodes m b n (nodes m b n (j) 1) 2 < nodes m b n (j) 1" { meson }
  have t "tree (nodes m b n) (nodes m b n (nodes m b n (i) 1) 2) = tree (nodes m b n) (nodes m b n (nodes m b n (j) 1) 2)" { unfold_at h8 [ti, tj]; assumption }
  have d "nodes m b n (nodes m b n (i) 1) 2 = nodes m b n (nodes m b n (j) 1) 2" { apply h6 >> { assumption | arith | { unfold [real_def]; left; arith } } }
  have c1 "nodes m b n (i) 1 = nodes m b n (j) 1" { apply thm_same "m" "b" "n" "c" >> assumption }
  note pi parts_made "m" "b" "n" "i"; note pj parts_made "m" "b" "n" "j"
  apply cells_same "m" "b" "n" "c" >> { assumption | arith | { unfold [same_cells_def]; conjs >> { assumption | meson | by [pi, pj] | by [qi, qj] } } }
qed

