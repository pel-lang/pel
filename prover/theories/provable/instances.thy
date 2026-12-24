theorem shift_none: !m b n c e h. ~(?x. stands m b n c h x) ==> shift m b n c e h = h
proof intro; simp [shift_def, h1] qed

theorem shift_good: !m b n c e x. sane m b n c /\ e < c /\ x < c /\ (nodes m b n x 0 = 0 \/ nodes m b n x 0 = 3) ==>
  shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x) /\ good m b n c x (spec_image (e + 1) m b n e x)
proof intro; split { apply shift_at >> assumption } { apply image_good >> assumption } qed

theorem shift_sort: !m b n c e k. sane m b n c /\ e < c ==> sorted (shift m b n c e (Tyvar k)) 0
proof
  intro; cases "?x. stands m b n c (Tyvar k) x"
  { cases h3; unfold_at h3 [stands_def]
    cases h4
    { have a "shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x) /\ good m b n c x (spec_image (e + 1) m b n e x)" { apply shift_good >> { assumption | { left; assumption } } }
      cases a; have g "good m b n c x (spec_image (e + 1) m b n e x)" { assumption }; unfold_at g [good_def]
      have at "tree (nodes m b n) (x) = Tyvar k" { assumption }; have s "shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x)" { assumption }
      unfold_at s [at]
      have lo "nodes m b n (spec_image (e + 1) m b n e x) 0 <= 2" { meson }
      have so "sorted (tree (nodes m b n) (spec_image (e + 1) m b n e x)) 0" { apply is_sort "m" "b" "n" "c" >> assumption }
      rewrite [h11]; assumption }
    { have o "tree (nodes m b n) (x) = Free (nodes m b n x 1) (tree (nodes m b n) (nodes m b n x 3))" { apply open_free "m" "b" "n" "c" >> assumption }
      have at "tree (nodes m b n) (x) = Tyvar k" { assumption }; simp_at at [o] } }
  { have s "shift m b n c e (Tyvar k) = Tyvar k" { apply shift_none; assumption }; rewrite [s]; unfold [sorted_def]; simp }
qed

theorem shift_term: !m b n c e k ty. sane m b n c /\ e < c /\ sorted ty 0 ==> term (shift m b n c e (Free k ty)) /\ typeof (shift m b n c e (Free k ty)) = ty
proof
  intro; cases "?x. stands m b n c (Free k ty) x"
  { cases h4; unfold_at h4 [stands_def]
    cases h5
    { have o "tree (nodes m b n) (x) = Tyvar (nodes m b n x 1)" { apply open_tyvar "m" "b" "n" "c" >> assumption }
      have at "tree (nodes m b n) (x) = Free k ty" { assumption }; simp_at at [o] }
    { have a "shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x) /\ good m b n c x (spec_image (e + 1) m b n e x)" { apply shift_good >> { assumption | { right; assumption } } }
      cases a; have g "good m b n c x (spec_image (e + 1) m b n e x)" { assumption }; unfold_at g [good_def]
      have o "tree (nodes m b n) (x) = Free (nodes m b n x 1) (tree (nodes m b n) (nodes m b n x 3))" { apply open_free "m" "b" "n" "c" >> assumption }
      have at "tree (nodes m b n) (x) = Free k ty" { assumption }; have at2 "tree (nodes m b n) (x) = Free k ty" { assumption }; simp_at at2 [o]
      have tt "tree (nodes m b n) (nodes m b n x 3) = ty" { assumption }
      have s "shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x)" { assumption }
      have s2 "shift m b n c e (Free k ty) = tree (nodes m b n) (spec_image (e + 1) m b n e x)" { unfold_at s [at]; assumption }
      have all "3 <= nodes m b n (spec_image (e + 1) m b n e x) 0 /\ nodes m b n (spec_image (e + 1) m b n e x) 0 <= 7 /\ nodes m b n (spec_image (e + 1) m b n e x) 5 = 0 /\ nodes m b n (spec_image (e + 1) m b n e x) 3 = nodes m b n x 3" { meson }
      cases all
      have ty2 "sorted (tree (nodes m b n) (spec_image (e + 1) m b n e x)) 2 /\ typeof (tree (nodes m b n) (spec_image (e + 1) m b n e x)) = tree (nodes m b n) (nodes m b n (spec_image (e + 1) m b n e x) 3) /\ below (tree (nodes m b n) (spec_image (e + 1) m b n e x)) (nodes m b n (spec_image (e + 1) m b n e x) 5)" { apply term_typed "m" "b" "n" "c" >> { assumption | split >> assumption } }
      cases ty2
      have e5 "nodes m b n (spec_image (e + 1) m b n e x) 5 = 0" { assumption }; have e3 "nodes m b n (spec_image (e + 1) m b n e x) 3 = nodes m b n x 3" { assumption }
      have be "below (tree (nodes m b n) (spec_image (e + 1) m b n e x)) 0" { have z "below (tree (nodes m b n) (spec_image (e + 1) m b n e x)) (nodes m b n (spec_image (e + 1) m b n e x) 5)" { assumption }; unfold_at z [e5]; assumption }
      have tz "typeof (tree (nodes m b n) (spec_image (e + 1) m b n e x)) = tree (nodes m b n) (nodes m b n (spec_image (e + 1) m b n e x) 3)" { assumption }
      rewrite [s2]; unfold [term_def]; conjs >> { assumption | rewrite [tz, e3, tt] } } }
  { have s "shift m b n c e (Free k ty) = Free k ty" { apply shift_none; assumption }; rewrite [s]; unfold [term_def, sorted_def, below_def, typeof_def]; simp; assumption }
qed

theorem finds_open: !k m b n d e t h. spec_finds (SUC k) m b n d e t h = 1 ==> nodes m b n h 0 = 9 /\ (spec_moves m b n d e (t) (nodes m b n h 1) = 1 \/ spec_finds k m b n d e t (nodes m b n h 2) = 1)
proof
  intro; have next "SUC k = k + 1" { arith }; note u spec_finds_unfold; cases u; unfold_at h1 [next, h3]; simp_at h1 [yes]
  unfold [nodes_def]; split { assumption } { cases h4 { left; assumption } { right; meson } }
qed

theorem images_open: !k m b n d e l h. spec_images (SUC k) m b n d e l h = 1 ==> ~(nodes m b n l 0 = 8) ==> spec_finds (h + 1) m b n d e (nodes m b n l 1) h = 1 /\ spec_images k m b n d e (nodes m b n l 2) h = 1
proof
  intro; have next "SUC k = k + 1" { arith }; note u spec_images_unfold; cases u; unfold_at h1 [next, h4]; unfold_at h2 [nodes_def]; simp_at h1 [h2, yes]
  unfold [nodes_def]; split >> assumption
qed

theorem finds_member: !m b n d e t c (f:hol -> hol). sane m b n c /\ (!r. r < c /\ spec_moves m b n d e (t) (r) = 1 ==> tree (nodes m b n) (r) = f (tree (nodes m b n) (t))) ==>
  !k h. h < c /\ spec_finds k m b n d e t h = 1 ==> member k (nodes m b n) h (f (tree (nodes m b n) (t)))
proof
  intro
  have all "!k h. h < c /\ spec_finds k m b n d e t h = 1 ==> member k (nodes m b n) h (f (tree (nodes m b n) (t)))"
    { clear h3; clear h4; apply num_induct
      { intro; note u spec_finds_unfold; cases u; unfold_at h4 [h5]; arith }
      { intro
        have o "nodes m b n h 0 = 9 /\ (spec_moves m b n d e (t) (nodes m b n h 1) = 1 \/ spec_finds n' m b n d e t (nodes m b n h 2) = 1)" { apply finds_open; assumption }
        cases o
        have fh "spec_fine m b n (h) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }; note q parts_list "m" "b" "n" "h"; cases q
        have step "member (SUC n') (nodes m b n) h (f (tree (nodes m b n) (t))) <=> nodes m b n h 0 = 9 /\ (tree (nodes m b n) (nodes m b n h 1) = f (tree (nodes m b n) (t)) \/ member n' (nodes m b n) (nodes m b n h 2) (f (tree (nodes m b n) (t))))" { simp [member_def] }
        rewrite [step]; split { assumption }
        { cases h7 { left; apply h2 >> { assumption | arith } } { right; apply h3 >> { assumption | arith } } } } }
  apply all >> assumption
qed

theorem images_member: !m b n d e h c (f:hol -> hol) j k l p. sane m b n c /\ h < c /\
  (!t r. t < c /\ r < c /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_moves m b n d e (t) (r) = 1 ==> tree (nodes m b n) (r) = f (tree (nodes m b n) (t))) /\
  l < c /\ spec_images k m b n d e l h = 1 /\ member j (nodes m b n) l p ==> hyps (nodes m b n) h (f p)
proof
  intro
  have all "!j k l p. l < c /\ spec_images k m b n d e l h = 1 /\ member j (nodes m b n) l p ==> hyps (nodes m b n) h (f p)"
    { clear h4; clear h5; clear h6; apply num_induct
      { intro; unfold_at h6 [member_def]; absurd }
      { intro
        have mo "nodes m b n l 0 = 9 /\ (tree (nodes m b n) (nodes m b n l 1) = p \/ member n' (nodes m b n) (nodes m b n l 2) p)" { simp_at h7 [member_def]; split >> assumption }
        cases mo
        cases "k = 0" { note u spec_images_unfold; cases u; unfold_at h6 [h10, h11]; arith }
        { have ks "SUC (DIFF k 1) = k" { diffs; arith }
          have im "spec_images (SUC (DIFF k 1)) m b n d e l h = 1" { rewrite [ks]; assumption }
          have o "spec_finds (h + 1) m b n d e (nodes m b n l 1) h = 1 /\ spec_images (DIFF k 1) m b n d e (nodes m b n l 2) h = 1" { apply images_open "DIFF k 1" "m" "b" "n" "d" "e" "l" "h" >> { assumption | arith } }
          cases o
          have fl "spec_fine m b n (l) = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }; note q parts_list "m" "b" "n" "l"; cases q
          cases h9
          { have g "tree (nodes m b n) (nodes m b n l 1) = p" { assumption }; have back "p = tree (nodes m b n) (nodes m b n l 1)" { rewrite [g] }
            have me "member (h + 1) (nodes m b n) h (f (tree (nodes m b n) (nodes m b n l 1)))" { apply finds_member "m" "b" "n" "d" "e" "nodes m b n l 1" "c" >> { assumption | { intro; apply h3 >> { assumption | arith } } } }
            have next "SUC h = h + 1" { arith }; rewrite [back]; unfold [hyps_def]; rewrite [next]; assumption }
          { apply h4 "DIFF k 1" "nodes m b n l 2" >> { assumption | arith } } } } }
  apply all "j" "k" "l" "p" >> assumption
qed

theorem moves_inst: !m b n i w t r. sane m b n (i + 1) /\ w < i + 1 /\ t < i + 1 /\ r < i + 1 /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_moves m b n 3 w t r = 1 ==>
  tree (nodes m b n) (r) = inst (tree (nodes m b n) (t)) (shift m b n (i + 1) w)
proof
  intro
    have bu "spec_built (t + 1) m b n 3 w t 0 r = 1" { apply done_built; simp_at h7 [spec_moves_def, yes]; assumption }
    apply built_inst "m" "b" "n" "i + 1" "w" "t + 1" "t" "0" "r" >> { assumption | { intro; have z "shift m b n (i + 1) w (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (w + 1) m b n w x)" { apply shift_at >> { assumption | { right; assumption } } }; rewrite [z] } }
qed

theorem case_inst: claim_case 8
proof
  unfold [claim_case_def]; intro
  have r "spec_thm m b n i (nodes m b n i 6) = 1 /\ nodes m b n i 7 < i /\ spec_moves m b n 3 (nodes m b n i 7) (nodes m b n (nodes m b n i 6) 2) (nodes m b n i 2) = 1 /\ spec_images (nodes m b n (nodes m b n i 6) 1 + 1) m b n 3 (nodes m b n i 7) (nodes m b n (nodes m b n i 6) 1) (nodes m b n i 1) = 1"
    { simp_at h3 [spec_rule_def, yes, spec_by_move_def, spec_chained_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> { apply typing_holds | assumption } }
  cases p
  have t "nodes m b n i 6 < i /\ nodes m b n (nodes m b n i 6) 0 = 10" { apply thm_cells; assumption }
  cases t
  have q "nodes m b n (nodes m b n i 6) 2 < nodes m b n i 6 /\ 3 <= nodes m b n (nodes m b n (nodes m b n i 6) 2) 0 /\ nodes m b n (nodes m b n (nodes m b n i 6) 2) 0 <= 7 /\ prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply thm_prop "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases q
  have fv "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have kk "nodes m b n (nodes m b n i 6) 1 < nodes m b n i 6 /\ nodes m b n (nodes m b n i 6) 2 < nodes m b n i 6" { apply kids_thm >> assumption }
  cases kk
  have s "stated (nodes m b n) (nodes m b n i 6)" { unfold_at h1 [poised_def]; meson }
  unfold_at s [stated_def]
  have w "tree (nodes m b n) (nodes m b n i 2) = inst (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) (shift m b n (i + 1) (nodes m b n i 7))" { apply moves_inst >> { assumption | arith } }
  unfold [stated_def]; rewrite [w]
  apply provable_rule10 "hyps (nodes m b n) (nodes m b n (nodes m b n i 6) 1)" { assumption }
  { intro; have mb "hyps (nodes m b n) (nodes m b n (nodes m b n i 6) 1) h" { assumption }; unfold_at mb [hyps_def]
    apply images_member "m" "b" "n" "3" "nodes m b n i 7" "nodes m b n i 1" "i + 1" "\x. inst x (shift m b n (i + 1) (nodes m b n i 7))" "SUC (nodes m b n (nodes m b n i 6) 1)" "nodes m b n (nodes m b n i 6) 1 + 1" "nodes m b n (nodes m b n i 6) 1" "h" >> { assumption | arith | { intro; apply moves_inst >> { assumption | arith } } } }
  { intro; apply shift_term >> { assumption | arith } }
qed

theorem moves_retype: !m b n i w t r. sane m b n (i + 1) /\ w < i + 1 /\ t < i + 1 /\ r < i + 1 /\ 3 <= nodes m b n t 0 /\ nodes m b n t 0 <= 7 /\ spec_moves m b n 4 w t r = 1 ==>
  tree (nodes m b n) (r) = retype (tree (nodes m b n) (t)) (shift m b n (i + 1) w)
proof
  intro
    have rc "spec_recast (t + 1) m b n w t r = 1" { simp_at h7 [spec_moves_def, yes]; assumption }
    apply recast_tree "m" "b" "n" "i + 1" "w" "t + 1" >> { assumption | arith }
qed

theorem case_cast: claim_case 9
proof
  unfold [claim_case_def]; intro
  have r "spec_thm m b n i (nodes m b n i 6) = 1 /\ nodes m b n i 7 < i /\ spec_moves m b n 4 (nodes m b n i 7) (nodes m b n (nodes m b n i 6) 2) (nodes m b n i 2) = 1 /\ spec_images (nodes m b n (nodes m b n i 6) 1 + 1) m b n 4 (nodes m b n i 7) (nodes m b n (nodes m b n i 6) 1) (nodes m b n i 1) = 1"
    { simp_at h3 [spec_rule_def, yes, spec_by_move_def, spec_chained_def, nodes_def]; unfold [nodes_def]; conjs >> assumption }
  cases r
  have p "i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ nodes m b n i 1 < i /\ nodes m b n i 2 < i /\ prop (tree (nodes m b n) (nodes m b n i 2))" { apply poised_facts >> { apply typing_holds | assumption } }
  cases p
  have t "nodes m b n i 6 < i /\ nodes m b n (nodes m b n i 6) 0 = 10" { apply thm_cells; assumption }
  cases t
  have q "nodes m b n (nodes m b n i 6) 2 < nodes m b n i 6 /\ 3 <= nodes m b n (nodes m b n (nodes m b n i 6) 2) 0 /\ nodes m b n (nodes m b n (nodes m b n i 6) 2) 0 <= 7 /\ prop (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2))" { apply thm_prop "m" "b" "n" "i + 1" >> { apply typing_holds | { conjs >> { assumption | arith } } } }
  cases q
  have fv "spec_fine m b n (nodes m b n i 6) = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  have kk "nodes m b n (nodes m b n i 6) 1 < nodes m b n i 6 /\ nodes m b n (nodes m b n i 6) 2 < nodes m b n i 6" { apply kids_thm >> assumption }
  cases kk
  have s "stated (nodes m b n) (nodes m b n i 6)" { unfold_at h1 [poised_def]; meson }
  unfold_at s [stated_def]
  have w "tree (nodes m b n) (nodes m b n i 2) = retype (tree (nodes m b n) (nodes m b n (nodes m b n i 6) 2)) (shift m b n (i + 1) (nodes m b n i 7))" { apply moves_retype >> { assumption | arith } }
  unfold [stated_def]; rewrite [w]
  apply provable_rule11 "hyps (nodes m b n) (nodes m b n (nodes m b n i 6) 1)" { assumption }
  { intro; have mb "hyps (nodes m b n) (nodes m b n (nodes m b n i 6) 1) h" { assumption }; unfold_at mb [hyps_def]
    apply images_member "m" "b" "n" "4" "nodes m b n i 7" "nodes m b n i 1" "i + 1" "\x. retype x (shift m b n (i + 1) (nodes m b n i 7))" "SUC (nodes m b n (nodes m b n i 6) 1)" "nodes m b n (nodes m b n i 6) 1 + 1" "nodes m b n (nodes m b n i 6) 1" "h" >> { assumption | arith | { intro; apply moves_retype >> { assumption | arith } } } }
  { intro; apply shift_sort >> { assumption | arith } }
qed
