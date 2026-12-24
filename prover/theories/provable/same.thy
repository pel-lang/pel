theorem step_same: !m b n i u g h. spec_fine m b n i = 1 /\ (!f. f < 8 ==> nodes m b n i f = u i f) /\ (!j. j < i ==> (g:num -> hol) j = h j) ==>
  node_step g (nodes m b n) i = node_step h u i
proof
  intro
  have f0 "u i 0 = nodes m b n i 0" { have z "nodes m b n i 0 = u i 0" { apply h2; arith }; by [z] }
  have f1 "u i 1 = nodes m b n i 1" { have z "nodes m b n i 1 = u i 1" { apply h2; arith }; by [z] }
  have f2 "u i 2 = nodes m b n i 2" { have z "nodes m b n i 2 = u i 2" { apply h2; arith }; by [z] }
  have f3 "u i 3 = nodes m b n i 3" { have z "nodes m b n i 3 = u i 3" { apply h2; arith }; by [z] }
  unfold [node_step_def]; rewrite [f0, f1, f2, f3]; clear f0; clear f1; clear f2; clear f3; clear h2
  cases "nodes m b n i 0 = 0" { simp } { simp
  cases "nodes m b n i 0 = 1"     { note kid kids_tyapp "m" "b" "n" "i"; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; cases "nodes m b n i 3 = 0" { simp } { have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; simp } } { simp
  cases "nodes m b n i 0 = 2"     { note kid kids_arrow "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 3"     { note kid kids_free "m" "b" "n" "i"; have g3 "(g:num -> hol) (nodes m b n i 3) = h (nodes m b n i 3)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 4"     { note kid kids_con "m" "b" "n" "i"; have g3 "(g:num -> hol) (nodes m b n i 3) = h (nodes m b n i 3)" { apply h3; meson }; cases "nodes m b n i 2 = 0" { simp } { have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; simp } } { simp
  cases "nodes m b n i 0 = 5"     { note kid kids_bound "m" "b" "n" "i"; have g3 "(g:num -> hol) (nodes m b n i 3) = h (nodes m b n i 3)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 6"     { note kid kids_comb "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 7"     { note kid kids_lam "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 10"     { note kid kids_thm "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 17"     { note kid kids_tcons "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp
  cases "nodes m b n i 0 = 18"     { note kid kids_made "m" "b" "n" "i"; have g1 "(g:num -> hol) (nodes m b n i 1) = h (nodes m b n i 1)" { apply h3; meson }; have g2 "(g:num -> hol) (nodes m b n i 2) = h (nodes m b n i 2)" { apply h3; meson }; simp } { simp }}}}}}}}}}}
qed

theorem deep_same: !m b n u c. sane m b n c /\ matched (nodes m b n) u c ==> !k l i. i < c /\ i < k /\ i < l ==> deep k (nodes m b n) i = deep l u i
proof
  intro
  have all "!k l i. i < c /\ i < k /\ i < l ==> deep k (nodes m b n) i = deep l u i"
    { apply num_induct
      { intro; arith }
      { intro; note z num_cases "l'"; cases z { arith }
        { rewrite [h10, deep_def]; apply step_same
          { unfold_at h1 [sane_def]; note a h1 "i'"; meson }
          { intro; unfold_at h2 [matched_def]; apply h2 >> assumption }
          { intro; apply h6 >> arith } } } }
  apply all >> assumption
qed

theorem tree_same: !m b n u c i. sane m b n c /\ matched (nodes m b n) u c /\ i < c ==> tree (nodes m b n) i = tree u i
proof intro; unfold [tree_def]; apply deep_same "m" "b" "n" "u" "c" >> { assumption | arith } qed

theorem tree_open: !m b n c i. sane m b n c /\ i < c ==> tree (nodes m b n) i = node_step (tree (nodes m b n)) (nodes m b n) i
proof
  intro; unfold [tree_def]; rewrite [deep_def]; apply step_same
  { unfold_at h1 [sane_def]; note a h1 "i"; meson }
  { intro; rewrite [reflexive] }
  { intro; unfold [tree_def]; apply deep_same "m" "b" "n" "nodes m b n" "c" >> { assumption | arith | apply matched_refl } }
qed

theorem member_same: !m b n u c. sane m b n c /\ matched (nodes m b n) u c ==> !k l p. l < c ==> (member k (nodes m b n) l p <=> member k u l p)
proof
  intro
  have all "!k l p. l < c ==> (member k (nodes m b n) l p <=> member k u l p)"
    { apply num_induct
      { intro; rewrite [member_def] }
      { intro; rewrite [member_def]
        have cell "!f. f < 8 ==> nodes m b n l' f = u l' f" { intro; unfold_at h2 [matched_def]; apply h2 >> assumption }
        have c0 "nodes m b n l' 0 = u l' 0" { apply cell; arith }
        have c1 "nodes m b n l' 1 = u l' 1" { apply cell; arith }
        have c2 "nodes m b n l' 2 = u l' 2" { apply cell; arith }
        cases "nodes m b n l' 0 = 9"
        { have fine "spec_fine m b n l' = 1" { unfold_at h1 [sane_def]; note a h1 "l'"; meson }
          note kid kids_list "m" "b" "n" "l'"
          have one "nodes m b n l' 1 < c" { have k1 "nodes m b n l' 1 < l'" { meson }; arith }
          have two "nodes m b n l' 2 < c" { have k2 "nodes m b n l' 2 < l'" { meson }; arith }
          have same "tree (nodes m b n) (nodes m b n l' 1) = tree u (nodes m b n l' 1)" { apply tree_same "m" "b" "n" "u" "c" >> assumption }
          have rest "member n' (nodes m b n) (nodes m b n l' 2) p <=> member n' u (nodes m b n l' 2) p" { apply h4; assumption }
          rewrite [same, rest]; rewrite [c0, c1, c2] }
        { have no "~(u l' 0 = 9)" { intro; have yes "nodes m b n l' 0 = 9" { rewrite [c0]; assumption }; absurd }; clear cell; clear c0; clear c1; clear c2; clear h2; simp [no] } } }
  apply all >> assumption
qed

theorem same_holds: claim_same
proof
  unfold [claim_same_def]; intro
  have fine "spec_fine u v w i = 1" { unfold_at h1 [sane_def]; note a h1 "i"; have lt "i < i + 1" { arith }; meson }
  note kid kids_thm "u" "v" "w" "i"
  have one "nodes u v w i 1 < i + 1" { have k1 "nodes u v w i 1 < i" { meson }; arith }
  have two "nodes u v w i 2 < i + 1" { have k2 "nodes u v w i 2 < i" { meson }; arith }
  have c1 "nodes u v w i 1 = nodes m b n i 1" { unfold_at h2 [matched_def]; apply h2 >> arith }
  have c2 "nodes u v w i 2 = nodes m b n i 2" { unfold_at h2 [matched_def]; apply h2 >> arith }
  have t "tree (nodes u v w) (nodes u v w i 2) = tree (nodes m b n) (nodes u v w i 2)" { apply tree_same "u" "v" "w" "nodes m b n" "i + 1" >> assumption }
  have h "hyps (nodes u v w) (nodes u v w i 1) = hyps (nodes m b n) (nodes u v w i 1)"
    { ext; unfold [hyps_def]; apply member_same "u" "v" "w" "nodes m b n" "i + 1" >> assumption }
  unfold [stated_def]; rewrite [t, h]; rewrite [c1, c2]
qed
