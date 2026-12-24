define marks t c x = load 4 t (c + x * 4);

define moved_to (at:num -> num) (yes:bool) x y = (if yes then at x = y + 1 else y = x);

define carried (s:num -> num -> num) (u:num -> num -> num) at e j =
  (u j 0 = s e 0 /\ moved_to at (spec_first (s e 0) (s e 2) (s e 3) = 1) (s e 1) (u j 1) /\
    moved_to at (spec_second (s e 0) = 1) (s e 2) (u j 2) /\ moved_to at (spec_third (s e 0) = 1) (s e 3) (u j 3));

theorem copied_open: !o p q m b n t c k e j. spec_copied o p q m b n t c k e j = 1 ==>
  carried (nodes o p q) (nodes m b n) (marks t c) e j
proof
  intro; simp_at h1 [spec_copied_def, yes, spec_sent_def, spec_went_def]; unfold [carried_def, moved_to_def, nodes_def, marks_def]
  conjs { assumption } { cases h2 >> { simp | meson } } { cases h3 >> { simp | meson } } { cases h4 >> { simp | meson } }
qed

theorem flag_tyapp: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 1 ==> nodes m b n i 3 = 0 \/ nodes m b n i 3 = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_family_def]; unfold [nodes_def]; meson
qed

theorem step_copy: !o p q m b n at e j g h. spec_fine o p q e = 1 /\ spec_fine m b n j = 1 /\ carried (nodes o p q) (nodes m b n) at e j /\
    (!x y. x < e /\ y < j /\ at x = y + 1 ==> (g:num -> hol) x = h y) ==>
  node_step g (nodes o p q) e = node_step h (nodes m b n) j
proof
  intro; unfold_at h3 [carried_def]
  have k0 "nodes m b n j 0 = nodes o p q e 0" { assumption }
  unfold [node_step_def]; rewrite [k0]
  cases "nodes o p q e 0 = 0" { have z "nodes o p q e 0 = 0" { assumption }; simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp } { simp
  cases "nodes o p q e 0 = 1"
    { have z "nodes o p q e 0 = 1" { assumption }; have w "nodes m b n j 0 = 1" { rewrite [k0]; assumption }
      note left kids_tyapp "o" "p" "q" "e"; note right kids_tyapp "m" "b" "n" "j"
      note flag flag_tyapp "o" "p" "q" "e"; simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have p3 "nodes m b n j 3 = nodes o p q e 3" { meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; 
      cases "nodes o p q e 3 = 0" { have c0 "nodes o p q e 3 = 0" { assumption }; simp_at h5 [c0]; have p1 "nodes m b n j 1 = nodes o p q e 1" { meson }; simp } { have c1 "nodes o p q e 3 = 1" { meson }; have c0 "~(nodes m b n j 3 = 0)" { rewrite [p3, c1]; simp }; simp_at h5 [c1]; have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; simp } } { simp
  cases "nodes o p q e 0 = 2"
    { have z "nodes o p q e 0 = 2" { assumption }; have w "nodes m b n j 0 = 2" { rewrite [k0]; assumption }
      note left kids_arrow "o" "p" "q" "e"; note right kids_arrow "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 3"
    { have z "nodes o p q e 0 = 3" { assumption }; have w "nodes m b n j 0 = 3" { rewrite [k0]; assumption }
      note left kids_free "o" "p" "q" "e"; note right kids_free "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have p1 "nodes m b n j 1 = nodes o p q e 1" { meson }; have g3 "(g:num -> hol) (nodes o p q e 3) = h (nodes m b n j 3)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 4"
    { have z "nodes o p q e 0 = 4" { assumption }; have w "nodes m b n j 0 = 4" { rewrite [k0]; assumption }
      note left kids_con "o" "p" "q" "e"; note right kids_con "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have p2 "nodes m b n j 2 = nodes o p q e 2" { meson }; have g3 "(g:num -> hol) (nodes o p q e 3) = h (nodes m b n j 3)" { apply h4 >> meson }; 
      cases "nodes o p q e 2 = 0" { have c0 "nodes o p q e 2 = 0" { assumption }; simp_at h5 [c0]; have p1 "nodes m b n j 1 = nodes o p q e 1" { meson }; simp } { have c1 "~(nodes o p q e 2 = 0)" { assumption }; have c0 "~(nodes m b n j 2 = 0)" { rewrite [p2]; assumption }; simp_at h5 [c1]; have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; simp } } { simp
  cases "nodes o p q e 0 = 5"
    { have z "nodes o p q e 0 = 5" { assumption }; have w "nodes m b n j 0 = 5" { rewrite [k0]; assumption }
      note left kids_bound "o" "p" "q" "e"; note right kids_bound "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have p1 "nodes m b n j 1 = nodes o p q e 1" { meson }; have g3 "(g:num -> hol) (nodes o p q e 3) = h (nodes m b n j 3)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 6"
    { have z "nodes o p q e 0 = 6" { assumption }; have w "nodes m b n j 0 = 6" { rewrite [k0]; assumption }
      note left kids_comb "o" "p" "q" "e"; note right kids_comb "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 7"
    { have z "nodes o p q e 0 = 7" { assumption }; have w "nodes m b n j 0 = 7" { rewrite [k0]; assumption }
      note left kids_lam "o" "p" "q" "e"; note right kids_lam "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 10"
    { have z "nodes o p q e 0 = 10" { assumption }; have w "nodes m b n j 0 = 10" { rewrite [k0]; assumption }
      note left kids_thm "o" "p" "q" "e"; note right kids_thm "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 17"
    { have z "nodes o p q e 0 = 17" { assumption }; have w "nodes m b n j 0 = 17" { rewrite [k0]; assumption }
      note left kids_tcons "o" "p" "q" "e"; note right kids_tcons "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  cases "nodes o p q e 0 = 18"
    { have z "nodes o p q e 0 = 18" { assumption }; have w "nodes m b n j 0 = 18" { rewrite [k0]; assumption }
      note left kids_made "o" "p" "q" "e"; note right kids_made "m" "b" "n" "j"
      simp_at h5 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h6 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]; simp_at h7 [z, moved_to_def, spec_first_def, spec_second_def, spec_third_def]
      have p3 "nodes m b n j 3 = nodes o p q e 3" { meson }; have g1 "(g:num -> hol) (nodes o p q e 1) = h (nodes m b n j 1)" { apply h4 >> meson }; have g2 "(g:num -> hol) (nodes o p q e 2) = h (nodes m b n j 2)" { apply h4 >> meson }; simp } { simp
  simp } } } } } } } } } } }
qed
