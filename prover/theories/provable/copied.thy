define carries s u (at:num -> num) c = (!e j. e < c /\ at e = j + 1 ==> carried s u at e j);

theorem sane_at: !m b n c i. sane m b n c /\ i < c ==> spec_fine m b n i = 1
proof intro; unfold_at h1 [sane_def]; note a h1 "i"; meson qed

theorem tree_copied: !o p q m b n at c d. sane o p q c /\ sane m b n d /\ carries (nodes o p q) (nodes m b n) at c ==>
  !e j. e < c /\ at e = j + 1 /\ j < d ==> tree (nodes o p q) e = tree (nodes m b n) j
proof
  intro
  have all "!w e j. e < w /\ e < c /\ at e = j + 1 /\ j < d ==> tree (nodes o p q) e = tree (nodes m b n) j"
    { apply num_induct
      { intro; arith }
      { intro
        have one "tree (nodes o p q) e' = node_step (tree (nodes o p q)) (nodes o p q) e'" { apply tree_open "o" "p" "q" "c" >> assumption }
        have two "tree (nodes m b n) j' = node_step (tree (nodes m b n)) (nodes m b n) j'" { apply tree_open "m" "b" "n" "d" >> assumption }
        rewrite [one, two]; apply step_copy "o" "p" "q" "m" "b" "n" "at"
        { apply sane_at "o" "p" "q" "c" >> assumption }
        { apply sane_at "m" "b" "n" "d" >> assumption }
        { unfold_at h3 [carries_def]; apply h3 >> assumption }
        { intro; apply h7 >> { arith | assumption } } } }
  apply all "e + 1" >> { arith | assumption }
qed

theorem list_copied: !s u at e j. carried s u at e j ==> s e 0 = 9 \/ s e 0 = 10 ==> at (s e 1) = u j 1 + 1 /\ at (s e 2) = u j 2 + 1 /\ u j 0 = s e 0
proof
  intro; unfold_at h1 [carried_def]
  cases h2
  { have z "s e 0 = 9" { assumption }
    simp_at h3 [z, moved_to_def, spec_first_def]; simp_at h4 [z, moved_to_def, spec_second_def]; conjs >> meson }
  { have z "s e 0 = 10" { assumption }
    simp_at h3 [z, moved_to_def, spec_first_def]; simp_at h4 [z, moved_to_def, spec_second_def]; conjs >> meson }
qed

theorem member_copied: !o p q m b n at c d. sane o p q c /\ sane m b n d /\ carries (nodes o p q) (nodes m b n) at c ==>
  !k e j x. e < c /\ at e = j + 1 /\ j < d ==> (member k (nodes o p q) e x <=> member k (nodes m b n) j x)
proof
  intro
  have all "!k e j x. e < c /\ at e = j + 1 /\ j < d ==> (member k (nodes o p q) e x <=> member k (nodes m b n) j x)"
    { apply num_induct
      { intro; rewrite [member_def] }
      { intro; rewrite [member_def]
        have one "carried (nodes o p q) (nodes m b n) at e' j'" { unfold_at h3 [carries_def]; apply h3 >> assumption }
        have kind "nodes m b n j' 0 = nodes o p q e' 0" { unfold_at one [carried_def]; assumption }
        rewrite [kind]
        cases "nodes o p q e' 0 = 9"
        { have z "nodes m b n j' 0 = 9" { rewrite [kind]; assumption }
          have both "at (nodes o p q e' 1) = nodes m b n j' 1 + 1 /\ at (nodes o p q e' 2) = nodes m b n j' 2 + 1 /\ nodes m b n j' 0 = nodes o p q e' 0"
            { apply list_copied { assumption } { left; assumption } }
          have f1 "spec_fine o p q e' = 1" { apply sane_at "o" "p" "q" "c" >> assumption }
          have f2 "spec_fine m b n j' = 1" { apply sane_at "m" "b" "n" "d" >> assumption }
          note k1 kids_list "o" "p" "q" "e'"; note k2 kids_list "m" "b" "n" "j'"
          have a1 "nodes o p q e' 1 < c" { have t "nodes o p q e' 1 < e'" { meson }; arith }
          have a2 "nodes o p q e' 2 < c" { have t "nodes o p q e' 2 < e'" { meson }; arith }
          have b1 "nodes m b n j' 1 < d" { have t "nodes m b n j' 1 < j'" { meson }; arith }
          have b2 "nodes m b n j' 2 < d" { have t "nodes m b n j' 2 < j'" { meson }; arith }
          have t1 "tree (nodes o p q) (nodes o p q e' 1) = tree (nodes m b n) (nodes m b n j' 1)"
            { apply tree_copied "o" "p" "q" "m" "b" "n" "at" "c" "d" >> { assumption | meson } }
          have t2 "member n' (nodes o p q) (nodes o p q e' 2) x <=> member n' (nodes m b n) (nodes m b n j' 2) x"
            { apply h7 >> { assumption | meson } }
          rewrite [t1, t2] }
        { have no "~(nodes o p q e' 0 = 9)" { assumption }; clear kind; simp [no] } } }
  apply all >> assumption
qed

theorem member_enough: !m b n c. sane m b n c ==> !k r l x. l < c /\ l < k /\ l < r ==> (member k (nodes m b n) l x <=> member r (nodes m b n) l x)
proof
  intro
  have all "!k r l x. l < c /\ l < k /\ l < r ==> (member k (nodes m b n) l x <=> member r (nodes m b n) l x)"
    { apply num_induct
      { intro; arith }
      { intro; note z num_cases "r'"; cases z { arith }
        { rewrite [h9, member_def]
          cases "nodes m b n l' 0 = 9"
          { have f "spec_fine m b n l' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
            note kid kids_list "m" "b" "n" "l'"
            have low "nodes m b n l' 2 < l'" { meson }
            have t "member n' (nodes m b n) (nodes m b n l' 2) x <=> member m' (nodes m b n) (nodes m b n l' 2) x" { apply h5 >> arith }
            rewrite [t] }
          { simp } } } }
  apply all >> assumption
qed

theorem carried_from: !s v u at e j. (!f. f < 8 ==> s e f = v e f) /\ carried v u at e j ==> carried s u at e j
proof
  intro
  have c0 "s e 0 = v e 0" { apply h1; arith }
  have c1 "s e 1 = v e 1" { apply h1; arith }
  have c2 "s e 2 = v e 2" { apply h1; arith }
  have c3 "s e 3 = v e 3" { apply h1; arith }
  unfold_at h2 [carried_def]; unfold [carried_def]; rewrite [c0, c1, c2, c3]; conjs >> assumption
qed

theorem copy_holds: claim_copy
proof
  unfold [claim_copy_def]; intro; unfold_at h4 [granted_def]
  have at "marks t c i = DIFF (load 4 t (c + i * 4)) 1 + 1" { unfold [marks_def]; diffs; arith }
  have all "carries (nodes u v w) (nodes m b n) (marks t c) (i + 1)"
    { unfold [carries_def]; intro
      have here "load 4 t (c + e * 4) = j + 1" { have raw "marks t c e = j + 1" { assumption }; unfold_at raw [marks_def]; assumption }
      have some "~(load 4 t (c + e * 4) = 0)" { rewrite [here]; arith }
      have low "DIFF (load 4 t (c + e * 4)) 1 = j" { rewrite [here]; diffs; arith }
      have copy "spec_copied o p q m b n t c k e j = 1" { note z h5 "e"; unfold_at z [low]; assumption }
      apply carried_from "nodes u v w" "nodes o p q"
      { intro; unfold_at h4 [matched_def]; apply h4 >> assumption }
      { apply copied_open "o" "p" "q" "m" "b" "n" "t" "c" "k"; assumption } }
  have set "?d. d = DIFF (load 4 t (c + i * 4)) 1" { exists "DIFF (load 4 t (c + i * 4)) 1"; rewrite [reflexive] }
  cases set
  have back "DIFF (load 4 t (c + i * 4)) 1 = d" { by [h10] }
  have top "load 4 t (c + i * 4) = d + 1" { diffs; arith }
  have mark "marks t c i = d + 1" { unfold [marks_def]; assumption }
  have clean "sane m b n (d + 1)" { unfold_at h6 [top]; assumption }
  rewrite [back]
  have one "carried (nodes u v w) (nodes m b n) (marks t c) i d" { unfold_at all [carries_def]; apply h11 >> { arith | assumption } }
  have both "marks t c (nodes u v w i 1) = nodes m b n d 1 + 1 /\ marks t c (nodes u v w i 2) = nodes m b n d 2 + 1 /\ nodes m b n d 0 = nodes u v w i 0"
    { apply list_copied { assumption } { right; assumption } }
  have kind "nodes m b n d 0 = 10" { by [both, h8] }
  split { assumption }
  have f1 "spec_fine u v w i = 1" { apply sane_at "u" "v" "w" "i + 1" >> { assumption | arith } }
  have f2 "spec_fine m b n d = 1" { apply sane_at "m" "b" "n" "d + 1" >> { assumption | arith } }
  note k1 kids_thm "u" "v" "w" "i"; note k2 kids_thm "m" "b" "n" "d"
  have a1 "nodes u v w i 1 < i" { meson }
  have a2 "nodes u v w i 2 < i" { meson }
  have b1 "nodes m b n d 1 < d" { meson }
  have b2 "nodes m b n d 2 < d" { meson }
  have t "tree (nodes u v w) (nodes u v w i 2) = tree (nodes m b n) (nodes m b n d 2)"
    { apply tree_copied "u" "v" "w" "m" "b" "n" "marks t c" "i + 1" "d + 1" >> { assumption | arith | meson } }
  have l "hyps (nodes u v w) (nodes u v w i 1) = hyps (nodes m b n) (nodes m b n d 1)"
    { ext; unfold [hyps_def]
      have left "member (SUC (nodes u v w i 1)) (nodes u v w) (nodes u v w i 1) x <=> member (i + d) (nodes u v w) (nodes u v w i 1) x"
        { apply member_enough "u" "v" "w" "i + 1" >> { assumption | arith } }
      have right "member (SUC (nodes m b n d 1)) (nodes m b n) (nodes m b n d 1) x <=> member (i + d) (nodes m b n) (nodes m b n d 1) x"
        { apply member_enough "m" "b" "n" "d + 1" >> { assumption | arith } }
      rewrite [left, right]
      apply member_copied "u" "v" "w" "m" "b" "n" "marks t c" "i + 1" "d + 1" >> { assumption | arith | meson } }
  unfold_at h9 [stated_def]; unfold [stated_def]; by [h9, t, l]
qed
