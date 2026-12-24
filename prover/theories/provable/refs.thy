theorem starts_fresh: !h a n x. spec_fresh_line h a n x = (if starts (text h a n) x then 1 else 0)
proof
  intro; note z num_cases "x"; unfold [spec_fresh_line_def, starts_def]; cases z { simp [h1] }
  have s "SUC m = m + 1" { arith }; have e "x = m + 1" { arith }; have t "~(m + 1 = 0)" { arith }; rewrite [e, byte_after]; simp [t]
  by_cases "text h a n m = 10" { simp [h2]; have g "?y. m + 1 = y + 1 /\ text h a n y = 10" { exists "m"; conjs { arith } { assumption } }; simp [g] }
  have g "~(?y. m + 1 = y + 1 /\ text h a n y = 10)" { intro; have w "m = y" { arith }; have u "text h a n m = 10" { rewrite [w]; assumption }; absurd }; simp [g, h2]
qed

theorem before_next: !x c s. before (x + 1) c s = (if opens s x then 0 else if starts s x /\ c s x then before x c s + 1 else before x c s)
proof intro; have e "x + 1 = SUC x" { arith }; rewrite [e]; note d before_def; cases d; apply h2 qed

theorem before_0: !c s. before 0 c s = 0
proof simp [before_def] qed

define kinds_known (h:num -> num) a n g = (clean h a n /\ g <= n /\ !x. x < g ==> starts (text h a n) x ==> (line_kind h a n x = 8 <=> opens (text h a n) x));

define fits_class (h:num -> num) a n (K:(num -> num) -> num -> bool) c = (~(c = 0) /\ !p. p <= n ==> (K (text h a n) p <=> spec_class (line_kind h a n p) = c));

theorem tally_is: !x h a n g K c. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==> spec_tally_in x h a n c = before x K (text h a n)
proof
  apply num_induct
  { intro; rewrite [spec_tally_in_0, before_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_tally_in_next, before_next, starts_fresh, kind_in_is]
  have i "spec_tally_in n h a n' c = before n K (text h a n')" { apply h1 "h" "a" "n'" "g" >> { assumption | arith } }; rewrite [i]; have gn "g <= n'" { unfold_at h2 [kinds_known_def]; assumption }
  by_cases "starts (text h a n') n"
  { have k "line_kind h a n' n = 8 <=> opens (text h a n') n" { unfold_at h2 [kinds_known_def]; apply h6 >> { assumption | arith } }
    have f "K (text h a n') n <=> spec_class (line_kind h a n' n) = c" { unfold_at h3 [fits_class_def]; apply h6; arith }
    rewrite [k, f]; simp [h5] }
  have o "~opens (text h a n') n" { intro; unfold_at h6 [opens_def]; absurd }
  simp [h5, o]
qed

theorem opens_starts: !s x. opens s x ==> starts s x
proof intro; unfold_at h1 [opens_def]; assumption qed

theorem class_open: spec_class 8 = 0
proof simp [spec_class_def] qed

define stands_at s x K v q = (q < x /\ starts s q /\ K s q /\ before q K s = v /\ !y. q < y /\ y < x ==> ~opens s y);

theorem stands_on: !s n K v q. stands_at s n K v q ==> ~opens s n ==> stands_at s (n + 1) K v q
proof
  intro; unfold_at h1 [stands_at_def]; unfold [stands_at_def]; conjs { arith } { assumption } { assumption } { assumption }
  intro; by_cases "y = n" { simp_at h9 [h10]; absurd }
  have u "~opens s y" { apply h6 >> arith }; absurd
qed

theorem known_facts: !h a n g K c x. kinds_known h a n g ==> fits_class h a n K c ==> x < g ==>
  (starts (text h a n) x ==> (line_kind h a n x = 8 <=> opens (text h a n) x)) /\ (K (text h a n) x <=> spec_class (line_kind h a n x) = c) /\ ~(c = 0)
proof
  intro; unfold_at h1 [kinds_known_def]; unfold_at h2 [fits_class_def]; conjs { intro; apply h5 >> assumption } { apply h6; arith } { assumption }
qed

theorem line_in_is: !x h a n g K c v q. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==> spec_line_in x h a n c v = q ==> ~(q = 4294967295) ==>
  stands_at (text h a n) x K v q
proof
  apply num_induct
  { intro; simp_at h4 [spec_line_in_0]; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h5 [s, spec_line_in_next, starts_fresh, kind_in_is]; rewrite [s]
  have f "(starts (text h a n') n ==> (line_kind h a n' n = 8 <=> opens (text h a n') n)) /\ (K (text h a n') n <=> spec_class (line_kind h a n' n) = c) /\ ~(c = 0)"
    { apply known_facts "h" "a" "n'" "g" >> { assumption | arith } }; cases f
  have i "spec_line_in n h a n' c v = q ==> stands_at (text h a n') n K v q" { intro; apply h1 "h" "a" "n'" "g" "K" "c" >> { assumption | arith } }
  by_cases "starts (text h a n') n"
  { by_cases "line_kind h a n' n = 8" { simp_at h5 [h10, h11]; absurd }
    have o "~opens (text h a n') n" { intro; absurd | meson }
    by_cases "spec_class (line_kind h a n' n) = c"
    { by_cases "spec_tally_in n h a n' c = v"
      { have kn "K (text h a n') n" { rewrite [h8]; assumption }; have t "spec_tally_in n h a n' c = before n K (text h a n')" { apply tally_is "n" "h" "a" "n'" "g" >> { assumption | arith } }
        have g "stands_at (text h a n') (n + 1) K v n" { unfold [stands_at_def]; conjs { arith } { assumption } { assumption } { arith } { intro; arith } }
        simp_at h5 [h10, h11, h12, h13]; have e "q = n" { arith }; rewrite [e]; assumption }
      simp_at h5 [h10, h11, h12, h13]; apply stands_on { apply i; assumption } { assumption } }
    simp_at h5 [h10, h11, h12]; apply stands_on { apply i; assumption } { assumption } }
  have o "~opens (text h a n') n" { intro; note z opens_starts "text h a n'" "n"; absurd }
  simp_at h5 [h10]; apply stands_on { apply i; assumption } { assumption }
qed

theorem stands_below: !s n K v q. stands_at s (n + 1) K v q ==> ~(q = n) ==> stands_at s n K v q /\ ~opens s n
proof
  intro; unfold_at h1 [stands_at_def]; unfold [stands_at_def]
  conjs { arith } { assumption } { assumption } { assumption } { intro; have u "~opens s y" { apply h6 >> arith }; absurd } { apply h6 >> arith }
qed

theorem before_grows: !x s K v q. stands_at s x K v q ==> ~opens s q ==> v + 1 <= before x K s
proof
  apply num_induct
  { intro; unfold_at h1 [stands_at_def]; have no "F" { arith }; absurd }
  intro; have s1 "SUC n = n + 1" { arith }; simp_at h2 [s1]; rewrite [s1, before_next]
  by_cases "q = n"
  { simp_at h2 [h4]; simp_at h3 [h4]; unfold_at h2 [stands_at_def]; simp [h3, h5, h6, h7]; arith }
  have b "stands_at s n K v q /\ ~opens s n" { apply stands_below >> assumption }; cases b
  have g "v + 1 <= before n K s" { apply h1 "s" "K" "v" "q" >> assumption }; simp [h6]; by_cases "starts s n /\ K s n" { simp [h7, h8]; arith } simp [h7]; assumption
qed

theorem line_in_found: !x h a n g K c v q. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==> stands_at (text h a n) x K v q ==> spec_line_in x h a n c v = q
proof
  apply num_induct
  { intro; unfold_at h4 [stands_at_def]; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h5 [s]; rewrite [s, spec_line_in_next, starts_fresh, kind_in_is]
  have f "(starts (text h a n') n ==> (line_kind h a n' n = 8 <=> opens (text h a n') n)) /\ (K (text h a n') n <=> spec_class (line_kind h a n' n) = c) /\ ~(c = 0)"
    { apply known_facts "h" "a" "n'" "g" >> { assumption | arith } }; cases f
  have t "spec_tally_in n h a n' c = before n K (text h a n')" { apply tally_is "n" "h" "a" "n'" "g" >> { assumption | arith } }
  by_cases "q = n"
  { simp_at h5 [h9]; unfold_at h5 [stands_at_def]; have cl "spec_class (line_kind h a n' n) = c" { simp_at h11 [h7]; assumption }
    have no "~(line_kind h a n' n = 8)" { intro; simp_at cl [h14, class_open]; have z "F" { arith }; absurd }
    simp [h10, no, cl, t, h12]; arith }
  have b "stands_at (text h a n') n K v q /\ ~opens (text h a n') n" { apply stands_below >> assumption }; cases b
  have i "spec_line_in n h a n' c v = q" { apply h1 "h" "a" "n'" "g" "K" >> { assumption | arith } }
  by_cases "starts (text h a n') n"
  { have no "~(line_kind h a n' n = 8)" { intro; have z "opens (text h a n') n" { meson }; absurd }
    by_cases "spec_class (line_kind h a n' n) = c"
    { have qo "~opens (text h a n') q"
      { intro; unfold_at h10 [stands_at_def]
        have w "(starts (text h a n') q ==> (line_kind h a n' q = 8 <=> opens (text h a n') q)) /\ (K (text h a n') q <=> spec_class (line_kind h a n' q) = c) /\ ~(c = 0)"
          { apply known_facts "h" "a" "n'" "g" >> { assumption | arith } }; cases w
        have k8 "line_kind h a n' q = 8" { meson }; have kc "spec_class (line_kind h a n' q) = c" { meson }; simp_at kc [k8, class_open]; have z "F" { arith }; absurd }
      have g "v + 1 <= before n K (text h a n')" { apply before_grows "n" "text h a n'" "K" "v" "q" >> assumption }
      have d "~(before n K (text h a n') = v)" { arith }
      simp [h12, no, h13, t, d]; assumption }
    simp [h12, no, h13]; assumption }
  simp [h12]; assumption
qed

theorem refers_line: !h a n g K c x k q. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==> 0 < k ==> refers K (text h a n) x k q ==>
  spec_line_in x h a n c (spec_ref_in h a n x k) = q
proof
  intro; unfold_at h5 [refers_def]; unfold [spec_ref_in_def]
  have e "v = spec_value_in h a n (spec_start_of k h a n x)" { apply number_read "k" >> assumption }
  apply line_in_found "x" "h" "a" "n" "g" "K" { assumption } { assumption } { assumption }
  unfold [stands_at_def]; conjs >> { assumption | arith }
qed

theorem line_refers: !h a n g K c x k q. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==>
  number_at (text h a n) x k (spec_ref_in h a n x k) ==> spec_line_in x h a n c (spec_ref_in h a n x k) = q ==> ~(q = 4294967295) ==> refers K (text h a n) x k q
proof
  intro; have g "stands_at (text h a n) x K (spec_ref_in h a n x k) q" { apply line_in_is "x" "h" "a" "n" "g" "K" "c" >> assumption }
  unfold [refers_def]; exists "spec_ref_in h a n x k"; unfold_at g [stands_at_def]; conjs >> assumption
qed

theorem line_in_there: !x h a n g K c v. kinds_known h a n g ==> fits_class h a n K c ==> x <= g ==> v < spec_tally_in x h a n c ==> stands_at (text h a n) x K v (spec_line_in x h a n c v)
proof
  apply num_induct
  { intro; simp_at h4 [spec_tally_in_0]; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h5 [s, spec_tally_in_next, starts_fresh, kind_in_is]; rewrite [s, spec_line_in_next, starts_fresh, kind_in_is]
  have f "(starts (text h a n') n ==> (line_kind h a n' n = 8 <=> opens (text h a n') n)) /\ (K (text h a n') n <=> spec_class (line_kind h a n' n) = c) /\ ~(c = 0)"
    { apply known_facts "h" "a" "n'" "g" >> { assumption | arith } }; cases f
  have i "v < spec_tally_in n h a n' c ==> stands_at (text h a n') n K v (spec_line_in n h a n' c v)" { intro; apply h1 "h" "a" "n'" "g" "K" "c" >> { assumption | arith } }
  by_cases "starts (text h a n') n"
  { by_cases "line_kind h a n' n = 8" { simp_at h5 [h9, h10]; absurd }
    have o "~opens (text h a n') n" { intro; have z "line_kind h a n' n = 8" { meson }; absurd }
    by_cases "spec_class (line_kind h a n' n) = c"
    { by_cases "spec_tally_in n h a n' c = v"
      { simp [h9, h10, h11, h12]; have t "spec_tally_in n h a n' c = before n K (text h a n')" { apply tally_is "n" "h" "a" "n'" "g" >> { assumption | arith } }
        have kn "K (text h a n') n" { rewrite [h7]; assumption }
        unfold [stands_at_def]; conjs { arith } { assumption } { assumption } { arith } { intro; arith } }
      simp_at h5 [h9, h10, h11]; simp [h9, h10, h11, h12]; apply stands_on { apply i; arith } { assumption } }
    simp_at h5 [h9, h10, h11]; simp [h9, h10, h11]; apply stands_on { apply i; assumption } { assumption } }
  have o "~opens (text h a n') n" { intro; note z opens_starts "text h a n'" "n"; absurd }
  simp_at h5 [h9]; simp [h9]; apply stands_on { apply i; assumption } { assumption }
qed
