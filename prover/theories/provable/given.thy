theorem points_give: !k j r. points k j r ==> spec_points k j = r /\ ~(r = 0)
proof
  intro; unfold_at h1 [points_def]; cases h1
  { cases h2 { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } } { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } } }
  { cases h2 { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } } { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } } }
  { have n1 "~(k = 1)" { arith }; have n2 "~(k = 2)" { arith }; conjs { simp [spec_points_def, n1, n2, h2, h3, h4] } { simp [h4] } }
  { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } }
  { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } }
  { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } }
  cases h1 { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } } { conjs { simp [spec_points_def, h1, h2, h3] } { simp [h3] } }
qed

theorem referred_at: !k j h a u x. spec_referred k h a u x = 1 ==> j < k ==> spec_points_back h a u x (j + 1) = 1
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have zz "SUC n = n + 1" { arith }; simp_at h2 [zz, spec_referred_next, yes]
  by_cases "j = n" { rewrite [h5]; assumption }
  apply h1 { assumption } { arith }
qed

theorem others_at: !k f w v g r. spec_others k w v g r = 1 ==> f < k ==> ~(f = r) ==> ~(spec_one_word w v g r f = 1)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have zz "SUC n = n + 1" { arith }; simp_at h2 [zz, spec_others_next, yes];
  by_cases "f = n"
  { have ow "spec_one_word w v g r n = 1" { have nf "n = f" { arith }; rewrite [nf]; assumption }
    cases h6 { have e "f = r" { arith }; absurd } { absurd } }
  note g1 h1 "f" "w" "v" "g" "r"; have lt "f < n" { arith }; have no "~(spec_one_word w v g r f = 1)" { apply h1 >> assumption }; absurd
qed

theorem same_make: !k w v g x r. (!i. i < k ==> spec_prior w v g (x + (i + 1)) = spec_prior w v g (r + (i + 1)) /\ 0 < spec_prior w v g (x + (i + 1))) ==> spec_same_letters k w v g x r = 1
proof
  apply num_induct { intro; apply spec_same_letters_0 }
  intro; have zz "SUC n = n + 1" { arith }; rewrite [zz, spec_same_letters_next]
  have i1 "spec_same_letters n w v g x r = 1" { apply h1; intro; apply h2; arith }
  have q "spec_prior w v g (x + (n + 1)) = spec_prior w v g (r + (n + 1)) /\ 0 < spec_prior w v g (x + (n + 1))" { apply h2; arith }; cases q
  have a1 "1 <= x + (n + 1)" { arith }; have a2 "1 <= r + (n + 1)" { arith }
  have b1 "x + (n + 1) <= g" { by_cases "x + (n + 1) <= g" { assumption } simp_at h4 [spec_prior_def, h5]; have no "F" { arith }; absurd }
  have p2 "0 < spec_prior w v g (r + (n + 1))" { arith }
  have b2 "r + (n + 1) <= g" { by_cases "r + (n + 1) <= g" { assumption } simp_at p2 [spec_prior_def, h5]; have no "F" { arith }; absurd }
  simp_at h3 [spec_prior_def, a1, a2, b1, b2]; simp [i1, h3]
qed

theorem single_given: !h a u w v g. (!x. x < load 4 w v ==> spec_others (load 4 w v) w v g x = 1) ==> 1 <= g ==> !p e f. spec_named h a u p w v g e = 1 ==> spec_named h a u p w v g f = 1 ==> e = f
proof
  intro; by_cases "e = f" { assumption }
  have p1 "spec_prior w v g 1 = load 4 w v" { have d "DIFF 1 1 = 0" { diffs; arith }; unfold [spec_prior_def]; simp [h2, d] }
  simp_at h3 [spec_named_def, spec_written_def, p1, yes]; simp_at h4 [spec_named_def, spec_written_def, p1, yes]
  have sp "!i. i < spec_word h a u p ==> spec_prior w v g (spec_begins_at w v g e + (i + 1)) = spec_prior w v g (spec_begins_at w v g f + (i + 1)) /\ 0 < spec_prior w v g (spec_begins_at w v g e + (i + 1))"
  { intro; have x1 "spec_prior w v g (spec_begins_at w v g e + (i + 1)) = (text h a u) (p + i)" { apply spells_all "spec_long_as w v g e" >> { assumption | arith } }
    have x2 "spec_prior w v g (spec_begins_at w v g f + (i + 1)) = (text h a u) (p + i)" { apply spells_all "spec_long_as w v g f" >> { assumption | arith } }
    have ww "wide (text h a u) p (spec_word h a u p)" { apply word_wide }; unfold_at ww [wide_def]; have big "32 < (text h a u) (p + i)" { apply h11; assumption }; conjs >> arith }
  have sl "spec_same_letters (spec_word h a u p) w v g (spec_begins_at w v g e) (spec_begins_at w v g f) = 1" { apply same_make; assumption }
  have ow "spec_one_word w v g e f = 1" { unfold [spec_one_word_def]; simp [h6, h8, sl] }
  have ot "spec_others (load 4 w v) w v g e = 1" { apply h1; assumption }
  have nf "~(f = e)" { intro; have z "e = f" { arith }; absurd }
  have no "~(spec_one_word w v g e f = 1)" { apply others_at "load 4 w v" >> assumption }; absurd
qed

theorem letters_at: !k i w v g x. spec_all_letters k w v g x = 1 ==> i < k ==> 32 < spec_prior w v g (x + (i + 1)) /\ spec_prior w v g (x + (i + 1)) < 256
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have zz "SUC n = n + 1" { arith }; simp_at h2 [zz, spec_all_letters_next, yes]
  by_cases "i = n"
  { have m1 "1 <= x + (n + 1)" { arith }
    have wi "DIFF (x + (n + 1)) 1 < g" { by_cases "DIFF (x + (n + 1)) 1 < g" { assumption } have dz "32 < spec_drawn w v g (DIFF (x + (n + 1)) 1)" { assumption }; simp_at dz [spec_drawn_def, h7]; have no "F" { arith }; absurd }
    have m2 "x + (n + 1) <= g" { have d "DIFF (x + (n + 1)) 1 = x + n" { diffs; arith }; arith }
    have e "spec_prior w v g (x + (n + 1)) = spec_drawn w v g (DIFF (x + (n + 1)) 1)" { unfold [spec_prior_def, spec_drawn_def]; simp [m1, m2, wi] }
    rewrite [h6, e]; conjs >> assumption }
  apply h1 { assumption } { arith }
qed

theorem name_letters: !w v g k i. spec_fixed_name_at w v g k = 1 ==> i < spec_fixed_size k ==>
  32 < spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) < 256
proof intro; simp_at h1 [spec_fixed_name_at_def, spec_reads_as_def, yes]; apply letters_at "spec_fixed_size k" >> assumption qed

theorem letters_given: !w v g k i. spec_fixed_words 7 w v g = 1 ==> k < 7 ==> i < spec_fixed_size k ==>
  32 < spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) < 256
proof intro; apply name_letters { apply fixed_at "7" >> assumption } { assumption } qed

theorem read_rightly: !h a u x. clean h a u ==> x <= u ==> starts (text h a u) x ==> spec_read_line h a u x = 1 ==> ~(line_kind h a u x = 8) ==>
  rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1 /\ spec_referred (spec_count u h a u x 0) h a u x = 1
proof
  intro; have f "spec_fresh_line h a u x = 1" { rewrite [starts_fresh]; simp [h3] }
  by_cases "spec_head_line h a u x = 1"
  { have k "line_kind h a u x = 8" { apply opens_kind { assumption } { assumption } { unfold [opens_def]; conjs { assumption } { right; apply head_says; assumption } } }; absurd }
  unfold_at h4 [spec_read_line_def]
  by_cases "spec_code (spec_key h a u x) = 0" { simp_at h4 [f, h6, h7]; absurd }
  simp_at h4 [f, h6, h7, yes]; note s spelled_right "h" "a" "u" "x"; simp_at s [kind_in_is]; conjs >> assumption
qed

theorem refs_given: !h a u x j r. clean h a u ==> x <= u ==> starts (text h a u) x ==> spec_read_line h a u x = 1 ==> points (line_kind h a u x) j r ==> number_at (text h a u) x j (spec_ref_in h a u x j) ==> spec_ref_in h a u x j < spec_tally_in x h a u r
proof
  intro; have pg "spec_points (line_kind h a u x) j = r /\ ~(r = 0)" { apply points_give; assumption }; cases pg
  have k8 "~(line_kind h a u x = 8)" { intro; simp_at h5 [points_def, h9]; absurd }
  have rr "rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1 /\ spec_referred (spec_count u h a u x 0) h a u x = 1" { apply read_rightly >> assumption }; cases rr
  unfold_at h9 [rightly_def]
  have pl "?p. place j (text h a u) x p" { unfold_at h6 [number_at_def]; cases h6; exists "p"; assumption }; cases pl
  have jc "j <= spec_count u h a u x 0" { apply closes_once "spec_count u h a u x 0" "j" "(text h a u)" "x" "p" >> assumption }
  have j0 "1 <= j" { by_cases "j = 0" { simp_at h5 [points_def, h15]; absurd } arith }
  have pb "spec_points_back h a u x (DIFF j 1 + 1) = 1" { apply referred_at "spec_count u h a u x 0" { assumption } { diffs; arith } }
  have dj "DIFF j 1 + 1 = j" { diffs; arith }; simp_at pb [dj, spec_points_back_def, kind_in_is, h7, h8, yes]; assumption
qed

theorem bare_given: !h a u w v g x. starts (text h a u) x ==> ~(x = 0) ==> line_kind h a u x = 7 ==> spec_known_name h a u w v g x = 1 ==>
  (spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1) /\ (spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1))
proof
  intro; have lb "spec_last_byte h a u x = 10" { unfold_at h1 [starts_def]; cases h1 { absurd }; rewrite [h1, byte_after]; assumption }
  simp_at h4 [spec_known_name_def, lb, kind_in_is, h3, yes]
  have no "~(12 = 0) /\ ~(30 = 0) /\ ~(30 = 12)" { conjs >> arith }; cases no
  conjs
  { intro; by_cases "spec_ended h a u x 1 = 1" { assumption }
    cases h10 { simp_at h6 [spec_bare_def, h10, h11]; absurd } { simp_at h6 [spec_bare_def, h10, h11, h7]; absurd } }
  { intro; simp_at h6 [spec_bare_def, h10, h11, h8, h9]; absurd }
qed

theorem fine_all: !m b z n. (!x. x < n ==> spec_fine m b z x = 1) ==> (!x. x < n ==> spec_new x m b z x = 1) ==> sane m b z n
proof intro; unfold [sane_def]; intro; conjs { apply h1; assumption } { apply h2; assumption } qed

theorem sworn_read: !m b z d e y n h a u w v g x. spec_sworn m b z d e y n h a u w v g x = 1 ==> spec_read_line h a u x = 1 /\ spec_known_name h a u w v g x = 1
proof intro; note sc sworn_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x"; cases sc; have cl "spec_clean h a u w v g x = 1" { assumption }; simp_at cl [spec_clean_def, yes]; conjs >> assumption qed

theorem world_given: !m b z d e y n h a u w v g t. clean h a u ==> t <= u ==> opens (text h a u) 0 ==> opens (text h a u) 17008 ==> (!x. x < t ==> spec_sworn m b z d e y n h a u w v g x = 1) ==>
  (!x. x < n ==> spec_fine m b z x = 1) ==> (!x. x < n ==> spec_new x m b z x = 1) ==> n * 8 <= z ==> 1 < n ==> spec_at_cell m b z 8 = 8 ==>
  spec_fixed_words 7 w v g = 1 ==> (!x. x < load 4 w v ==> spec_others (load 4 w v) w v g x = 1) ==> g = 8388608 ==> world m b z d e y n h a u w v g t n
proof
  intro
  have sg "!p e f. spec_named h a u p w v g e = 1 ==> spec_named h a u p w v g f = 1 ==> e = f" { have g1 "1 <= g" { arith }; note su single_given "h" "a" "u" "w" "v" "g"; assumption }
  have rd "!x. x < t ==> spec_read_line h a u x = 1 /\ spec_known_name h a u w v g x = 1"
  { intro; have sw "spec_sworn m b z d e y n h a u w v g x = 1" { apply h5; assumption }; apply sworn_read "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g"; assumption }
  have ba "!x. x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> (spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1) /\ (spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1))"
  { intro; have rx "spec_read_line h a u x = 1 /\ spec_known_name h a u w v g x = 1" { apply rd; assumption }; cases rx
    have x0 "~(x = 0)" { intro; have k "line_kind h a u 0 = 8" { apply opens_kind >> { assumption | arith } }; have ko "line_kind h a u 0 = 7" { have e "0 = x" { arith }; rewrite [e]; assumption }; arith }
    apply bare_given >> assumption }
  have pl "!x. x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1" { intro; have bb "(spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1) /\ (spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1))" { apply ba >> assumption }; cases bb; apply h18; assumption }
  have th "!x. x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1)" { intro; have bb "(spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1) /\ (spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1))" { apply ba >> assumption }; cases bb; have no "~(spec_ended h a u x 1 = 1)" { apply h20; assumption }; absurd }
  have rf "!x j r. x < t ==> starts (text h a u) x ==> points (line_kind h a u x) j r ==> number_at (text h a u) x j (spec_ref_in h a u x j) ==> spec_ref_in h a u x j < spec_tally_in x h a u r"
  { intro; have rx "spec_read_line h a u x = 1 /\ spec_known_name h a u w v g x = 1" { apply rd; assumption }; cases rx; apply refs_given >> { assumption | arith } }
  have sa "sane m b z n" { apply fine_all >> assumption }
  have em "nodes m b z 1 0 = 8" { have z8 "8 < z" { arith }; note cl cell_load "m" "b" "z" "8"; unfold [nodes_def, spec_field_def]; simp_at h10 [cl]; assumption }
  have le "!k i. k < 7 ==> i < spec_fixed_size k ==> 32 < spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) < 256" { intro; apply letters_given >> assumption }
  have gs "g < 4294967296" { arith }; have nn "n <= n" { arith }
  unfold [world_def]; conjs >> assumption
qed
