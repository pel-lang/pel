theorem spells_all: !k h a n p w wa wn b. spec_spells k h a n p w wa wn b = 1 ==> !i. i < k ==> spec_prior w wa wn (b + (i + 1)) = text h a n (p + i)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h2 [s, spec_spells_next, yes]
  have e "p + (n + 1) = p + n + 1" { arith }
  by_cases "i = n" { rewrite [h5, h4, e, byte_after] }
  apply h1 "h" "a" "n'" "p" "w" "wa" "wn" { assumption } { arith }
qed

theorem spells_moved: !k h a n p q w wa wn b. (!i. i < k ==> text h a n (p + i) = text h a n (q + i)) ==> spec_spells k h a n p w wa wn b = spec_spells k h a n q w wa wn b
proof
  apply num_induct { intro; rewrite [spec_spells_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_spells_next]
  have i "spec_spells n h a n' p w wa wn b = spec_spells n h a n' q w wa wn b" { apply h1; intro; apply h2; arith }
  have e "p + (n + 1) = p + n + 1" { arith }; have f "q + (n + 1) = q + n + 1" { arith }; have t "text h a n' (p + n) = text h a n' (q + n)" { apply h2; arith }
  rewrite [i, e, f, byte_after, t]
qed

theorem same_facts: !h a n p q. same_word (text h a n) p q ==> spec_word h a n p = spec_word h a n q /\ !i. i < spec_word h a n p ==> text h a n (p + i) = text h a n (q + i)
proof
  intro; unfold_at h1 [same_word_def]
  have a1 "n' = spec_word h a n p" { apply word_is; assumption }; have a2 "n' = spec_word h a n q" { apply word_is; assumption }
  conjs { arith } { intro; apply h3; arith }
qed

theorem same_from: !h a n p q. spec_word h a n p = spec_word h a n q ==> (!i. i < spec_word h a n p ==> text h a n (p + i) = text h a n (q + i)) ==> same_word (text h a n) p q
proof
  intro; unfold [same_word_def]; exists "spec_word h a n p"; conjs { apply word_wide } { rewrite [h1]; apply word_wide } { assumption }
qed

theorem named_same: !h a n p q w wa wn e. same_word (text h a n) p q ==> spec_named h a n p w wa wn e = spec_named h a n q w wa wn e
proof
  intro; have f "spec_word h a n p = spec_word h a n q /\ !i. i < spec_word h a n p ==> text h a n (p + i) = text h a n (q + i)" { apply same_facts; assumption }; cases f
  unfold [spec_named_def, spec_written_def]; rewrite [h2]
  by_cases "spec_long_as w wa wn e = spec_word h a n q"
  { have m "spec_spells (spec_long_as w wa wn e) h a n p w wa wn (spec_begins_at w wa wn e) = spec_spells (spec_long_as w wa wn e) h a n q w wa wn (spec_begins_at w wa wn e)" { apply spells_moved; intro; apply h3; arith }
    rewrite [m] }
  simp [h4]
qed

theorem entry_same: !k h a n p q w wa wn. same_word (text h a n) p q ==> spec_entry_of k h a n p w wa wn = spec_entry_of k h a n q w wa wn
proof
  apply num_induct { intro; rewrite [spec_entry_of_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_entry_of_next]
  have i "spec_entry_of n h a n' p w wa wn = spec_entry_of n h a n' q w wa wn" { apply h1; assumption }
  have e "spec_named h a n' p w wa wn n = spec_named h a n' q w wa wn n" { apply named_same; assumption }
  rewrite [i, e]
qed

theorem entry_named: !k h a n p w wa wn. ~(spec_entry_of k h a n p w wa wn = 4294967295) ==> spec_entry_of k h a n p w wa wn < k /\ spec_named h a n p w wa wn (spec_entry_of k h a n p w wa wn) = 1
proof
  apply num_induct { intro; simp_at h1 [spec_entry_of_0]; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h2 [s, spec_entry_of_next]; rewrite [s, spec_entry_of_next]
  by_cases "spec_named h a n' p w wa wn n = 1" { simp [h3]; arith }
  simp_at h2 [h3]; simp [h3]
  have i "spec_entry_of n h a n' p w wa wn < n /\ spec_named h a n' p w wa wn (spec_entry_of n h a n' p w wa wn) = 1" { apply h1; assumption }
  cases i; conjs { arith } { assumption }
qed

theorem named_words: !h a n p q w wa wn e. spec_named h a n p w wa wn e = 1 ==> spec_named h a n q w wa wn e = 1 ==> same_word (text h a n) p q
proof
  intro; simp_at h1 [spec_named_def, spec_written_def, yes]; simp_at h2 [spec_named_def, spec_written_def, yes]; simp_at h4 [h3]
  apply same_from { assumption }
  intro; have x "spec_prior w wa wn (spec_begins_at w wa wn e + (i + 1)) = text h a n (p + i)" { apply spells_all "spec_word h a n q" >> { assumption | arith } }
  have y "spec_prior w wa wn (spec_begins_at w wa wn e + (i + 1)) = text h a n (q + i)" { apply spells_all "spec_word h a n p" >> assumption }
  arith
qed

define entry (h:num -> num) a n (w:num -> num) wa wn p = spec_entry_of 1048576 h a n p w wa wn;

define number_of (h:num -> num) a n (w:num -> num) wa wn p =
  (if entry h a n w wa wn p = 4294967295 then 4294967296 + weigh (spec_word h a n p) (text h a n) p else entry h a n w wa wn p);

theorem number_known: !h a n w wa wn p. ~(entry h a n w wa wn p = 4294967295) ==> number_of h a n w wa wn p = entry h a n w wa wn p
proof intro; unfold [number_of_def]; simp [h1] qed

theorem weigh_moved: !k s p q. (!i. i < k ==> s (p + i) = s (q + i)) ==> weigh k s p = weigh k s q
proof
  apply num_induct { intro; rewrite [weigh_0] }
  intro; have s1 "SUC n = n + 1" { arith }; rewrite [s1, weigh_next]
  have i "weigh n s p = weigh n s q" { apply h1; intro; apply h2; arith }; have t "s (p + n) = s (q + n)" { apply h2; arith }; rewrite [i, t]
qed

theorem numbers_name: !h a n w wa wn. clean h a n ==> naming (text h a n) (number_of h a n w wa wn)
proof
  intro; unfold [naming_def]; intro; split
  { intro; unfold_at h2 [number_of_def]
    have ep "~(entry h a n w wa wn p = 4294967295) ==> entry h a n w wa wn p < 1048576 /\ spec_named h a n p w wa wn (entry h a n w wa wn p) = 1" { unfold [entry_def]; intro; apply entry_named; assumption }
    have eq "~(entry h a n w wa wn q = 4294967295) ==> entry h a n w wa wn q < 1048576 /\ spec_named h a n q w wa wn (entry h a n w wa wn q) = 1" { unfold [entry_def]; intro; apply entry_named; assumption }
    by_cases "entry h a n w wa wn p = 4294967295"
    { by_cases "entry h a n w wa wn q = 4294967295"
      { simp_at h2 [h3, h4]; have g "weigh (spec_word h a n p) (text h a n) p = weigh (spec_word h a n q) (text h a n) q" { arith }
        have b "!z i. i < spec_word h a n z ==> 32 < text h a n (z + i) /\ text h a n (z + i) < 256" { intro; note u word_wide "h" "a" "n" "z"; unfold_at u [wide_def]; unfold_at h1 [clean_def]; conjs { apply h6; assumption } { apply h1 } }
        have c "spec_word h a n p = spec_word h a n q /\ !i. i < spec_word h a n p ==> text h a n (p + i) = text h a n (q + i)" { apply weigh_same >> { assumption | { intro; apply b; assumption } } }
        cases c; apply same_from >> assumption }
      have f "entry h a n w wa wn q < 1048576 /\ spec_named h a n q w wa wn (entry h a n w wa wn q) = 1" { apply eq; assumption }; cases f
      simp_at h2 [h3, h4]; have no "F" { arith }; absurd }
    have f "entry h a n w wa wn p < 1048576 /\ spec_named h a n p w wa wn (entry h a n w wa wn p) = 1" { apply ep; assumption }; cases f
    by_cases "entry h a n w wa wn q = 4294967295" { simp_at h2 [h3, h6]; have no "F" { arith }; absurd }
    have g "entry h a n w wa wn q < 1048576 /\ spec_named h a n q w wa wn (entry h a n w wa wn q) = 1" { apply eq; assumption }; cases g
    simp_at h2 [h3, h6]; have k "spec_named h a n p w wa wn (entry h a n w wa wn q) = 1" { { have r "entry h a n w wa wn q = entry h a n w wa wn p" { arith }; rewrite [r]; assumption } }
    apply named_words "h" "a" "n" "p" "q" "w" "wa" "wn" "entry h a n w wa wn q" >> assumption }
  intro; have e "entry h a n w wa wn p = entry h a n w wa wn q" { unfold [entry_def]; apply entry_same; assumption }
  have f "spec_word h a n p = spec_word h a n q /\ !i. i < spec_word h a n p ==> text h a n (p + i) = text h a n (q + i)" { apply same_facts; assumption }; cases f
  have g "weigh (spec_word h a n p) (text h a n) p = weigh (spec_word h a n p) (text h a n) q" { apply weigh_moved; assumption }
  simp_at g [h3]; unfold [number_of_def]; rewrite [e, h3, h5]
qed
