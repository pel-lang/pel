theorem lettered_is: !k w wa wn b s p. (!i. i < k ==> spec_prior w wa wn (b + (i + 1)) = s (p + i) /\ 32 < s (p + i)) ==> spec_lettered k w wa wn b = weigh k s p
proof
  apply num_induct { intro; rewrite [spec_lettered_0, weigh_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_lettered_next, weigh_next]
  have i "spec_lettered n w wa wn b = weigh n s p" { apply h1; intro; apply h2; arith }
  have q "spec_prior w wa wn (b + (n + 1)) = s (p + n) /\ 32 < s (p + n)" { apply h2; arith }; cases q
  by_cases "b + (n + 1) <= wn"
  { have o "1 <= b + (n + 1)" { arith }; simp_at h3 [spec_prior_def, o, h5]; rewrite [i]; arith }
  simp_at h3 [spec_prior_def, h5]; have no "F" { arith }; absurd
qed

theorem entry_word: !h a u w v g p. ~(entry h a u w v g p = 4294967295) ==> spec_named h a u p w v g (entry h a u w v g p) = 1
proof
  intro; unfold_at h1 [entry_def]; unfold [entry_def]
  have k "spec_entry_of 1048576 h a u p w v g < 1048576 /\ spec_named h a u p w v g (spec_entry_of 1048576 h a u p w v g) = 1" { apply entry_named; assumption }; cases k; assumption
qed

theorem reads_right: !W h a u w v g p e k c. sound_word W ==> clean h a u ==> spec_named h a u p w v g e = 1 ==> letters W = k ==> heavy W 0 = c ==>
  spec_reads_as w v g e k c = 1 ==> says W (text h a u) p
proof
  intro; unfold_at h2 [clean_def]; simp_at h3 [spec_named_def, spec_written_def, yes]
  have ww "wide (text h a u) p (spec_word h a u p)" { apply word_wide }
  have le "spec_lettered (spec_word h a u p) w v g (spec_begins_at w v g e) = weigh (spec_word h a u p) (text h a u) p"
  { apply lettered_is; intro; conjs { simp_at h8 [h7]; apply spells_all "spec_word h a u p" >> assumption } { unfold_at ww [wide_def]; apply h10; assumption } }
  simp_at h6 [spec_reads_as_def, yes]
  apply word_known "W" "(text h a u)" "p" "spec_word h a u p"; conjs >> { assumption | { have x1 "weigh (spec_word h a u p) (text h a u) p = heavy W 0" { simp_at le [h9]; rewrite [h9]; arith }; assumption } }
qed

theorem spells_make: !k h a n p w wa wn b. (!i. i < k ==> spec_prior w wa wn (b + (i + 1)) = text h a n (p + i)) ==> spec_spells k h a n p w wa wn b = 1
proof
  apply num_induct { intro; rewrite [spec_spells_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_spells_next]
  have i "spec_spells n h a n' p w wa wn b = 1" { apply h1; intro; apply h2; arith }
  have q "spec_prior w wa wn (b + (n + 1)) = text h a n' (p + n)" { apply h2; arith }
  have z "p + (n + 1) = p + n + 1" { arith }; rewrite [z, byte_after]; simp [i, q]
qed

theorem right_with: !G W h a u w v g p e k c. (!i. G i = spec_prior w v g (spec_begins_at w v g e + (i + 1))) ==> sound_word W ==> clean h a u ==> letters W = k ==> heavy W 0 = c ==> spec_reads_as w v g e k c = 1 ==>
  (!i. i < k ==> 32 < spec_prior w v g (spec_begins_at w v g e + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g e + (i + 1)) < 256) ==> 0 < k ==> says W (text h a u) p ==> spec_named h a u p w v g e = 1
proof
  intro; unfold_at h3 [clean_def]; simp_at h6 [spec_reads_as_def, yes]
  have wd "wide (text h a u) p (letters W)" { apply says_wide >> assumption }
  have wn "letters W = spec_word h a u p" { apply word_is; assumption }
  have hv "weigh (letters W) (text h a u) p = heavy W 0" { apply says_heavy; assumption }
  have gs "!i. i < k ==> 32 < G (0 + i) /\ G (0 + i) < 256" { intro; have z "0 + i = i" { arith }; rewrite [z, h1]; apply h7; assumption }
  have le "spec_lettered k w v g (spec_begins_at w v g e) = weigh k G 0"
  { apply lettered_is; intro; have y "32 < G (0 + i) /\ G (0 + i) < 256" { apply gs; assumption }; cases y; conjs { have z "0 + i = i" { arith }; rewrite [z, h1] } { assumption } }
  have wu "weigh (letters W) (text h a u) p = weigh k G 0" { arith }
  unfold_at wd [wide_def]
  have al "letters W = k /\ !i. i < letters W ==> (text h a u) (p + i) = G (0 + i)"
  { apply weigh_same { intro; conjs { apply h13; assumption } { apply h3 } } { assumption } { assumption } }
  cases al
  have sp "spec_spells k h a u p w v g (spec_begins_at w v g e) = 1"
  { apply spells_make; intro; have y "(text h a u) (p + i) = G (0 + i)" { apply h15; arith }; have z "0 + i = i" { arith }; rewrite [y, z, h1] }
  have pr "e < spec_prior w v g 1"
  { have y "32 < G (0 + 0) /\ G (0 + 0) < 256" { apply gs; assumption }; cases y; have z "0 + 0 = 0" { arith }; simp_at h16 [z, h1]
    have b "1 <= g" { by_cases "1 <= g" { assumption } have m "~(spec_begins_at w v g e + 1 <= g)" { arith }; simp_at h16 [spec_prior_def, m]; absurd | { have no "F" { arith }; absurd } }
    have d "DIFF 1 1 = 0" { diffs; arith }; have r "spec_prior w v g 1 = load 4 w v" { unfold [spec_prior_def]; simp [b, d] }; arith }
  unfold [spec_named_def, spec_written_def]; have kw "spec_word h a u p = k" { arith }; simp [pr, h10, sp, kw]
qed
theorem fixed_down: !k w v g. spec_fixed_words (k + 1) w v g = 1 ==> spec_fixed_words k w v g = 1 /\ spec_fixed_name_at w v g k = 1
proof intro; simp_at h1 [spec_fixed_words_next, yes]; conjs >> assumption qed

theorem fixed_at: !k j w v g. j < k ==> spec_fixed_words k w v g = 1 ==> spec_fixed_name_at w v g j = 1
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h3 [s]
  have d "spec_fixed_words n w v g = 1 /\ spec_fixed_name_at w v g n = 1" { apply fixed_down; assumption }; cases d
  by_cases "j = n" { rewrite [h6]; assumption }
  apply h1 { arith } { assumption }
qed

theorem entry_found: !k h a n p w wa wn e. e < k ==> k <= 4294967295 ==> spec_named h a n p w wa wn e = 1 ==> ~(spec_entry_of k h a n p w wa wn = 4294967295)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h5 [s, spec_entry_of_next]
  by_cases "spec_named h a n' p w wa wn n = 1" { simp_at h5 [h6]; have no "F" { arith }; absurd }
  simp_at h5 [h6]; have ne "~(e = n)" { intro; simp_at h4 [h7]; absurd }
  have r "~(spec_entry_of n h a n' p w wa wn = 4294967295)" { apply h1 "h" "a" "n'" "p" "w" "wa" "wn" "e" >> { assumption | arith } }; absurd
qed

theorem is_bool: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 0 <=> says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 0 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 98 (Byte 111 (Byte 111 (Byte 108 End))))" { simp [sound_word_def] }; have lw "letters (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) = 4" { simp [letters_def] }; have hw "heavy (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) 0 = 1651470188" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 0 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 0" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 0" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 98 (Byte 111 (Byte 111 (Byte 108 End))))" "h" "a" "u" "w" "v" "g" "p" "0" "4" "1651470188" >> assumption }
  intro; have b "spec_named h a u p w v g 0 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 0 + (i + 1))" "(Byte 98 (Byte 111 (Byte 111 (Byte 108 End))))" "h" "a" "u" "w" "v" "g" "p" "0" "4" "1651470188" >> { assumption | { simp } | { intro; have ii "i < 4" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "0" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "0" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_ind: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 12 <=> says (Byte 105 (Byte 110 (Byte 100 End))) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 1 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 105 (Byte 110 (Byte 100 End)))" { simp [sound_word_def] }; have lw "letters (Byte 105 (Byte 110 (Byte 100 End))) = 3" { simp [letters_def] }; have hw "heavy (Byte 105 (Byte 110 (Byte 100 End))) 0 = 6909540" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 12 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 12" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 12" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 105 (Byte 110 (Byte 100 End)))" "h" "a" "u" "w" "v" "g" "p" "12" "3" "6909540" >> assumption }
  intro; have b "spec_named h a u p w v g 12 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 12 + (i + 1))" "(Byte 105 (Byte 110 (Byte 100 End)))" "h" "a" "u" "w" "v" "g" "p" "12" "3" "6909540" >> { assumption | { simp } | { intro; have ii "i < 3" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "1" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "12" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_eq: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 28 <=> says (Byte 61 End) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 2 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 61 End)" { simp [sound_word_def] }; have lw "letters (Byte 61 End) = 1" { simp [letters_def] }; have hw "heavy (Byte 61 End) 0 = 61" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 28 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 28" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 28" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 61 End)" "h" "a" "u" "w" "v" "g" "p" "28" "1" "61" >> assumption }
  intro; have b "spec_named h a u p w v g 28 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 28 + (i + 1))" "(Byte 61 End)" "h" "a" "u" "w" "v" "g" "p" "28" "1" "61" >> { assumption | { simp } | { intro; have ii "i < 1" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "2" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "28" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_fun: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 30 <=> says (Byte 102 (Byte 117 (Byte 110 End))) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 3 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 102 (Byte 117 (Byte 110 End)))" { simp [sound_word_def] }; have lw "letters (Byte 102 (Byte 117 (Byte 110 End))) = 3" { simp [letters_def] }; have hw "heavy (Byte 102 (Byte 117 (Byte 110 End))) 0 = 6714734" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 30 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 30" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 30" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 102 (Byte 117 (Byte 110 End)))" "h" "a" "u" "w" "v" "g" "p" "30" "3" "6714734" >> assumption }
  intro; have b "spec_named h a u p w v g 30 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 30 + (i + 1))" "(Byte 102 (Byte 117 (Byte 110 End)))" "h" "a" "u" "w" "v" "g" "p" "30" "3" "6714734" >> { assumption | { simp } | { intro; have ii "i < 3" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "3" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "30" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_at: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 31 <=> says (Byte 64 End) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 4 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 64 End)" { simp [sound_word_def] }; have lw "letters (Byte 64 End) = 1" { simp [letters_def] }; have hw "heavy (Byte 64 End) 0 = 64" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 31 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 31" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 31" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 64 End)" "h" "a" "u" "w" "v" "g" "p" "31" "1" "64" >> assumption }
  intro; have b "spec_named h a u p w v g 31 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 31 + (i + 1))" "(Byte 64 End)" "h" "a" "u" "w" "v" "g" "p" "31" "1" "64" >> { assumption | { simp } | { intro; have ii "i < 1" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "4" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "31" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_pair: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 32 <=> says (Byte 37 (Byte 83 End)) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 5 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 37 (Byte 83 End))" { simp [sound_word_def] }; have lw "letters (Byte 37 (Byte 83 End)) = 2" { simp [letters_def] }; have hw "heavy (Byte 37 (Byte 83 End)) 0 = 9555" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 32 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 32" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 32" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 37 (Byte 83 End))" "h" "a" "u" "w" "v" "g" "p" "32" "2" "9555" >> assumption }
  intro; have b "spec_named h a u p w v g 32 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 32 + (i + 1))" "(Byte 37 (Byte 83 End))" "h" "a" "u" "w" "v" "g" "p" "32" "2" "9555" >> { assumption | { simp } | { intro; have ii "i < 2" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "5" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "32" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

theorem is_none: !m b z d e y n h a u w v g t c p. world m b z d e y n h a u w v g t c ==> (entry h a u w v g p = 33 <=> says (Byte 37 (Byte 90 End)) (text h a u) p)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fw "spec_fixed_words 7 w v g = 1" { apply w_fixed "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have q "spec_fixed_name_at w v g 6 = 1" { apply fixed_at "7" >> { assumption | arith } }
  simp_at q [spec_fixed_name_at_def, spec_fixed_place_def, spec_fixed_size_def, spec_fixed_code_def, yes]
  have sw "sound_word (Byte 37 (Byte 90 End))" { simp [sound_word_def] }; have lw "letters (Byte 37 (Byte 90 End)) = 2" { simp [letters_def] }; have hw "heavy (Byte 37 (Byte 90 End)) 0 = 9562" { simp [heavy_def] }
  split
  { intro; have b "spec_named h a u p w v g 33 = 1" { have bb "~(entry h a u w v g p = 4294967295)" { have ez "entry h a u w v g p = 33" { assumption }; simp [ez] }; note bw entry_word "h" "a" "u" "w" "v" "g" "p"; have ez "entry h a u w v g p = 33" { assumption }; simp_at bw [ez]; assumption }
    apply reads_right "(Byte 37 (Byte 90 End))" "h" "a" "u" "w" "v" "g" "p" "33" "2" "9562" >> assumption }
  intro; have b "spec_named h a u p w v g 33 = 1"
  { apply right_with "\i. spec_prior w v g (spec_begins_at w v g 33 + (i + 1))" "(Byte 37 (Byte 90 End))" "h" "a" "u" "w" "v" "g" "p" "33" "2" "9562" >> { assumption | { simp } | { intro; have ii "i < 2" { assumption }; note y w_letters "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "6" "i"; simp_at y [h1, spec_fixed_place_def, spec_fixed_size_def, ii]; conjs >> assumption } | { probe; fail } } }
  have f "~(entry h a u w v g p = 4294967295)" { unfold [entry_def]; apply entry_found "1048576" "h" "a" "u" "p" "w" "v" "g" "33" >> { assumption | arith } }
  apply w_single "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "p" >> { assumption | { apply entry_word; assumption } }
qed

