theorem shifted: !h a n p k. p <= n ==> text h (a + p) (DIFF n p) k = text h a n (p + k)
proof
  intro; unfold [text_def]; have e "a + (p + k) = a + p + k" { arith }; rewrite [e]
  by_cases "p + k < n" { have x "k < DIFF n p" { diffs; arith }; simp [x, h2] }
  have x "~(k < DIFF n p)" { diffs; arith }; simp [x, h2]
qed

theorem weigh_exists: ?f. (!(s:num -> num) (p:num). f 0 s p = 0) /\ (!n s p. f (SUC n) s p = f n s p * 256 + s (p + n))
proof
  use num_rec "\(s:num -> num) (p:num). 0" "\(g:(num -> num) -> num -> num) (n:num) (s:num -> num) p. g s p * 256 + s (p + n)"
  exists "g"; simp
qed

specify weigh_def weigh weigh_exists;

theorem weigh_0: !s p. weigh 0 s p = 0
proof simp [weigh_def] qed

theorem weigh_next: !n s p. weigh (n + 1) s p = weigh n s p * 256 + s (p + n)
proof intro; have e "n + 1 = SUC n" { arith }; rewrite [e]; note d weigh_def; cases d; apply h2 qed

theorem decimal_0: !s p. decimal 0 s p = 0
proof simp [decimal_def] qed

theorem decimal_next: !n s p. decimal (n + 1) s p = decimal n s p * 10 + DIFF (s (p + n)) 48
proof intro; have e "n + 1 = SUC n" { arith }; rewrite [e]; note d decimal_def; cases d; apply h2 qed

theorem packed_is: !k h a n p. p <= n ==> spec_packed k h (a + p) (DIFF n p) = weigh k (text h a n) p
proof
  apply num_induct
  { intro; rewrite [spec_packed_0, weigh_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_packed_next, weigh_next, byte_after]
  have e "spec_packed n h (a + p) (DIFF n' p) = weigh n (text h a n') p" { apply h1; assumption }
  have f "text h (a + p) (DIFF n' p) n = text h a n' (p + n)" { apply shifted; assumption }
  rewrite [e, f]
qed

theorem number_is: !k h a n p. p <= n ==> spec_number k h (a + p) (DIFF n p) = decimal k (text h a n) p
proof
  apply num_induct
  { intro; rewrite [spec_number_0, decimal_0] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s, spec_number_next, decimal_next, byte_after]
  have e "spec_number n h (a + p) (DIFF n' p) = decimal n (text h a n') p" { apply h1; assumption }
  have f "text h (a + p) (DIFF n' p) n = text h a n' (p + n)" { apply shifted; assumption }
  rewrite [e, f]
qed

theorem inside: !h a n p. 32 < text h a n p ==> p < n
proof
  intro; by_cases "p < n" { assumption }
  unfold_at h1 [text_def]; simp_at h1 [h2]; absurd
qed

theorem place_letter: !k s x p. 0 < k /\ place k s x p ==> 32 < s p
proof
  intro; note z num_cases "k"; cases z { arith }
  simp_at h2 [h3]; unfold_at h2 [place_next]; assumption
qed

theorem number_read: !k h a n x v. 0 < k /\ number_at (text h a n) x k v ==> v = spec_value_in h a n (spec_start_of k h a n x)
proof
  intro; unfold_at h2 [number_at_def]; have e "p = spec_start_of k h a n x" { apply place_is; assumption }
  have w "n' = spec_word h a n p" { apply word_is; assumption }
  have l "32 < text h a n p" { apply place_letter "k" "text h a n" "x" >> assumption }
  have i "p < n" { apply inside "h" "a"; assumption }; have j "p <= n" { arith }
  unfold [spec_value_in_def]; have z "spec_start_of k h a n x = p" { arith }; rewrite [z]; simp [j]
  have q "spec_number (spec_word h a n p) h (a + p) (DIFF n p) = decimal (spec_word h a n p) (text h a n) p" { apply number_is; assumption }
  rewrite [q, h5, w]
qed

primrec letters:
  (letters End = 0) /\
  (!c w. letters (Byte c w) = letters w + 1);

primrec heavy:
  (!v. heavy End v = v) /\
  (!c w v. heavy (Byte c w) v = heavy w (v * 256 + c));

primrec spelled:
  (!i. spelled End i = 0) /\
  (!c w i. spelled (Byte c w) i = (if i = 0 then c else spelled w (DIFF i 1)));

primrec sound_word:
  (sound_word End <=> T) /\
  (!c w. sound_word (Byte c w) <=> 32 < c /\ c < 256 /\ sound_word w);

theorem says_weigh: !w s p q m. says w s p ==> p = q + m ==> weigh (m + letters w) s q = heavy w (weigh m s q)
proof
  apply bytes_induct
  { intro; have e "m + 0 = m" { arith }; rewrite [letters_def, heavy_def, e] }
  intro; unfold_at h2 [says_def]; have e "m + letters (Byte x0 x1) = (m + 1) + letters x1" { rewrite [letters_def]; arith }
  rewrite [e]; have i "weigh ((m + 1) + letters x1) s q = heavy x1 (weigh (m + 1) s q)" { apply h1 "s" "p + 1" { assumption } { arith } }
  have v "s (q + m) = x0" { rewrite [h3] | { have z "s (q + m) = s p" { rewrite [h3] }; arith } }; rewrite [i, heavy_def, weigh_next, v]
qed

theorem says_wide: !w s p. sound_word w ==> says w s p ==> wide s p (letters w)
proof
  apply bytes_induct
  { intro; unfold_at h2 [says_def]; unfold [wide_def, letters_def]; conjs { intro; arith } { have e "p + 0 = p" { arith }; rewrite [e]; assumption } }
  intro; unfold_at h2 [sound_word_def]; unfold_at h3 [says_def]
  have w "wide s (p + 1) (letters x1)" { apply h1 >> assumption }; unfold_at w [wide_def]
  unfold [wide_def, letters_def]; conjs
  { intro; by_cases "i = 0" { have e "p + i = p" { arith }; rewrite [e]; arith }
    have e "p + i = p + 1 + DIFF i 1" { diffs; arith }; rewrite [e]; apply h7; diffs; arith }
  have e "p + (letters x1 + 1) = p + 1 + letters x1" { arith }; rewrite [e]; assumption
qed

theorem weigh_positive: !n s p. (!i. i < n ==> 32 < s (p + i)) ==> 0 < n ==> 0 < weigh n s p
proof
  apply num_induct { intro; arith }
  intro; have s1 "SUC n = n + 1" { arith }; rewrite [s1, weigh_next]; have g "32 < s (p + n)" { apply h2; arith }; arith
qed

theorem weigh_same: !n k s p t q. (!i. i < n ==> 32 < s (p + i) /\ s (p + i) < 256) ==> (!i. i < k ==> 32 < t (q + i) /\ t (q + i) < 256) ==>
  weigh n s p = weigh k t q ==> n = k /\ !i. i < n ==> s (p + i) = t (q + i)
proof
  apply num_induct
  { intro; simp_at h3 [weigh_0]; by_cases "k = 0" { conjs { arith } { intro; arith } }
    have g "0 < weigh k t q" { apply weigh_positive { intro; have y "32 < t (q + i) /\ t (q + i) < 256" { apply h2; assumption }; cases y; assumption } { arith } }; arith }
  intro; note z num_cases "k"; have s1 "SUC n = n + 1" { arith }; cases z
  { simp_at h4 [h5, weigh_0]; have g "0 < weigh (SUC n) s p" { apply weigh_positive { intro; have y "32 < s (p + i) /\ s (p + i) < 256" { apply h2; assumption }; cases y; assumption } { arith } }; simp_at g [s1]; have no "F" { arith }; absurd }
  have s2 "SUC m = m + 1" { arith }; have e "weigh (SUC n) s p = weigh (SUC m) t q" { rewrite [h4, h5] }
  simp_at e [s1, s2, weigh_next]
  have a "32 < s (p + n) /\ s (p + n) < 256" { apply h2; arith }; have b "32 < t (q + m) /\ t (q + m) < 256" { apply h3; arith }
  cases a; cases b
  have c "weigh n s p = weigh m t q /\ s (p + n) = t (q + m)" { conjs >> arith }; cases c
  have d "n = m /\ !i. i < n ==> s (p + i) = t (q + i)" { apply h1 >> { assumption | { intro; apply h2; arith } | { intro; apply h3; arith } } }
  cases d; conjs { arith }
  intro; by_cases "i = n" { have im "i = m" { arith }; have u "s (p + i) = s (p + n)" { rewrite [h16] }; have v "t (q + i) = t (q + m)" { rewrite [im] }; arith }
  apply h14; arith
qed

theorem spelled_says: !w k t. sound_word w ==> (!i. t (k + i) = spelled w i) ==> says w t k
proof
  apply bytes_induct
  { intro; unfold [says_def]; have g "t k = 0" { note a h2 "0"; simp_at a [spelled_def]; assumption }; simp [g] }
  intro; unfold_at h2 [sound_word_def]; unfold [says_def]; conjs
  { note a h3 "0"; simp_at a [spelled_def]; assumption }
  apply h1 { assumption }
  intro; have e "k + 1 + i = k + (i + 1)" { arith }; rewrite [e, h3, spelled_def]; have z "~(i + 1 = 0)" { arith }; have d "DIFF (i + 1) 1 = i" { diffs; arith }; simp [z, d]
qed

theorem says_moved: !w s p t q. says w t q ==> sound_word w ==> wide s p (letters w) ==> (!i. i < letters w ==> s (p + i) = t (q + i)) ==> says w s p
proof
  apply bytes_induct
  { intro; unfold [says_def]; unfold_at h3 [wide_def, letters_def]; simp_at h5 []; assumption }
  intro; unfold_at h2 [says_def]; unfold_at h3 [sound_word_def]; unfold_at h4 [wide_def, letters_def]; unfold [says_def]; simp_at h5 [letters_def]; conjs
  { have g "s (p + 0) = t (q + 0)" { apply h5; arith }; simp_at g []; arith }
  apply h1 "s" "p + 1" "t" "q + 1" { assumption } { assumption }
  { unfold [wide_def]; conjs
    { intro; have e "p + 1 + i = p + (i + 1)" { arith }; rewrite [e]; apply h4; arith }
    have e "p + 1 + letters x1 = p + (letters x1 + 1)" { arith }; rewrite [e]; assumption }
  intro; have e "p + 1 + i = p + (i + 1)" { arith }; have f "q + 1 + i = q + (i + 1)" { arith }; rewrite [e, f]; apply h5; arith
qed

theorem says_heavy: !w s p. says w s p ==> weigh (letters w) s p = heavy w 0
proof
  intro; note a says_weigh "w" "s" "p" "p" "0"; have e "0 + letters w = letters w" { arith }; have f "p = p + 0" { arith }
  simp_at a [e, weigh_0]; apply a | assumption
qed

theorem spelled_small: !w i. sound_word w ==> spelled w i < 256
proof
  apply bytes_induct { intro; simp [spelled_def] }
  intro; unfold_at h2 [sound_word_def]; by_cases "i = 0" { simp [spelled_def, h5]; assumption }
  simp [spelled_def, h5]; apply h1; assumption
qed

theorem word_known: !w s p n. sound_word w /\ wide s p n /\ (!i. s i < 256) /\ weigh n s p = heavy w 0 ==> says w s p
proof
  intro; have t "says w (spelled w) 0" { apply spelled_says { assumption } { intro; have e "0 + i = i" { arith }; rewrite [e] } }
  have v "wide (spelled w) 0 (letters w)" { apply says_wide >> assumption }
  have k "weigh n s p = weigh (letters w) (spelled w) 0" { have g "weigh (letters w) (spelled w) 0 = heavy w 0" { apply says_heavy; assumption }; arith }
  have c "!i. i < letters w ==> 32 < spelled w (0 + i) /\ spelled w (0 + i) < 256"
    { unfold_at v [wide_def]; intro; conjs { apply h5; assumption } { apply spelled_small; assumption } }
  have b "!i. i < n ==> 32 < s (p + i) /\ s (p + i) < 256" { unfold_at h2 [wide_def]; intro; conjs { apply h2; assumption } { apply h3 } }
  have q "n = letters w /\ !i. i < n ==> s (p + i) = spelled w (0 + i)" { apply weigh_same >> assumption }
  cases q; have m "wide s p (letters w)" { rewrite [h5] | { have r "letters w = n" { arith }; rewrite [r]; assumption } }
  apply says_moved "w" "s" "p" "spelled w" "0" { assumption } { assumption } { assumption } { intro; apply h6; arith }
qed

theorem key_says: !w h a n p. sound_word w /\ (!i. text h a n i < 256) /\ p <= n ==> (says w (text h a n) p <=> spec_key h a n p = heavy w 0)
proof
  intro; have e "spec_key h a n p = weigh (spec_word h a n p) (text h a n) p"
    { unfold [spec_key_def]; simp [h3]; apply packed_is; assumption }
  rewrite [e]; split
  { intro; have v "wide (text h a n) p (letters w)" { apply says_wide >> assumption }
    have l "letters w = spec_word h a n p" { apply word_is; assumption }
    have g "weigh (letters w) (text h a n) p = heavy w 0" { apply says_heavy; assumption }; simp_at g [l]; assumption }
  intro; apply word_known "w" "text h a n" "p" "spec_word h a n p"; conjs >> { assumption | apply word_wide }
qed
