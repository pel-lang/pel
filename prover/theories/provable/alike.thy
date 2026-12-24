define text (h:num -> num) a n = (\i:num. if i < n then h (a + i) else 0);

theorem byte_after: !h a n p. spec_last_byte h a n (p + 1) = text h a n p
proof
  intro; unfold [spec_last_byte_def, text_def]; by_cases "p < n"
  { have x "p + 1 <= n" { arith }; have y "1 <= p + 1" { arith }; have z "DIFF (p + 1) 1 = p" { diffs; arith }; simp [x, y, z, h1] }
  have x "~(p + 1 <= n)" { arith }; simp [x, h1]
qed

theorem width_facts: !k h a n. spec_width k h a n <= k /\ (!i. i < spec_width k h a n ==> 32 < h (a + i)) /\
  (spec_width k h a n < k ==> ~(32 < h (a + spec_width k h a n)))
proof
  apply num_induct
  { intro; rewrite [spec_width_0]; conjs { arith } { intro; arith } { intro; absurd } }
  intro; note e spec_width_next "n" "h" "a" "n'"; have s "SUC n = n + 1" { arith }; rewrite [s, e]; note f h1 "h" "a" "n'"; cases f
  by_cases "spec_width n h a n' = n"
  { by_cases "32 < h (a + n)"
    { simp [h5, h6]; conjs >> { arith | { intro; arith } | { intro; by_cases "i = n" { rewrite [h8]; assumption } apply h3; arith } } }
    { simp [h5, h6]; conjs >> { arith | { intro; apply h3; arith } | { intro; assumption } | assumption } } }
  simp [h5]; conjs >> { arith | assumption | { intro; apply h4; arith } }
qed

theorem wide_from: !h a n p w. p <= n /\ w <= DIFF n p /\ (!i. i < w ==> 32 < h (a + p + i)) /\ (w < DIFF n p ==> ~(32 < h (a + p + w))) ==>
  wide (text h a n) p w
proof
  intro; unfold [wide_def, text_def]; have r "!i. a + (p + i) = a + p + i" { intro; arith }; rewrite [r]; conjs
  { intro; have x "p + i < n" { diffs; arith }; simp [x]; apply h3; assumption }
  by_cases "p + w < n" { simp [h5]; apply h4; diffs; arith }
  simp [h5]
qed

theorem word_wide: !h a n p. wide (text h a n) p (spec_word h a n p)
proof
  intro; unfold [spec_word_def]; by_cases "p <= n"
  { simp [h1]; apply wide_from; note f width_facts "DIFF n p" "h" "a + p" "DIFF n p"; cases f; conjs >> assumption }
  simp [h1]; unfold [wide_def, text_def]; have x "~(p < n)" { arith }; conjs { intro; arith } { simp [x] }
qed

theorem word_is: !h a n p w. wide (text h a n) p w ==> w = spec_word h a n p
proof
  intro; note q word_wide "h" "a" "n" "p"; apply wide_one "text h a n" "p" >> assumption
qed

theorem place_is: !k h a n x p. place k (text h a n) x p ==> p = spec_start_of k h a n x
proof
  apply num_induct
  { intro; simp_at h1 [place_zero]; simp [spec_start_of_0, h1] }
  intro; unfold_at h2 [place_next]; have s "SUC n = n + 1" { arith }; rewrite [s, spec_start_of_next]
  have e "q = spec_start_of n h a n' x" { apply h1; assumption }; have w "n'' = spec_word h a n' q" { apply word_is; assumption }
  rewrite [h5, w, e]; arith
qed

theorem byte_here: !h a n p v. spec_last_byte h a n (p + 1) = v ==> text h a n p = v
proof
  intro; note b byte_after "h" "a" "n" "p"; arith
qed

theorem word_lead: !h a n p. 1 <= spec_word h a n p ==> 32 < text h a n p
proof
  intro; note w word_wide "h" "a" "n" "p"; unfold_at w [wide_def]; have x "32 < text h a n (p + 0)" { apply h2; arith }; have y "p + 0 = p" { arith }; simp_at x [y]; assumption
qed

theorem place_start: !k h a n x. (!j. j < k ==> spec_last_byte h a n (spec_start_of (j + 1) h a n x) = 32 /\ 1 <= spec_word h a n (spec_start_of (j + 1) h a n x)) ==>
  place k (text h a n) x (spec_start_of k h a n x)
proof
  apply num_induct
  { intro; simp [place_zero, spec_start_of_0] }
  intro; have s "SUC n = n + 1" { arith }; unfold [place_next]; rewrite [s, spec_start_of_next]
  exists "spec_start_of n h a n' x" "spec_word h a n' (spec_start_of n h a n' x)"
  have f "spec_last_byte h a n' (spec_start_of (n + 1) h a n' x) = 32 /\ 1 <= spec_word h a n' (spec_start_of (n + 1) h a n' x)" { apply h2; arith }
  cases f; simp_at h3 [spec_start_of_next]; simp_at h4 [spec_start_of_next]
  conjs { apply h1; intro; apply h2; arith } { apply word_wide } { apply byte_here; assumption } { arith } { apply word_lead; assumption }
qed

theorem closes_is: !k h a n x. closes_at (text h a n) x k ==> spec_last_byte h a n (spec_start_of (k + 1) h a n x) = 10
proof
  intro; unfold_at h1 [closes_at_def]; have e "p = spec_start_of k h a n x" { apply place_is; assumption }
  have w "n' = spec_word h a n p" { apply word_is; assumption }; rewrite [spec_start_of_next, byte_after]; simp_at h3 [w, e]; assumption
qed

theorem closes_start: !k h a n x. place k (text h a n) x (spec_start_of k h a n x) /\ spec_last_byte h a n (spec_start_of (k + 1) h a n x) = 10 ==>
  closes_at (text h a n) x k
proof
  intro; unfold [closes_at_def]; exists "spec_start_of k h a n x" "spec_word h a n (spec_start_of k h a n x)"
  conjs { assumption } { apply word_wide } { apply byte_here; simp_at h2 [spec_start_of_next]; assumption }
qed
