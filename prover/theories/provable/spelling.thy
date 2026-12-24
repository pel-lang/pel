theorem yes_if: !p. (if p then 1 else 0) = 1 ==> p
proof intro; by_cases "p:bool" { assumption } simp_at h1 [h2]; absurd qed

define rightly h a n x m = (
  (!k. k <= m ==> place k (text h a n) x (spec_start_of k h a n x)) /\
  closes_at (text h a n) x m /\
  !k. k < m ==> spec_form_in h a n x k = 1 ==> number_at (text h a n) x (k + 1) (spec_ref_in h a n x (k + 1)));

theorem spaced_facts: !m h a n x c. spec_spaced m h a n x c = 1 ==> !j. j < m ==>
  spec_last_byte h a n (spec_start_of (j + 1) h a n x) = 32 /\ 1 <= spec_word h a n (spec_start_of (j + 1) h a n x) /\
  (spec_form c j = 1 ==> spec_figures h a n (spec_start_of (j + 1) h a n x) = 1)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h2 [s, spec_spaced_next, yes]
  by_cases "j = n" { rewrite [h7]; conjs { assumption } { assumption } { intro; cases h6 { have no "F" { arith }; absurd } { cases h6; assumption } } }
  apply h1 { assumption } { arith }
qed

theorem digits_all: !k h a n. spec_digits k h a n = 1 ==> !i. i < k ==> 48 <= text h a n i /\ text h a n i <= 57
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have s "SUC n = n + 1" { arith }; simp_at h2 [s, spec_digits_next, yes, spec_digit_def, byte_after]
  by_cases "i = n" { rewrite [h6]; conjs >> assumption }
  apply h1 { assumption } { arith }
qed

theorem figures_number: !h a n x k. place k (text h a n) x (spec_start_of k h a n x) ==> spec_figures h a n (spec_start_of k h a n x) = 1 ==>
  number_at (text h a n) x k (spec_ref_in h a n x k)
proof
  intro; simp_at h2 [spec_figures_def, yes]; unfold [number_at_def, spec_ref_in_def, spec_value_in_def]; simp [h2]
  exists "spec_start_of k h a n x"; conjs { assumption }
  exists "spec_word h a n (spec_start_of k h a n x)"; conjs { apply word_wide }
  { intro; have q "text h (a + spec_start_of k h a n x) (DIFF n (spec_start_of k h a n x)) i = text h a n (spec_start_of k h a n x + i)" { apply shifted; assumption }
    note d digits_all "spec_word h a n (spec_start_of k h a n x)" "h" "a + spec_start_of k h a n x" "DIFF n (spec_start_of k h a n x)"
    have e "48 <= text h (a + spec_start_of k h a n x) (DIFF n (spec_start_of k h a n x)) i /\ text h (a + spec_start_of k h a n x) (DIFF n (spec_start_of k h a n x)) i <= 57" { apply d >> assumption }
    simp_at e [q]; conjs >> assumption }
  apply number_is; assumption
qed

theorem spelled_right: !h a n x. spec_spelled h a n x = 1 ==> rightly h a n x (spec_count n h a n x 0) /\ spec_arity_ok (spec_kind_in h a n x) (spec_count n h a n x 0) = 1
proof
  intro; simp_at h1 [spec_spelled_def, yes, spec_ended_def]; split
  { unfold [rightly_def]
    have f "!j. j < spec_count n h a n x 0 ==> spec_last_byte h a n (spec_start_of (j + 1) h a n x) = 32 /\ 1 <= spec_word h a n (spec_start_of (j + 1) h a n x) /\ (spec_form (spec_code (spec_key h a n x)) j = 1 ==> spec_figures h a n (spec_start_of (j + 1) h a n x) = 1)" { apply spaced_facts; assumption }
    have p "!k. k <= spec_count n h a n x 0 ==> place k (text h a n) x (spec_start_of k h a n x)"
    { intro; apply place_start; intro; have g "j < spec_count n h a n x 0" { arith }; note q f "j"; cases q; conjs >> assumption }
    conjs { assumption } { apply closes_start >> { assumption | { apply p; arith } } }
    intro; apply figures_number { apply p; arith } { note q f "k"; cases q; unfold_at h5 [spec_form_in_def]; apply h8; assumption } }
  assumption
qed
