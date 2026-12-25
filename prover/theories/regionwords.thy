define region_words s =
  sq_of (DIV (sq_len s) 8) (\i. load 8 (sq_at s) (8 * i));

define region_words_pre (P:seq -> num -> num -> num -> bool) s n m x = P (region_words s) n m x;

define region_words_post (E:seq -> num -> num -> num -> seq -> num -> bool) s n m x u v =
  (E (region_words s) n m x (region_words u) v /\
   (!i. 8 * DIV (sq_len s) 8 <= i /\ i < sq_len s ==> sq_at u i = sq_at s i));

theorem region_rebase: !n (h:num -> num) b j.
  load n (\i. h (b + i)) j = load n h (b + j)
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def, h1]; have eq "b + (j + 1) = b + j + 1" { arith }; rewrite [eq] }
qed

theorem region_words_of: !l (h:num -> num) b.
  region_words (sq_of l (\j. h (b + j))) = sq_of (DIV l 8) (\i. load 8 h (b + 8 * i))
proof
  intro; unfold [region_words_def, sq_len_of]
  apply sq_ext { simp }
  { intro; unfold_at h1 [sq_len_of]
    have bound "DIV l 8 * 8 <= l" { apply div_mul_le; arith }
    have eq "load 8 (sq_at (sq_of l (\j. h (b + j)))) (8 * i) = load 8 (\j. h (b + j)) (8 * i)"
      { apply load_same; intro; have below "j < l" { arith }; simp [below] }
    rewrite [sq_at_of_if, h1]; rewrite [eq, region_rebase] }
qed

define region_word_code = Cons (Movz 5 8) (Cons (Udiv 1 1 5) Nil);

compute region_word_stub = lay region_word_code [region_word_code_def, split_word_def];

theorem region_word_loaded: !h p. aligned p /\ loaded region_word_stub h p ==>
  installed region_word_code (fetch h) p
proof
  unfold [region_word_stub_def, region_word_code_def]
  repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } }
  intro; apply load_nil >> assumption
qed

theorem region_word_size: blen region_word_stub = 8
proof simp [region_word_stub_def, blen_def] qed

define region_word_regs (r:num -> num) = UPDATE (UPDATE r 5 8) 1 (DIV (r 1) 8);

theorem region_word_start: !f R W p (r:num -> num) z c h nf vf.
  installed region_word_code f p /\ p + 8 < WORD ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\
      (at u (\j w x q g. g = h /\ q = p + 8 /\ j = region_word_regs r))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_word_code f p" { assumption }
  unfold_at inst [region_word_code_def, installed_def, add_assoc]
  run_to "p + 8" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, region_word_regs_def, update_at, update_same, WDIV_def]
    }
  }
qed

theorem region_word_enter: !R W p (r:num -> num) z c h nf vf.
  aligned p /\ loaded region_word_stub h p /\ p + 8 < WORD /\ untouched W p (p + 8) ==>
  ?w x i j. runs R W (Mach r z c p h nf vf) (Mach (region_word_regs r) w x (p + 8) h i j)
proof
  intro
  have ins "installed region_word_code (fetch h) p" { apply region_word_loaded >> assumption }
  have mask "installed region_word_code (within p (p + 8) (fetch h)) p"
    { apply installed_within >> { assumption | arith | { simp [region_word_code_def, size_def]; arith } } }
  use region_word_start "within p (p + 8) (fetch h)" "R" "W" "p" "r" "z" "c" "h" "nf" "vf"
  use mach_cases "u"
  unfold_at h6 [h7, at_def]; unfold_at h5 [h7, h6, h8, h9]
  exists "x1" "x2" "x5" "x6"
  apply start_conv "R" "W" "p" "p + 8" "h" >> { assumption | intro >> simp }
qed

theorem region_word_more: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem region_word_ready: !R W r h need j.
  fine r h /\ stack R W r need /\ j = region_word_regs r ==>
  fine j h /\ stack R W j need /\ abi j r /\
  j 0 = r 0 /\ j 1 = DIV (r 1) 8 /\ j 2 = r 2 /\ j 3 = r 3 /\ j 4 = r 4 /\
  j 30 = r 30 /\ j 31 = r 31
proof
  intro
  have reg "!q. r q < WORD" { unfold_at h1 [fine_def]; assumption }
  have div "DIV (r 1) 8 <= r 1" { apply div_le; arith }
  have lim "r 1 < WORD" { apply reg }
  unfold [h3, region_word_regs_def]
  conjs >> {
    { apply fine_update { apply fine_update >> { assumption | arith [WORD_def] } } { arith } }
    | { unfold_at h2 [stack_def]; simp [stack_def, update_at, update_same] }
    | { repeat { apply abi_low { arith } }; apply abi_same }
    | simp [update_at, update_same]
  }
qed

define region_word_function image size need P E =
  (!R W h p r z w nf vf.
   loaded image h p /\ aligned p /\ p + size < WORD /\ untouched W p (p + size) /\
   fine r h /\ stack R W r need /\
   r 0 + 8 * r 1 < WORD /\ r 1 < 1152921504606846976 /\
   (!x. r 0 <= x /\ x < r 0 + 8 * r 1 ==> R x /\ W x /\ ~(r 31 <= x + need /\ x < r 31)) /\
   P (sq_of (r 1) (\i. load 8 h (r 0 + 8 * i))) (r 2) (r 3) (r 4) ==>
   ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
     (?u. (sq_len u = r 1 /\ (!i. i < r 1 ==> load 8 h1 (r 0 + 8 * i) = sq_at u i)) /\
          E (sq_of (r 1) (\i. load 8 h (r 0 + 8 * i))) (r 2) (r 3) (r 4) u (k 0)) /\
     abi k r /\ (!x. ~(r 31 <= x + need /\ x < r 31) /\ ~(r 0 <= x /\ x < r 0 + 8 * r 1) ==> h1 x = h x));

theorem region_words_at: !h b l u.
  sq_len u = DIV l 8 /\ (!i. i < DIV l 8 ==> load 8 h (b + 8 * i) = sq_at u i) ==>
  region_words (sq_of l (\i. h (b + i))) = u
proof
  intro; rewrite [region_words_of]
  apply sq_ext { simp [h1] }
  { intro; unfold_at h3 [sq_len_of]; simp [h3, h2] }
qed

theorem region_word_adapter: !image nbytes need P E.
  region_word_function image nbytes need P E ==>
  region_function (join region_word_stub image) (8 + nbytes) need (region_words_pre P) (region_words_post E)
proof
  intro; unfold_at h1 [region_word_function_def]
  unfold [region_function_def]; intro
  unfold_at h2 [loaded_join, region_word_size]
  have a "aligned (p + 8)" { have z "aligned (p + 4 * 2)" { apply aligned_far; assumption }; simp_at z []; assumption }
  have end "p + 8 < WORD" { arith }
  have upper "p + 8 + nbytes < WORD" { arith }
  have protect "untouched W p (p + 8)" { unfold_at h5 [untouched_def]; unfold [untouched_def]; intro; apply h5 "q" >> { arith | assumption } }
  have rest "untouched W (p + 8) (p + 8 + nbytes)" { unfold_at h5 [untouched_def]; unfold [untouched_def]; intro; apply h5 "q" >> { arith | assumption } }
  use region_word_enter "R" "W" "p" "r" "z" "w" "h" "nf" "vf"
  have same "region_word_regs r = region_word_regs r" { simp }
  use region_word_ready "R" "W" "r" "h" "need" "region_word_regs r"
  have d "DIV (r 1) 8 * 8 <= r 1" { apply div_mul_le; arith }
  have sp "region_word_regs r 31 = r 31" { assumption }
  have ra "region_word_regs r 30 = r 30" { assumption }
  have below "region_word_regs r 0 + 8 * region_word_regs r 1 < WORD" { arith }
  have length "region_word_regs r 1 < 1152921504606846976" { arith }
  have valid "!q. region_word_regs r 0 <= q /\ q < region_word_regs r 0 + 8 * region_word_regs r 1 ==> R q /\ W q /\ ~(region_word_regs r 31 <= q + need /\ q < region_word_regs r 31)"
    { intro; rewrite [sp]; have at "r 0 + DIFF q (r 0) = q" { diffs; arith }
      have rw "R (r 0 + DIFF q (r 0)) /\ W (r 0 + DIFF q (r 0)) /\ ~(r 31 <= r 0 + DIFF q (r 0) + need /\ r 0 + DIFF q (r 0) < r 31)" { apply h10; diffs; arith }
      unfold_at rw [at]; conjs >> assumption }
  have pre "P (sq_of (region_word_regs r 1) (\k. load 8 h (region_word_regs r 0 + 8 * k))) (region_word_regs r 2) (region_word_regs r 3) (region_word_regs r 4)"
    { unfold_at h11 [region_words_pre_def, view_def, region_words_of]
      simp [region_word_regs_def, update_at, update_same] }
  use h1 "R" "W" "h" "p + 8" "region_word_regs r" "w'" "x" "i" "j"
  unfold_at h24 [ra]; unfold_at h25 [h18]; unfold_at h26 [h18, h17]
  unfold_at h27 [h17, h18, h19, h20, h21]
  unfold_at h29 [h17, h18, sp]
  have after "region_words (sq_of (r 1) (\i. h1 (r 0 + i))) = u" { apply region_words_at >> assumption }
  exists "k" "z1" "w1" "h1" "nf1" "vf1"
  conjs
  { apply region_word_more "R" "W" "Mach r z w p h nf vf" "Mach (region_word_regs r) w' x (p + 8) h i j" >> assumption }
  { exists "sq_of (r 1) (\i. h1 (r 0 + i))"
    unfold [region_words_post_def, view_def]
    conjs >> {
      simp |
      { intro; simp } |
      { rewrite [after, region_words_of]; assumption } |
      { intro; unfold_at h30 [sq_len_of]; unfold_at h31 [sq_len_of]
        have tail "R (r 0 + i') /\ W (r 0 + i') /\ ~(r 31 <= r 0 + i' + need /\ r 0 + i' < r 31)" { apply h10; assumption }
        cases tail; simp [h31]; apply h29 >> { assumption | { intro; arith } } }
    } }
  { apply abi_link "k" "region_word_regs r" >> assumption }
  { intro; apply h29 >> { assumption | { intro; apply h31 >> arith } } }
qed

define region_word_bounds s n m x =
  (sq_len s <= 35184372088832 /\ n < 8 * sq_len s + 8 /\
   0 < m /\ m < 8 * sq_len s + 8 /\ x < WORD);

theorem region_word_limit: !s n m x.
  region_bounds s n m x ==> region_word_bounds (region_words s) n m x
proof
  intro; unfold_at h1 [region_bounds_def, region_limit_def]
  have ok "0 < 8" { arith }
  use div_mod "sq_len s" "8"
  unfold [region_word_bounds_def, region_words_def, sq_len_of]
  conjs >> arith
qed

theorem region_word_gate: !P E.
  (!s n m x. region_word_bounds s n m x ==> P s n m x) /\
  (!s n m x u v. region_word_bounds s n m x /\ sq_len u = sq_len s /\ E s n m x u v ==> v < 18446744073709551615) ==>
  region_interface (region_words_pre P) (region_words_post E)
proof
  intro; unfold [region_interface_def]
  split
  { intro; unfold [region_words_pre_def]; apply h1; apply region_word_limit; assumption }
  { intro; unfold_at h5 [region_words_post_def]
    apply h2 "region_words s" "n" "m" "x" "region_words u" >>
      { { apply region_word_limit; assumption } | { simp [region_words_def, h4] } | assumption } }
qed

theorem region_word_size_join: !image. blen (join region_word_stub image) = 8 + blen image
proof intro; simp [region_word_stub_def, join_def, blen_def]; arith qed
